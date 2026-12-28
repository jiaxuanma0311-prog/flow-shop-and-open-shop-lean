import EliminateAsymptotic
import RunOpenCNF

namespace SharpFlow.Advice
namespace Eliminate

open FlowShop.OpenShop.Global.Assembly.Construction (Cl Var)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal meaning Satisfiable)

variable {m n : Nat}

def literal (a : Literal m) : Net Port :=
  let w := Net.ret (Port.bit a.1.val)
  if a.2 then w.neg else w

def assignment (y : Bits) (v : Var m) : Prop := atBit y v.val = true

theorem literal_ok (a : Literal m) (w : Bits) :
    (literal a).run (read [] w) = true ↔ meaning (assignment w) a := by
  by_cases h : a.2 = true
  · simp [literal,h,meaning,assignment,read,Net.run]
  · simp [literal,h,meaning,assignment,read,Net.run]

def clause (a b c : Literal m) := (literal a).disj ((literal b).disj (literal c))

theorem clause_ok (a b c : Literal m) (w : Bits) :
    (clause a b c).run (read [] w) = true ↔
    meaning (assignment w) a ∨ meaning (assignment w) b ∨ meaning (assignment w) c := by
  simp only [clause,Net.disj_eval,Bool.or_eq_true,literal_ok]

def andAll {α : Type} (p : α → Net Port) : List α → Net Port
  | [] => .ret (.lit true)
  | a::as => (p a).conj (andAll p as)

theorem andAll_ok {α : Type} (p : α → Net Port) (as : List α) (w : Bits) :
    (andAll p as).run (read [] w) = true ↔ ∀ a ∈ as, (p a).run (read [] w) = true := by
  induction as with
  | nil => simp [andAll,Net.run,read]
  | cons a as ih => simp [andAll,ih]

def raw (a b c : Cl n → Literal m) :=
  andAll (fun j => clause (a j) (b j) (c j)) (List.finRange (n+1))

theorem raw_ok (a b c : Cl n → Literal m) :
    (∃ w : Bits, w.length = m ∧ (raw a b c).run (read [] w) = true) ↔ Satisfiable a b c := by
  constructor
  · rintro ⟨w,_,hw⟩
    refine ⟨assignment w, fun j => ?_⟩
    apply (clause_ok _ _ _ _).mp
    exact (andAll_ok _ _ _).mp hw j
      (List.mem_iff_getElem.mpr ⟨j.val,by simp [j.isLt],by rw [List.getElem_finRange];rfl⟩)
  · classical
    rintro ⟨x,hx⟩
    let w := List.ofFn (fun j : Fin m => decide (x j))
    have e : assignment (m:=m) w = x := by
      funext i
      simp [assignment,w,atBit,i.isLt]
    refine ⟨w,by simp [w],(andAll_ok _ _ _).mpr ?_⟩
    intro j _
    exact (clause_ok _ _ _ _).mpr (by rw [e]; exact hx j)

theorem literal_size (a : Literal m) : (literal a).size ≤ 1 := by
  cases h : a.2 <;> simp [literal,h,Net.size]

theorem raw_size (a b c : Cl n → Literal m) :
    (raw a b c).size ≤ 11*(n+1) := by
  have h (cs : List (Cl n)) :
      (andAll (fun j => clause (a j) (b j) (c j)) cs).size ≤ 11*cs.length := by
    induction cs with
    | nil => simp [andAll,Net.size]
    | cons j js ih =>
      have u := literal_size (a j)
      have v := literal_size (b j)
      have w := literal_size (c j)
      simp only [andAll,Net.size_conj,clause,Net.size_disj,List.length_cons] at ih ⊢
      omega
  simpa [raw] using h (List.finRange (n+1))

/-- Normalize all out-of-range ports before producing the SAT instance. -/
def cnfNet (a b c : Cl n → Literal m) :=
  (raw a b c).rename (Advised.limit 0)

def cnf (a b c : Cl n → Literal m) : Formula := encode (cnfNet a b c) m

def decideCNF (A : Advised) (s : A.Spec) (a b c : Cl n → Literal m) : Bool :=
  A.solve s (cnf a b c) [] [] (m + (cnfNet a b c).size)

theorem decideCNF_iff (A : Advised) (s : A.Spec) (a b c : Cl n → Literal m) :
    decideCNF A s a b c = true ↔ Satisfiable a b c := by
  rw [decideCNF,Advised.sat_without_advice,cnf,encode_correct]
  have h (w : Bits) : read [] w ∘ Advised.limit 0 = read [] w := Advised.limit_read [] w
  simp only [cnfNet,Net.run_rename,h,raw_ok]

def cnfLength (a b c : Cl n → Literal m) :=
  ((cnf a b c).input [] [] (m + (cnfNet a b c).size)).length

theorem cnfLength_bound (a b c : Cl n → Literal m) :
    cnfLength a b c ≤ (11*(n+1)+1)*(3*(2*(m+11*(n+1))+3)+1) + m + 11*(n+1) + 3 := by
  have z := raw_size a b c
  have y := lower_size (raw a b c) (cap m ∘ Advised.limit 0) m
    (m+11*(n+1)) (by omega) (limit_bound (Nat.zero_le _) (by omega))
  have t := Nat.le_trans y (Nat.mul_le_mul_right _ (Nat.add_le_add_right z 1))
  simp only [cnfLength,input_length,Formula.q,cnf,encode,cnfNet,Net.size_rename,
    lower_rename,List.length_nil]
  omega

theorem cnf_quadratic (a b c : Cl n → Literal m) :
    cnfLength a b c ≤ 1000*(m+n+1)^2 := by
  let w := m+n+1
  have pos : 1 ≤ w := by unfold w;omega
  have sq : w ≤ w*w := by simpa using Nat.mul_le_mul_left w pos
  have x : 11*(n+1)+1 ≤ 12*w := by unfold w; omega
  have y : 3*(2*(m+11*(n+1))+3)+1 ≤ 76*w := by unfold w;omega
  have z := Nat.mul_le_mul x y
  rw [Nat.mul_mul_mul_comm] at z
  have z' : m + 11*(n+1) + 3 ≤ 14*w := by unfold w;omega
  have h := cnfLength_bound a b c
  change cnfLength a b c ≤ 1000*w^2
  rw [Nat.pow_two]
  omega

/-- NAND work for both searches, including checking the recovered
assignments and running the original decision program.  The CNF circuit
and the length of the encoded query are charged as well. -/
def cnfCharge (A : Advised) (s : A.Spec) (a b c : Cl n → Literal m) :=
  (raw a b c).size + cnfLength a b c + A.charge s (cnfLength a b c)

/-- This only counts the described gates and bits.  A uniform compiler
for the supplied length-indexed programs is a separate requirement. -/
theorem cnf_poly {A : Advised} {r d : Nat} (s : A.Spec)
    (B : Budget A d) (H : RowBound A r) :
    ∃ C, ∀ m n : Nat, ∀ a b c : Cl n → Literal m,
      (decideCNF A s a b c = true ↔ Satisfiable a b c) ∧
      cnfCharge A s a b c ≤ C * (m+n+1)^(2*d+2) := by
  obtain ⟨C,h⟩ := Advised.charge_bound s B H
  refine ⟨C+2011+8008^d,fun m n a b c => ⟨decideCNF_iff A s a b c,?_⟩⟩
  let w := m+n+1
  have pos : 1 ≤ w := by unfold w; omega
  have sq : w ≤ w^2 := by rw [Nat.pow_two]; simpa using Nat.mul_le_mul_left w pos
  have big : w^2 ≤ w^(2*d+2) := Nat.pow_le_pow_right pos (by omega)
  have Big : 1 ≤ w^(2*d+2) := Nat.le_trans pos (Nat.le_trans sq big)
  have hs : (raw a b c).size ≤ 11*w :=
    Nat.le_trans (raw_size a b c) (Nat.mul_le_mul_left _ (by unfold w;omega))
  have z : cnfLength a b c ≤ 1000*w^2 := cnf_quadratic a b c
  have hh := h (cnfLength a b c)
  have y := Nat.pow_le_pow_left (show 8*(cnfLength a b c+1) ≤ 8008*w^2 by omega) d
  rw [Nat.mul_pow 8008,← Nat.pow_mul] at y
  have y' := Nat.le_trans y
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (show 2*d ≤ 2*d+2 by omega)))
  have hC : C ≤ C * w^(2*d+2) := by simpa using Nat.mul_le_mul_left C Big
  change (raw a b c).size + cnfLength a b c + A.charge s (cnfLength a b c) ≤
    (C+2011+8008^d)*w^(2*d+2)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end Eliminate
end SharpFlow.Advice

