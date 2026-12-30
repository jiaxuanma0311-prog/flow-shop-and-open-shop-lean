import PadEnumerate
import PadSATPacked

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

set_option exponentiation.threshold 10000
variable {NP : Class}

/-- On either input alphabet, translate an ordinary nondeterministic
    language to binary and run a polynomial machine after a unary
    workspace has been written. No advice or optimization primitive. -/
structure Alphabet (m : Native D) (NP : Class) (α : Type)
    (size : α → ℕ) (dtime ntime : Time α) where
  encode : α → Bits
  size_bound : ∃ e : ℕ, ∀ x, (bits (encode x)).mass ≤ (size x+2)^e
  to_binary : ∀ {L t}, Moderate t → ntime t L →
    ∃ K ∈ NP, ∀ x, K (encode x) ↔ L x
  execute : ∀ {L f b p}, Writer f b → m.poly p →
    (∀ x, (p (expanded (bits (encode x)) (f (size x)))).ok = true ↔ L x) →
    ∃ c : ℕ, dtime (fun n => (n + b n + f n + 2)^c) L

def Growth (m : Native D) :=
  ∀ p, m.poly p → ∃ a : ℕ, ∀ s : W, (p s).mass ≤ (s.mass+2)^a

def Computes (m : Native D) (f : Bits → Bool) :=
  ∃ g, m.poly g ∧ ∀ b, g (bits b) = .bit (f b)

def many (n : ℕ) := 2^((Prime.bits n + 2)^(2+3*2641))

theorem many_q : QBound many := by
  refine QBound.of_exp ((Moderate.var.add (Moderate.const 3)).pow (2+3*2641)) ?_
  intro j n le
  have e := Prime.upper (le.trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.le_succ j))) (Nat.succ_pos j)
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) _)

theorem bound_reduction {α : Type} {size : α → ℕ} {input : α → W}
    (len : ∃ e : ℕ, ∀ x, (input x).mass ≤ (size x+2)^e)
    {g : W → W} (hg : m.poly g) (out : Growth m) :
    ∃ a, 1 ≤ a ∧ ∀ x, ∀ xs : List Clause, g (input x) = formula xs →
        2^((widths (SAT.Q xs)).sum) ≤ clock a (size x) := by
  obtain ⟨b,h⟩ := out g hg
  obtain ⟨e,he⟩ := len
  have c := Moderate.var.add (Moderate.const 2)
  have u := ((c.pow e).add (Moderate.const 2)).pow b
  have v := (Moderate.const 16014).mul ((((Moderate.const 2).mul u).add (Moderate.const 1)).pow 2)
  obtain ⟨k,_,large⟩ := many_q.envelope
  obtain ⟨a,ha,fit⟩ := ((QBound.clock_bound k).comp (poly_q v)).envelope
  refine ⟨a,ha,fun x xs eq => ?_⟩
  have l : xs.length ≤ ((size x+2)^e+2)^b := by
    have ub := (h (input x)).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (he x) 2) b)
    rw [eq] at ub
    simpa only [formula,codeList_read,List.length_map] using (formula xs).len_bound.trans ub
  have q := (SAT.Q_bound xs).trans (Nat.mul_le_mul_left 16014
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) 1) 2))
  have count : 2^((widths (SAT.Q xs)).sum) ≤ many (SAT.Q xs) :=
    Nat.pow_le_pow_right (by decide) (SAT.sum_bound xs _ (Prime.lower _))
  exact ((count.trans (large _)).trans (clock_mono k q)).trans (fit (size x))

theorem binary_qp {α : Type} {size : α → ℕ} {dt nt : Time α}
    (A : Alphabet m NP α size dt nt) (hard : ThreeSAT m.standard NP) (out : Growth m)
    (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass))
    {f : Bits → Bool} (compute : Computes m f) (spec : covers f)
    (t : ℕ → ℕ) (L : α → Prop) (poly : Moderate t) (run : nt t L) : QP dt L := by
  obtain ⟨K,mem,eq⟩ := A.to_binary poly run
  obtain ⟨g,hg,red⟩ := hard K mem
  obtain ⟨k,p,hk,hp,ek,ok⟩ := SAT.packed ops measure compute spec
  obtain ⟨r,hr,er⟩ := enumerate ops hk hp
  obtain ⟨a,ha,cap⟩ := bound_reduction A.size_bound (g:=g) (m:=m) hg out
  have prog := m.compose (m.pair (m.compose (m.left m.identity) (show m.poly g from hg))
    (m.right m.identity)) hr
  obtain ⟨c,go⟩ := A.execute (L:=L) (clock_write ha) prog (by
    intro x
    obtain ⟨xs,conv,sat⟩ := red (A.encode x)
    change (r (expanded (g (bits (A.encode x))) (clock a (size x)))).ok = true ↔ _
    rw [conv,er _ _ (by rw [ek,W.num]; exact cap x xs conv),ek,W.num,ok,←sat,eq])
  have q := QBound.clock_bound a
  exact ⟨_,(((QBound.id.add (q.pow 2)).add q).add (QBound.const 2)).pow c,go⟩

structure Encodings (M : Rules m) (NP : Class) where
  plain : Alphabet m NP W W.mass M.dt M.nt
  blanks : Alphabet m NP (W × ℕ) (fun x => x.1.mass + x.2) M.dtPad M.ntPad

theorem first_search {M : Rules m} (E : Encodings M NP)
    (hard : ThreeSAT m.standard NP) (out : Growth m)
    (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass))
    {f : Bits → Bool} (compute : Computes m f) (spec : covers f) : FastNP M :=
  ⟨binary_qp E.plain hard out ops measure compute spec,
    binary_qp E.blanks hard out ops measure compute spec⟩

end SharpFlow.Advice.Eliminate.Wiring.Padding
