import EliminateJoint

namespace SharpFlow.Advice
namespace Eliminate
namespace Sampling

open FlowShop.CurrentPaths.Seed.Existence
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Materialize the finite domain only once. -/
def materialize {V : Type} (f : X → V) : List V :=
  List.ofFn (fun j => f ((Fintype.equivFin X).symm j))

theorem read_materialized {V : Type} (f : X → V) (x : X) (z : V) :
    (materialize f)[(Fintype.equivFin X x).val]?.getD z = f x := by
  rw [materialize,List.getElem?_ofFn,dif_pos (Fin.isLt _)]
  simp

theorem sum_materialized (f : X → ℕ) :
    (materialize f).sum = ∑ x, f x := by
  rw [materialize,List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin X).symm _ f (fun _ => rfl)

variable [Nonempty Y]
/-- Read the unique set coordinate if it exists.  To test well-formedness
we re-encode the result.  This avoids searching over all maps. -/
def parse (w : Bits) (x : X) : Y :=
  let q := materialize (id : Y → Y)
  (q.find? (fun y => atBit w (Fintype.equivFin (X × Y) (x,y)).val)).getD
    (Classical.arbitrary Y)

theorem parse_map (f : X → Y) : parse (encodeMap f) = f := by
  funext x
  let p := fun y => atBit (encodeMap f) (Fintype.equivFin (X × Y) (x,y)).val
  have val (y : Y) : p y = true ↔ f x = y := by
    simp only [p,atBit,encodeMap,List.getElem?_ofFn,dif_pos (Fin.isLt _)]
    simp
  let q := materialize (id : Y → Y)
  have mem : f x ∈ q :=
    List.mem_ofFn.mpr ⟨Fintype.equivFin Y (f x),by simp⟩
  change (q.find? p).getD _ = _
  cases h : q.find? p with
  | none => exact False.elim (List.find?_eq_none.mp h _ mem ((val _).mpr rfl))
  | some y => exact ((val y).mp (List.find?_some h)).symm

def exactMap (X Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (w : Bits) : Bool :=
  encodeMap (parse w : X → Y) == w

theorem exact_encoded (f : X → Y) : exactMap X Y (encodeMap f) = true := by
  simp [exactMap,parse_map]

theorem exact_decode (w : Bits) (hw : exactMap X Y w = true) :
    (parse w : X → Y) = decodeMap w := by
  have h : encodeMap (parse w : X → Y) = w := beq_iff_eq.mp hw
  exact (decode_encode _).symm.trans (congrArg decodeMap h)

/- The update reads the previous list of state counts, so each
sublayer is calculated only once, including states with many parents. -/
namespace DP
variable {A Q R : Type} [Fintype A] [Fintype Q] [Fintype R]
    (prog : FlowShop.CurrentPaths.Seed.Program A Q)

def counts : ℕ → List ℕ
  | 0 => materialize (fun q => if prog.accept q then 1 else 0)
  | n+1 =>
    let old := counts n
    materialize (fun q => (materialize (fun a =>
      old[(Fintype.equivFin Q (prog.step n q a)).val]?.getD 0)).sum)

theorem counts_at (n : ℕ) (q : Q) :
    (counts prog n)[(Fintype.equivFin Q q).val]?.getD 0 = ways prog n q := by
  induction n generalizing q with
  | zero => rw [counts,read_materialized,ways]
  | succ n ih =>
    rw [counts,read_materialized,sum_materialized,ways]
    exact Finset.sum_congr rfl (fun a _ => ih _)

@[simp] theorem count_width (n : ℕ) : (counts prog n).length = Fintype.card Q := by
  cases n <;> simp [counts,materialize]

theorem count_bits {P b : ℕ} (aw : Fintype.card A ≤ P^b) (n : ℕ)
    (q : Q) : (counts prog n)[(Fintype.equivFin Q q).val]?.getD 0 <
      2^((P.log2+1)*(b*n)+1) := by
  rw [counts_at]
  exact counter_size aw _ _ _

variable [Nonempty A] [Nonempty R]
def compare {W width : ℕ} (P : ℕ) (t : R → ℕ → A) (d : Description A W width) : Bool :=
  let v := counts (machine d) W
  let c := v[(Fintype.equivFin (Fin width) d.1).val]?.getD 0
  let h := (materialize (fun i => runBit (machine d) (t i) W d.1)).sum
  let base := (Fintype.card A)^W
  decide ((c * P^110 + base) * Fintype.card R < h * (base * P^110))

omit [Nonempty A] [Nonempty R] in
theorem compare_correct {W width : ℕ} (P : ℕ) (t : R → ℕ → A) (d : Description A W width) :
    compare P t d = true ↔ rejects t P d := by
  simp only [compare,counts_at,sum_materialized,decide_eq_true_eq,rejects,hits]

end DP

namespace Shape

variable {i α : ℕ} (S : Shape i α)

def parsed (x : Bits) (r : Rows (i+2) α) : ℕ → S.A :=
  extend (fun j : Fin S.W => (parse x : S.Addr → S.A) (r,j))

def description (w : Bits) : S.Desc :=
  let f : S.Field → State i × Bool := parse w
  ⟨(f (.inl none)).1,fun j => (f (.inl (some j))).2,
    fun k j a => (f (.inr (k,j,a))).1⟩

def clean (x : Bits) := exactMap S.Addr S.A x
def legal (w : Bits) := exactMap S.Field (State i × Bool) w

/-- Malformed tables must fail. Malformed witnesses cannot invalidate
a well-formed table. -/
def check (x w : Bits) : Bool :=
  if S.clean x then S.legal w && DP.compare (i+2) (S.parsed x) (S.description w)
  else true

theorem check_spec (x w : Bits) (hx : S.clean x = true) :
    S.check x w = true ↔ S.legal w = true ∧
      rejects (S.table x) (i+2) (S.witness w) := by
  rw [check,if_pos hx,Bool.and_eq_true,DP.compare_correct]
  apply and_congr_right
  intro hw
  have h₁ : S.parsed x = S.table x := by
    funext r
    rw [parsed,table,exact_decode x (show exactMap S.Addr S.A x = true from hx)]
  have h₂ : S.description w = S.witness w := by
    rw [description,witness,exact_decode w (show exactMap S.Field (State i × Bool) w = true from hw)]
  rw [h₁,h₂]

theorem check_complete (x : Bits) :
    (¬ ∃ w : Bits, w.length = S.proofBits ∧ S.check x w = true) ↔
      S.clean x = true ∧ S.goodTable x := by
  constructor
  · intro ok
    have hx : S.clean x = true := by
      by_contra h
      exact ok ⟨List.replicate S.proofBits false,by simp, by simp [check,h]⟩
    refine ⟨hx,?_⟩
    by_contra bad
    obtain ⟨d,hd⟩ := (certificate (S.table x) (by omega : 0 < i+2)).mp bad
    refine ok ⟨encodeMap (S.fields d),map_width _,(S.check_spec _ _ hx).mpr
      ⟨exact_encoded _,?_⟩⟩
    rw [witness,decode_encode]
    exact hd
  · rintro ⟨hx,good⟩ ⟨w,l,bad⟩
    exact ((S.bad_iff x).mpr ⟨w,l,((S.check_spec _ _ hx).mp bad).2⟩) good

theorem encoded_good :
    ∃ x : Bits, x.length = S.bits ∧ S.clean x = true ∧ S.goodTable x := by
  obtain ⟨t,h,_⟩ := paper_table (by omega : 2 ≤ i+2) S.alphabet S.window
  let f : S.Addr → S.A := fun y => t y.1 y.2
  refine ⟨encodeMap f,map_width _,exact_encoded _,?_⟩
  have eq : S.table (encodeMap f) = fun r => extend (t r) := by
    funext r
    rw [table,decode_encode]
  rw [goodTable,eq]
  exact h

/-- Number of symbols inspected by the row simulations and the
counting recurrence. -/
def transitions := Fintype.card (Rows (i+2) α) * S.W +
  S.W * (i+2)^500 * Fintype.card S.A

set_option exponentiation.threshold 1800 in
theorem transitions_bound : S.transitions ≤ 6*(i+2)^(α+1001) := by
  obtain ⟨_,h,g⟩ := advice_size (by omega : 2 ≤ i+2) S.alphabet S.window
  have p := Nat.pow_le_pow_right (by omega : 0 < i+2) (show α+501 ≤ α+1001 by omega)
  unfold transitions
  omega

end Shape

end
end Sampling

end Eliminate
end SharpFlow.Advice

