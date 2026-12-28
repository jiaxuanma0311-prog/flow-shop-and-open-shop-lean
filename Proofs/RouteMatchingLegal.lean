import RouteMatchingLegalCount
namespace SharpFlow.Tests.Ports.Numbered.LocalLegal
open FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate
open MatrixWork
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 260000

/-- A table lookup at a specified triple is one operation, and
    arithmetic, comparisons and list operations have unit cost. The
    factor 128 per slot covers the six gate reads when building the
    record, three coordinate reads (each scans the wire list and the
    cons representation of the selected word), checks and loop costs.
    The extra index at each depth reserves initialization, the output
    check and terminal tests. Early exits only save operations. -/
def bill (P vertices width triples candidates : ℕ) :=
  64*(P+1) + wordBill P width +
  128*(vertices+1)*(width+1)*(triples+1)*(candidates+1)

/-- Enumerate only over the small unrepeated certificate. The
    caller supplies the same two indexes and local gate table as
    the matrix constructor. The list of vectors is shared. -/
def run {X I : Type} [DecidableEq I] (P : ℕ) [Fact P.Prime]
    (xs : Index X) (w : Index I) (o : I) (g : X → Gates I) : Bool × ℕ :=
  let words := vectors w (Index.field P)
  (scan xs w o g words,
   bill P xs.items.length w.items.length (triples w).items.length words.items.length)

theorem price {X I : Type} [DecidableEq I] (P : ℕ) [Fact P.Prime]
    (xs : Index X) (w : Index I) (o : I) (g : X → Gates I) :
    (run P xs w o g).2 =
      bill P xs.items.length w.items.length (w.items.length^3) (P^w.items.length) := by
  letI : Fintype I := Fintype.ofList w.items w.covers
  have h : (vectors w (Index.field P)).items.length = P^w.items.length := by
    rw [Index.size,Fintype.card_fun,ZMod.card,w.size]
  have tr : (triples w).items.length = w.items.length^3 := by
    rw [Index.size,Fintype.card_prod,Fintype.card_prod,w.size]
    ring
  simp only [run,h,tr]

theorem bill_bound {P n m W : ℕ} (pos : 0 < P) (base : P ≤ W)
    (vertices : n ≤ W) (width : m ≤ W) (candidates : P^m ≤ W) :
    bill P n m (m^3) (P^m) ≤ 4096*W^6 := by
  have p : 1 ≤ W := pos.trans_le base
  have v : 1 ≤ W^3 := one_le_pow₀ p
  have vert : n+1 ≤ 2*W := by omega
  have wire : m+1 ≤ 2*W := by omega
  have triples : m^3+1 ≤ 2*W^3 := by have := Nat.pow_le_pow_left width 3;omega
  have cand : P^m+1 ≤ 2*W := by omega
  have main : 128*(n+1)*(m+1)*(m^3+1)*(P^m+1) ≤ 2048*W^6 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 128 vert)
      wire) triples) cand).trans_eq
    ring
  have boot : 64*(P+1) ≤ 128*W^6 := by
    have := Nat.le_self_pow (show 6 ≠ 0 by decide) W
    omega
  have words : wordBill P m ≤ 32*W^6 := by
    apply (wordBill_bound pos m).trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 16 wire) candidates).trans
    rw [show 16*(2*W)*W = 32*W^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by decide))
  unfold bill
  omega

def baseDegree (h : ℕ) := 1+8*h+36
def computeDegree (h : ℕ) := 12+baseDegree h * 6

variable {t a h z k : ℕ} [Fact (t+1).Prime] {F : Eliminate.Formula} {x v : Bits}
  (g : Compact F x v k t a h z) [DecidableEq g.wires.I]
  (xs : Index g.M.X) (w : Index g.wires.I) (c : g.M.X → Gates g.wires.I)

theorem fee (prime : t+1 = Prime.row (F.input x v k).length+2) :
    (run (t+1) xs w g.wires.wires.o c).2 ≤ ((F.input x v k).length+2)^computeDegree h := by
  let q := (F.input x v k).length
  let W := (q+2)^baseDegree h
  have p : t+1 ≤ W := by
    apply (Nat.lt_two_pow_self.le : t+1 ≤ 2^(t+1)).trans
    rw [prime]
    exact (Prime.radix_bound q).trans
      (Nat.pow_le_pow_right (by omega) (by unfold baseDegree;omega))
  have v : xs.items.length ≤ W := (count_vertices g xs).trans
    (Nat.pow_le_pow_right (by omega) (by unfold baseDegree;omega))
  have b : w.items.length ≤ W := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans
    ((count_wires g w).trans p)
  have words : (t+1)^w.items.length ≤ W := (count_candidates g w prime).trans
    (Nat.pow_le_pow_right (by omega) (by unfold baseDegree;omega))
  rw [price,computeDegree,pow_add,pow_mul]
  exact (bill_bound (Nat.succ_pos _) p v b words).trans
    (Nat.mul_le_mul_right _ (show 4096 ≤ (q+2)^12 from Nat.pow_le_pow_left (by omega : 2 ≤ q+2) 12))

theorem certified (ok : ∀ y, (c y).Correct (g.wires.wires.C y))
    (prime : t+1 = Prime.row (F.input x v k).length+2) :
    let actual := run (t+1) xs w g.wires.wires.o c
    (actual.1 = true ↔ ∀ y, ∃ l, g.M.game.valid y l) ∧
      actual.2 ≤ ((F.input x v k).length+2)^computeDegree h :=
  ⟨scan_ok g.wires.wires xs w c ok (vectors w (Index.field (t+1))),fee g xs w c prime⟩

end SharpFlow.Tests.Ports.Numbered.LocalLegal
#print axioms SharpFlow.Tests.Ports.Numbered.LocalLegal.certified

