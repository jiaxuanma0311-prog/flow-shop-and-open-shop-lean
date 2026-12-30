import JointSearchCost
import JointPrimeUse
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible
noncomputable section
namespace Tagged
set_option maxHeartbeats 800000

/-- Two calls to one language. The first bit selects the table checker
(true) or the reduction (false). A unary header fixes the index even if
different indices have equal input widths. -/
def word (tag : Bool) (q : ℕ) (x y : Bits) := (tag :: unary q) ++ x ++ y
def span (q a b : ℕ) := q+2+a+b
theorem length (tag : Bool) (q : ℕ) (x y : Bits) :
    (word tag q x y).length = span q x.length y.length := by
  simp [word,span]; omega

def ports (tag : Bool) (q a b : ℕ) :=
  (tag :: unary q).map Port.lit ++ (List.range a).map Port.key ++ (List.range b).map Port.bit

theorem count (tag : Bool) (q a b : ℕ) : (ports tag q a b).length = span q a b := by
  simp [ports,span]; omega

theorem wiring (tag : Bool) (q : ℕ) (x y : Bits) :
    (ports tag q x.length y.length).map (read x y) = word tag q x y := by
  have r1 : read x y ∘ Port.lit = id := rfl
  have r2 : read x y ∘ Port.key = atBit x := rfl
  have r3 : read x y ∘ Port.bit = atBit y := rfl
  simp only [ports,List.map_append,List.map_map,r1,r2,r3,List.map_id,all_at,word]

def atWidth (C : ℕ → Net Port) (tag : Bool) (q a b : ℕ) :=
  Runner.fixedInput (C (span q a b)) (ports tag q a b)

theorem run (C : ℕ → Net Port) (tag : Bool) (q : ℕ) (x y : Bits) :
    (atWidth C tag q x.length y.length).run (read x y) =
      (C (word tag q x y).length).run (read [] (word tag q x y)) := by
  rw [atWidth,Runner.fixed_eval,wiring,length]

theorem size (C : ℕ → Net Port) (tag : Bool) (q a b : ℕ) :
    (atWidth C tag q a b).size = (C (span q a b)).size := by
  simp [atWidth,Runner.fixedInput]

structure Format where
  tables : ℕ → ℕ
  proofs : ℕ → ℕ

def Format.bounds (S : Format) (k : ℕ) :=
  ∀ i, S.tables i ≤ (i+2)^k ∧ S.proofs i ≤ (i+2)^k

def Format.runner (S : Format) (C : ℕ → Net Port) : Runner where
  row := Prime.Search.rowIndex
  slots := Prime.slots
  fits m q h := by rw [(Prime.Search.query q).2.1]; exact Prime.fits m q h
  width := S.tables
  cert := S.proofs
  verifier i := atWidth C true i (S.tables i) (S.proofs i)
  decision q := atWidth C false q 0 (q+S.tables (Prime.Search.rowIndex q))

theorem overhead {q a b k : ℕ} (h : a+b ≤ 2*(q+2)^k) : span q a b ≤ (q+2)^(k+2) := by
  unfold span
  rw [pow_add]
  have one : 1 ≤ (q+2)^k := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left (q+2) one]

theorem Format.spans {S : Format} {k : ℕ} (h : S.bounds k) (q : ℕ) :
    span q (S.tables q) (S.proofs q) ≤ (q+2)^((2*k+1)+2) ∧
    span q 0 (q+S.tables (Prime.Search.rowIndex q)) ≤ (q+2)^((2*k+1)+2) := by
  have hr := Prime.fits q q le_rfl
  have hb := Nat.log2_le_self (q-1)
  rw [(Prime.Search.query q).2.1]
  unfold Prime.slots Prime.bits at hr
  have u : Prime.row q + 2 ≤ (q+2)^2 := by nlinarith [Nat.sub_le q 1]
  have v := Nat.pow_le_pow_left u k
  rw [←pow_mul] at v
  have t := Nat.pow_le_pow_right (by omega : 0 < q+2) (show k ≤ 2*k+1 by omega)
  have y := Nat.pow_le_pow_right (by omega : 0 < q+2) (show 2*k ≤ 2*k+1 by omega)
  have w : q+2 ≤ (q+2)^(2*k+1) := Nat.le_self_pow (by omega) _
  obtain ⟨j,j'⟩ := h q
  have b := (h (Prime.row q)).1
  exact ⟨overhead (by omega),overhead (by omega)⟩

end Tagged
end
end SharpFlow.Advice.Eliminate.Sampling.Flexible
