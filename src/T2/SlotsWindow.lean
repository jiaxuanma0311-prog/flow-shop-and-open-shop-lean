import T2.SlotsShift
import T2.PathMeasure
import T2.PathLink
import T2.ExportPaths

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

open Reference Joint.Family SharpFlow.Window

def divisor (A C : ℝ) : ℕ := max 6 (denSlots A C)

theorem divisor_pos (A C : ℝ) : 0 < divisor A C :=
  lt_of_lt_of_le (by decide : 0 < 6) (le_max_left _ _)

theorem automatic (hs : 4 ≤ s) (A C : ℝ) (B : Finset (ℕ × ℕ))
    (lar : (J:ℝ)*S s ≤ B.card) :
    J*s ≤ divisor A C * B.card := by
  apply le_trans _ (Nat.mul_le_mul_right _ (show 6 ≤ divisor A C from le_max_left _ _))
  have h : (J:ℝ)*s ≤ 6*B.card := by
    linarith only [mul_le_mul_of_nonneg_left (budget s hs).2.1.le
      (Nat.cast_nonneg J : (0:ℝ) ≤ J),lar]
  exact_mod_cast h

def reader (P s : ℕ) (B : Finset (ℕ × ℕ)) (c : Parameters) (k : Key P) :
    Reader (s*P) := experiment P s B c k

abbrev Pair (P s : ℕ) := Table.Cell (2^depth P) (horizon s P)

def prob (P s : ℕ) (B : Finset (ℕ × ℕ)) (c : Parameters) (k : Key P) :
    Pair P s → ℝ := lawF s (reader P s B c k)

def massAt (P s : ℕ) (B : Finset (ℕ × ℕ)) (c : Parameters) (k : Key P) :=
  zeta s (reader P s B c k)

def fineCount (P s : ℕ) (B : Finset (ℕ × ℕ)) (c : Parameters) (k : Key P) :=
  Y (prob P s B c k) (massAt P s B c k) (fine P) (initialJ s) k.val
def coarseCount (P s : ℕ) (B : Finset (ℕ × ℕ)) (c : Parameters) (k : Key P) :=
  Y (prob P s B c k) (massAt P s B c k) (coarse P) (initialJ s) k.val

/-- The extension is common to every good k and chosen only after fixing
the unextended table. The two bounds below are for the actual read law. -/
theorem slot_bound (big : 2^200 ≤ P) (hp : 2 ≤ P) (hs : 4 ≤ s) (even : 2 ∣ s)
    (B : Finset (ℕ × ℕ)) (rangeJ : ∀ z ∈ B, z.1 < 2^depth P)
    (small : (B.card:ℝ) < ((2^depth P:ℕ):ℝ)*S s)
    (K : Set (Key P)) (many : (P:ℝ)/4 ≤ Fintype.card K)
    (c : Parameters) (zp : ∀ k : K, 0 < massAt P s B c k.val)
    {A C : ℝ}
    (eq18 : ∀ U : Finset (Pair P s), event _ _ B ⊆ U → U ⊆ rectangle _ _ →
      U.card = ⌈((2^depth P:ℕ):ℝ)*S s⌉₊ → ∀ k : K,
      Reveal.kl (prob P s B c k.val) (uniformOn U) ≤
        A + 4*(1/256)*(fineCount P s B c k.val / massAt P s B c k.val))
    (eq17 : ∀ k : K, coarseCount P s B c k.val / (2*massAt P s B c k.val) ≤ C) :
    2^depth P*s ≤ divisor A C * B.card := by
  let J := 2^depth P
  have jp : 0 < J := by unfold J; positivity
  have sp : 0 < S s := (by norm_num : (0:ℝ) < 1).trans_le
    (one_le_pow₀ (by norm_num [rise] : 1 ≤ rise))
  have pp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  letI : Nonempty K := Fintype.card_pos_iff.mp (by
    have v : (0:ℝ) < Fintype.card K := lt_of_lt_of_le (by positivity) many
    exact_mod_cast v)
  obtain ⟨U,inc,sub,sz⟩ := pad_table hs hp B small
  obtain ⟨nn,pos,tot,ratio,mass⟩ := common_law sp hp jp (fits hs hp) U sz
  let E := event J (horizon s P) B
  let p := fun k : K => prob P s B c k.val
  have law (k : K) := lawF_support (experiment_valid P s B c k.val) rangeJ
    (show s*P < horizon s P from (horizon_bounds hs hp).1) hs even (zp k)
  have p1 (k : K) : ∑ z, p k z = 1 := (law k).2 univ (subset_univ _)
  have support (k : K) (z) (h : 0 < p k z) : 0 < uniformOn U z := by
    apply pos
    apply inc
    by_contra m
    have aux : ∑ y ∈ insert z E, p k y = 1 := (law k).2 _ (subset_insert _ _)
    have f : ∑ y ∈ E, p k y = 1 := (law k).2 _ (Subset.refl _)
    rw [sum_insert m,f] at aux
    linarith
  obtain ⟨k,kl⟩ := claim3 big (initialJ s) (fun k : K => k.val)
    Subtype.val_injective many p (uniformOn U) (fun k => (law k).1) p1 nn tot
    support ratio (fun k => massAt P s B c k.val) zp (eq18 U inc sub sz) eq17
  have count := projection_to_slots (p k) (uniformOn U) (law k).1 nn (support k)
    (p1 k) tot (by omega : 0 < s) jp (budget s hs).2.1.le E
    ((law k).2 _ (Subset.refl _)) (mass E) kl
  exact count.trans (Nat.mul_le_mul (le_max_right _ _) (event_card _))

#print axioms slot_bound

end
end FinalT2.Path.Slots

