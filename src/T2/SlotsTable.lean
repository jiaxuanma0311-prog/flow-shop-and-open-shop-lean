import T2.PathBudget
import T2.PathEntropy
import JointShiftSize

namespace FinalT2.Path.Slots
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint
open FlowShop.CurrentPaths.Joint.Table FlowShop.CurrentPaths.Joint.Orders
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
variable {J T s P : ℕ}

def horizon (s P : ℕ) := 2 ^ ((s*P).log2+1)

theorem horizon_bounds (hs : 4 ≤ s) (hp : 2 ≤ P) :
    s*P+1 ≤ horizon s P ∧ horizon s P ≤ 2*(s*P) := by
  have pos : 0 < s*P := by have : 0 < s := by omega
                           have : 0 < P := by omega
                           positivity
  refine ⟨Nat.lt_log2_self,?_⟩
  rw [horizon,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le pos.ne')

/-- Enough slack for the two sentinel states of the finite clock. -/
theorem five (hs : 4 ≤ s) : (s:ℝ) ≤ 5*S s := by
  have aux := (budget s hs).2.2.2
  have step : s/4 < rise^(initialJ s+1) := lt_of_not_ge fun e =>
    Nat.not_succ_le_self _ (aux _ e)
  rw [pow_succ] at step
  have hi : rise ≤ 5/4 := by norm_num [rise]
  have pos : 0 ≤ rise^(initialJ s) := by unfold rise; positivity
  unfold S
  linarith [mul_le_mul_of_nonneg_left hi pos]

theorem fits (hs : 4 ≤ s) (hp : 2 ≤ P) :
    (horizon s P:ℝ) + 1 + 1 ≤ 12*P*S s := by
  have v : (horizon s P:ℝ) ≤ 2*((s:ℝ)*P) := by exact_mod_cast (horizon_bounds hs hp).2
  have a : (4:ℝ) ≤ s := by exact_mod_cast hs
  have b : (2:ℝ) ≤ P := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_right (five hs) (Nat.cast_nonneg P : (0:ℝ) ≤ P)]

def embed (z : Fin J × Fin T) : Table.Cell J T :=
  (z.1,⟨z.2.val+1,by have := z.2.isLt;omega⟩)

theorem embed_inj : Function.Injective (embed (J:=J) (T:=T)) := by
  intro x y h
  have e := congrArg Prod.fst h
  exact Prod.ext e
    (Fin.ext (Nat.succ.inj (congrArg (fun z => z.2.val) h)))

def rectangle (J T : ℕ) : Finset (Table.Cell J T) := univ.image embed

theorem rectangle_card (J T : ℕ) : (rectangle J T).card = J*T := by
  simp [rectangle,card_image_of_injective _ embed_inj]

/-- Stored times are already increased by one, so slot one is blank. -/
def event (J T : ℕ) (A : Finset (ℕ × ℕ)) :=
  (rectangle J T).filter (fun z => (z.1.val,z.2.val - 1) ∈ A)

theorem event_card (A : Finset (ℕ × ℕ)) :
    (event J T A).card ≤ A.card := by
  let f := fun z : Table.Cell J T => (z.1.val,z.2.val-1)
  apply card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
  intro u hu v hv eq
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hv).1
  exact congrArg embed (Prod.ext (Fin.ext (congrArg Prod.fst eq))
    (Fin.ext (congrArg Prod.snd eq)) : x = y)

theorem pad_table (hs : 4 ≤ s) (hp : 2 ≤ P) (A : Finset (ℕ × ℕ))
    (small : (A.card:ℝ) < (J:ℝ)*S s) :
    ∃ U, event J (horizon s P) A ⊆ U ∧ U ⊆ rectangle J (horizon s P) ∧
      U.card = ⌈(J:ℝ)*S s⌉₊ := by
  have low : (event J (horizon s P) A).card ≤ ⌈(J:ℝ)*S s⌉₊ :=
    (event_card A).trans (by exact_mod_cast small.le.trans (Nat.le_ceil _))
  have high : ⌈(J:ℝ)*S s⌉₊ ≤ (rectangle J (horizon s P)).card := by
    rw [rectangle_card,Nat.ceil_le,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h : s ≤ horizon s P := by
      have := Nat.le_mul_of_pos_right s (show 0 < P by omega)
      have := (horizon_bounds hs hp).1
      omega
    exact (budget s hs).2.2.1.trans (by linarith [(show (s:ℝ) ≤ horizon s P by exact_mod_cast h), Nat.cast_nonneg (α:=ℝ) s])
  exact exists_subsuperset_card_eq (filter_subset _ _) low high

def uniformOn (U : Finset (Table.Cell J T)) (z : Table.Cell J T) : ℝ :=
  if z ∈ U then 1/(U.card:ℝ) else 0

theorem common_law {B : ℝ} (sp : 0 < B) (hp : 2 ≤ P) (hj : 0 < J)
    (fit : (T:ℝ) + 1 + 1 ≤ 12*P*B)
    (U : Finset (Table.Cell J T)) (card : U.card = ⌈(J:ℝ)*B⌉₊) :
    (∀ z, 0 ≤ uniformOn U z) ∧ (∀ z ∈ U, 0 < uniformOn U z) ∧
    (∑ z, uniformOn U z = 1) ∧
    (∀ z, uniformOn U z ≤ 12*P*product 1 z) ∧
    (∀ E, ∑ z ∈ E, uniformOn U z ≤ E.card / ((J:ℝ)*B)) := by
  have low : (J:ℝ)*B ≤ U.card := by rw [card]; exact Nat.le_ceil _
  have pos : (0:ℝ) < U.card := lt_of_lt_of_le (by positivity) low
  have hP : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  refine ⟨fun z => by unfold uniformOn;split <;> positivity,
    fun z hz => by rw [uniformOn,if_pos hz]; positivity,?_,?_,?_⟩
  · simp only [uniformOn,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    field_simp
  · intro z
    have d : denom J T 1 ≤ 12*P*U.card := by
      unfold denom
      apply (mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg J)).trans
      linarith only [mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 12*P by positivity)]
    rw [uniformOn,product,show allWeight 1 z = 1 by simp [allWeight],←mul_div_assoc,mul_one]
    have dp : 0 < denom J T 1 := by unfold denom; positivity
    split
    · rw [div_le_div_iff₀ pos dp,one_mul]; exact d
    · positivity
  · intro E
    have u (z) : uniformOn U z ≤ 1/((J:ℝ)*B) := by
      unfold uniformOn
      split
      · exact one_div_le_one_div_of_le (by positivity) low
      · positivity
    exact (sum_le_sum (s:=E) (fun i _ => u i)).trans_eq (by simp [div_eq_mul_inv])
#print axioms pad_table
#print axioms common_law

end
end FinalT2.Path.Slots

