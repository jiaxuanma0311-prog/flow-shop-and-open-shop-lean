import GridCell
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
namespace SharpFlow
open scoped Classical
noncomputable section

/-- The records in a fixed subline and window. Widths use half of
    the excess processing time after rescaling to integral ticks. -/
structure Window (J T : ℕ) where
  events : Finset ℕ
  pos : ℕ → ℕ
  width : ℕ → ℕ
  time : ℕ → ℕ
  bounds : ∀ i ∈ events, pos i < J ∧ 0 < width i ∧ time i + 2*width i ≤ T
  divides : ∀ i ∈ events, ∀ k ∈ events, width i ≤ width k → width i ∣ width k
  space : ∀ i ∈ events, ∀ k ∈ events, width i < width k → 4*width i ≤ width k

namespace Window
variable {J T : ℕ} (a : Window J T)
def cell (i : ℕ) := Cell.choose (a.time i) (a.width i)
theorem inside {i : ℕ} (hi : i ∈ a.events) :
    (a.cell i).proper ∧ a.time i ≤ (a.cell i).lo ∧
    (a.cell i).hi ≤ a.time i + 2*a.width i ∧ (a.cell i).hi ≤ T := by
  obtain ⟨_,p,t⟩ := a.bounds i hi
  obtain ⟨r,s,u⟩ := Cell.fits (s:=a.time i) p
  exact ⟨r,s,u,u.trans t⟩

def Top (i j : ℕ) : Prop :=
  j ∈ a.events ∧ a.pos j = a.pos i ∧ (a.cell j).covers (a.cell i) ∧
  ∀ k ∈ a.events, a.pos k = a.pos i → (a.cell k).covers (a.cell i) →
    a.width k ≤ a.width j

theorem top_exists {i : ℕ} (hi : i ∈ a.events) : ∃ j, a.Top i j := by
  classical
  let D := a.events.filter fun k => a.pos k = a.pos i ∧ (a.cell k).covers (a.cell i)
  have di : i ∈ D := mem_filter.mpr ⟨hi,rfl,Cell.refl _⟩
  obtain ⟨j,hj,mx⟩ := exists_max_image D a.width ⟨i,di⟩
  obtain ⟨hj,hp,hc⟩ := mem_filter.mp hj
  exact ⟨j,hj,hp,hc,fun k hk p c => mx k (mem_filter.mpr ⟨hk,p,c⟩)⟩

def top (i : ℕ) := if h : i ∈ a.events then Classical.choose (a.top_exists h) else i
theorem isTop {i : ℕ} (hi : i ∈ a.events) : a.Top i (a.top i) := by
  rw [top,dif_pos hi]
  exact Classical.choose_spec (a.top_exists hi)

def endpoint (i : ℕ) := (a.cell (a.top i)).hi

theorem endpoint_ok {i : ℕ} (hi : i ∈ a.events) :
    a.width i ∣ a.endpoint i ∧ a.time i + a.width i ≤ a.endpoint i ∧ a.endpoint i ≤ T := by
  obtain ⟨hj,_,c,_⟩ := a.isTop hi
  have w : a.width i ≤ a.width (a.top i) := Cell.width_le c
  have di := a.divides i hi _ hj w
  have low : a.time i + a.width i ≤ (a.cell i).hi :=
    Nat.add_le_add_right (a.inside hi).2.1 _
  exact ⟨dvd_trans di (Cell.ends (a.inside hj).1),low.trans c.2,(a.inside hj).2.2.2⟩

theorem top_separate {i j : ℕ} (hi : i ∈ a.events) (hj : j ∈ a.events)
    (eq : a.pos i = a.pos j) (ne : a.endpoint i ≠ a.endpoint j) :
    (a.cell (a.top i)).disjoint (a.cell (a.top j)) := by
  obtain ⟨u,x,c,mx⟩ := a.isTop hi
  obtain ⟨v,y,d,my⟩ := a.isTop hj
  have p := (a.inside u).1
  have q := (a.inside v).1
  by_contra meet
  apply ne
  unfold endpoint
  rcases le_total (a.width (a.top i)) (a.width (a.top j)) with le | le
  · have inc := Cell.nested p q (a.divides _ u _ v le) meet
    have b := mx _ v (y.trans eq.symm) (Cell.trans inc c)
    rw [Cell.eq_of_covers inc b]
  · have rev : ¬ (a.cell (a.top j)).disjoint (a.cell (a.top i)) :=
      fun h => meet (Or.symm h)
    have inc := Cell.nested q p (a.divides _ v _ u le) rev
    have b := my _ u (x.trans eq) (Cell.trans inc d)
    rw [Cell.eq_of_covers inc b]

abbrev Label := ℕ × ℕ × ℕ
def label (i : ℕ) : Label := (a.pos i,a.width i,a.endpoint i)
def records := a.events.image a.label
def bill (l : Label) := Cell.charged l.2.2 l.2.1

theorem charge_disjoint {l r : Label} (hl : l ∈ a.records) (hr : r ∈ a.records)
    (pos : l.1 = r.1) (ne : l ≠ r) : (bill l).disjoint (bill r) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  change a.pos i = a.pos j at pos
  by_cases e : a.endpoint i = a.endpoint j
  · have f : a.width i ≠ a.width j := by
      intro g
      apply ne
      simp [label,pos,g,e]
    have x := (a.endpoint_ok hi).2.1
    have y := (a.endpoint_ok hj).2.1
    change (Cell.charged (a.endpoint i) (a.width i)).disjoint
      (Cell.charged (a.endpoint j) (a.width j))
    rw [e]
    apply Cell.same_end (by omega) (by omega)
    rcases lt_or_gt_of_ne f with lt | lt
    · exact Or.inl (a.space i hi j hj lt)
    · exact Or.inr (a.space j hj i hi lt)
  · exact Cell.different_end (Cell.width_le (a.isTop hi).2.2.1)
      (Cell.width_le (a.isTop hj).2.2.1) (a.top_separate hi hj pos e)

def slots (l : Label) := ({l.1} : Finset ℕ) ×ˢ Ico (bill l).lo (bill l).hi

theorem slots_card (l : Label) : (slots l).card = 3*l.2.1 := by
  simp [slots,card_product,Nat.card_Ico,Cell.hi,bill,Cell.charged]

theorem cost : (∑ l ∈ a.records, 3*l.2.1) ≤ J * (4*T) := by
  have sub : a.records.biUnion slots ⊆ range J ×ˢ range (4*T) := by
    intro p hp
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨x,t⟩ := mem_product.mp h
    have e : p.1 = a.pos i := mem_singleton.mp x
    have B := (a.endpoint_ok hi).2.2
    have lo := (a.endpoint_ok hi).2.1
    have H := (mem_Ico.mp t).2
    change p.2 < (Cell.charged (a.endpoint i) (a.width i)).hi at H
    rw [Cell.charged_end (by omega : a.width i ≤ a.endpoint i)] at H
    exact mem_product.mpr ⟨mem_range.mpr (e ▸ (a.bounds i hi).1),mem_range.mpr (by omega)⟩
  have dis : (↑a.records : Set Label).PairwiseDisjoint slots := by
    intro l hl r hr ne
    apply Finset.disjoint_left.mpr
    intro p pl pr
    obtain ⟨el,tl⟩ := mem_product.mp pl
    obtain ⟨er,tr⟩ := mem_product.mp pr
    have pos : l.1 = r.1 := (mem_singleton.mp el).symm.trans (mem_singleton.mp er)
    have h := a.charge_disjoint hl hr pos ne
    have := mem_Ico.mp tl
    have := mem_Ico.mp tr
    unfold Cell.disjoint at h
    omega
  have tot := card_le_card sub
  rw [card_biUnion dis,card_product,card_range,card_range] at tot
  simpa only [slots_card] using tot

def layer (w : ℕ) := a.records.filter fun l => l.2.1 = w
def table (w : ℕ) : Finset (ℕ × ℕ) :=
  (a.layer w).image fun l => (l.1,l.2.2 / w)

theorem recorded {i : ℕ} (hi : i ∈ a.events) :
    (a.pos i, a.endpoint i / a.width i) ∈ a.table (a.width i) := by
  exact mem_image.mpr ⟨a.label i,mem_filter.mpr
    ⟨mem_image.mpr ⟨i,hi,rfl⟩,rfl⟩,rfl⟩

theorem capacity (A : Finset ℕ) {numer den V : ℕ}
    (enough : ∀ w ∈ A, numer * J * V ≤ den * (a.table w).card * w) :
    A.card * (3 * (numer * J * V)) ≤ den * (J * (4*T)) := by
  let mass (l : Label) := 3*l.2.1
  have per (w : ℕ) (h : w ∈ A) : 3*(numer*J*V) ≤ den * ∑ l ∈ a.layer w, mass l := by
    have eq : (∑ l ∈ a.layer w, mass l) = (a.layer w).card * (3*w) := by
      calc
        _ = ∑ _l ∈ a.layer w, 3*w := sum_congr rfl (fun l hl => by
          unfold mass
          rw [(mem_filter.mp hl).2])
        _ = _ := by simp
    rw [eq]
    calc
      _ ≤ 3 * (den * (a.table w).card * w) := Nat.mul_le_mul_left _ (enough w h)
      _ ≤ 3 * (den * (a.layer w).card * w) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card_image_le))
      _ = _ := by ring
  have dis : (↑A : Set ℕ).PairwiseDisjoint a.layer := by
    intro w _ u _ ne
    exact Finset.disjoint_left.mpr (fun l hw hu =>
      ne ((mem_filter.mp hw).2.symm.trans (mem_filter.mp hu).2))
  have sub : A.biUnion a.layer ⊆ a.records := by
    intro l hl
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp h).1
  calc
    _ = ∑ _w ∈ A, 3 * (numer * J * V) := by simp
    _ ≤ ∑ w ∈ A, den * ∑ l ∈ a.layer w, mass l := sum_le_sum per
    _ = den * ∑ l ∈ A.biUnion a.layer, mass l := by rw [sum_biUnion dis,mul_sum]
    _ ≤ den * ∑ l ∈ a.records, mass l := Nat.mul_le_mul_left _
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    _ ≤ _ := Nat.mul_le_mul_left den a.cost

end Window
end
end SharpFlow
