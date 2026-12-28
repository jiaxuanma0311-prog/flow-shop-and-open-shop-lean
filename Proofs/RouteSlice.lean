import RouteTable
import ScheduleGrid

namespace SharpFlow.Choices
open Finset Window FlowShop.Compose
open scoped Classical
noncomputable section
variable {n P : ℕ} (a : Choices n P) (all : a.fullSpectrum)

/-- A window of length L in units of 1/D. Only the scheduled main
    operations in the given subline enter its events. -/
def slice (s : Grid) (line D start L : ℕ) (hd : 0 < D) :
    Routes.Slice (a.routes all) s a.J (2*L) where
  D := D
  base := 2*start
  positive := hd
  events := (range a.count).filter fun i =>
    a.line (a.record i) = line ∧
    2*start ≤ 2*D*s i (a.record i).job ∧
    2*D*(s i (a.record i).job + (a.routes all).matrix i (a.record i).job) ≤ 2*start+2*L
  pos := fun i => a.point (a.record i)
  valid := fun _ h => ⟨mem_range.mp (mem_filter.mp h).1,a.path_lt _ _ _ _⟩
  inside := fun _ h => (mem_filter.mp h).2.2
  position := by
    intro i h k g lt
    have hi := mem_range.mp (mem_filter.mp h).1
    have hk := mem_range.mp (mem_filter.mp g).1
    exact (a.order hi hk).mp (a.forward (a.get hi).1
      ((mem_filter.mp h).2.1.trans (mem_filter.mp g).2.1.symm) lt)
  level := by
    intro i h k g eq lt
    have hi := mem_range.mp (mem_filter.mp h).1
    have hk := mem_range.mp (mem_filter.mp g).1
    have z := (mem_filter.mp h).2.1.trans (mem_filter.mp g).2.1.symm
    apply (a.order hi hk).mp
    unfold key
    rw [z,eq]
    have b := ((a.mem _).mp (a.get hi).1).1
    have r := Nat.mul_le_mul_right n (Nat.add_lt_add_left lt
      ((a.line (a.record k)*a.J+a.point (a.record k))*P))
    rw [Nat.succ_mul] at r
    change a.power (a.record i) < a.power (a.record k) at lt
    change (_+a.power (a.record i))*n+_ < (_+a.power (a.record k))*n+_
    simp only [routes] at r
    omega

def atMachine (j i k t : ℕ) := a.rank ⟨j,i,k,t⟩

theorem atMachine_ok {j i k t : ℕ} (hj : j < n) (hi : i < P) (hk : k < P)
    (ht : t < lengthAt P (a.exp j i k)) :
    a.atMachine j i k t < a.count ∧
    a.record (a.atMachine j i k t) = ⟨j,i,k,t⟩ :=
  a.locate ((a.mem _).mpr ⟨hj,hi,hk,ht⟩)

def within (s : Grid) (j i k D start L : ℕ) :=
  ∀ t, t < lengthAt P (a.exp j i k) →
    let m := a.atMachine j i k t
    start ≤ D*s m j ∧ D*(s m j+(a.routes all).matrix m j) ≤ start+L

variable {Ω : Type} [Fintype Ω]
  (path : ∀ e, Ω → Fin (lengthAt P e) → ℕ)

/-- A pass is witnessed by the visits of a job. Requiring only these
    visits to fit in the window enlarges the paper's passing set. -/
def passes (s : Grid) (line D start L e : ℕ) (w : Ω) :=
  ∃ j i k, j < n ∧ i < P ∧ k < P ∧ a.line ⟨j,i,k,0⟩ = line ∧
    a.exp j i k = e ∧ (∀ t : Fin (lengthAt P e), a.path j i k (Fin.val t) = path e w t) ∧
    a.within all s j i k D start L

def active (s : Grid) (l D b L : ℕ) : Finset ℕ :=
  (range P).filter fun e => 7*Fintype.card Ω ≤
    8*(univ.filter (a.passes all path s l D b L e)).card

omit [Fintype Ω] in
theorem slot_pass {s : Grid} {l D b L e : ℕ} {w : Ω} (hd : 0 < D)
    (h : a.passes all path s l D b L e w) :
    (a.slice all s l D b L hd).window.Pass (a.routes all) (path e w)
      (stepAt a.count n D e) := by
  obtain ⟨j,i,k,hj,hi,hk,line,exp,pos,timed⟩ := h
  subst e
  refine ⟨j,fun t => a.atMachine j i k t.val,?_⟩
  intro t
  obtain ⟨lt,rec⟩ := a.atMachine_ok hj hi hk t.isLt
  obtain ⟨lb,ub⟩ := timed _ t.isLt
  refine ⟨?_,?_,?_,?_⟩
  · change _ ∈ (a.slice all s l D b L hd).events
    simp only [slice,mem_filter,mem_range,rec]
    refine ⟨lt,line,?_,?_⟩
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ lb
    · rw [Nat.mul_assoc,←Nat.mul_add]
      exact Nat.mul_le_mul_left _ ub
  · exact congrArg Visit.job rec
  · change a.point (a.record (a.atMachine j i k t.val)) = _
    rw [rec]
    exact pos _
  · change stepAt a.count n D (a.power (a.record (a.atMachine j i k t.val))) = _
    rw [rec]
    rfl

theorem capacity {s : Grid} {C p d W : ℕ}
    (run : Schedule (a.routes all).matrix s a.count n C)
    (hj : 0 < a.J) (hp : 0 < p) (ratio : p ≤ d) (budget : W ≤ P)
    (bound : ∀ e, e < P → PathBound (path e) p d a.J P)
    (inc : ∀ e, e < P → ∀ w, StrictMono (path e w)) (l b : ℕ) :
    (a.active all path s l (4*d) b (p*W*volume a.count n P)).card ≤ W := by
  let D := 4*d
  have hd : 0 < D := by unfold D; omega
  let L := p*W*volume a.count n P
  let u := (a.slice all s l D b L hd).onSchedule run
  let A := a.active all path s l D b L
  have he (e) (h : e ∈ A) : e < P := mem_range.mp (mem_filter.mp h).1
  refine (lemma5 u path A hj hp ratio budget ?_ he (fun e h => bound e (he e h))
    (fun e h => inc e (he e h)) ?_).2
  · change 2*d*(2*L) ≤ p*W*(D*volume a.count n P)
    unfold D L
    exact le_of_eq (by ring)
  · intro e h
    refine le_trans (mem_filter.mp h).2 (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,a.slot_pass all path hd (mem_filter.mp hw).2⟩

end
end SharpFlow.Choices

