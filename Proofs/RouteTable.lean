import SharpComplete
import Mathlib.Data.Finset.Sort

open Finset
namespace SharpFlow
noncomputable section

structure Visit where
  job : ℕ
  layer : ℕ
  inner : ℕ
  num : ℕ
  deriving DecidableEq, Inhabited

/-- The output of the walk enumeration before private machines are sorted.
    Outside the relevant range the choices can be extended by zero.
    Exponents are P-a, so sorting by increasing exponent breaks ties by
    decreasing level. Positions are zero based. -/
structure Choices (n P : ℕ) where
  hp : 0 < P
  hn : 2 ≤ n
  B : ℕ
  J : ℕ
  left : ℕ → ℕ → ℕ
  shift : ℕ → ℕ → ℕ → ℕ
  exp : ℕ → ℕ → ℕ → ℕ
  path : ℕ → ℕ → ℕ → ℕ → ℕ
  left_lt : ∀ j i, left j i < B
  shift_lt : ∀ j i k, shift j i k < B
  exp_lt : ∀ j i k, exp j i k < P
  path_lt : ∀ j i k t, path j i k t < J
  increasing : ∀ j i k t u, t < u → u < 4^(P-exp j i k) →
    path j i k t < path j i k u

namespace Choices
variable {n P : ℕ} (a : Choices n P)

def line (v : Visit) := ((v.layer*a.B+a.left v.job v.layer)*P+v.inner)*a.B+
  a.shift v.job v.layer v.inner
def power (v : Visit) := a.exp v.job v.layer v.inner
def point (v : Visit) := a.path v.job v.layer v.inner v.num
def key (v : Visit) := ((a.line v*a.J+a.point v)*P+a.power v)*n+v.job

def events : Finset Visit :=
  (((range n ×ˢ range P) ×ˢ (range P ×ˢ range (4^P))).image
    (fun q => Visit.mk q.1.1 q.1.2 q.2.1 q.2.2)).filter
      (fun v => v.num < 4^(P-a.power v))

theorem mem (v : Visit) : v ∈ a.events ↔ v.job < n ∧ v.layer < P ∧
    v.inner < P ∧ v.num < 4^(P-a.power v) := by
  cases v with
  | mk j i k t =>
    simp only [events,mem_filter,mem_image,mem_product,mem_range,Prod.exists,Visit.mk.injEq]
    constructor
    · rintro ⟨⟨x,y,u,w,⟨⟨hx,hy⟩,hu,hw⟩,rfl,rfl,rfl,rfl⟩,e⟩
      exact ⟨hx,hy,hu,e⟩
    · rintro ⟨hj,hi,hk,ht⟩
      exact ⟨⟨j,i,k,t,⟨⟨hj,hi⟩,hk,ht.trans_le (Nat.pow_le_pow_right
        (by decide : 0 < 4) (Nat.sub_le _ _))⟩,rfl,rfl,rfl,rfl⟩,ht⟩

private theorem digit_lt {x y u v b : ℕ} (h : x < y) (h' : u < b) :
    x*b+u < y*b+v := by
  have r := Nat.mul_le_mul_right b h
  rw [Nat.succ_mul] at r
  omega

private theorem digit_le {x y u v b : ℕ} (h : x*b+u ≤ y*b+v) (h' : v < b) :
    x ≤ y := by
  by_contra! bad
  exact (not_lt_of_ge h) (digit_lt bad h')

private theorem digit_eq {x y u v b : ℕ} (h : x*b+u = y*b+v) (hu : u < b) (hv : v < b) :
    x = y ∧ u = v := by
  have hx := le_antisymm (digit_le h.le hv) (digit_le h.ge hu)
  subst y
  exact ⟨rfl,Nat.add_left_cancel h⟩

theorem line_order {v w : Visit} (hw : w ∈ a.events) (h : a.key v ≤ a.key w) :
    a.line v ≤ a.line w := by
  exact digit_le (digit_le (digit_le h ((a.mem w).mp hw).1)
    (a.exp_lt _ _ _)) (a.path_lt _ _ _ _)

theorem line_parts {v w : Visit} (hv : v ∈ a.events) (hw : w ∈ a.events)
    (e : a.line v = a.line w) :
    v.layer = w.layer ∧ a.left v.job v.layer = a.left w.job w.layer ∧
    v.inner = w.inner ∧ a.shift v.job v.layer v.inner = a.shift w.job w.layer w.inner := by
  obtain ⟨h,s⟩ := digit_eq e (a.shift_lt _ _ _) (a.shift_lt _ _ _)
  obtain ⟨h,i⟩ := digit_eq h ((a.mem v).mp hv).2.2.1 ((a.mem w).mp hw).2.2.1
  obtain ⟨l,x⟩ := digit_eq h (a.left_lt _ _) (a.left_lt _ _)
  exact ⟨l,x,i,s⟩

theorem forward {v w : Visit} (hv : v ∈ a.events) (e : a.line v = a.line w)
    (h : a.point v < a.point w) : a.key v < a.key w := by
  unfold key
  rw [e]
  apply digit_lt _ ((a.mem v).mp hv).1
  exact digit_lt (Nat.add_lt_add_left h _) (a.exp_lt _ _ _)

theorem key_injective : Set.InjOn a.key ↑a.events := by
  intro v hv w hw eq
  obtain ⟨h,job⟩ := digit_eq eq ((a.mem v).mp hv).1 ((a.mem w).mp hw).1
  obtain ⟨h,_⟩ := digit_eq h (a.exp_lt _ _ _) (a.exp_lt _ _ _)
  obtain ⟨h,pos⟩ := digit_eq h (a.path_lt _ _ _ _) (a.path_lt _ _ _ _)
  obtain ⟨lay,_,inner,_⟩ := a.line_parts hv hw h
  have vt := ((a.mem v).mp hv).2.2.2
  have wt := ((a.mem w).mp hw).2.2.2
  cases v; cases w
  simp only at job lay inner
  subst_vars
  simp only [Visit.mk.injEq, true_and]
  apply le_antisymm <;> by_contra! l
  · exact ((a.increasing _ _ _ _ _ l vt).ne pos.symm).elim
  · exact ((a.increasing _ _ _ _ _ l wt).ne pos).elim

def keys := a.events.image a.key
def count := a.keys.card

theorem count_bounds : 4*n*P^2 ≤ a.count ∧ a.count ≤ n*P^2*4^P := by
  let box := fun t => (range n ×ˢ range P) ×ˢ (range P ×ˢ range t)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → Visit := fun q => ⟨q.1.1,q.1.2,q.2.1,q.2.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨j,i⟩,k,t⟩ ⟨⟨l,u⟩,r,s⟩ h
    simpa [f,and_assoc] using h
  have card (t) : ((box t).image f).card = n*P^2*t := by
    rw [card_image_of_injective _ inj]
    simp only [box,card_product,card_range]
    ring
  rw [count,keys,card_image_iff.mpr a.key_injective]
  constructor
  · rw [show 4*n*P^2=n*P^2*4 by ring,← card 4]
    apply card_le_card
    intro v hv
    obtain ⟨⟨⟨j,i⟩,k,t⟩,h,rfl⟩ := mem_image.mp hv
    simp only [box,mem_product,mem_range] at h
    have g := a.exp_lt j i k
    have z : 4^1 ≤ (4:ℕ)^(P-a.exp j i k) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (a.mem _).mpr ⟨h.1.1,h.1.2,h.2.1,h.2.2.trans_le z⟩
  · rw [← card (4^P)]
    exact card_le_card (filter_subset _ _)

def iso : Fin a.count ≃o {x // x ∈ a.keys} := a.keys.orderIsoOfFin rfl

def record (i : ℕ) : Visit :=
  if hi : i < a.count then
    (mem_image.mp (show (a.iso ⟨i,hi⟩).val ∈ a.events.image a.key from
      (a.iso ⟨i,hi⟩).property)).choose
  else default

theorem get {i : ℕ} (hi : i < a.count) :
    a.record i ∈ a.events ∧ a.key (a.record i) = (a.iso ⟨i,hi⟩).val := by
  rw [record,dif_pos hi]
  exact (mem_image.mp (show (a.iso ⟨i,hi⟩).val ∈ a.events.image a.key from
    (a.iso ⟨i,hi⟩).property)).choose_spec

def rank (v : Visit) :=
  if hv : v ∈ a.events then
    (a.iso.symm ⟨a.key v,mem_image.mpr ⟨v,hv,rfl⟩⟩).val
  else 0

theorem locate {v : Visit} (hv : v ∈ a.events) :
    a.rank v < a.count ∧ a.record (a.rank v) = v := by
  rw [rank,dif_pos hv]
  let k : {x // x ∈ a.keys} := ⟨a.key v,mem_image.mpr ⟨v,hv,rfl⟩⟩
  let i := a.iso.symm k
  refine ⟨i.isLt,a.key_injective (a.get i.isLt).1 hv ?_⟩
  exact (a.get i.isLt).2.trans (congrArg Subtype.val (a.iso.apply_symm_apply k))

theorem order {i k : ℕ} (hi : i < a.count) (hk : k < a.count) :
    a.key (a.record i) < a.key (a.record k) ↔ i < k := by
  rw [(a.get hi).2,(a.get hk).2]
  exact a.iso.lt_iff_lt

def fullSpectrum := ∀ e, e < P → ∃ j, j < n ∧ a.exp j 0 0 = e

def routes (spectrum : a.fullSpectrum) : Routes a.count n P where
  owner := fun i => (a.record i).job
  exponent := fun i => a.power (a.record i)
  hp := a.hp
  hn := a.hn
  valid := by
    intro i hi
    exact ⟨((a.mem _).mp (a.get hi).1).1,a.exp_lt _ _ _⟩
  visits := by
    intro j hj
    have v : Visit.mk j 0 0 0 ∈ a.events :=
      (a.mem _).mpr ⟨hj,a.hp,a.hp,Nat.pow_pos (by decide)⟩
    exact ⟨_,(a.locate v).1,congrArg Visit.job (a.locate v).2⟩
  first := by
    intro e he
    obtain ⟨j,hj,exp⟩ := spectrum e he
    let v := fun t => Visit.mk j 0 0 t
    have ok (t) (h : t < 4^(P-e)) : v t ∈ a.events := by
      apply (a.mem _).mpr
      exact ⟨hj,a.hp,a.hp,by simpa [v,power,exp] using h⟩
    refine ⟨j,hj,fun t => a.rank (v t),?_,?_⟩
    · intro t ht u hu eq
      have r := (a.locate (ok t (mem_range.mp ht))).2
      change a.rank (v t) = a.rank (v u) at eq
      rw [eq,(a.locate (ok u (mem_range.mp hu))).2] at r
      exact congrArg Visit.num r.symm
    · intro t ht
      obtain ⟨h,r⟩ := a.locate (ok t ht)
      rw [r]
      exact ⟨h,rfl,exp⟩

theorem sorted {i k : ℕ} (ik : i ≤ k) (hk : k < a.count) :
    a.line (a.record i) ≤ a.line (a.record k) := by
  rcases ik.eq_or_lt with e | h
  · rw [e]
  exact a.line_order (a.get hk).1 ((a.order (h.trans hk) hk).mpr h).le

theorem route {v w : Visit} (hv : v ∈ a.events) (hw : w ∈ a.events)
    (ik : a.key v < a.key w) (same : v.job = w.job) :
    v.layer < w.layer ∨ v.layer = w.layer ∧
    (v.inner < w.inner ∨ v.inner = w.inner ∧ a.line v = a.line w ∧ v.num < w.num) := by
  have l := a.line_order hw ik.le
  have h := digit_le l (a.shift_lt _ _ _)
  have h' := digit_le h ((a.mem w).mp hw).2.2.1
  rcases (digit_le h' (a.left_lt _ _)).lt_or_eq with lt|eq
  · exact Or.inl lt
  refine Or.inr ⟨eq,?_⟩
  rw [eq,same] at h
  rcases (Nat.le_of_add_le_add_left h).lt_or_eq with lt|e
  · exact Or.inl lt
  have line : a.line v = a.line w := by simp only [Choices.line,same,eq,e]
  refine Or.inr ⟨e,line,?_⟩
  by_contra! rev
  rcases rev.eq_or_lt with z|z
  · unfold key at ik
    simp only [line,point,power,eq,e,same,z,lt_self_iff_false] at ik
  have pos : a.point w < a.point v := by
    unfold point
    rw [← eq,← same,← e]
    exact a.increasing _ _ _ _ _ z ((a.mem v).mp hv).2.2.2
  exact ik.asymm (a.forward hw line.symm pos)

def layout (spectrum : a.fullSpectrum)
    (outer : ℕ → ℕ) (offset : ℕ → ℕ → ℕ) (predict : ℕ → ℕ → ℕ → ℕ)
    (outerBound : ∀ j, j < n → outer j < P)
    (offsetBound : ∀ j i, j < n → i < P → offset j i < P)
    (eq : ∀ j i k, j < n → i < P → k < P → a.exp j i k =
      predict (a.line ⟨j,i,k,0⟩) (outer j) (offset j i)) :
    Routes.Layout (a.routes spectrum) where
  line := fun i => a.line (a.record i)
  layer := fun i => (a.record i).layer
  inner := fun i => (a.record i).inner
  index := fun i => (a.record i).num
  outerOffset := outer
  innerOffset := offset
  valid := by
    intro i hi
    obtain ⟨j,l,k,t⟩ := (a.mem _).mp (a.get hi).1
    exact ⟨l,k,outerBound _ j,offsetBound _ _ j l,t⟩
  sorted := fun _ _ h hk => a.sorted h hk
  same := by
    intro i k h hk e
    obtain ⟨l,_,j,_⟩ := a.line_parts (a.get (h.trans hk)).1 (a.get hk).1 e
    exact ⟨l,j⟩
  route := fun _ _ h hk e => a.route (a.get (h.trans hk)).1 (a.get hk).1
    ((a.order (h.trans hk) hk).mpr h) e
  level := predict
  consistent := by
    intro i hi
    obtain ⟨j,l,k,_⟩ := (a.mem _).mp (a.get hi).1
    exact eq _ _ _ j l k

theorem machine_bound {b : ℕ} (hn : n ≤ 2^(b*P)) :
    a.count ≤ 2^((b+4)*P) := by
  have p : P ≤ 2^P := Nat.lt_two_pow_self.le
  calc
    _ ≤ n*P^2*4^P := a.count_bounds.2
    _ ≤ 2^(b*P)*(2^P)^2*4^P := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn
      (Nat.pow_le_pow_left p _))
    _ = 2^((b+4)*P) := by
      rw [Nat.add_mul,pow_add,show 4*P=P*2+2*P by ring,pow_add,pow_mul 2 P 2,
        pow_mul 2 2 P, Nat.mul_assoc]
      rfl

end Choices
end
end SharpFlow

