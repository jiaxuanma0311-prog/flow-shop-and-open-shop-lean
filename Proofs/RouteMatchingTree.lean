import RouteMatchingBasic
namespace SharpFlow.Tests.Ports.Search
open Finset FlowShop.Walk
set_option maxHeartbeats 800000
variable {X : Type} [DecidableEq X]

variable {A : Matrix X} {p : Path X} {r : X} {f : Frontier X}

structure Valid (A : Matrix X) (p : Path X) (r : X) (x : X) (w : Path X) : Prop where
  returnTo : act w x = r
  fixed : ∀ z, z ≠ x → z = r ∨ 0 < A z (act p z) → 0 < A z (act p (act w z))

structure State (A : Matrix X) (p : Path X) (r : X) (f : Frontier X) : Prop where
  root : r ∈ seen f
  space : (seen f).card = f.length
  good : ∀ x w, (x,w) ∈ f → Valid A p r x w
  outside : ∀ x w, (x,w) ∈ f → ∀ y ∉ seen f, act w y = y
  short : ∀ x w, (x,w) ∈ f → w.length < f.length

theorem initial (A : Matrix X) (p : Path X) (r : X) :
    State A p r [(r,[])] := by
  refine ⟨by simp [seen],by simp [seen],?_,?_,?_⟩
  · intro x w h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,fun z ne g => g.resolve_left ne⟩
  · intro x w h y _
    simp at h
    rw [h.2];rfl
  · intro x w h
    simp at h
    simp [h.2]

theorem grow (h : State A p r f) {x y : X} {w : Path X}
    (mem : (x,w) ∈ f) (fresh : y ∉ seen f) (edge : 0 < A x (act p y)) :
    State A p r ((y,(x,y)::w)::f) := by
  have valid := h.good x w mem
  have old : x ∈ seen f := member.mpr ⟨w,mem⟩
  have ne : y ≠ x := by rintro rfl; exact fresh old
  have ins : seen ((y,(x,y)::w)::f) = insert y (seen f) := by simp [seen]
  refine ⟨by rw [ins];exact mem_insert_of_mem h.root,?_,?_,?_,?_⟩
  · rw [ins,card_insert_of_not_mem fresh,h.space,List.length_cons]
  · intro z b hz
    rcases List.mem_cons.mp hz with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      refine ⟨by rw [act,if_neg ne,if_pos rfl,valid.returnTo],?_⟩
      intro i diff need
      by_cases e : i = x
      · subst i
        rw [act,if_pos rfl,h.outside x w mem _ fresh]
        exact edge
      rw [act,if_neg e,if_neg diff]
      exact valid.fixed _ e need
    · exact h.good _ _ m
  · intro z b hz i hi
    rw [ins] at hi
    have iy : i ≠ y := fun eq => hi (mem_insert.mpr (Or.inl eq))
    have unseen : i ∉ seen f := fun m => hi (mem_insert_of_mem m)
    have ix : i ≠ x := by rintro rfl;exact unseen old
    rcases List.mem_cons.mp hz with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [act,if_neg ix,if_neg iy,h.outside x w mem _ unseen]
    · exact h.outside _ _ m _ unseen
  · intro z b hz
    rcases List.mem_cons.mp hz with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact Nat.succ_lt_succ (h.short _ _ mem)
    · exact Nat.lt_succ_of_lt (h.short _ _ m)

/-- A matrix lookup costs u operations, including evaluation of the
    previously subtracted matchings. Count each produced record pair,
    every attempted test, the membership scan, the swap evaluations,
    and fixed overhead including inserting a new node by sharing tails. -/
def stepCost (n u len front tried : ℕ) :=
  12*((front+1)*(n+1)) + tried*(6*front+6*len+u+16)
def stepBudget (n u : ℕ) := stepCost n u (n*n) n (n*n)

def extend (A : Matrix X) (xs : List X) (u : ℕ) (p : Path X) (r : X) :
    ℕ → Frontier X → Path X × ℕ
  | 0, _ => ([],0)
  | t+1, f =>
    let hit := pick (test A p r f) (f.product xs)
    let fee := stepCost xs.length u p.length f.length hit.2
    match hit.1 with
    | none => ([],fee)
    | some ((x,w),y) =>
      if y = r then (w,fee) else
        let q := extend A xs u p r t ((y,(x,y)::w)::f)
        (q.1,fee+q.2)

theorem seen_le {xs : List X} (all : ∀ i, i ∈ xs) (h : State A p r f) :
    f.length ≤ xs.length := by
  have sub : seen f ⊆ xs.toFinset := fun i _ => List.mem_toFinset.mpr (all i)
  rw [←h.space]
  exact (card_le_card sub).trans (List.toFinset_card_le _)

theorem step_bound {xs : List X} (all : ∀ i, i ∈ xs) (h : State A p r f)
    (short : p.length ≤ xs.length*xs.length) (u : ℕ) :
    stepCost xs.length u p.length f.length (pick (test A p r f) (f.product xs)).2 ≤
      stepBudget xs.length u := by
  have fl := seen_le all h
  have cnt := pick_size (test A p r f) (f.product xs)
  have prod : (f.product xs).length = f.length * xs.length := List.length_product f xs
  rw [prod] at cnt
  have hits := cnt.trans (Nat.mul_le_mul_right xs.length fl)
  unfold stepBudget stepCost
  gcongr

theorem augment [Fintype X] {d : ℕ} (reg : Regular A (d+1)) {xs : List X}
    (all : ∀ i, i ∈ xs) (u : ℕ) (short : p.length ≤ xs.length*xs.length)
    (t : ℕ) (h : State A p r f) (fuel : xs.length < f.length+t) :
    let z := extend A xs u p r t f
    z.1.length ≤ xs.length ∧ z.2 ≤ t*stepBudget xs.length u ∧
      ∀ i, i = r ∨ 0 < A i (act p i) → 0 < A i (act p (act z.1 i)) := by
  induction t generalizing f with
  | zero =>
    have small := seen_le all h
    omega
  | succ t ih =>
    obtain ⟨x,w,y,hit,m,next,edge⟩ := next_edge reg xs all p h.root
    have fee := step_bound all h short u
    simp only [extend,hit]
    by_cases close : y = r
    · rw [if_pos close,Nat.succ_mul]
      have ok := h.good _ _ m
      refine ⟨(h.short _ _ m).le.trans (seen_le all h),fee.trans (Nat.le_add_left _ _),?_⟩
      intro i need
      by_cases eq : i = x
      · subst i
        rw [ok.returnTo,←close]; exact edge
      exact ok.fixed _ eq need
    · rw [if_neg close,Nat.succ_mul]
      have go := grow h m (next.resolve_left close) edge
      obtain ⟨size,cost,better⟩ := ih go (by rw [List.length_cons];omega)
      exact ⟨size,(Nat.add_le_add fee cost).trans (le_of_eq (Nat.add_comm _ _)),better⟩
end SharpFlow.Tests.Ports.Search

