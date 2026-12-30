import RunFlowInspect

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


theorem frames_eq (t : Op s → ℕ) : frames t = univ.image (frame t) := by
  ext q
  constructor
  · intro h
    obtain ⟨k,_,m⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨u,mem_univ _,by rw [frame,(mem_filter.mp hu).2]⟩
  · intro h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact present t u

theorem frames_le (t : Op s → ℕ) : (frames t).card ≤ s.n*s.m := by
  rw [frames_eq]
  exact card_image_le.trans ((card_univ).le.trans (op_count s))

theorem colors_small (s : Shop) : A s ≤ s.m := by
  have p := (bounds s).1
  have h := ceil_spec s.m (K s) p
  have z : A s * K s < s.m + K s := h.2
  by_contra! bad
  have t := Nat.mul_le_mul_right (K s) bad
  rw [Nat.succ_mul] at t
  have := Nat.le_mul_of_pos_right s.m p
  omega

/-- A literal implementation need not cache color loads. To choose
    the next color, each comparison may evaluate both sums afresh.
    A previously colored segment consumes at most four operations
    (color equality, two endpoints, addition). -/
def minLoop (u : ℕ → ℕ) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let a := minLoop u n j
    (if u (j+1) < u a.1 then j+1 else a.1,a.2 + (8*n+1))

theorem min_loop (u : ℕ → ℕ) (n j : ℕ) :
    minLoop u n j = (best u j,j*(8*n+1)) := by
  induction j with
  | zero => simp [minLoop,best]
  | succ j ih => rw [minLoop,ih,best,Nat.succ_mul j]

def paintLoop : List (Op s) → (Op s → ℕ) × ℕ
  | [] => (fun _ => 0,0)
  | x :: xs =>
    let a := paintLoop xs
    let c := minLoop (usage xs.toFinset v a.1 (v x).first) xs.length (A s - 1)
    ((fun y => if y=x then c.1 else a.1 y),a.2+c.2)

theorem paint_loop (xs : List (Op s)) (n : ℕ) (len : xs.length ≤ n) :
    (paintLoop xs).1 = recolor xs ∧ (paintLoop xs).2 ≤ xs.length*(s.m*(8*n+1)) := by
  induction xs with
  | nil => simp [paintLoop,recolor]
  | cons x xs ih =>
    rw [List.length_cons] at len
    obtain ⟨e,w⟩ := ih (by omega)
    rw [paintLoop,min_loop,List.length_cons,Nat.succ_mul xs.length]
    constructor
    · simp only [recolor,e]
    · exact Nat.add_le_add w (Nat.mul_le_mul ((Nat.sub_le _ _).trans (colors_small s))
        (show 8*xs.length+1 ≤ 8*n+1 by omega))

def colorCost (t : Op s → ℕ) :=
  ∑ q ∈ frames t, ((piecesOf t q).2 + (paintLoop (piecesOf t q).1).2)

theorem color_cost (t : Op s → ℕ) (hn : 0 < s.n) : colorCost t ≤ 10*(s.n*s.m)^4 := by
  let N := s.n*s.m
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have hp : 0 < N := Nat.mul_pos hn s.pos
  have b (q : Frame) : (piecesOf t q).2 + (paintLoop (piecesOf t q).1).2 ≤
      10*N^3 := by
    obtain ⟨e,nd,_,le⟩ := piecesOf_ok t q
    have n : (piecesOf t q).1.length ≤ N := by
      rw [← List.toFinset_card_of_nodup nd,e]
      exact (card_le_univ _).trans (op_count s)
    have p := (paint_loop _ _ n).2
    apply le_trans (Nat.add_le_add le (p.trans (Nat.mul_le_mul n
      (Nat.mul_le_mul hm (show 8*N+1 ≤ 9*N by omega)))))
    change N^2 + N*(N*(9*N)) ≤ _
    have t := Nat.pow_le_pow_right hp (show 2 ≤ 3 by decide)
    nlinarith
  apply le_trans (sum_le_sum (fun q _ => b q))
  rw [sum_const,smul_eq_mul]
  exact le_trans (Nat.mul_le_mul_right _ (frames_le t)) (le_of_eq (by unfold N;ring))

end
end FlowShop.RunFlow

