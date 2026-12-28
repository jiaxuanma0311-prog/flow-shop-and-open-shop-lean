import GapGameClosingMain
import JointDivergence
namespace SharpFlow.Advice.Eliminate.Literature
open FlowShop.Game FlowShop.Game.Projection
open scoped Classical
noncomputable section

/-- Dinur and Steurer (2014), Corollary 1.3, restricted to the uniform
edge-index distribution and k = 4*z. The first answer is determined
by the second. Each edge index is sampled separately. -/
def DS14 : Prop :=
  ∀ (E X Y A : Type) [Fintype E] [Fintype X] [Fintype Y] [Fintype A]
    [Nonempty E] [Nonempty X] [Nonempty Y] [Nonempty A]
    (r : E → Y) (l : E → X) (π : E → A → A → Prop),
    (∀ e u v t, π e u t → π e v t → u = v) →
    ∀ (v : ℝ), 0 ≤ v →
    (∀ (b : Y → A) (a : X → A),
      avg (fun e => ind (π e (b (r e)) (a (l e)))) ≤ v) →
    ∀ z : ℕ, 0 < z →
    ∀ (b : (Fin (4*z) → Y) → Fin (4*z) → A)
      (a : (Fin (4*z) → X) → Fin (4*z) → A),
      avg (fun E' : Fin (4*z) → E => ind (∀ i : Fin (4*z), π (E' i)
        (b (fun j => r (E' j)) i) (a (fun j => l (E' j)) i))) ≤ (4*v)^z

private abbrev Alphabet (M : Bundle) := (M.E → M.S) × M.S
variable {z : ℕ}
theorem repeat_at (input : DS14) (hz : 0 < z) (M : Bundle) : M.game.RepetitionAt z := by
  intro v vp sound a b legal
  let G := M.game
  let i₀ : Fin (4*z) := ⟨0,by omega⟩
  let fallback (x : M.X) := a (fun _ => x) i₀
  have hf (x : M.X) : G.valid x (fallback x) := legal (fun _ => x) i₀
  let root : M.S := Classical.choice M.ns
  let ret (s : M.S) : Alphabet M := (fun _ => root,s)
  let send (l : M.L) : Alphabet M := (fun e => G.proj e l,root)
  let π (e : M.E) (u t : Alphabet M) :=
    u = ret (t.1 e) ∧ ∃ l, G.valid (G.left e) l ∧ send l = t
  have unique (e : M.E) (u w t : Alphabet M) (h : π e u t) (g : π e w t) : u = w :=
    h.1.trans g.1.symm
  have base (b : M.Y → Alphabet M) (a : M.X → Alphabet M) :
      avg (fun e => ind (π e (b (G.right e)) (a (G.left e)))) ≤ v := by
    let ok (x) := ∃ l, G.valid x l ∧ send l = a x
    let lift (x) := if h : ok x then h.choose else fallback x
    have good (x) : G.valid x (lift x) := by
      unfold lift
      split
      · next h => exact h.choose_spec.1
      exact hf x
    refine le_trans (avg_mono ?_) (sound lift (fun y => (b y).2) good)
    intro e
    apply ind_mono
    intro accepted
    have ok' : ok (G.left e) := accepted.2
    have eq : send (lift (G.left e)) = a (G.left e) := by
      rw [show lift (G.left e) = ok'.choose by simp [lift,ok']]
      exact ok'.choose_spec.2
    exact (congrArg Prod.snd accepted.1).trans (congrArg (fun u : Alphabet M => u.1 e) eq.symm)
  letI : Nonempty M.X := ⟨G.left (Classical.choice M.ne)⟩
  letI : Nonempty M.Y := ⟨G.right (Classical.choice M.ne)⟩
  have rep := input M.E M.X M.Y (Alphabet M) G.right G.left π unique v vp base z hz
    (fun y i => ret (b y i)) (fun x i => send (a x i))
  refine le_trans (avg_mono ?_) rep
  intro u
  apply ind_mono
  intro ok i
  exact ⟨congrArg ret (congrFun ok i),_,legal (fun j => G.left (u j)) i,rfl⟩

end
end SharpFlow.Advice.Eliminate.Literature
