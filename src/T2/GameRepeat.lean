import JointExternalDS

namespace FinalT2.GameRepeat
open FlowShop.Game FlowShop.Game.Projection
open SharpFlow.Advice.Eliminate.Literature
open scoped Classical

/- The fallback may be illegal. Illegality loses exactly the incident
   edges, so the argument also covers a vertex accepting no label. -/
abbrev Alphabet (M : Bundle) := (M.E → M.S) × M.S
theorem robust (input : DS14) {z : ℕ} (hz : 0 < z) (M : Bundle)
    {v : ℝ} (vp : 0 ≤ v) (sound : M.game.RobustSound v) :
    (M.game.parallel (4*z)).RobustSound ((4*v)^z) := by
  intro a b
  let G := M.game
  let i₀ : Fin (4*z) := ⟨0,by omega⟩
  let fallback (x : M.X) := a (fun _ => x) i₀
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
    refine le_trans (avg_mono ?_) (sound lift (fun y => (b y).2))
    intro e
    apply ind_mono
    intro accepted
    have ok' : ok (G.left e) := accepted.2
    have eq : lift (G.left e) = ok'.choose := by simp [lift,ok']
    rw [eq]
    exact ⟨ok'.choose_spec.1,
      (congrArg (fun u : Alphabet M => u.1 e) ok'.choose_spec.2).trans
        (congrArg Prod.snd accepted.1).symm⟩
  letI : Nonempty M.X := ⟨G.left (Classical.choice M.ne)⟩
  letI : Nonempty M.Y := ⟨G.right (Classical.choice M.ne)⟩
  have rep := input M.E M.X M.Y (Alphabet M) G.right G.left π unique v vp base z hz
    (fun y i => ret (b y i)) (fun x i => send (a x i))
  refine le_trans (avg_mono ?_) rep
  intro u
  apply ind_mono
  intro ok i
  exact ⟨congrArg ret (congrFun ok.2 i).symm,_,ok.1 i,rfl⟩

theorem repeated (input : DS14) {z P w : ℕ} (hz : 0 < z) (hP : 0 < P) (hw : P ≤ w^z)
    (M : Bundle) (sound : M.game.RobustSound (1 / (↑(2*w) : ℝ)^2)) :
    (M.game.parallel (4*z)).RobustSound (1 / (P:ℝ)^2) := by
  intro a b
  refine le_trans (robust input hz M (by positivity) sound a b) ?_
  have h : (P:ℝ) ≤ (w:ℝ)^z := by exact_mod_cast hw
  rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, mul_one, mul_pow,
      show (2:ℝ)^2 = 4 by norm_num,
      show (4:ℝ) / (4 * (w:ℝ)^2) = 1 / (w:ℝ)^2 by
        rw [← mul_div_mul_left 1 ((w:ℝ)^2) (show (4:ℝ) ≠ 0 by norm_num),mul_one],
      div_pow, one_pow, pow_right_comm]
  exact one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr hP) _)
    (pow_le_pow_left₀ (by positivity) h 2)

#print axioms robust
#print axioms repeated
end FinalT2.GameRepeat
