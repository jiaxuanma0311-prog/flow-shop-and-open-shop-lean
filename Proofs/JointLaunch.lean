import JointSelect
namespace FlowShop.CurrentPaths.Joint.Family.Generator
open Forest Kernel Seed Records
noncomputable section
variable {L J P W : ℕ} {I U V : Type} [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]

theorem disintegrate (g : Generator J L P I U) (k : I)
    (split : Bits g.d × V ≃ U)
    (out : Tree g.c Word (cap g.c g.j) → V → List ℕ)
    (raw : ∀ b v, g.raw k (split (b,v)) =
      out (select g.c g.block g.j g.d (g.index k) [] b) v)
    (f : List ℕ → ℝ) :
    (draw U).E (fun z => f (g.raw k z)) =
    (Forest.choose g.c g.block g.j g.d (g.index k) []).E
      (fun tr => (draw V).E (fun v => f (out tr v))) := by
  rw [← selects,drawE]
  have e : mean (fun z => f (g.raw k z)) = mean (fun z => f (g.raw k (split z))) := by
    rw [mean,mean,split.sum_comp (fun z => f (g.raw k z)),Fintype.card_congr split]
  rw [e,mean_product]
  simp only [raw,drawE]

theorem reachable (g : Generator J L P I U) (k : I)
    (A : Finset (ℕ × ℕ)) (split : Bits g.d × V ≃ U)
    (out : Tree g.c Word (cap g.c g.j) → V → List ℕ)
    (raw : ∀ b v, g.raw k (split (b,v)) =
      out (select g.c g.block g.j g.d (g.index k) [] b) v)
    (check : ∀ b, let tr := select g.c g.block g.j g.d (g.index k) [] b
      (draw V).E (fun v => ((out tr v).length:ℝ)) ≤
        cap g.c g.j * (1+(W:ℝ)*(1/(P:ℝ)^110))^g.d ∧
      ∃ p : K (L*P), Implements (g.sample A k).step tr p ∧
        ∀ f : Clock (L*P) → ℝ, (draw V).E (fun v => f (Greedy.run A (out tr v) 0)) = (p 0).E f) :
    (draw U).E (fun u => ((g.raw k u).length:ℝ)) ≤
      cap g.c g.j * (1+(W:ℝ)*(1/(P:ℝ)^110))^g.d ∧
    Nonempty (g.Alignment A k) := by
  let root := select g.c g.block g.j g.d (g.index k) []
  let law := Forest.choose g.c g.block g.j g.d (g.index k) []
  have full (tr : Tree g.c Word (cap g.c g.j)) :
      ∃ p : K (L*P), tr ∈ Set.range root →
        Implements (g.sample A k).step tr p ∧
        ∀ f : Clock (L*P) → ℝ, (draw V).E (fun v => f (Greedy.run A (out tr v) 0)) = (p 0).E f := by
    by_cases e : tr ∈ Set.range root
    · obtain ⟨b,rfl⟩ := e
      obtain ⟨p,h⟩ := (check b).2
      exact ⟨p,fun _ => h⟩
    exact ⟨Law.pt,fun h => (e h).elim⟩
  choose p hp using full
  have all (i : law.Ω) : law.read i ∈ Set.range root := covers _ _ _ _ _ _ _
  constructor
  · rw [g.disintegrate k split out raw (fun z => (z.length:ℝ))]
    refine le_trans (law.mono (g:=fun _ => cap g.c g.j * (1+(W:ℝ)*(1/(P:ℝ)^110))^g.d) ?_)
      (law.constE _).le
    intro i
    obtain ⟨b,e⟩ := all i
    rw [← e]
    exact (check b).1
  · refine ⟨⟨p,fun i => (hp _ (all i)).1,?_⟩⟩
    intro f
    rw [g.disintegrate k split out raw (fun z => f (Greedy.run A z (0 : Clock (L*P))))]
    exact le_antisymm (law.mono (fun i => ((hp _ (all i)).2 f).le))
      (law.mono (fun i => ((hp _ (all i)).2 f).ge))
end
end FlowShop.CurrentPaths.Joint.Family.Generator
