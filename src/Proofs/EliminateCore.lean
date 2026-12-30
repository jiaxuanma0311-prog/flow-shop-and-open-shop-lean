import EliminateSockets

namespace SharpFlow.Advice.Eliminate.Sampling
open scoped Classical
noncomputable section
open FlowShop.CurrentPaths.Seed.Existence
open Build

namespace Shape
variable {i α : ℕ} (S : Shape i α)

theorem scalar_agreement {R A J : Type} [Fintype A] [Fintype J] {width W : ℕ}
    (P : ℕ) (I : Build.Instance R A J (Fin width)) (r : R)
    (u : J → ℕ → A) (d : Description A W width)
    (hp : I.program r = machine d) (hs : I.start r = d.1) (hu : I.row r = u) :
    I.decision W P r = DP.compare P u d := by
  simp only [Build.Instance.decision,DP.compare,DP.counts_at,sum_materialized,
    hp,hs,hu,hits]

theorem agrees (r : S.Input) :
    S.inst.decision S.W (i+2) r =
      DP.compare (i+2) (S.parsed (encodeMap r.letters)) (S.description (encodeMap r.fields)) := by
  unfold description parsed
  simp only [parse_map]
  exact scalar_agreement _ _ _ _ _ rfl rfl rfl

def cost := Build.Instance.charge (Fintype.card S.A) (Fintype.card (State i)) S.W (i+2)
    (Fintype.card (Rows (i+2) α)) (fetchCost i)

theorem reencode {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (w : Bits) (hw : exactMap X Y w = true) : ∃ f : X → Y, encodeMap f = w :=
  ⟨parse w,beq_iff_eq.mp hw⟩

theorem body_exists : ∃ body : Net Port, S.Core body ∧ body.size ≤ S.cost := by
  obtain ⟨c,hc,ev⟩ := S.inst.compute S.wiring (i+2) S.valuation S.ready
  refine ⟨c,?_,hc⟩
  intro x w clean legal
  obtain ⟨letters,rfl⟩ := reencode (X:=S.Addr) (Y:=S.A) x clean
  obtain ⟨fields,rfl⟩ := reencode (X:=S.Field) (Y:=State i × Bool) w legal
  exact (ev ⟨letters,fields⟩).trans (S.agrees ⟨letters,fields⟩)

def body := Classical.choose S.body_exists

theorem body_correct : S.Core S.body := (Classical.choose_spec S.body_exists).1
theorem body_size : S.body.size ≤ S.cost := (Classical.choose_spec S.body_exists).2

theorem verified (x w : Bits) (hx : x.length = S.bits) (hw : w.length = S.proofBits) :
    (S.guard S.body).run (read x w) = S.check x w :=
  S.guard_correct S.body_correct _ _ hx hw

end Shape
end
end SharpFlow.Advice.Eliminate.Sampling
