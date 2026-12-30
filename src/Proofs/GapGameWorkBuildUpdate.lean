import GapGameWorkBuildPack
import GapGameWorkBuildSource
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
variable {M : Bundle} {u a h C k : ℕ} {p : Parameters}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)

noncomputable def join [DecidableEq M.E] [DecidableEq M.Y]
    (q : Round M u a h C k) [DecidableEq q.gates.I] [DecidableEq q.gates.C]
    (hu : 16 ≤ u) (ha : 225 ≤ a) (old : M.game.LocalSizes (u^8) a)
    (i : Index q.gates.I) (c : Index q.gates.C)
    (m : ∀ e seed, Mask (q.gates.localCheck.net e seed)) :
    Source (q.nextGame H hu) u a := by
  letI := q.eqR
  letI := q.eqJ
  letI := q.eqZ
  let r := q.packet.lowered H hu
  let g := directGame H q hu ha old
  let s : State (q.nextGame H hu) u a :=
    ⟨g,q.packet.orderOf H hu,Index.tape (r:=r) q.packet.J i c,Index.field r.q,next r hu⟩
  exact ⟨s, Index.field q.r.q, directMasks H q hu ha old m,
    inferInstanceAs (DecidableEq (Rows.Edge q.r)),
    inferInstanceAs (DecidableEq (q.r.R × M.Y)),
    inferInstanceAs (DecidableEq (Packet.Item q.r × ZMod q.r.q)),
    inferInstanceAs (DecidableEq (ZMod q.r.q)),
    inferInstanceAs (DecidableEq (Rows.Tape u (Check.Cell q.r q.gates.I) q.gates.C)),
    inferInstanceAs (DecidableEq (ZMod q.r.q))⟩

structure Update (H : SharpFlow.Tests.Ports.Numbered.Provider) (D : Provider p)
    (M : Bundle) (u a : ℕ) where
  game : Bundle
  source : Source game u a
  charge : ℕ
  bound : ∀ {V : Type} [Fintype V] {φ : (V → Bool) → Bool} {top N : ℕ},
    Bounded φ M.game top (u^8) a (overhead a p.A) →
    top ≤ N^8 → u^8 ≤ top → Fintype.card V ≤ N →
      Bounded φ game.game top u a (overhead a p.A) ∧ charge ≤ perStep H D N a

/-- The local gate masks are derived from the decoder output. The
    interpolation weights and every subsequent mask are internal. -/
noncomputable def Source.step {D : Provider p} (s : Source M (u^8) a)
    (Q : Tables D) (ok : p.Fits a) (large : minimum p a ≤ u)
    (old : M.game.LocalSizes (u^8) a) : Update H D M u a := by
  letI := s.eqX
  letI := s.eqE
  letI := s.eqY
  letI := s.eqS
  letI := s.eqI
  letI := s.eqJ
  let hu := (available large).1
  let ht := hu.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  let E := atScale D ok large s.state.P
  let p₀ : Physical E := Q.scale ok large s.state.P
  let b : Data s.state := s.prepare p₀
  let q := b.round E p₀.key H ok.1 hu (step_size large)
  let m : RawMask b E ht ok.1 := provide b p₀ ht ok.1
  let g : ∀ e seed, Mask (q.gates.localCheck.net e seed) :=
    b.roundMasks E p₀.key ok.1 H hu (step_size large) m
  letI := q.eqJ
  let J : Index q.gates.I :=
    Index.layout (Batch.guardedLength s.state.P E) (degree (length (u^8) a) p.A) E.query s.state.J
  letI : DecidableEq q.gates.I :=
    inferInstanceAs (DecidableEq (Chip.Layout (Batch.guardedLength s.state.P E)
       q.r.J s.state.P.J (degree (length (u^8) a) p.A)))
  letI : DecidableEq q.gates.C := s.eqJ
  refine ⟨q.nextGame H hu,join H q hu ok.1 old J s.state.J g,q.due H + b.volume,?_⟩
  intro V fi φ top N c high hs base
  have n := b.payload_bound hu ok.1 c high hs base
  obtain ⟨_,chain,fee⟩ := q.advance H hu ok.1 s.state.cover c (enough ok.1) high hs base
  exact ⟨chain,(Nat.add_le_add fee n).trans (by unfold perStep; dsimp only; omega)⟩

#print axioms Source.step
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
