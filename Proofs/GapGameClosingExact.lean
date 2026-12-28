import GapGameClosingCodec
namespace SharpFlow.Advice.Eliminate.Closing
open FlowShop FlowShop.CurrentPaths FlowShop.Game FlowShop.Game.Projection Traversal
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 1500
variable {a h z L d : ℕ} {B H : ℝ} {C : Context a h z B H} {r : Request}

section
variable {i : ℕ} [Fact (i+1).Prime] {X : Type} [Fintype X] [Nonempty X]
    (g : Compact r.F r.x r.v r.k i a h z)
    (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
    [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.Y)]
    (inner : g.First p legal × X → WalkPort → g.First p legal × X)
    (outer : ∀ y, g.Letter p legal y X WalkPort → WalkPort → g.Letter p legal y X WalkPort)

def emitted (f : Tests.Family (i+1) X) : MatrixInput := {
  n := g.jobs p legal X WalkPort WalkPort
  P := i+1
  tape := Fintype.card g.Tape
  width := Fintype.card g.Readout
  A := Slot (g.enc p legal).o
  K := ZMod (i+1)
  data := g.wired p legal inner outer f
  valid := (g.wired_ok p legal inner outer f).valid }

theorem coverage {Z U : Type} [Fintype Z] [Nonempty Z] [Fintype U] [Nonempty U]
    (inside : g.First p legal × X → Z → g.First p legal × X)
    (outside : ∀ y, g.Letter p legal y X Z → U → g.Letter p legal y X Z)
    (f : Tests.Family (i+1) X) :
    (g.selectedRows p legal inside outside f).fullSpectrum :=
  (Tests.table g.game (g.enc p legal) (g.system p legal).linearTest inside outside).spectrum
    (Tests.paths g.game (g.enc p legal) (g.system p legal).linearTest inside outside f)

theorem computed {J : ℕ} (prime : i+1 = Prime.row r.q + 2)
    (si : Tests.Spectral inner) (so : ∀ y, Tests.Spectral (outer y))
    (large : 512 ≤ i+1) (threshold : L ≤ i+1)
    (R : Raw (i+1) J X)
    (ki : Fintype.card R.I ≤ 2^(i+1).log2)
    (ui : Fintype.card R.U ≤ 2^(Raw.rest (i+1) depth alphabet))
    (est : R.Estimates 1 d) :
    Valid (C.sources.cutoff L) L a h z d r.F r.x r.v r.k
      (.routed (emitted g p legal inner outer R.family)) := by
    let m := emitted g p legal inner outer R.family
    letI : DecidableEq m.K := m.dec
    change Valid (C.sources.cutoff L) L a h z d r.F r.x r.v r.k (.routed m)
    have reply : (Call.routed m).reply d = g.test p legal inner outer R.family 1 d :=
      g.query_agrees p legal inner outer R.family 1 d
    have cost : (Call.routed m).charge = g.charge p legal inner outer R.family :=
      g.trace_charge p legal inner outer R.family
    have cover : (m.data.prepare m.valid).fullSpectrum := by
      change ((g.wired p legal inner outer R.family).prepare
        (g.wired_ok p legal inner outer R.family).valid).fullSpectrum
      rw [(g.wired_ok p legal inner outer R.family).agree]
      exact coverage g p legal inner outer R.family
    have eq : i+1 = Prime.row (r.F.input r.x r.v r.k).length+2 := prime
    refine ⟨?_,?_,eq,cover⟩
    · rw [reply,cost]
      exact .matrix g eq p legal inner outer si so large threshold R ki ui est
    · exact Nat.add_le_add_left ((m.data.prepare m.valid).scalar_output cover) _
end

/-- A concrete choice of all objects before scheduling, including the
    spectral walks and the unadjusted traversal. No test result,
    verification circuit or claim about a makespan is a field. -/
inductive Recipe (C : Context a h z B H) (L : ℕ) (r : Request) : Type 1 where
  | short (small : r.q ≤ C.sources.cutoff L)
  | reject {i : ℕ} [Fact (i+2).Prime] (prime : i = Prime.row r.q)
      (g : Compact r.F r.x r.v r.k (i+1) a h z)
      (bad : ¬ ∀ y, ∃ l, g.M.game.valid y l)
  | routed {i : ℕ} [Fact (i+2).Prime] (prime : i = Prime.row r.q)
      (g : Compact r.F r.x r.v r.k (i+1) a h z)
      (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
      [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.Y)]
      (inner : g.First p legal × Domain i → WalkPort → g.First p legal × Domain i)
      (outer : ∀ y, g.Letter p legal y (Domain i) WalkPort → WalkPort →
        g.Letter p legal y (Domain i) WalkPort)
      (si : Tests.Spectral inner) (so : ∀ y, Tests.Spectral (outer y))
      (base : C.sources.start ≤ i+2)
      (big : 240*depth ≤ i+2) (large : 512 ≤ i+2) (threshold : L ≤ i+2)
      (R : Raw (i+2) (2^(Joint.Family.D 26 (i+2))) (Domain i))
      (ready : Ready (by decide : 2 ≤ 26) (by omega) R)

def Recipe.call (g : Recipe C L r) : Call := by
  cases g with
  | short => exact .direct ((allBits r.k).any (fun u => r.F.sat r.x (r.v++u)))
  | reject => exact .direct false
  | @routed i _ prime g p legal _ _ _ inner outer si so base big large threshold R ready =>
    exact .routed (emitted (i:=i+1) g p legal inner outer R.family)

theorem Recipe.checked (fit : Fits B H d) (g : Recipe C L r) :
    Valid (C.sources.cutoff L) L a h z d r.F r.x r.v r.k g.call := by
  cases g with
  | short small =>
    let b := (allBits r.k).any (fun u => r.F.sat r.x (r.v++u))
    exact (show Valid (C.sources.cutoff L) L a h z d r.F r.x r.v r.k (.direct b) from
      ⟨by rw [Call.direct_reply]; exact .small small, le_rfl,trivial⟩)
  | reject prime g bad =>
    exact (show Valid (C.sources.cutoff L) L a h z d r.F r.x r.v r.k (.direct false) from
      ⟨by rw [Call.direct_reply]; exact .illegal g bad, le_rfl,trivial⟩)
  | @routed i _ prime g p legal _ _ _ inner outer si so base big large threshold R ready =>
    have capacity := ready.capacity big fit (C.sources.localBounds i base R ready ready.claims)
    exact computed (C:=C) (i:=i+1) g p legal inner outer (congrArg (·+2) prime) si so large threshold R ready.ki ready.ui
      (ready.estimates capacity)

theorem recipe (C : Context a h z B H) (L : ℕ) (r : Request) :
    Nonempty (Recipe C L r) := by
  let s := C.sources
  by_cases hq : r.q ≤ s.cutoff L
  · exact ⟨.short hq⟩
  let i := Prime.row r.q
  obtain ⟨pr,lo,le,hi⟩ := Prime.scale (M:=s.bound L) (q:=r.q) (lt_of_not_ge hq)
  letI : Fact (i+2).Prime := ⟨pr⟩
  obtain ⟨base,size,threshold,large,big⟩ := Sources.parts s.start (8^z) L 512 (240*depth) (i+2) lo
  obtain ⟨g⟩ := Compact.build (t:=i+1) r.F r.x r.v r.k s.ha s.ex s.hz size le hi
    (s.init _ _ _ _) s.step (s.finish (i+2) size) s.ds
  classical
  by_cases legal : ∀ y, ∃ l, g.M.game.valid y l
  · obtain ⟨p⟩ := g.ports
    letI : LinearOrder g.Tape := LinearOrder.lift' (Fintype.equivFin g.Tape)
      (Fintype.equivFin g.Tape).injective
    obtain ⟨R,ready,_⟩ := checked_paths (by decide : 2 ≤ 26) big
      (fun j _ => s.graphs _) r.w ((admit_iff _ _).mp r.legal).2
    obtain ⟨inner,si⟩ := s.graphs.chooseWalk (g.First p legal × Domain i)
    choose outer so using fun y => s.graphs.chooseWalk (g.Letter p legal y (Domain i) WalkPort)
    exact ⟨.routed rfl g p legal inner outer (si _ _) (fun y => so y _ _)
      base big large threshold R ready⟩
  exact ⟨.reject rfl g legal⟩

#print axioms Recipe.checked
#print axioms recipe
end
end SharpFlow.Advice.Eliminate.Closing
