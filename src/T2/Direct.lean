import T2.Gaps
import T2.Flexible
import T2.GameProgram
import OrbitPolyEntry
import OrbitPolyLegal

namespace FinalT2.Direct
open SharpFlow FlowShop SharpFlow.Advice SharpFlow.Advice.Eliminate
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork Wiring.Threshold Closing
open FlowShop.Game.Projection.Bundle.Apply
open SharpFlow.Tests.Ports.Numbered
open Literature OrbitPoly UniformWork.PortPoly FlowShop.Game.Projection
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 12500
set_option exponentiation.threshold 6000
variable {D NP : Class} {M : Native D} {H : SharpFlow.Tests.Ports.Numbered.Provider}
    {p : Parameters} {E : Work.Provider p} {Q : Work.Build.Tables E}
    {a z c d i L s : ℕ}

def TableOK (i d s : ℕ) (x : W) :=
  ∃ (N : ℕ) (u : Tests.Family (i+2) (Fin N)) (tab : MatrixWork.PathTable),
    x = Flexible.pathWord N u.size tab ∧ MatrixWork.Realizes tab u ∧
    0 < N ∧ N ≤ 2^(s*(i+2)) ∧
    ∀ e, e < i+2 → Window.PathBound (u.path e) 1 d u.size (i+2)

/-- Intermediate specification for the path program on the explicit clock.
There is no extra input tape. -/
def PathProgram (M : Native D) (d L s : ℕ) :=
  ∃ f, M.poly f ∧ ∀ x : Bits, let i := Prime.row x.length
    L ≤ i+2 → TableOK i d s (f (bits x))

def run (H : SharpFlow.Tests.Ports.Numbered.Provider) (a h z C : ℕ)
    (body frame paths emit : W → W) (s : W) : W :=
  let w := body s
  let q := frame s
  if (Legal.program 36 (OrbitPoly.guard w q)).ok then
    let plan := Flexible.produce H a h z C w q (paths w)
    .pair (.nat ((OrbitPoly.clock w).list.length+1))
      (emit plan)
  else .nil

theorem run_poly (ops : CheckOps M) (ports : PortPoly.Routine M H)
    {body frame paths emit : W → W}
    (hw : M.poly body) (hf : M.poly frame) (hp : M.poly paths) (he : M.poly emit)
    (a h z C : ℕ) : M.poly (run H a h z C body frame paths emit) := by
  have legal := M.compose (OrbitPoly.guard_poly ops hw hf) (admit_program ops)
  have clk := M.add (M.len (OrbitPoly.clock_poly ops hw)) (M.const (.nat 1))
  have fill := Flexible.produce_poly ops ports a h z C hw hf (M.compose hw hp)
  exact M.branch legal (M.pair clk (M.compose fill he)) (M.const .nil)

open SharpFlow.RoutePoly in
theorem guard_ok {F : Formula} {x v : Bits} {k : ℕ} [Fact (i+2).Prime]
    (r : Work.Build.Result H E F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length) :
    OrbitPoly.guard (bits (F.input x v k)) (GamePoly.Loop.frame r.source) = EndGame.wires r := by
  letI := r.source.eqI
  change W.pair (bits (F.input x v k))
    (.pair (.nat ((clock (bits (F.input x v k))).list.length+1))
      (.pair (ids r.source.state.I.items.length)
        (.pair (unary (ids r.source.state.I.items.length)
          (GamePoly.Slots.addr r.source.state.I r.source.state.P.net.o))
          (gateList (ids r.source.state.I.items.length)
            (GamePoly.state r.source).snd.snd.snd.snd)))) = _
  rw [gateList_ok,unary_ok,clock,val_size,bits_length,←prime]
  rfl

def Emits (emit : W → W) :=
  ∀ {n P} (c : Choices n P) (full : c.fullSpectrum),
    emit (encChoices c) = encDense (Quote.pack c.count n (c.routes full).matrix)

theorem run_ok {F : Formula} {x v : Bits} {k N : ℕ} [Fact (i+2).Prime]
    (r : Work.Build.Result H E F x v k (i+1) a z)
    (prime : i = Prime.row (F.input x v k).length)
    {body frame paths emit : W → W} {xs : List Clause}
    (sat : Sat (predicate F x v k) ↔ SAT xs)
    (hw : body (formula xs) = bits (F.input x v k))
    (hf : frame (formula xs) = GamePoly.Loop.frame r.source)
    (tab : TableOK i d s (paths (bits (F.input x v k))))
    (he : Emits emit) (hd : 0 < d) (big : 512 ≤ i+2) (hN : N ≤ i+2) :
    FinalT2.Gap (Flexible.exponent p a z s) d N xs
      (run H a (overhead a p.A) z s body frame paths emit (formula xs)) := by
  obtain ⟨cnt,u,t,eq,vfy,nonempty,sz,path⟩ := tab
  let w := bits (F.input x v k)
  have idx : i = Prime.row w.list.length := by
    change i = Prime.row (bits (F.input x v k)).list.length
    rw [bits_length]
    exact prime
  have len : (clock w).list.length+1 = i+2 := by rw [clock, val_size,←idx]
  simp only [run,hw,hf,guard_ok r prime]
  split
  · rename_i yes
    obtain ⟨n,c,full,fill,small,count,ok,no⟩ := Flexible.matrix_gap r prime yes u nonempty sz w idx t vfy hd big path
    refine Or.inr ⟨i+2,c.count,n,c.routes full,hN,small,count,?_,?_,?_⟩
    · rw [eq,fill,he c full,len]
      rfl
    · intro proof
      obtain ⟨y,feas,up⟩ := ok (sat.mpr proof)
      exact ⟨y,_,feas,up⟩
    · exact fun h => no (mt sat.mp h)
  · rename_i fail
    exact Or.inl ⟨rfl,mt sat.mpr (failed_unsat r prime fail)⟩

theorem single (ops : CheckOps M) (measure : M.poly (fun x => W.nat x.mass))
    (ports : PortPoly.Routine M H) (dec : GamePoly.Decode.Canonical M Q)
    (ds : DS14) (fit : p.Fits a) (hz : 1024*a ≤ z) (hd : 0 < d)
    (path : PathProgram M d L s) : Reduction M (Flexible.exponent p a z s) d := by
  intro N
  let c := max (max L N) (max 512 ((minimum p a)^z))
  have large : (minimum p a)^z ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨body,hw,bodyEq⟩ := GameInput.native ops measure c
  obtain ⟨frame,_,hf,good⟩ := GameProgram.build ops measure ports dec ds fit hz large
  obtain ⟨paths,hp,pc⟩ := path
  obtain ⟨emit,he,write⟩ := Machines.matrix_program ops
  refine ⟨_,run_poly ops ports hw hf hp he a (overhead a p.A) z s,?_⟩
  intro xs
  let i := Prime.row (GameInput.word c xs).length
  obtain ⟨pr,lo,_⟩ := GameInput.prime c xs
  letI : Fact (i+2).Prime := ⟨pr⟩
  obtain ⟨r,eq,_,_⟩ := good xs
  have hL : L ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN : N ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB : 512 ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  exact run_ok (i:=i) (paths:=paths) (body:=body) (frame:=frame) (emit:=emit) (xs:=xs) r rfl (GameInput.correct c xs) (bodyEq xs) eq
    (pc (GameInput.word c xs) (hL.trans lo)) write hd (hB.trans lo) (hN.trans lo)

/-- The constant is fixed before the algorithm and before the size cut-off. -/
theorem conditional (ops : CheckOps M) (measure : M.poly (fun x => W.nat x.mass))
    (source : ThreeSAT M.standard NP) (incl : D ⊆ NP) (sep : D ≠ NP)
    (ports : PortPoly.Routine M H) (dec : GamePoly.Decode.Canonical M Q)
    (ds : DS14) (hd : 0 < d) (path : PathProgram M d L s) : Explicit M := by
  obtain ⟨a,fit⟩ := p.choose
  exact from_reduction ops source incl sep hd
    (single ops measure ports dec ds fit (z:=1024*a) le_rfl hd path)

#print axioms run_ok
#print axioms single
#print axioms conditional
end
end FinalT2.Direct
