import RoutePolyProject
import UniformWorkGame

namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}

namespace Cap
open SharpFlow.Advice SharpFlow.Advice.Eliminate
open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring
open CheckWork (Small)
set_option maxRecDepth 5600
set_option synthInstance.maxSize 8100
set_option exponentiation.threshold 6000
noncomputable section

def degree (h z : ℕ) := 4*Compact.exponent h z (seedFactor depth alphabet)

def cap (h z : ℕ) (w : W) := Project.unary ((w.list.length+2)^degree h z)
def ids (w : W) := Project.unary (2^PathWork.seedSize 26 (Prime.row w.list.length+2))

theorem cap_poly (ops : CheckOps m) (h z : ℕ) : m.poly (cap h z) := by
  have power := check_power ops (m.add (m.len m.identity) (m.const (.nat 2)))
    (m.const (Project.unary (degree h z)))
  simp only [Project.unary_len,W.num] at power
  exact check_range ops m.identity power (Small.par.pow (degree h z))
    (fun w => Nat.pow_le_pow_left (Nat.add_le_add_right w.len_bound 2) _)

theorem ids_poly (ops : CheckOps m) : m.poly ids := by
  obtain ⟨v,hv,eq⟩ := SafeScan.row_count ops m.identity
  let u := fun s => seq ((List.range (1*(v s).list.length+2)).map W.nat)
  have hu : m.poly u := m.tabs hv 1 2
  have hp : ∀ s, (u s).list.length = Prime.row s.list.length + 2 := by
    intro s
    simp only [u,list_seq,List.length_map,List.length_range,one_mul,eq]
  have out := SafeScan.seed_range ops hu m.identity hp 26
  simp only [hp] at out
  exact out

theorem ids_eq {i : ℕ} (w : W) (prime : i = Prime.row w.list.length) :
    ids w = Project.unary (Fintype.card (PathWork.ID 26 (i+2))) := by
  simp only [ids,prime,PathWork.ID,Fintype.card_fin]

section
open FlowShop.Game FlowShop.Game.Projection MatrixWork
open FlowShop.Game.Projection.Bundle.Apply.Work (Index)
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
  [Fintype E] [Nonempty E] [Fintype I] [Fintype J]
  [Fintype Ω] [Nonempty Ω] (s : Source G B Ω)

omit [DecidableEq X] in
theorem factors :
    (t+1)^s.pins.items.length ≤ s.count ∧
    (t+1)^s.coords.items.length ≤ s.count ∧
    (2^13)^t ≤ s.count := by
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ s.names.2.2.1
    simp only [MatrixWork.seeds,vectors,Index.prod,Index.via,List.length_product,List.length_map]
    rw [Index.size (words _ _),Fintype.card_fun,Fintype.card_fin,(Index.field (t+1)).size,ZMod.card]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · apply le_trans _ s.names.1
    simp only [Source.marks,vectors,Index.via,List.length_map]
    rw [Index.size (words _ _),Fintype.card_fun,Fintype.card_fin,ZMod.card]
  · apply le_trans _ s.names.2.2.2.2
    rw [Index.size,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
end

section
variable {i k a h z : ℕ} {F : Formula} {x v : Bits}
  [Fact (i+2).Prime] (g : Compact F x v k (i+1) a h z)
  (p : g.M.game.Ports g.D) (legal : ∀ y, ∃ l, g.M.game.valid y l)
  [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
  [DecidableEq (Fin (4*z) → g.M.Y)] [DecidableEq (Fin (4*z) → g.M.E)]
  (o : MatrixWork.Order g.game (g.enc p legal) (PathWork.ID 26 (i+2)))

omit [DecidableEq (Fin (4*z) → g.M.X)] in
theorem for_order (H : SharpFlow.Tests.Ports.Numbered.Provider) (u : Wiring.Paths i)
    (w : W) (prime : i = Prime.row w.list.length) :
    let s := o.build H u
    let c := (cap h z w).list.length
    s.count ≤ c ∧ (i+2)^s.pins.items.length ≤ c ∧
      (i+2)^s.coords.items.length ≤ c ∧ (2^13)^(i+1) ≤ c := by
  intro s c
  have sizes := g.count p legal (cardinal i) (Z:=MatrixWork.Port) (U:=MatrixWork.Port)
    (Fintype.card_fin _) (Fintype.card_fin _)
  have all : s.count ≤ c := by
    rw [show c = (w.list.length+2)^degree h z from Project.unary_len _]
    exact from_prime (congrArg (· + 2) prime) (s.size.le.trans sizes)
  have f := factors s
  exact ⟨all,f.1.trans all,f.2.1.trans all,f.2.2.trans all⟩
end

section
variable {p : Parameters} {i k a z : ℕ} {F : Formula} {x v : Bits} [Fact (i+2).Prime]
  (H : SharpFlow.Tests.Ports.Numbered.Provider)
  (g : Compact F x v k (i+1) a (overhead a p.A) z)
  (s : Work.State g.M (2*g.w) a)
  [DecidableEq g.M.E] [DecidableEq g.M.X] [DecidableEq g.M.Y]
  [DecidableEq s.P.I] [DecidableEq s.P.J]
  (masks : ∀ y, Work.Build.Mask (s.P.net.net y))
  (legal : ∀ y, ∃ l, g.M.game.valid y l)

def Covers (u : Wiring.Paths i) (c : ℕ) : Prop :=
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  let table := (showOrder g s masks legal).build H u
  table.count ≤ c ∧ (i+2)^table.pins.items.length ≤ c ∧
    (i+2)^table.coords.items.length ≤ c ∧ (2^13)^(i+1) ≤ c

theorem terminal (u : Wiring.Paths i) (w : W) (prime : i = Prime.row w.list.length) :
    Covers (p:=p) H g s masks legal u (cap (overhead a p.A) z w).list.length := by
  letI : DecidableEq (finish g s).M.X := inferInstanceAs (DecidableEq g.M.X)
  letI : DecidableEq (finish g s).M.Y := inferInstanceAs (DecidableEq g.M.Y)
  letI : DecidableEq (finish g s).M.E := inferInstanceAs (DecidableEq g.M.E)
  letI := tapeOrder g s
  letI : DecidableEq (finish g s).Readout := inferInstanceAs
    (DecidableEq (Option (Fin (4*z) × (s.P.J ⊕ Fin (finish g s).D × s.P.I))))
  letI : DecidableEq (Fin (4*z) → (finish g s).M.X) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.Y) := MatrixWork.eqFn (Work.Index.fin _)
  letI : DecidableEq (Fin (4*z) → (finish g s).M.E) := MatrixWork.eqFn (Work.Index.fin _)
  exact for_order (finish g s) (numberedPorts g s) legal (showOrder g s masks legal) H u w prime
end

section
variable {p : Parameters} {a z L : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)

def clocks (h z : ℕ) (s : W) := W.pair (cap h z s.fst.fst) (ids s.fst.fst)

theorem clocks_poly (ops : CheckOps m) (h z : ℕ) : m.poly (clocks h z) :=
  m.pair (m.compose (m.left (m.left m.identity)) (cap_poly ops h z))
    (m.compose (m.left (m.left m.identity)) (ids_poly ops))


section
variable {i k : ℕ} {F : Formula} {x v : Bits} [Fact (i+2).Prime]
    (r : Work.Build.Result H U F x v k (i+1) a z)

def CoversResult (u : Wiring.Paths i) (c : ℕ) : Prop :=
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  ∀ legal : ∀ y, ∃ l, r.compact.M.game.valid y l,
    Covers (p:=p) H r.compact r.source.state r.source.masks legal u c

theorem for_result (u : Wiring.Paths i) (w : W) (prime : i = Prime.row w.list.length) :
    CoversResult H r u (cap (overhead a p.A) z w).list.length := by
  letI : DecidableEq r.compact.M.E := r.source.eqE
  letI : DecidableEq r.compact.M.X := r.source.eqX
  letI : DecidableEq r.compact.M.Y := r.source.eqY
  letI := r.source.eqI
  letI := r.source.eqJ
  exact fun legal => terminal (p:=p) H r.compact r.source.state r.source.masks legal u w prime

theorem paired (u : Wiring.Paths i) (w : W) (prime : i = Prime.row w.fst.fst.list.length) :
    ids w.fst.fst = Project.unary (Fintype.card (PathWork.ID 26 (i+2))) ∧
      CoversResult H r u (cap (overhead a p.A) z w.fst.fst).list.length :=
  ⟨ids_eq w.fst.fst prime,for_result H r u w.fst.fst prime⟩
end

theorem request (b : Request p a z L) (u : Wiring.Paths b.i) :
    let input := (b.prepared H Q ds ok hz).fst.fst
    ids input = Project.unary (Fintype.card (PathWork.ID 26 (b.i+2))) ∧
    letI : Fact (b.i+2).Prime := ⟨b.valid.prime⟩
    CoversResult H (b.game H Q ds ok hz) u (cap (overhead a p.A) z input).list.length := by
  let w := (b.prepared H Q ds ok hz).fst.fst
  have prime : b.i = Prime.row w.list.length := by
    change b.i = Prime.row (bits b.raw).list.length
    rw [bits_length]
    exact b.valid.eq
  letI : Fact (b.i+2).Prime := ⟨b.valid.prime⟩
  exact paired H (b.game H Q ds ok hz) u (b.prepared H Q ds ok hz) prime
end
end
end Cap
end SharpFlow.RoutePoly
