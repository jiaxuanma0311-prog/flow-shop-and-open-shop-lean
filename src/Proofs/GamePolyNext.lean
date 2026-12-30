import GamePolyTargets
import GamePolyTrial
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots Incidence
namespace Next
open SharpFlow.Tests.Ports.Numbered (degreeOf)
variable {L : Class} {m : Native L}

def environment (raw : W → W) (a : ℕ) (w : W) :=
  W.pair w.fst (.pair w.snd (Decode.requests raw a w))

def portIds (w : W) := ids (degreeOf w.fst.list.length)
def fieldIds (w : W) := ids (Trial.candidate (w.fst.list.length^8))
def seedIds (w : W) := cross (tape w.snd) (dimensions w.snd).fst
def leftIds (w : W) := cross (seedIds w) w.snd.fst.fst.snd.snd.fst
def rightIds (w : W) := cross (Incidence.all w.snd) (fieldIds w)
def edgeIds (w : W) := cross (portIds w) (cross (fieldIds w) (Incidence.all w.snd))

theorem port_poly (h : CheckOps m) : m.poly portIds := by
  have f := m.left m.identity
  refine check_range h f (n:=fun w => degreeOf w.fst.list.length)
    (m.mul (m.const (.nat 8)) (Scale.fixed_pow (Scale.fixed_pow (m.len f) 8) 2))
    ((CheckWork.Small.const 8).mul ((CheckWork.Small.par.pow 8).pow 2)) ?_
  intro w
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (w.fst.len_bound.trans (Nat.le_add_right _ _)) _) _)

theorem field_poly (h : CheckOps m) : m.poly fieldIds :=
  TrialScan.field_poly h (m.left m.identity)

theorem seed_poly (m : Native L) : m.poly seedIds :=
  cross_poly (m.compose (m.right m.identity) (tape_poly m))
    (m.left (m.compose (m.right m.identity) (dimensions_poly m)))

theorem left_poly (m : Native L) : m.poly leftIds :=
  cross_poly (seed_poly m) (m.left (m.right (m.right (m.left (m.left (m.right m.identity))))))

theorem right_poly (h : CheckOps m) : m.poly rightIds :=
  cross_poly (m.compose (m.right m.identity) (all_poly m)) (field_poly h)

theorem edge_poly (h : CheckOps m) : m.poly edgeIds :=
  cross_poly (port_poly h) (cross_poly (field_poly h) (m.compose (m.right m.identity) (all_poly m)))

variable {M : Bundle} {u a : ℕ} (s : Source M (u^8) a)
    {p : Parameters} {E : Work.Provider p} (Q : Tables E)
    (ok : p.Fits a) (large : minimum p a ≤ u)
    (H : SharpFlow.Tests.Ports.Numbered.Provider)

def decoder := atScale E ok large s.state.P

def prepared (lbl : (decoder s (E:=E) ok large).D.Z ↪ W) :=
  W.pair (ids u) (data s (Q.scale ok large s.state.P) lbl (available large).2.1 ok.1)

theorem environment_poly {Q : Tables E} (r : Decode.Routine m Q) (ops : CheckOps m) (a : ℕ) :
    m.poly (environment r.raw a) :=
  m.pair (m.left m.identity) (m.pair (m.right m.identity) (Decode.requests_poly r ops a))

theorem environment_ok (r : Decode.Routine m Q) :
    ∃ lbl, environment r.raw a (.pair (ids u) (state s)) = prepared s Q ok large lbl := by
  obtain ⟨lbl,t⟩ := Decode.requests_ok s r ok large
  exact ⟨lbl,congrArg (fun w => W.pair (ids u) (.pair (state s) w)) t⟩

noncomputable def round : Work.Round M u a (overhead a p.A) E.constant E.exponent :=
  letI := s.eqX
  letI := s.eqE
  letI := s.eqI
  letI := s.eqS
  letI := s.eqJ
  let d := decoder s (E:=E) ok large
  let v := Q.scale ok large s.state.P
  (s.prepare v).round d v.key H ok.1 (available large).1 (step_size large)

local notation "d₀" => decoder s (E:=E) ok large
local notation "q₀" => round s Q ok large H
local notation "v₀" => Q.scale ok large s.state.P



def seedName (y : s.state.P.I × (d₀).D.R) :=
  letI := (d₀).eqR
  W.pair (Slots.wire s y.1) (addr (d₀).seed y.2)

def leftName (x : (s.state.P.I × (d₀).D.R) × M.Y) :=
  letI := s.eqY
  W.pair (seedName s (E:=E) ok large x.1) (addr s.state.order.Y x.2)

def phy (hu : 16 ≤ u) : Work.Index (ZMod (Trial.candidate (u^8))) :=
  letI : Fact (Trial.candidate (u^8)).Prime := ⟨(Trial.found (hu.trans (Nat.le_self_pow (by decide) _))).1⟩
  Work.Index.field _

def rankQ (large : minimum p a ≤ u) (v : ZMod (Trial.candidate (u^8))) :=
  addr (phy (available large).1) v

def rightName (y : Item s d₀ × ZMod (Trial.candidate (u^8))) :=
  W.pair (addrRow s d₀ y.1) (rankQ (p:=p) (a:=a) large y.2)
def edgeName (e : Fin (degreeOf u) × ZMod (Trial.candidate (u^8)) × Item s d₀) :=
  W.pair (.nat e.1.val) (.pair (rankQ (p:=p) (a:=a) large e.2.1) (addrRow s d₀ e.2.2))

theorem left_inj : Function.Injective (leftName s (E:=E) ok large) := by
  letI := s.eqY
  letI := s.eqI
  letI := (d₀).eqR
  rintro ⟨⟨i,ρ⟩,y⟩ ⟨⟨j,σ⟩,z⟩
  simp [leftName,seedName,Slots.wire,addr_eq]

theorem right_inj : Function.Injective (rightName s (E:=E) ok large) := by
  rintro ⟨y,i⟩ ⟨z,j⟩
  simp [rightName,(addr_inj s (D:=d₀)).eq_iff,rankQ,addr_eq]

theorem left_ok (lbl : (decoder s (E:=E) ok large).D.Z ↪ W) :
    leftIds (prepared s Q ok large lbl) =
      tab ((s.state.I.prod (d₀).seed).prod s.state.order.Y) (leftName s (E:=E) ok large) := by
  letI := s.eqI
  letI := s.eqY
  letI := (d₀).eqR
  unfold leftIds seedIds
  have h : dimensions (prepared s Q ok large lbl).snd = Decode.header d₀ :=
    dims_ok s v₀ lbl _ _
  rw [h]
  change cross (cross (ids s.state.I.items.length) (ids (d₀).seed.items.length))
    (ids s.state.order.Y.items.length) = _
  rw [ids_addr,ids_addr,ids_addr,cross_tab,cross_tab]
  rfl

theorem field_ok (lbl : (decoder s (E:=E) ok large).D.Z ↪ W) : fieldIds (prepared s Q ok large lbl) =
    tab (phy (available large).1) (rankQ (p:=p) (a:=a) large) := by
  change ids (Trial.candidate ((ids u).list.length^8)) = _
  rw [ids_length]
  letI : Fact (Trial.candidate (u^8)).Prime := ⟨(Trial.found (available large).2.1).1⟩
  have t := ids_addr (phy (available large).1)
  rw [Work.Index.size,ZMod.card] at t
  exact t

theorem items_ok (lbl : (decoder s (E:=E) ok large).D.Z ↪ W) : Incidence.all (prepared s Q ok large lbl).snd =
    tab (axis s d₀) (addrRow s d₀) := all_ok s v₀ lbl _ _

theorem right_ok (lbl : (decoder s (E:=E) ok large).D.Z ↪ W) :
    rightIds (prepared s Q ok large lbl) =
      tab ((axis s d₀).prod (phy (available large).1)) (rightName s (E:=E) ok large) := by
  rw [rightIds,items_ok,field_ok,cross_tab]
  rfl

theorem edge_ok (lbl : (decoder s (E:=E) ok large).D.Z ↪ W) :
    edgeIds (prepared s Q ok large lbl) =
      tab ((Work.Index.fin (degreeOf u)).prod ((phy (available large).1).prod (axis s d₀)))
        (edgeName s (E:=E) ok large) := by
  have t : portIds (prepared s Q ok large lbl) =
      tab (Work.Index.fin (degreeOf u)) (fun k => W.nat k.val) := by
    change ids (degreeOf (ids u).list.length) = _
    rw [ids_length]
    have e := ids_addr (Work.Index.fin (degreeOf u))
    rw [Work.Index.size,Fintype.card_fin] at e
    refine e.trans (congrArg (tab _) ?_)
    funext k
    simp [addr]
  rw [edgeIds,t,items_ok,field_ok,cross_tab,cross_tab]
  rfl

end Next

end SharpFlow.Advice.Eliminate.GamePoly
