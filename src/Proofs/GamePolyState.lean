import UniformWorkReadData
import GapGameWorkBuildSource

namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

/-- An explicit array of the identifiers 0,...,n-1. -/
def ids (n : ℕ) : W := seq ((List.range n).map W.nat)

def tab {A : Type} (I : Work.Index A) (f : A → W) : W := seq (I.items.map f)

def read (a : W) (i : ℕ) : W := a.list[i]?.getD W.nil

@[simp] theorem ids_list (n : ℕ) : (ids n).list = (List.range n).map W.nat := list_seq _
@[simp] theorem ids_length (n : ℕ) : (ids n).list.length = n := by simp
@[simp] theorem tab_list {A : Type} (I : Work.Index A) (f : A → W) :
    (tab I f).list = I.items.map f := list_seq _

theorem read_tab {A : Type} [DecidableEq A] (I : Work.Index A) (f : A → W) (x : A) :
    read (tab I f) (I.rank x).val = f x := by
  rw [read,tab_list,List.getElem?_map,List.getElem?_eq_getElem (I.rank x).isLt]
  exact congrArg f (I.rank.symm_apply_apply x)

/-- For each gate relation, axes in the exact order of Work.Index.items. -/
def gateTable {I : Type} {N : FlowShop.Game.Projection.Net I} (i : Work.Index I)
    (g : Build.Mask N) : W :=
  .pair (tab i fun x => tab i fun y => tab i fun z => .bit (@decide _ (g.band x y z)))
    (.pair (tab i fun x => tab i fun y => .bit (@decide _ (g.bnot x y)))
      (.pair (tab i fun x => tab i fun y => .bit (@decide _ (g.copy x y)))
        (.pair (tab i fun x => .bit (@decide _ (g.one x)))
          (tab i fun x => .bit (@decide _ (g.zero x))))))

def header (E X Y S I J : ℕ) : W :=
  .pair (ids E) (.pair (ids X) (.pair (ids Y) (.pair (ids S) (.pair (ids I) (ids J)))))

def pack (dims output edges letters gates : W) : W :=
  .pair dims (.pair output (.pair edges (.pair letters gates)))

section
variable {M : Bundle} {T a : ℕ} (s : Build.Source M T a)

def dims : W :=
  header s.state.order.E.items.length s.state.order.X.items.length
    s.state.order.Y.items.length s.letters.items.length
    s.state.I.items.length s.state.J.items.length

def output : W :=
  letI := s.eqI
  .nat (s.state.I.rank s.state.P.net.o).val

def edge (e : M.E) : W :=
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  .pair (.nat (s.state.order.X.rank (M.game.left e)).val)
    (.pair (.nat (s.state.order.Y.rank (M.game.right e)).val)
      (tab s.state.J fun j => .nat (s.state.I.rank (s.state.P.net.wires e j)).val))

def label (b : M.S) : W :=
  tab s.state.J fun j => .bit (s.state.P.net.bits b j)

/-- Variable length part of a layer. Includes every terminal wire and every gate. -/
def state (s : Build.Source M T a) : W :=
  pack (dims s) (output s) (tab s.state.order.E (edge s))
    (tab s.letters (label s)) (tab s.state.order.X fun x => gateTable s.state.I (s.masks x))

theorem read_edge (e : M.E) :
    letI := s.eqE
    read (state s).snd.snd.fst (s.state.order.E.rank e).val = edge s e := by
  letI := s.eqE
  exact read_tab s.state.order.E (edge s) e

theorem read_gates (x : M.X) :
    letI := s.eqX
    read (state s).snd.snd.snd.snd (s.state.order.X.rank x).val = gateTable s.state.I (s.masks x) := by
  letI := s.eqX
  exact read_tab s.state.order.X (fun x => gateTable s.state.I (s.masks x)) x

theorem read_label (b : M.S) :
    letI := s.eqS
    read (state s).snd.snd.snd.fst (s.letters.rank b).val = label s b := by
  letI := s.eqS
  exact read_tab s.letters (label s) b

end

end SharpFlow.Advice.Eliminate.GamePoly
