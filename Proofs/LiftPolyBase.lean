import GamePolySlots
import JointTerminalState
import RoutePolyProject
namespace SharpFlow.Advice.Eliminate.LiftPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work LocalWires
open GamePoly GamePoly.Slots SharpFlow.RoutePoly
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6400
variable {D : Class} {m : Native D} {n d : ℕ}
variable {A B I J : Type}


def vec [DecidableEq A] (i : Work.Index A) (v : Fin n → A) :=
  tab (Work.Index.fin n) (fun a => addr i (v a))

theorem vec_inj [DecidableEq A] (i : Work.Index A) :
    Function.Injective (vec (n:=n) i) := by
  intro u v h
  funext a
  have e := congrArg (fun w => get w (addr (Work.Index.fin n) a)) h
  simp only [vec,get_tab,addr_eq] at e
  exact e

theorem vec_at [DecidableEq A] (i : Work.Index A) (v : Fin n → A) (a : Fin n) :
    get (vec i v) (.nat a.val) = addr i (v a) := by
  have x : addr (Work.Index.fin n) a = .nat a.val := congrArg W.nat (idx_fin a)
  rw [← x,vec,get_tab]

def opt (xs : W) := W.pair W.nil xs

def encOpt (f : A → W) : Option A → W
  | none => .nil
  | some x => f x

def encSum (f : A → W) (g : B → W) : A ⊕ B → W
  | .inl x => .pair (.nat 0) (f x)
  | .inr y => .pair (.nat 1) (g y)

theorem opt_ok (i : Work.Index A) (u : A → W) :
    opt (tab i u) = tab (MatrixWork.optional i) (encOpt u) := by
  simp only [opt,tab,MatrixWork.optional,List.map_cons,List.map_map,Function.comp_def,encOpt,seq]

theorem sum_ok (i : Work.Index A) (j : Work.Index B) (u : A → W) (v : B → W) :
    concat (tag 0 (tab i u)) (tag 1 (tab j v)) =
      tab (MatrixWork.either i j) (encSum u v) := by
  simp only [concat,tag,tab,MatrixWork.either,list_seq,List.map_append,List.map_map,
    Function.comp_def,encSum]

theorem fin_ok (n : ℕ) : ids n = tab (Work.Index.fin n) (fun x => .nat x.val) := by
  have a := ids_addr (Work.Index.fin n)
  rw [Work.Index.size,Fintype.card_fin] at a
  exact a.trans (congrArg _ (funext fun x => congrArg W.nat (idx_fin x)))

def port : Option (Fin d × Fin d) → W
  | none => .nil
  | some (p,q) => .pair (.nat p.val) (.nat q.val)

def addressT [DecidableEq I] (i : Work.Index I) : Tape n d I → W
  | none => .nil
  | some (a,p,x) => .pair (.nat a.val) (.pair (port p) (addr i x))

def addressP [DecidableEq I] [DecidableEq J] (i : Work.Index I) (j : Work.Index J) :
    Readout n d I J → W
  | none => .nil
  | some (a,.inl y) => .pair (.nat a.val) (.pair (.nat 0) (addr j y))
  | some (a,.inr (q,x)) =>
    .pair (.nat a.val) (.pair (.nat 1) (.pair (.nat q.val) (addr i x)))

theorem port_inj : Function.Injective (@port d) := by
  rintro (_|⟨p,q⟩) (_|⟨r,s⟩) <;> simp [port,Fin.ext_iff]

theorem tape_inj [DecidableEq I] (i : Work.Index I) :
    Function.Injective (addressT (n:=n) (d:=d) i) := by
  rintro (_|⟨a,p,x⟩) (_|⟨b,q,y⟩) <;> simp [addressT,addr_eq,port_inj.eq_iff,Fin.ext_iff]

def tapeRows (n : ℕ) (d i : W) := opt (cross (ids n) (cross (opt (cross d d)) i))
def pinRows (n : ℕ) (d i j : W) :=
  opt (cross (ids n) (concat (tag 0 j) (tag 1 (cross d i))))

theorem tape_ok [DecidableEq I] (n d : ℕ) (i : Work.Index I) :
    tapeRows n (ids d) (ids i.items.length) =
      tab (MatrixWork.tape n d i) (addressT i) := by
  rw [tapeRows,fin_ok n,fin_ok d,ids_addr,cross_tab,opt_ok,cross_tab,cross_tab,opt_ok]
  apply congrArg (tab (MatrixWork.tape n d i))
  funext x
  rcases x with (_|⟨a,_|⟨p,q⟩,y⟩) <;> rfl

theorem pins_ok [DecidableEq I] [DecidableEq J] (n d : ℕ) (i : Work.Index I) (j : Work.Index J) :
    pinRows n (ids d) (ids i.items.length) (ids j.items.length) =
      tab (MatrixWork.pins n d i j) (addressP i j) := by
  rw [pinRows,fin_ok n,fin_ok d,ids_addr,ids_addr,cross_tab,sum_ok,cross_tab,opt_ok]
  apply congrArg (tab (MatrixWork.pins n d i j))
  funext x
  rcases x with (_|⟨a,y|⟨q,t⟩⟩) <;> rfl

theorem tapeRows_poly (n : ℕ) {a i : W → W} (ha : m.poly a) (hi : m.poly i) :
    m.poly (fun s => tapeRows n (a s) (i s)) :=
  m.pair (m.const .nil) (cross_poly (m.const (ids n))
    (cross_poly (m.pair (m.const .nil) (cross_poly ha ha)) hi))

theorem pinRows_poly (n : ℕ) {a i j : W → W} (ha : m.poly a) (hi : m.poly i) (hj : m.poly j) :
    m.poly (fun s => pinRows n (a s) (i s) (j s)) :=
  m.pair (m.const .nil) (cross_poly (m.const (ids n))
    (cat_poly (tag_poly 0 hj) (tag_poly 1 (cross_poly ha hi))))

def seek (v xs : W) := W.nat (xs.list.idxOf v)
theorem seek_ok [DecidableEq A] (i : Work.Index A) (f : A → W) (hf : Function.Injective f)
    (a : A) : seek (f a) (tab i f) = addr i a := by
  rw [seek,tab_list,Project.idxOf_map f hf]
  rfl

end SharpFlow.Advice.Eliminate.LiftPoly
