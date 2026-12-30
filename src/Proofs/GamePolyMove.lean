import GamePolyDecode
import PortPolyTable
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build
namespace Move
open SharpFlow.Tests.Ports.Numbered
variable {D : Class} {m : Native D} {H : SharpFlow.Tests.Ports.Numbered.Provider}

def half (u : ℕ) := (4*(u^8)^2-3)+3
def matrix (H : SharpFlow.Tests.Ports.Numbered.Provider) (u n : ℕ) :=
  PortPoly.tab H n (half u + half u)

theorem matrix_poly (h : CheckOps m) (r : PortPoly.Routine m H)
    {a b : W → W} (size : m.poly a) (rows : m.poly b) :
    m.poly (fun s => matrix H (a s).list.length (b s).list.length) := by
  have v := Scale.fixed_pow (Scale.fixed_pow (m.len size) 8) 2
  have c := m.const (.nat 3)
  have p := m.add (m.sub (m.mul (m.const (.nat 4)) v) c) c
  have q := check_range h size (n:=fun s => half (a s).list.length) p
    (((CheckWork.Small.const 4).mul ((CheckWork.Small.par.pow 8).pow 2)).add
      (CheckWork.Small.const 3)) (by
        intro s
        unfold half
        exact Nat.add_le_add_right ((Nat.sub_le _ _).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left
            ((a s).len_bound.trans (Nat.le_add_right _ _)) _) _))) _)
  exact PortPoly.tabulate r rows q (n:=fun s => (b s).list.length)
    (q:=fun s => half (a s).list.length) (fun _ => rfl) (fun _ => by simp)
    (fun _ => Nat.le_add_left _ _)

theorem matrix_ok (H : SharpFlow.Tests.Ports.Numbered.Provider) {u : ℕ} (hu : 16 ≤ u) (n : ℕ) :
    matrix H u n = PortPoly.tab H n (degreeOf u) := by
  unfold matrix half
  have q := (degreeOk hu).2
  unfold degreeOf at *
  congr 1
  omega

theorem list_eq {n : ℕ} (f : Fin n → W) : tab (Work.Index.fin n) f = seq (List.ofFn f) := by
  apply congrArg seq
  apply List.ext_getElem
  · simp [Work.Index.fin]
  · intro i hi h; simp [Work.Index.fin]

theorem cell (H : SharpFlow.Tests.Ports.Numbered.Provider) {n j : ℕ} (i : Fin n) (k : Fin j) :
    Slots.get (Slots.get (PortPoly.tab H n j) (.nat k.val)) (.nat i.val) =
      .nat (SharpFlow.Tests.Ports.Numbered.read (compile H n j).1 i k).val := by
  rw [PortPoly.entry]
  simp [Slots.get,GamePoly.read,i.isLt,k.isLt,W.num]

def travel (H : SharpFlow.Tests.Ports.Numbered.Provider) (u : ℕ) (xs v k : W) : W :=
  let port := Slots.get (matrix H u xs.list.length) k
  Slots.get xs (Slots.get port (.nat (xs.list.idxOf v)))

theorem travel_poly (h : CheckOps m) (r : PortPoly.Routine m H)
    {a b c d : W → W} (size : m.poly a) (rows : m.poly b) (v : m.poly c) (k : m.poly d) :
    m.poly (fun s => travel H (a s).list.length (b s) (c s) (d s)) :=
  Slots.get_poly rows (Slots.get_poly (Slots.get_poly (matrix_poly h r size rows) k) (m.pos v rows))

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem travel_ok (H : SharpFlow.Tests.Ports.Numbered.Provider) {u : ℕ} (hu : 16 ≤ u)
    (I : Work.Index A) {f : A → W} (inj : Function.Injective f) (v : A) (k : Fin (degreeOf u)) :
    travel H u (tab I f) (f v) (.nat k.val) = f (walk H I.rank (degreeOf u) v k) := by
  unfold travel
  rw [matrix_ok H hu,Book.locate I inj]
  have len : (tab I f).list.length = I.items.length := by rw [tab_list,List.length_map]
  dsimp only
  rw [len,show idx I v = (I.rank v).val from rfl,cell H (I.rank v) k]
  let w := walk H I.rank (degreeOf u) v k
  have e : idx I w = (SharpFlow.Tests.Ports.Numbered.read
      (compile H I.items.length (degreeOf u)).1 (I.rank v) k).val :=
    congrArg Fin.val (I.rank.apply_symm_apply _)
  rw [← e]
  exact read_tab I f w

def fibre (all : W) (label : W → W) (x : W) :=
  seq (all.list.filter (fun y => decide (label y = label x)))

theorem fibre_poly {a b x : W → W} (ha : m.poly a) (hb : m.poly b) (hx : m.poly x) :
    m.poly (fun s => fibre (a s) (fun y => b (.pair s y)) (x s)) :=
  m.keep ha (m.eq hb (pre (m.compose (m.pair m.identity hx) hb)))

omit [DecidableEq A] in
theorem fibre_ok (I : Work.Index A) (l : A → B) (f : A → W)
    (b : W → W) (eq : ∀ x y, b (f x) = b (f y) ↔ l x = l y) (x : A) :
    fibre (tab I f) b (f x) = tab (I.fibre l (l x)) (fun y => f y.val) := by
  rw [fibre,tab_list,List.filter_map]
  let P := fun y => l y = l x
  let p := fun y => decide (P y)
  have h : ∀ y ∈ I.items.filter p, P y := fun _ hy =>
    of_decide_eq_true (List.mem_filter.mp hy).2
  have t : (fun y => decide (b (f y) = b (f x))) = p := by
    funext y
    exact Bool.eq_iff_iff.mpr (by simp [p,P,eq])
  change seq ((I.items.filter (fun y => decide (b (f y) = b (f x)))).map f) = _
  rw [t]
  exact congrArg seq (List.attachWith_map_val (f:=f) h).symm

theorem linked (H : SharpFlow.Tests.Ports.Numbered.Provider) {u : ℕ} (hu : 16 ≤ u)
    (I : Work.Index A) (l : A → B) {f : A → W} (inj : Function.Injective f)
    (b : W → W) (eq : ∀ x y, b (f x) = b (f y) ↔ l x = l y) (x : A) (k : Fin (degreeOf u)) :
    travel H u (fibre (tab I f) b (f x)) (f x) (.nat k.val) =
      f (Work.Ports.moveAt H I l u (l x) ⟨x,rfl⟩ k).val := by
  rw [fibre_ok _ _ _ _ eq]
  exact travel_ok H hu (I.fibre l (l x)) (f:=fun y => f y.val)
    (inj.comp Subtype.val_injective) ⟨x,rfl⟩ k

end Move

end SharpFlow.Advice.Eliminate.GamePoly
