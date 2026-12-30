import RoutePolyRows
import UniformWorkCells

namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}

namespace Project
open Rows

def combine (p base pro out i : W) :=
  plus p (pick base i) (minus p (pick pro i) (pick out i))

def total (p addr base rs pro : W) :=
  mapW addr (combine p base pro (cleaned (packet p addr pro rs)))

def label (p marks left seed r : W) :=
  W.pair left (.pair (.nat (marks.list.idxOf r.snd)) (.pair (minus p (.nat 0) r.fst) seed))

def sample (q l v : W) :=
  label q.fst q.snd.snd l.fst v.snd
    (total q.fst q.snd.fst l.snd.fst l.snd.snd.fst v.fst)

def stage (q l : W) := mapW l.snd.snd.snd (sample q l)
def batch (q b : W) := mapW b (stage q)
def program (s : W) :=
  W.pair s.snd.fst (.pair s.snd.snd.fst (mapW s.snd.snd.snd (batch s.fst)))

section
variable {p addr base rs pro out i q l v marks left seed r : W → W}

theorem combine_poly (hp : m.poly p) (hb : m.poly base) (hu : m.poly pro)
    (ho : m.poly out) (hi : m.poly i) :
    m.poly (fun s => combine (p s) (base s) (pro s) (out s) (i s)) :=
  plus_poly hp (pick_poly hb hi) (minus_poly hp (pick_poly hu hi) (pick_poly ho hi))

theorem total_poly (ops : CheckOps m) (hp : m.poly p) (ha : m.poly addr)
    (hb : m.poly base) (hr : m.poly rs) (hu : m.poly pro) :
    m.poly (fun s => total (p s) (addr s) (base s) (rs s) (pro s)) := by
  have o : m.poly (fun s => cleaned (packet (p s) (addr s) (pro s) (rs s))) := m.compose (m.pair (m.pair hp ha) (m.pair hu hr)) (cleaned_poly ops)
  exact map_poly (v:=fun s => combine (p s) (base s) (pro s)
    (cleaned (packet (p s) (addr s) (pro s) (rs s)))) ha
    (combine_poly (out:=fun w => cleaned (packet (p w.fst) (addr w.fst) (pro w.fst) (rs w.fst)))
      (m.compose (m.left m.identity) hp) (m.compose (m.left m.identity) hb)
      (m.compose (m.left m.identity) hu) (m.compose (f:=W.fst) (g:=fun s => cleaned (packet (p s) (addr s) (pro s) (rs s))) (m.left m.identity) o) (m.right m.identity))

theorem label_poly (hp : m.poly p) (hm : m.poly marks) (hl : m.poly left)
    (hs : m.poly seed) (hr : m.poly r) :
    m.poly (fun s => label (p s) (marks s) (left s) (seed s) (r s)) :=
  m.pair hl (m.pair (m.pos (m.right hr) hm)
    (m.pair (minus_poly hp (m.const (.nat 0)) (m.left hr)) hs))

theorem sample_poly (ops : CheckOps m) (hq : m.poly q) (hl : m.poly l) (hv : m.poly v) :
    m.poly (fun s => sample (q s) (l s) (v s)) :=
  label_poly (m.left hq) (m.right (m.right hq)) (m.left hl) (m.right hv)
    (total_poly ops (m.left hq) (m.left (m.right hq)) (m.left (m.right hl))
      (m.left (m.right (m.right hl))) (m.left hv))

theorem stage_poly (ops : CheckOps m) (hq : m.poly q) (hl : m.poly l) :
    m.poly (fun s => stage (q s) (l s)) :=
  map_poly (v:=fun s => sample (q s) (l s)) (m.right (m.right (m.right hl)))
    (sample_poly ops (m.compose (m.left m.identity) hq) (m.compose (m.left m.identity) hl)
      (m.right m.identity))

theorem batch_poly (ops : CheckOps m) (hq : m.poly q) (hl : m.poly l) :
    m.poly (fun s => batch (q s) (l s)) :=
  map_poly (v:=fun s => stage (q s)) hl
    (stage_poly ops (m.compose (m.left m.identity) hq) (m.right m.identity))

theorem program_poly (ops : CheckOps m) : m.poly program :=
  m.pair (m.left (m.right m.identity)) (m.pair (m.left (m.right (m.right m.identity)))
    (map_poly (v:=fun s => batch s.fst) (m.right (m.right (m.right m.identity)))
      (batch_poly ops (m.left (m.left m.identity)) (m.right m.identity))))
end

section
variable {A : Type} {t : ℕ} [Fact (t+1).Prime] {p : W} {cs : Elimination.Layout A}

theorem total_eq (hp : p.list.length = t) (ok : cs.Correct)
    (base pro : Vec A t) (rs : List (Vec A t)) :
    total p (axis cs) (row cs base) (codeList (row cs) rs) (row cs pro) =
      row cs (base + (cs.applyRows rs pro).1) := by
  rw [total,cleaned_eq hp ok,cs.applyRows_spec ok]
  simp only [axis,mapW,codeList_read]
  conv_rhs => rw [row]
  unfold codeList
  rw [List.map_map]
  apply congrArg seq
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,combine,read_eq ok,minus_eq hp,plus_eq hp]
  rfl

theorem idxOf_map {X : Type} [DecidableEq X] (f : X → W) (inj : Function.Injective f)
    (x : X) (xs : List X) : (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hh : (f y == f x) = (y == x) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,inj.eq_iff]
    simp only [List.map_cons,List.idxOf_cons,hh,ih]

open FlowShop.Game.Projection.Bundle.Apply.Work
def mark (a : Index A) (v : Vec A t) := codeList (fun i => field (v i)) a.items

omit [Fact (t+1).Prime] in
theorem mark_inj (a : Index A) : Function.Injective (@mark A t a) := by
  intro v w eq
  have z := congrArg W.list eq
  simp only [mark,codeList_read] at z
  exact funext fun i => field_inj (List.map_inj_left.mp z i (a.covers i))

omit [Fact (t+1).Prime] in
theorem mark_snd [DecidableEq A] (a : Index A) (v : Vec (Option A) t) :
    (row (MatrixWork.axis (MatrixWork.optional a)) v).snd = mark a (fun i => v (some i)) := by
  simp only [row,MatrixWork.axis,MatrixWork.optional,codeList,List.map_cons,List.map_map,
    Function.comp_def,seq,W.snd,mark]

omit [Fact (t+1).Prime] in
theorem mark_fst [DecidableEq A] (a : Index A) (v : Vec (Option A) t) :
    (row (MatrixWork.axis (MatrixWork.optional a)) v).fst = field (v none) := rfl
end

open FlowShop.Game FlowShop.Game.Projection
open MatrixWork (Source)
section
variable {E X Y H S I J : Type} {t N : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
  [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
  [NeZero N] (s : Source G B (Fin N))

def unary (t : ℕ) := codeList W.nat (List.range t)

def header : W :=
  .pair (unary t) (.pair (Rows.axis s.data.layout) (codeList (mark s.coords) s.marks.items))

def pen (j i k : ℕ) : W :=
  .pair (row s.data.layout (s.data.probe j i k)) (.nat (s.sample j i k).2.val)

def sectionAt (j i : ℕ) : W :=
  .pair (.nat (s.data.left j i)) (.pair (row s.data.layout (s.data.base j i))
    (.pair (codeList (row s.data.layout) (s.data.rows j i)) (codeList (pen s j i) (List.range (t+1)))))

def packetAt (j : ℕ) := codeList (sectionAt s j) (List.range (t+1))

def raw : W :=
  .pair (header s) (.pair (.nat s.width) (.pair (.nat s.paths.size)
    (codeList (packetAt s) (List.range s.count))))

theorem unary_len (t : ℕ) : (unary t).list.length = t := by
  simp only [unary,codeList_read,List.length_map,List.length_range]

theorem sample_eq (j i k : ℕ) :
    sample (header s) (sectionAt s j i) (pen s j i k) =
      W.pair (.nat (s.data.left j i)) (.pair (.nat (s.digit j i k))
        (.pair (.nat (s.level j i k)) (.nat (s.sample j i k).2.val))) := by
  have he : s.data.base j i + (s.data.layout.applyRows (s.data.rows j i)
      (s.data.probe j i k)).1 = s.total j i k := by rw [s.apply_eq]; rfl
  have hh : s.data.layout = MatrixWork.axis (MatrixWork.optional s.coords) := rfl
  simp only [sample,header,sectionAt,pen,W.fst,W.snd,total_eq (unary_len t) s.layout_ok,he]
  rw [label,hh,mark_snd,mark_fst,codeList_read]
  letI := MatrixWork.eqFn (Y:=ZMod (t+1)) s.coords
  rw [idxOf_map _ (mark_inj s.coords)]
  have hm : W.nat 0 = field (0 : ZMod (t+1)) := by simp [field]
  rw [hm,minus_eq (unary_len t),zero_sub]
  rfl

theorem source_eq : program (raw s) = sourceCells s := by
  simp only [program,raw,sourceCells,encCells,W.fst,W.snd,mapW,packetAt,batch,stage,
    sectionAt,codeList,list_seq,List.map_map,Function.comp_def]
  apply congrArg (fun x => W.pair (.nat s.width) (.pair (.nat s.paths.size) x))
  apply congrArg seq
  apply List.map_congr_left
  intro j _
  apply congrArg seq
  apply List.map_congr_left
  intro i _
  apply congrArg seq
  apply List.map_congr_left
  intro k _
  exact sample_eq s j i k
end
end Project
end SharpFlow.RoutePoly
