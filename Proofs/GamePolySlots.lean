import GamePolyIndex
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

namespace Slots
variable {D : Class} {m : Native D} {A B : Type}

def cross (a b : W) := seq (a.list.flatMap (fun i => b.list.map (fun j => W.pair i j)))
def get (a i : W) := read a i.num
def concat (a b : W) := seq (a.list ++ b.list)
def tag (n : ℕ) (a : W) := seq (a.list.map (fun i => W.pair (.nat n) i))

variable {f g : W → W}
theorem get_poly (a : m.poly f) (b : m.poly g) : m.poly (fun s => get (f s) (g s)) :=
  m.key a b (m.const .nil)
theorem cat_poly (a : m.poly f) (b : m.poly g) : m.poly (fun s => concat (f s) (g s)) :=
  m.cat a b
theorem tag_poly (n : ℕ) (a : m.poly f) : m.poly (fun s => tag n (f s)) :=
  m.map a (m.pair (m.const (.nat n)) (m.right m.identity))
theorem cross_poly (a : m.poly f) (b : m.poly g) : m.poly (fun s => cross (f s) (g s)) := by
  have e := m.flatten (m.map a (m.map (pre b) (m.pair (pre (m.right m.identity)) (m.right m.identity))))
  simp only [list_seq,List.flatMap_map,Function.comp_def,W.fst,W.snd] at e
  exact e

def addr [DecidableEq A] (I : Work.Index A) (x : A) := W.nat (idx I x)

theorem ids_addr [DecidableEq A] (I : Work.Index A) :
    ids I.items.length = tab I (addr I) :=
  nums_tab I W.nat (addr I) (fun _ => rfl)

theorem cross_tab (I : Work.Index A) (J : Work.Index B) (u : A → W) (v : B → W) :
    cross (tab I u) (tab J v) = tab (I.prod J) (fun z => .pair (u z.1) (v z.2)) := by
  have e : I.items ×ˢ J.items = I.items.flatMap (fun a => J.items.map (Prod.mk a)) := rfl
  simp only [cross,tab,list_seq,Work.Index.prod,e,List.map_flatMap,List.flatMap_map,
    Function.comp_def,List.map_map]

theorem tag_tab (n : ℕ) (I : Work.Index A) (u : A → W) :
    tag n (tab I u) = tab I (fun x => .pair (.nat n) (u x)) := by
  simp only [tag,tab,list_seq,List.map_map,Function.comp_def]

theorem cat_tab (I : Work.Index A) (J : Work.Index B) (u : A → W) (v : B → W) :
    concat (tab I u) (tab J v) = tab (I.sum J) (Sum.elim u v) := by
  simp only [concat,tab,list_seq,Work.Index.sum,List.map_append,List.map_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr]

def incident (s : W) : W :=
  seq (s.fst.fst.fst.list.filter (fun e => decide ((get s.fst.snd.snd.fst e).fst = s.snd)))

def tape (s : W) := s.fst.fst.snd.snd.snd.snd.fst
def pins (s : W) := s.fst.fst.snd.snd.snd.snd.snd
def points (s : W) := cross (incident s) (tape s)

def slots (s : W) : W :=
  let i := tape s
  let sq := cross i i
  concat (tag 0 (cross i sq)) (concat (tag 1 sq) (concat (tag 2 sq)
    (concat (tag 3 i) (concat (tag 4 i) (tag 5 (cross (incident s) (cross (pins s) i)))))))

variable (m : Native D)
theorem incident_poly : m.poly incident := by
  have l := m.left m.identity
  have e := m.left (m.right (m.right l))
  exact m.keep (m.left (m.left l)) (m.eq (m.left (get_poly (pre e) (m.right m.identity)))
    (pre (m.right m.identity)))

theorem tape_poly : m.poly tape :=
  m.left (m.right (m.right (m.right (m.right (m.left (m.left m.identity))))))

theorem pins_poly : m.poly pins :=
  m.right (m.right (m.right (m.right (m.right (m.left (m.left m.identity))))))

theorem points_poly : m.poly points := cross_poly (incident_poly m) (tape_poly m)
theorem slots_poly : m.poly slots := by
  have i := tape_poly m
  have sq := cross_poly i i
  exact cat_poly (tag_poly 0 (cross_poly i sq)) (cat_poly (tag_poly 1 sq)
    (cat_poly (tag_poly 2 sq) (cat_poly (tag_poly 3 i) (cat_poly (tag_poly 4 i)
      (tag_poly 5 (cross_poly (incident_poly m) (cross_poly (pins_poly m) i)))))))

variable {M : Bundle} {T a : ℕ} (s : Build.Source M T a) (x : M.X)

def localState : W :=
  letI := s.eqX
  .pair (state s) (addr s.state.order.X x)

def edgeId (e : M.E) :=
  letI := s.eqE
  addr s.state.order.E e

def wire (i : s.state.P.I) :=
  letI := s.eqI
  addr s.state.I i

def pin (j : s.state.P.J) :=
  letI := s.eqJ
  addr s.state.J j

theorem tape_ok : tape (localState s x) = tab s.state.I (wire s) := by
  letI := s.eqI
  exact ids_addr s.state.I

theorem pins_ok : pins (localState s x) = tab s.state.J (pin s) := by
  letI := s.eqJ
  exact ids_addr s.state.J

theorem incident_ok :
    letI := s.eqX
    incident (localState s x) = tab (Build.Data.incident s.state x) (fun e => edgeId s e.val) := by
  letI := s.eqX
  letI := s.eqE
  let Q := fun e : M.E => decide ((get (state s).snd.snd.fst (edgeId s e)).fst =
      addr s.state.order.X x)
  have t (e : M.E) : Q e = decide (M.game.left e = x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Q,decide_eq_true_eq]
    change (read (state s).snd.snd.fst (s.state.order.E.rank e).val).fst = _ ↔ _
    rw [read_edge]
    change W.nat (idx s.state.order.X (M.game.left e)) = W.nat (idx s.state.order.X x) ↔ _
    rw [W.nat.injEq,idx_inj]
  let I := s.state.order.E
  let p := fun e => M.game.left e = x
  let pred := fun e => decide (p e)
  have q : Q = pred := funext t
  change seq ((ids I.items.length).list.filter (fun n => decide
    ((get (state s).snd.snd.fst n).fst = addr s.state.order.X x))) =
    tab (I.select p) (fun z => edgeId s z.val)
  rw [ids_addr,tab_list,List.filter_map]
  change seq ((I.items.filter Q).map (edgeId s)) = _
  rw [q]
  have h : ∀ y ∈ I.items.filter pred, p y := fun _ hy =>
    of_decide_eq_true (List.mem_filter.mp hy).2
  exact congrArg seq (List.attachWith_map_val (f:=edgeId s) h).symm

def location (z : s.state.P.Position x) := W.pair (edgeId s z.1.val) (wire s z.2)

theorem points_ok :
    letI := s.eqX
    points (localState s x) = tab (Build.Data.positions s.state x) (location s x) := by
  letI := s.eqX
  rw [points,incident_ok,tape_ok,cross_tab]
  rfl

def address : s.state.P.toCompact.Slots x → W
  | .inl (i,j,k) => .pair (.nat 0) (.pair (wire s i) (.pair (wire s j) (wire s k)))
  | .inr (.inl (i,j)) => .pair (.nat 1) (.pair (wire s i) (wire s j))
  | .inr (.inr (.inl (i,j))) => .pair (.nat 2) (.pair (wire s i) (wire s j))
  | .inr (.inr (.inr (.inl i))) => .pair (.nat 3) (wire s i)
  | .inr (.inr (.inr (.inr (.inl i)))) => .pair (.nat 4) (wire s i)
  | .inr (.inr (.inr (.inr (.inr (e,j,i))))) =>
    .pair (.nat 5) (.pair (edgeId s e.val) (.pair (pin s j) (wire s i)))

theorem slots_ok :
    letI := s.eqX
    slots (localState s x) = tab (Build.Data.slots s.state x) (address s x) := by
  letI := s.eqX
  simp only [slots,tape_ok,pins_ok,incident_ok,cross_tab,tag_tab,cat_tab]
  apply congrArg (tab (Build.Data.slots s.state x))
  funext z
  rcases z with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩) <;> rfl

def mask (s p : W) : W :=
  let t := get s.fst.snd.snd.snd.snd s.snd
  let a := p.snd
  let i := a.fst
  let j := a.snd.fst
  let k := a.snd.snd
  if p.fst = .nat 0 then get (get (get t.fst i) j) k
  else if p.fst = .nat 1 then get (get t.snd.fst i) a.snd
  else if p.fst = .nat 2 then get (get t.snd.snd.fst i) a.snd
  else if p.fst = .nat 3 then .bit ((get t.snd.snd.snd.fst a).ok || decide (a = s.fst.snd.fst))
  else if p.fst = .nat 4 then get t.snd.snd.snd.snd a
  else .bit (decide (get (get s.fst.snd.snd.fst i).snd.snd j = k))

theorem ifEq {f a b : W → W} (n : ℕ) (hf : m.poly f) (ha : m.poly a) (hb : m.poly b) :
    m.poly fun s => if f s = .nat n then a s else b s := by
  have e := m.branch (m.eq hf (m.const (.nat n))) ha hb
  simp only [W.ok,decide_eq_true_eq] at e
  exact e

theorem mask_poly : m.poly (fun s => mask s.fst s.snd) := by
  have l := m.left m.identity
  have p := m.right m.identity
  have a := m.right p
  have i := m.left a
  have j := m.left (m.right a)
  have k := m.right (m.right a)
  have t := m.right (m.left l)
  have e := m.left (m.right t)
  have g := get_poly (m.right (m.right (m.right t))) (m.right l)
  have n := m.left p
  have b := m.right g
  have c := m.right b
  have h := m.right c
  exact ifEq m 0 n (get_poly (get_poly (get_poly (m.left g) i) j) k)
    (ifEq m 1 n (get_poly (get_poly (m.left b) i) (m.right a))
      (ifEq m 2 n (get_poly (get_poly (m.left c) i) (m.right a))
        (ifEq m 3 n (m.either (get_poly (m.left h) a) (m.eq a (m.left t)))
          (ifEq m 4 n (get_poly (m.right h) a)
            (m.eq (get_poly (m.right (m.right (get_poly e i))) j) k)))))

theorem get_tab [DecidableEq A] (i : Work.Index A) (r : A → W) (u : A) :
    get (tab i r) (addr i u) = r u := read_tab i r u

theorem addr_eq [DecidableEq A] (i : Work.Index A) (u v : A) :
    addr i u = addr i v ↔ u = v := by
  rw [addr,addr,W.nat.injEq,idx_inj]

theorem mask_ok (b : Build.Data s.state) (p : s.state.P.toCompact.Slots x) :
    mask (localState s x) (address s x p) = .bit (b.flags x p) := by
  letI := s.eqI
  letI := s.eqX
  letI := s.eqE
  letI := s.eqJ
  have t : output s = addr s.state.I s.state.P.net.o := rfl
  have es (e : M.E) : (edge s e).snd.snd =
      tab s.state.J (fun j => addr s.state.I (s.state.P.net.wires e j)) := rfl
  have l (u v : W) : (W.pair u v).fst = u := rfl
  have r (u v : W) : (W.pair u v).snd = v := rfl
  rcases p with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩) <;>
    simp only [mask,address,localState,state,pack,wire,edgeId,pin,
      l,r,W.nat.injEq,gateTable,get_tab,es,t] <;>
    norm_num <;>
    apply Bool.eq_iff_iff.mpr <;>
    rw [b.stored] <;>
    simp [Bundle.Compact.entry,addr_eq,W.ok]

def flagged (s : W) := seq ((slots s).list.map (fun p => W.pair (mask s p) p))
theorem flagged_poly : m.poly flagged :=
  m.map (slots_poly m) (m.pair (mask_poly m) (m.right m.identity))

theorem flagged_ok (b : Build.Data s.state) :
    letI := s.eqX
    flagged (localState s x) = tab (Build.Data.slots s.state x) (fun p =>
      W.pair (.bit (b.flags x p)) (address s x p)) := by
  letI := s.eqX
  rw [flagged,slots_ok,tab_list,List.map_map]
  exact congrArg seq (List.map_congr_left fun p _ => congrArg (fun v => W.pair v _) (mask_ok s x b p))
end Slots

end SharpFlow.Advice.Eliminate.GamePoly
