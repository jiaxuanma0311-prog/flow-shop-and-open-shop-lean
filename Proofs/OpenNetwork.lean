import OpenAssembly

/-! Compiling local port declarations to a processing-time matrix.
Each vertex names one neighbor for each possible label.  An edge is
present exactly when these two declarations agree in both directions.
No validity of the wiring or of any schedule is assumed. -/
namespace FlowShop.OpenShop.Global.Assembly
open Padding

structure Network (N V C : Type) where
  number : N → Nat
  inj : ∀ {x y}, number x = number y → x = y
  side : N → Bool
  live : N → Prop
  frame : N → Frame V C
  peer : N → Event V C → N
  weight : N → N → Nat

namespace Network
variable {N V C : Type} (g : Network N V C)

def address (x : N) : Vertex := (g.side x,g.number x)
def edge (x y : N) : Edge :=
  if g.side x then (g.number y,g.number x) else (g.number x,g.number y)

theorem address_inj {x y} (h : g.address x = g.address y) : x = y :=
  g.inj (congrArg Prod.snd h)

theorem edge_swap {x y} (h : g.side x ≠ g.side y) : g.edge x y = g.edge y x := by
  unfold edge
  cases a : g.side x <;> cases b : g.side y <;> simp_all

theorem touch (x y : N) : Touch (g.address x) (g.edge x y) := by
  cases a : g.side x <;> simp [address,Touch,edge,a]

theorem touch_rev {x y} (h : g.side x ≠ g.side y) : Touch (g.address y) (g.edge x y) := by
  rw [g.edge_swap h]
  exact g.touch _ _

theorem meet (x : N) {y z} (h : y ≠ z) : Meet (g.edge x y) (g.edge x z) := by
  have n : g.number y ≠ g.number z := fun e => h (g.inj e)
  cases a : g.side x <;> simp [Meet,edge,a,n]

variable (i j k : C → V)

structure Mark (x y : N) (a : Event V C) : Prop where
  left : g.live x
  right : g.live y
  diff : g.side x ≠ g.side y
  src : a ∈ pattern i j k (g.frame x)
  dst : a ∈ pattern i j k (g.frame y)
  forward : g.peer x a = y
  back : g.peer y a = x
  first : duration a = g.weight x y
  last : duration a = g.weight y x

variable {g i j k}

theorem Mark.rev {x y a} (h : g.Mark i j k x y a) : g.Mark i j k y x a :=
  ⟨h.right,h.left,Ne.symm h.diff,h.dst,h.src,h.back,h.forward,h.last,h.first⟩

variable (g i j k)

def Offered (e : Edge) (a : Event V C) : Prop :=
  ∃ x y, g.side x = false ∧ g.side y = true ∧
    e = (g.number x,g.number y) ∧ g.Mark i j k x y a

open Classical in
noncomputable def label (e : Edge) : Event V C :=
  if h : ∃ a, g.Offered i j k e a then h.choose else .empty

noncomputable def matrix (e : Edge) := duration (g.label i j k e)

open Classical in
noncomputable def atVertex (z : Vertex) : Frame V C :=
  if h : ∃ x, g.address x = z then g.frame h.choose else .empty

theorem at_address (x) : g.atVertex (g.address x) = g.frame x := by
  have h : ∃ y, g.address y = g.address x := ⟨x,rfl⟩
  rw [atVertex,dif_pos h,g.address_inj h.choose_spec]

theorem chosen {e} (h : ∃ a, g.Offered i j k e a) :
    g.Offered i j k e (g.label i j k e) := by
  rw [label,dif_pos h]
  exact h.choose_spec

theorem active {e} (h : 0 < g.matrix i j k e) :
    g.Offered i j k e (g.label i j k e) := by
  by_cases ht : ∃ a, g.Offered i j k e a
  · exact g.chosen i j k ht
  · simp [matrix,label,ht,duration] at h

theorem unique_length {e a b} (u : g.Offered i j k e a) (v : g.Offered i j k e b) :
    duration a = duration b := by
  obtain ⟨x,y,_,_,rfl,m⟩ := u
  obtain ⟨z,w,_,_,h,n⟩ := v
  obtain ⟨rfl,rfl⟩ := And.intro (g.inj (congrArg Prod.fst h)) (g.inj (congrArg Prod.snd h))
  exact m.first.trans n.first.symm

variable {g i j k}

theorem Mark.weight_at {x y a} (u : g.Mark i j k x y a) :
    g.matrix i j k (g.edge x y) = duration a := by
  have m : g.Offered i j k (g.edge x y) a := by
    cases b : g.side x
    · have d : g.side y = true := by
        have t := u.diff
        cases e : g.side y <;> simp_all
      exact ⟨x,y,b,d,by simp [edge,b],u⟩
    · have d : g.side y = false := by
        have t := u.diff
        cases e : g.side y <;> simp_all
      exact ⟨y,x,d,b,by simp [edge,b],u.rev⟩
  exact g.unique_length i j k (g.chosen i j k ⟨_,m⟩) m

variable (g i j k)

theorem incident {z e} (a : Touch z e) (p : 0 < g.matrix i j k e) :
    ∃ x y, z = g.address x ∧ e = g.edge x y ∧ g.Mark i j k x y (g.label i j k e) := by
  obtain ⟨x,y,hx,hy,rfl,u⟩ := g.active i j k p
  rcases a with ⟨b,t⟩ | ⟨b,t⟩
  · exact ⟨x,y,Prod.ext (b.trans hx.symm) t,by simp [edge,hx],u⟩
  · exact ⟨y,x,Prod.ext (b.trans hy.symm) t,by simp [edge,hy],u.rev⟩

noncomputable def layout : Layout (g.matrix i j k) i j k where
  label := g.label i j k
  frame := g.atVertex
  weight := fun _ _ => rfl
  member := by
    intro z e t p
    obtain ⟨x,y,rfl,_,m⟩ := g.incident i j k t p
    rw [g.at_address x]
    exact m.src
  distinct := by
    intro z e f a b u v eq
    obtain ⟨x,y,rfl,he,m⟩ := g.incident i j k a u
    obtain ⟨x',y',hx,hf,n⟩ := g.incident i j k b v
    have same := g.address_inj hx
    subst x'
    have q : y = y' := m.forward.symm.trans ((congrArg (g.peer x) eq).trans n.forward)
    exact he.trans ((congrArg (g.edge x) q).trans hf.symm)

/- A finite list of at most four candidates covers all operations
incident to a coded vertex, even before filtering unused labels. -/
open Classical in
noncomputable def candidates (z : Vertex) : List Edge :=
  if h : ∃ x, g.address x = z then
    let x := h.choose
    (pattern i j k (g.frame x)).map (fun a => g.edge x (g.peer x a))
  else []

theorem candidates_cover (z e) (t : Touch z e) (p : 0 < g.matrix i j k e) :
    e ∈ g.candidates i j k z := by
  obtain ⟨x,y,rfl,he,m⟩ := g.incident i j k t p
  have h : ∃ w, g.address w = g.address x := ⟨x,rfl⟩
  rw [candidates,dif_pos h,g.address_inj h.choose_spec]
  exact List.mem_map.mpr ⟨_,m.src,(congrArg (g.edge x) m.forward).trans he.symm⟩

end Network
end FlowShop.OpenShop.Global.Assembly
