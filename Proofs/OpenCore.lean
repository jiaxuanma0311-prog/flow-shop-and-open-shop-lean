import OpenWiring

namespace FlowShop.OpenShop.Global.Assembly.Construction
variable {m n : Nat}

def op (x y : Node m n) : Edge :=
  if side x then (number y,number x) else (number x,number y)

def leg (n : Nat) (v : Var m) (b : Bar) (e : Bool) :=
  op (n:=n) (.leaf v b e) (.center v b)

def root (n : Nat) (v : Var m) := leg n v (.main 0) true

theorem swap_op {x y : Node m n} (a : side x ≠ side y) : op x y = op y x := by
  unfold op
  cases p : side x <;> cases q : side y <;> simp_all

theorem meet_op (x : Node m n) {y z : Node m n} (a : y ≠ z) : Meet (op x y) (op x z) := by
  have ne : number y ≠ number z := fun eq => a (number_inj eq)
  cases h : side x <;> simp [Meet,op,h,ne]

theorem meet_rev {x y z : Node m n} (a : side x ≠ side y) (d : x ≠ z) :
    Meet (op x y) (op y z) := by
  rw [swap_op a]
  exact meet_op y d

theorem odd_next (q : Nat) : odd (q+1) = !(odd q) := by
  cases h : odd q <;> simp [odd] at h ⊢ <;> omega

@[simp] theorem last_even (n : Nat) : odd (links n) = false := by
  simp [odd,links]
  omega

variable (i j k : Cl n → Var m)

noncomputable abbrev graph := (net i j k).matrix i j k

abbrev connected (x y : Node m n) (a : Event (Var m) (Cl n)) :=
  (net i j k).Mark i j k x y a

theorem star_port (v : Var m) (b : Bar) (e : Bool) :
    Event.star v (ref b e) ∈ pattern i j k (frame i j k (.leaf v b e)) := by
  cases b with
  | main q =>
    simp only [frame]
    split <;> simp [pattern]
  | arm t a => simp [frame,pattern]
  | occ o r =>
    simp only [frame]
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; simp [pattern,ref,refEntry,odd]
    · simp [pattern]

theorem marked_star (v : Var m) {b : Bar} (h : valid n b) (e : Bool) :
    connected i j k (.leaf v b e) (.center v b) (.star v (ref b e)) := by
  refine ⟨h,h,?_,star_port i j k v b e,?_,rfl,?_,?_,rfl⟩
  · simp [net,side]
  · cases d : ref b e <;> simp [net,frame,pattern]
  · cases e <;> cases d : refEntry b <;> simp [net,peer,ref,d]
  · cases b <;> rfl

theorem leg_length (v : Var m) {b : Bar} (h : valid n b) (e : Bool) :
    graph i j k (leg n v b e) = 3 :=
  (marked_star i j k v h e).weight_at

theorem star_at (v : Var m) {b : Bar} (h : valid n b) (e : Bool) :
    StarAt (graph i j k) (leg n v b e) (leg n v b (!e)) := by
  refine ⟨leg_length i j k v h e,leg_length i j k v h (!e),?_⟩
  unfold leg
  rw [swap_op (x:=Node.leaf v b e) (y:=Node.center v b) (n:=n) (by simp [side]),
    swap_op (x:=Node.leaf v b (!e)) (y:=Node.center v b) (n:=n) (by simp [side])]
  exact meet_op _ (by simp)

theorem leaf_at (v : Var m) {b : Bar} (h : valid n b) (e : Bool) :
    LeafAt (graph i j k) (leg n v b e) := ⟨_,star_at i j k v h e⟩

theorem join_legs {v : Var m} {b d : Bar} {e f : Bool} {a : Event (Var m) (Cl n)}
    (h : connected i j k (.leaf v b e) (.leaf v d f) a) :
    LinkAt (graph i j k) (duration a) (leg n v b e) (leg n v d f)
      (op (n:=n) (.leaf v b e) (.leaf v d f)) :=
  ⟨h.weight_at,leg_length i j k v (b:=b) h.left e,leg_length i j k v (b:=d) h.right f,
    meet_op _ (by simp),meet_rev h.diff (by simp)⟩

theorem mark_main (v : Var m) {q : Nat} (hq : q < links n) :
    connected i j k (.leaf v (.main q) false) (.leaf v (.main (q+1)) true)
      (.main v (odd q) (odd (q/2))) := by
  have dn : q ≠ links n := by omega
  constructor <;>
    simp [net,live,valid,side,bank,odd_next,frame,pattern,ref,refEntry,linkAt,
      peer,duration,weight,dn] <;> omega

theorem main_route (v : Var m) {q : Nat} (hq : q ≤ links n) (e : Bool) :
    Route (graph i j k) (root n v) (leg n v (.main q) e) (ref (.main q) e) := by
  have hx : ∀ r, r ≤ links n →
      Route (graph i j k) (root n v) (leg n v (.main r) true) (!(odd r)) := by
    intro r hr
    induction r with
    | zero => exact .source (leaf_at i j k v (b:=.main 0) (Nat.zero_le _) true)
    | succ r ih =>
      have rt := ih (by omega)
      have f := Route.turn rt (star_at i j k v (b:=.main r) (show r ≤ links n by omega) true)
      have step := Route.main f (leaf_at i j k v (b:=.main (r+1)) hr true)
        (join_legs i j k (mark_main i j k v (q:=r) hr))
      simpa only [odd_next] using step
  cases e
  · exact Route.turn (hx q hq) (star_at i j k v (b:=.main q) hq true)
  · exact hx q hq

end FlowShop.OpenShop.Global.Assembly.Construction
