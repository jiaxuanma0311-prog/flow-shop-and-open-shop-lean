import OpenArms

namespace FlowShop.OpenShop.Global.Assembly.Construction
variable {m n : Nat}

def Socket (r : Nat) (e : Bool) := if e then 1 ≤ r ∧ r ≤ 4 else r ≤ 3

theorem socket_valid {r e} (h : Socket r e) : r ≤ 4 ∧ ¬(r = 0 ∧ e = true) := by
  cases e <;> simp [Socket] at h ⊢ <;> omega

theorem supply_bits (o r : Nat) (e u : Bool) :
    supplyIndex o r e u / 4 = o ∧ odd (supplyIndex o r e u) = odd r ∧
    odd (supplyIndex o r e u / 2) = phase (memberBit r e) u ∧
    supplyIndex o r e u < 4*(o+1) := by
  unfold supplyIndex
  cases phase (memberBit r e) u <;> cases odd r <;> simp [digit,odd] <;> omega

theorem supply_valid {o : Nat} (ho : o < total n) (r : Nat) (e u : Bool) :
    supplyIndex o r e u < steps n := by
  have h := (supply_bits o r e u).2.2.2
  unfold steps
  omega

theorem supply_ref (o r : Nat) (e u : Bool) :
    (!(armRef (supplyIndex o r e u) e)) = ref (.occ o r) e := by
  cases e <;> simp [armRef,ref,refEntry,(supply_bits o r _ u).2.1]

theorem destination_eq (o : Nat) {r e} (h : Socket r e) (u : Bool) :
    destination (supplyIndex o r e u) e u = r := by
  obtain ⟨_,a,b,_⟩ := supply_bits o r e u
  have inv : phase (phase (memberBit r e) u) u = memberBit r e := by
    cases u <;> simp [phase]
  simp only [destination,a,b,inv]
  have hr := (socket_valid h).1
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> cases e <;> simp [Socket] at h <;> decide

theorem supply_diff (o r : Nat) (e : Bool) : supplyIndex o r e true ≠ supplyIndex o r e false := by
  intro h
  have t := congrArg (fun x => odd (x/2)) h
  simp only [(supply_bits o r e true).2.2.1,(supply_bits o r e false).2.2.1] at t
  simp [phase] at t

theorem meet_right {x y z : Node m n} (a : side x ≠ side y) (b : side z ≠ side y)
    (h : x ≠ z) : Meet (op x y) (op z y) := by
  rw [swap_op a,swap_op b]
  exact meet_op y h

variable (i j k : Cl n → Var m)

theorem mark_supply (v : Var m) {o} (ho : o < total n) {r e} (h : Socket r e) (u : Bool) :
    connected i j k (.leaf v (.occ o r) e) (.leaf v (.arm (supplyIndex o r e u) e) false)
      (.side v (ref (.occ o r) e) u) := by
  obtain ⟨hr,b⟩ := socket_valid h
  obtain ⟨ft,bt,_⟩ := supply_bits o r e u
  refine ⟨⟨ho,hr⟩,supply_valid ho r e u,?_,?_,?_,rfl,?_,rfl,rfl⟩
  · simp [net,side,bank,bt]
  · cases u <;> simp [net,frame,b,pattern]
  · have q : ref (.arm (supplyIndex o r e u) e) false = ref (.occ o r) e :=
      supply_ref o r e u
    cases u <;> simp [net,frame,pattern,q]
  · simp [net,peer,ft,destination_eq o h u]

theorem route_supply (v : Var m) {o} (ho : o < total n) (r : Nat) (e u : Bool) :
    Route (graph i j k) (root n v) (leg n v (.arm (supplyIndex o r e u) e) false)
      (ref (.occ o r) e) := by
  have h := route_arm i j k v (supply_valid ho r e u) e
  rwa [supply_ref] at h

theorem feed (v : Var m) {o} (ho : o < total n) {r e} (h : Socket r e)
    (s : Nat) (f : Bool) :
    FeedAt (graph i j k) (root n v) (ref (.occ o r) e) (leg n v (.occ o r) e)
      (op (n:=n) (.leaf v (.occ o r) e) (.leaf v (.occ o s) f)) :=
  ⟨_,_,_,_,route_supply i j k v ho r e true,route_supply i j k v ho r e false,
    join_legs i j k (mark_supply i j k v ho h true),
    join_legs i j k (mark_supply i j k v ho h false),
    meet_op _ (by simp),meet_op _ (by simp [supply_diff]),meet_op _ (by simp)⟩

theorem mark_occ (v : Var m) {o} (ho : o < total n) {r} (hr : r < 4) :
    connected i j k (.leaf v (.occ o r) false) (.leaf v (.occ o (r+1)) true)
      (.middle v (odd r)) := by
  constructor <;>
    simp [net,live,valid,side,bank,odd_next,frame,pattern,ref,refEntry,
      peer,duration,weight,ho] <;> omega

theorem join_occ (v : Var m) {o} (ho : o < total n) {r} (hr : r < 4) :
    JoinAt (graph i j k) (root n v) (odd r)
      (leg n v (.occ o r) false) (leg n v (.occ o (r+1)) true) := by
  have a := mark_occ i j k v ho hr
  refine ⟨_,join_legs i j k a,?_,?_⟩
  · simpa [ref,refEntry] using feed i j k v ho
      (show Socket r false by simp [Socket]; omega) (r+1) true
  · rw [swap_op (x:=Node.leaf v (.occ o r) false) (y:=Node.leaf v (.occ o (r+1)) true)
      (n:=n) a.diff]
    simpa [ref,refEntry,odd_next] using feed i j k v ho
      (show Socket (r+1) true by simp [Socket]; omega) r false

theorem grid (v : Var m) {o} (ho : o < total n) (e : Bool) :
    GridAt (graph i j k) (root n v) (ref (.occ o 1) e)
      (leg n v (.occ o 1) e) (leg n v (.occ o 3) e) := by
  have s1 : Socket 1 e := by cases e <;> simp [Socket]
  have s3 : Socket 3 e := by cases e <;> simp [Socket]
  have a := (mark_supply i j k v ho s1 true).rev
  have b := (mark_supply i j k v ho s3 false).rev
  have c := (mark_supply i j k v ho s1 false).rev
  have d := (mark_supply i j k v ho s3 true).rev
  have eq1 : supplyIndex o 3 e false = supplyIndex o 1 e true := by cases e <;> rfl
  have eq2 : supplyIndex o 3 e true = supplyIndex o 1 e false := by cases e <;> rfl
  rw [eq1] at b
  rw [eq2] at d
  exact ⟨_,_,_,_,_,_,route_supply i j k v ho 1 e true,route_supply i j k v ho 1 e false,
    join_legs i j k a,join_legs i j k b,join_legs i j k c,join_legs i j k d,
    meet_op _ (by simp),meet_op _ (by simp),
    meet_right a.diff c.diff (by simp [supply_diff]),
    meet_right b.diff d.diff (by simp [supply_diff])⟩

theorem occurrence (v : Var m) {o} (ho : o < total n) :
    OccursAt (graph i j k) (root n v)
      (leg n v (.occ o 0) true) (leg n v (.occ o 0) false) :=
  ⟨_,_,_,_,_,_,star_at i j k v (b:=.occ o 0) ⟨ho,by decide⟩ true,
    star_at i j k v (b:=.occ o 1) ⟨ho,by decide⟩ true,
    star_at i j k v (b:=.occ o 2) ⟨ho,by decide⟩ true,
    star_at i j k v (b:=.occ o 3) ⟨ho,by decide⟩ true,
    join_occ i j k v ho (r:=0) (by decide),join_occ i j k v ho (r:=1) (by decide),
    join_occ i j k v ho (r:=2) (by decide),grid i j k v ho false,grid i j k v ho true⟩

end FlowShop.OpenShop.Global.Assembly.Construction
