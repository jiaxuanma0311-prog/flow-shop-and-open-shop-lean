import RunOpenArms

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

theorem supply_valid {o : Nat} (ho : o < n) (r : Nat) (e u : Bool) :
    supplyIndex o r e u < steps n := by
  have h := (supply_bits o r e u).2.2.2
  unfold steps
  omega

variable (i j k : Cl n → Var m)

theorem mark_supply (v : Var m) {o} (ho : o < count i j k v) {r e} (h : Socket r e) (u : Bool) :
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

theorem route_supply (v : Var m) {o} (ho : o < count i j k v) (r : Nat) (e u : Bool) :
    Route (graph i j k) (root n v) (leg n v (.arm (supplyIndex o r e u) e) false)
      (ref (.occ o r) e) := by
  have h := route_arm i j k v (supply_valid ho r e u) e
  rwa [supply_ref] at h

theorem feed (v : Var m) {o} (ho : o < count i j k v) {r e} (h : Socket r e)
    (s : Nat) (f : Bool) :
    FeedAt (graph i j k) (root n v) (ref (.occ o r) e) (leg n v (.occ o r) e)
      (op (n:=n) (.leaf v (.occ o r) e) (.leaf v (.occ o s) f)) :=
  ⟨_,_,_,_,route_supply i j k v ho r e true,route_supply i j k v ho r e false,
    join_legs i j k (mark_supply i j k v ho h true),
    join_legs i j k (mark_supply i j k v ho h false),
    meet_op _ (by simp),meet_op _ (by simp [supply_diff]),meet_op _ (by simp)⟩

theorem mark_occ (v : Var m) {o} (ho : o < count i j k v) {r} (hr : r < 4) :
    connected i j k (.leaf v (.occ o r) false) (.leaf v (.occ o (r+1)) true)
      (.middle v (odd r)) := by
  constructor <;>
    simp [net,live,valid,side,bank,odd_next,frame,pattern,ref,refEntry,
      peer,duration,weight,ho] <;> omega

theorem join_occ (v : Var m) {o} (ho : o < count i j k v) {r} (hr : r < 4) :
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

theorem grid (v : Var m) {o} (ho : o < count i j k v) (e : Bool) :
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

theorem occurrence (v : Var m) {o} (ho : o < count i j k v) :
    OccursAt (graph i j k) (root n v)
      (leg n v (.occ o 0) true) (leg n v (.occ o 0) false) :=
  ⟨_,_,_,_,_,_,star_at i j k v (b:=.occ o 0) ⟨ho,by decide⟩ true,
    star_at i j k v (b:=.occ o 1) ⟨ho,by decide⟩ true,
    star_at i j k v (b:=.occ o 2) ⟨ho,by decide⟩ true,
    star_at i j k v (b:=.occ o 3) ⟨ho,by decide⟩ true,
    join_occ i j k v ho (r:=0) (by decide),join_occ i j k v ho (r:=1) (by decide),
    join_occ i j k v ho (r:=2) (by decide),grid i j k v ho false,grid i j k v ho true⟩


end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
