import OpenTheorem

/-! A distinct local slot is assigned to each actual clause position,
    including repeated appearances in a single clause. -/
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}


abbrev Place (n : Nat) := Cl n × Port

def places (n : Nat) : List (Place n) :=
  (allFin (n+1)).flatMap (fun c => (allFin 3).map (fun p => (c,p)))

theorem places_length : (places n).length = total n := by
  rw [places,flat_length (d:=3) _ _ (by intro; simp),allFin_length,total,Nat.mul_comm]

theorem placed (c : Cl n) (p : Port) : (c,p) ∈ places n := by
  exact List.mem_flatMap.mpr ⟨c,mem_allFin _,List.mem_map.mpr ⟨p,mem_allFin _,rfl⟩⟩

variable (i j k : Cl n → Var m)

def whereAt (z : Place n) := value i j k z.1 z.2
def uses (v : Var m) := (places n).filter (fun z => decide (whereAt i j k z = v))
def count (v : Var m) := (uses i j k v).length

def rank {A : Type} [DecidableEq A] (x : A) : List A → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else rank x ys + 1

theorem rank_hit {A : Type} [DecidableEq A] {x : A} {xs : List A} (mem : x ∈ xs) :
    rank x xs < xs.length ∧ xs[rank x xs]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [rank]
    · have q := ih ((List.mem_cons.mp mem).resolve_left h)
      rw [rank,if_neg h,List.getElem?_cons_succ,List.length_cons]
      exact ⟨Nat.succ_lt_succ q.1,q.2⟩

def slot (c : Cl n) (p : Port) :=
  rank (c,p) (uses i j k (value i j k c p))

def get (v : Var m) (o : Nat) : Place n :=
  (uses i j k v)[o]?.getD (⟨0,by omega⟩,0)

theorem used (c : Cl n) (p : Port) : (c,p) ∈ uses i j k (value i j k c p) :=
  List.mem_filter.mpr ⟨placed c p,decide_eq_true rfl⟩


theorem slot_lt (c : Cl n) (p : Port) :
    slot i j k c p < count i j k (value i j k c p) :=
  (rank_hit (used i j k c p)).1

@[simp] theorem get_slot (c : Cl n) (p : Port) :
    get i j k (value i j k c p) (slot i j k c p) = (c,p) := by
  simp [get,slot,(rank_hit (used i j k c p)).2]


theorem different {c d : Cl n} {p t : Port}
    (hv : value i j k c p = value i j k d t)
    (eq : slot i j k c p = slot i j k d t) : c = d ∧ p = t := by
  have a := get_slot i j k c p
  rw [hv,eq,get_slot] at a
  exact Prod.mk.inj a.symm

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
