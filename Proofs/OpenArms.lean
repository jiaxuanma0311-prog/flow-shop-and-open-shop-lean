import OpenCore

namespace FlowShop.OpenShop.Global.Assembly.Construction
variable {m n : Nat}

def chosenMain (t : Nat) (a u : Bool) :=
  if a then donorIndex t a u else donorIndex t a u + 1

theorem donor_bits (t : Nat) (a u : Bool) :
    donorIndex t a u / 4 = t ∧ odd (donorIndex t a u / 2) = u ∧
    odd (donorIndex t a u) = armRef t a ∧ donorIndex t a u < 4*(t+1) := by
  cases u <;> cases h : armRef t a <;> simp [donorIndex,h,digit,odd] <;> omega

theorem chosen_link (t : Nat) (a u : Bool) :
    linkAt (chosenMain t a u) (!a) = donorIndex t a u := by
  cases a <;> simp [linkAt,chosenMain]

theorem chosen_bank (t : Nat) (a u : Bool) : odd (chosenMain t a u) = odd t := by
  cases a <;> simp [chosenMain,odd_next,(donor_bits t _ u).2.2.1,armRef]

theorem chosen_ref (t : Nat) (a u : Bool) :
    ref (.main (chosenMain t a u)) (!a) = armRef t a := by
  cases a <;> simp [ref,refEntry,chosen_bank,armRef]

theorem endpoints {t : Nat} (ht : t < steps n) (a u : Bool) :
    chosenMain t a u ≤ links n ∧
    ¬ (((!a) = true ∧ chosenMain t a u = 0) ∨
       ((!a) = false ∧ chosenMain t a u = links n)) := by
  have h := (donor_bits t a u).2.2.2
  cases a <;> simp [chosenMain,links] <;> omega

theorem chosen_diff (t : Nat) (a : Bool) :
    chosenMain t a true ≠ chosenMain t a false := by
  intro h
  have eq := congrArg (fun z => odd (linkAt z (!a) / 2)) h
  simp only [chosen_link,(donor_bits t a true).2.1,(donor_bits t a false).2.1] at eq
  contradiction

def prev (n t : Nat) (a : Bool) : Bar :=
  if t = 0 then .main (if a then links n else 0) else .arm (t-1) a
def previousEnd (t : Nat) (a : Bool) := if t = 0 then !a else false

theorem prev_diff {t : Nat} (ht : t < steps n) (a u : Bool) :
    prev n t a ≠ .main (chosenMain t a u) := by
  have h := (endpoints ht a u).2
  cases t <;> cases a <;> simp [prev] at h ⊢ <;> omega

variable (i j k : Cl n → Var m)

theorem mark_donor (v : Var m) {t} (ht : t < steps n) (a u : Bool) :
    connected i j k (.leaf v (.arm t a) true)
      (.leaf v (.main (chosenMain t a u)) (!a)) (.side v (armRef t a) u) := by
  obtain ⟨q,r,b,_⟩ := donor_bits t a u
  obtain ⟨bound,away⟩ := endpoints ht a u
  refine ⟨ht,bound,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp [net,side,bank,chosen_bank]
  · cases u <;> simp [net,frame,pattern,ref,refEntry]
  · simp only [net,frame,if_neg away,chosen_ref,chosen_link,r,pattern]
    simp
  · simp only [net,peer,donor,q,b]
    cases a <;> simp [armRef,chosenMain]
  · simp only [net,peer,chosen_link,q,b]
    cases a <;> simp [armRef]

theorem mark_middle (v : Var m) {t} (ht : t < steps n) (a : Bool) :
    connected i j k (.leaf v (.arm t a) true)
      (.leaf v (prev n t a) (previousEnd t a)) (.middle v (armRef t a)) := by
  cases t with
  | zero =>
    cases a <;> constructor <;>
      simp [net,live,valid,side,bank,prev,previousEnd,frame,pattern,peer,ref,refEntry,
        current,armRef,duration,weight,ht] <;> decide
  | succ t =>
    constructor <;>
      simp [net,live,valid,side,bank,prev,previousEnd,frame,pattern,peer,ref,refEntry,
        current,armRef,duration,weight,ht,odd_next]
    all_goals first | omega | cases a <;> simp

theorem route_donor (v : Var m) {t} (ht : t < steps n) (a u : Bool) :
    Route (graph i j k) (root n v) (leg n v (.main (chosenMain t a u)) (!a)) (armRef t a) := by
  have d := main_route i j k v (endpoints ht a u).1 (!a)
  rwa [chosen_ref] at d

theorem route_arm (v : Var m) {t} (ht : t < steps n) (a : Bool) :
    Route (graph i j k) (root n v) (leg n v (.arm t a) false) (!(armRef t a)) := by
  have step : ∀ r, r < steps n →
      Route (graph i j k) (root n v)
        (leg n v (prev n r a) (previousEnd r a)) (armRef r a) →
      Route (graph i j k) (root n v) (leg n v (.arm r a) false) (!(armRef r a)) := by
    intro r hr prevRoute
    have z := Route.extend prevRoute (route_donor i j k v hr a true)
      (route_donor i j k v hr a false) (leaf_at i j k v (b:=.arm r a) hr true)
      (join_legs i j k (mark_middle i j k v hr a))
      (join_legs i j k (mark_donor i j k v hr a true))
      (join_legs i j k (mark_donor i j k v hr a false))
      ⟨meet_op _ (by simp [prev_diff hr a true]),
       meet_op _ (by simp [chosen_diff]),meet_op _ (by simp [prev_diff hr a false])⟩
    exact .turn z (star_at i j k v (b:=.arm r a) hr true)
  induction t with
  | zero =>
    apply step 0 ht
    cases a
    · exact main_route i j k v (Nat.zero_le _) true
    · simpa [prev,previousEnd,ref,refEntry,armRef,show odd 0 = false by decide] using
        (main_route i j k v (Nat.le_refl (links n)) false)
  | succ t ih =>
    apply step (t+1) ht
    have z := ih (by omega)
    cases a <;> simpa [prev,previousEnd,armRef,odd_next] using z

end FlowShop.OpenShop.Global.Assembly.Construction
