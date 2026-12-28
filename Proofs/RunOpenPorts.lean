import RunOpenProbe

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}
open FlowShop.OpenShop.Global.Assembly.Construction.Work

variable (i j k : Cl n → Var m)

def inspect (x : Node m n) (a : Event (Var m) (Cl n)) :
    Timed (Bool × (Edge × Nat)) :=
  let u := probe i j k x a
  let y := u.1.2.2
  let v := probe i j k y a
  let b := decide (side x = false ∧ side y = true ∧ v.1.1 = true ∧
    a ∈ pattern i j k v.1.2.1 ∧ v.1.2.2 = x ∧
    duration a = weight x y ∧ duration a = weight y x ∧ 0 < duration a)
  ((b, (number x,number y), duration a),u.2+v.2+5)

theorem inspect_test (x : Node m n) (a : Event (Var m) (Cl n)) :
    (inspect i j k x a).1.1 = test i j k x a := by
  apply Bool.eq_iff_iff.mpr
  simp only [inspect,test,decide_eq_true_eq,probe_peer,probe_live,probe_frame]

theorem inspect_edge (x : Node m n) (a : Event (Var m) (Cl n)) :
    (inspect i j k x a).1.2 = ((number x,number (peer i j k x a)), duration a) := by
  simp only [inspect,probe_peer]

theorem inspect_cost (x : Node m n) (a : Event (Var m) (Cl n)) :
    (inspect i j k x a).2 ≤ 18*total n + 7 := by
  have u := probe_cost i j k x a
  have v := probe_cost i j k (probe i j k x a).1.2.2 a
  simp only [inspect]
  omega

def keep (x : Node m n) : List (Event (Var m) (Cl n)) → Timed Records
  | [] => ([],0)
  | a::as =>
    let w := inspect i j k x a
    let z := keep x as
    (if w.1.1 then w.1.2::z.1 else z.1,w.2+z.2+1)

theorem keep_spec (x : Node m n) (as : List (Event (Var m) (Cl n))) :
    (keep i j k x as).1 =
      (as.filter (test i j k x)).map (fun a => ((number x,number (peer i j k x a)),duration a)) ∧
    (keep i j k x as).2 ≤ as.length*(18*total n + 8) := by
  induction as with
  | nil => simp [keep]
  | cons a as ih =>
    constructor
    · cases h : test i j k x a <;> simp [keep,inspect_test,inspect_edge,h,ih.1]
    · simp only [keep]
      rw [List.length_cons,Nat.succ_mul]
      have c := inspect_cost i j k x a
      omega

def portRun (x : Node m n) : Timed Records :=
  let u := probe i j k x .empty
  let z := keep i j k x (pattern i j k u.1.2.1)
  (z.1,u.2+z.2+1)

theorem port_spec (x : Node m n) :
    (portRun i j k x).1 = outgoing i j k x ∧
    (portRun i j k x).2 ≤ 81*total n + 34 := by
  simp only [portRun,probe_frame]
  have l := keep_spec i j k x (pattern i j k (frame i j k x))
  have d := probe_cost i j k x .empty
  have b := Nat.le_trans l.2 (Nat.mul_le_mul_right _ (frame_bounds i j k _).1)
  exact ⟨l.1,by omega⟩

#print axioms port_spec

end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
