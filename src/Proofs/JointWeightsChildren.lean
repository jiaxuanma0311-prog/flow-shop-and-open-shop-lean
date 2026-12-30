import JointWeightsRight
namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints
open scoped Classical
noncomputable section
variable {T : ℕ}


variable (c : Config) (small : c.β ≤ 1/4)
    (p q : Clock T → Law (Trace Word T)) (e : Law (Clock T))

def leftWeight (D : Weight T) : Weight T := fun t a =>
  (D t a + 2*c.β*(q a.out).E (fun b => D t (Trace.append a b)))/(1+2*c.β)

theorem leftGood (D : Weight T) (h : GoodWeight D) : GoodWeight (leftWeight c q D) := by
  have bp := c.lo
  constructor
  · intro t a
    have lo : 0 ≤ (q a.out).E (fun b => D t (Trace.append a b)) :=
      ((q _).constE 0).symm.le.trans ((q _).mono (fun _ => h.1 _ _))
    exact div_nonneg (add_nonneg (h.1 _ _) (mul_nonneg (by positivity) lo)) (by positivity)
  · intro t a
    have hi : (q a.out).E (fun b => D t (Trace.append a b)) ≤ 1 :=
      ((q a.out).mono (f:=fun b => D t (Trace.append a b)) (g:=fun _ => (1:ℝ))
        (fun _ => h.2 _ _)).trans_eq ((q a.out).constE 1)
    apply (div_le_iff₀ (by positivity : 0 < 1+2*c.β)).mpr
    rw [one_mul]
    exact add_le_add (h.2 _ _) (mul_le_of_le_one_right (by positivity) hi)

def carryLeft (D f : Weight T) :=
  e.E (fun t => (p t).E (fun a =>
    (q a.out).E (fun b => D t (Trace.append a b) * f t a)))

theorem projectLeft (D f : Weight T) :
    (1+2*c.β)*weigh e p (leftWeight c q D) f =
      weigh e p D f + 2*c.β * carryLeft p q e D f := by
  have pos : 0 < 1+2*c.β := by linarith [c.lo]
  have point (t : Clock T) (a : Trace Word T) :
      (1+2*c.β)*(leftWeight c q D t a * f t a) =
        D t a * f t a + 2*c.β*(q a.out).E (fun b => D t (Trace.append a b) * f t a) := by
    have e' : (q a.out).E (fun b => D t (Trace.append a b) * f t a) =
        (q a.out).E (fun b => D t (Trace.append a b)) * f t a := by
      simp only [Law.E,Finset.sum_mul,mul_assoc]
    rw [e',leftWeight,←mul_assoc,mul_div_cancel₀ _ pos.ne']
    ring
  unfold weigh carryLeft
  rw [←Law.scale,←Law.scale e (2*c.β),←Law.plus]
  apply congrArg e.E
  funext t
  rw [←Law.scale,←Law.scale (p t) (2*c.β),←Law.plus]
  exact congrArg (p t).E (funext (point t))

theorem split (D f : Weight T)
    (add : ∀ t a b, f t (Trace.append a b) = f t a + f a.out b) :
    weigh e (fun t => branch c t (p t) q) D f =
      1/2*weigh e p D f + (1/2-c.β)*weigh e q D f +
        c.β*(carryLeft p q e D f + carryRight p q e D f) := by
  simp only [weigh,branch,Law.forkE,seqE,add,mul_add,Law.plus,Law.scale,carryLeft,carryRight]

/-- The two weights are chosen before the test function. In particular
the same weights apply to every cell of a partition. -/
theorem children (flag : Bool) (W : Weight T) (hw : GoodWeight W) :
    ∃ U V : Weight T, GoodWeight U ∧ GoodWeight V ∧
      ∀ f : Weight T, (∀ t a b, f t (Trace.append a b) = f t a + f a.out b) →
        (∀ t a, f t (Trace.erase t a) = 0) →
        weigh e (fun t => correct c flag t (branch c t (p t) q)) W f =
          ((1+2*c.β)*weigh e p U f + weigh (right c small e p) q V f)/2 := by
  obtain ⟨D,hd,same⟩ := remove c flag (fun t => branch c t (p t) q) W hw
  obtain ⟨V,hv,hr⟩ := projectRight c small p q e D hd
  refine ⟨leftWeight c q D,V,leftGood c q D hd,hv,?_⟩
  intro f add zero
  rw [same e f zero,split c p q e D f add,hr,projectLeft]
  ring

end
end FlowShop.CurrentPaths.Joint.Survival
