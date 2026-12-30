import CheckWorkCode

namespace SharpFlow.Advice.Eliminate.CheckWork

def Fits (a u : Nat) := a ≤ 2^u
namespace Fits
variable {a b u v : Nat}
theorem mono (ha : Fits a u) (h : u ≤ v) : Fits a v :=
  Nat.le_trans ha (Nat.pow_le_pow_right (by decide) h)
theorem self (a : Nat) : Fits a a := Nat.le_of_lt Nat.lt_two_pow_self
theorem one (v : Nat) : Fits 1 v := Nat.two_pow_pos v
theorem zero (v : Nat) : Fits 0 v := Nat.zero_le _
theorem mul (ha : Fits a u) (hb : Fits b v) : Fits (a*b) (u+v) := by
  rw [Fits,Nat.pow_add]
  exact Nat.mul_le_mul ha hb

theorem op (o : Op) (ha : Fits a u) (hb : Fits b v) :
    Fits (o.run a b) (u+v+1) := by
  cases o with
  | mul => exact (ha.mul hb).mono (Nat.le_succ _)
  | lt => rw [Op.run]; split <;> first | exact one _ | exact zero _
  | ne => rw [Op.run]; split <;> first | exact one _ | exact zero _
  | add =>
    have h1 : a ≤ 2^(u+v) := ha.mono (Nat.le_add_right _ _)
    have h2 : b ≤ 2^(u+v) := hb.mono (Nat.le_add_left _ _)
    rw [Op.run,Fits,Nat.pow_succ]
    omega

theorem power (a b : Nat) : Fits (a^b) ((a+1)*(b+1)+1) := by
  have h : Fits (a^b) (a*b) := by
    rw [Fits,Nat.pow_mul]
    exact Nat.pow_le_pow_left (self a) b
  exact h.mono (Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _))

theorem sum_list (l : List Nat) (u : Nat) (h : ∀ x ∈ l, Fits x u) :
    l.sum ≤ l.length * 2^u := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*_)]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum (n : Nat) (f : Nat → Nat) (h : ∀ j, j < n → Fits (f j) u) :
    Fits (total n f) (u+n) := by
  let l := List.ofFn (fun j : Fin n => f j)
  have hl : ∀ x ∈ l, Fits x u := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h j j.isLt
  have k := sum_list l u hl
  rw [show l.length = n from List.length_ofFn,Nat.mul_comm] at k
  rw [Fits,Nat.pow_add]
  exact Nat.le_trans k (Nat.mul_le_mul_left _ (self n))

theorem layers_at {n m p t : Nat} (a : Nat → Nat) (c : Nat → Nat → Nat → Nat)
    (ha : ∀ q, q < m → Fits (a q) p)
    (hc : ∀ k q j, k < n → q < m → j < m → Fits (c k q j) t)
    (k : Nat) (hk : k ≤ n) (q : Nat) (hq : q < m) :
    Fits ((layers m a c k)[q]?.getD 0) (p+k*(t+m+1)) := by
  induction k generalizing q with
  | zero =>
    rw [layers,List.getElem?_ofFn,dif_pos hq,Nat.zero_mul,Nat.add_zero]
    exact ha _ hq
  | succ k ih =>
    rw [layers,List.getElem?_ofFn,dif_pos hq,Nat.succ_mul]
    refine (sum m (fun j => c k q j * (layers m a c k)[j]?.getD 0)
      (fun j hj => (hc k q j hk hq hj).mul (ih (by omega) j hj))).mono ?_
    omega

theorem product_at {n m p t r : Nat} (a : Nat → Nat) (c : Nat → Nat → Nat → Nat)
    (z : Nat → Nat) (ha : ∀ q, q < m → Fits (a q) p)
    (hc : ∀ k q j, k < n → q < m → j < m → Fits (c k q j) t)
    (hz : ∀ j, j < m → Fits (z j) r) :
    Fits (product n m a c z) (p + (n+1)*(t+m+1)+r+m+1) := by
  refine (sum m (fun j => z j * (layers m a c n)[j]?.getD 0)
    (fun j hj => (hz j hj).mul (layers_at a c ha hc n (Nat.le_refl _) j hj))).mono ?_
  rw [Nat.succ_mul]
  omega
end Fits

def Scope (s : List Nat) (v : Nat) := ∀ j : Nat, Fits (s[j]?.getD 0) v

theorem Scope.push {s : List Nat} {v w : Nat} (h : Scope s v) (j : Nat)
    (hj : j ≤ w) (hv : v ≤ w) : Scope (j::s) w := by
  intro k
  cases k with
  | zero => exact (Fits.self j).mono hj
  | succ k => exact (h k).mono hv

theorem Code.fits (e : Code) (i : Nat) (x w : Bits) {s : List Nat} {v : Nat}
    (h : Scope s v) : Fits (e.eval i x w s) (e.width i v) := by
  induction e generalizing s v with
  | num d => exact (Fits.self _).mono (Nat.le_succ _)
  | idx j => exact (h j).mono (Nat.le_succ _)
  | bit t a _ =>
    rw [eval,input]
    split <;> split
    all_goals first | exact Fits.one _ | exact Fits.zero _
  | op o _ _ a b => exact Fits.op o (a h) (b h)
  | zero _ _ _ _ b c =>
    rw [eval,width]
    split
    · exact (b h).mono (by omega)
    · exact (c h).mono (by omega)
  | power a b => exact Fits.power _ _
  | sum d e ih =>
    rw [eval,width]
    exact (Fits.sum _ _ (fun j hj => ih (h.push (w:=v+d.val i) j (by omega) (by omega)))).mono
      (Nat.le_succ _)
  | mat n m a c z ia ic iz =>
    rw [eval,width]
    apply Fits.product_at
    · exact fun q hq => ia (h.push q (by omega) (by omega))
    · intro k q j hk hq hj
      let b := v+n.val i+m.val i
      have h1 := h.push (w:=b) k (by unfold b;omega) (by unfold b;omega)
      have h2 := h1.push (w:=b) q (by unfold b;omega) (Nat.le_refl _)
      exact ic (h2.push (w:=b) j (by unfold b;omega) (Nat.le_refl _))
    · exact fun j hj => iz (h.push j (by omega) (by omega))

end SharpFlow.Advice.Eliminate.CheckWork

