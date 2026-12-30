import T2.PathReplace
namespace FinalT2.Path.Replay
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence FlowShop.CurrentPaths.Joint
noncomputable section
variable {X Y R : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable {k l : ℕ} {a e p q r : ℝ}

def Compares (a e : ℝ) (k : ℕ) (p q : ℝ) :=
  q ≤ a^k*p+2*a^k*k*e ∧ 1-p ≤ a^k*(1-q)+2*a^k*k*e

theorem Compares.trans (b : Compares a e k p q) (c : Compares a e l q r)
    (big : 1 ≤ a) (pos : 0 ≤ e) : Compares a e (k+l) p r := by
  have an := zero_le_one.trans big
  have f := mul_le_mul_of_nonneg_left b.1 (pow_nonneg an l)
  have g := mul_le_mul_of_nonneg_left c.2 (pow_nonneg an k)
  have hx := mul_le_mul_of_nonneg_right (one_le_pow₀ big (n:=k))
    (show 0 ≤ 2*a^l*l*e by positivity)
  have hy := mul_le_mul_of_nonneg_right (one_le_pow₀ big (n:=l))
    (show 0 ≤ 2*a^k*k*e by positivity)
  unfold Compares
  rw [pow_add,Nat.cast_add]
  constructor <;> linarith [b.2,c.1]

theorem mean_sub (x : ℝ) (f : X → ℝ) : mean (fun i => x-f i) = x-mean f := by
  have h := mean_const (A:=X) x
  rw [mean,mean,Finset.sum_sub_distrib,sub_div]
  exact congrArg (· - _) h

theorem Compares.avg {f g : X → ℝ} (b : ∀ i, Compares a e k (f i) (g i)) :
    Compares a e k (mean f) (mean g) := by
  have f₁ := mean_mono (f:=g) (g:=fun i => a^k*f i+2*a^k*k*e) fun i => (b i).1
  have f₂ := mean_mono (f:=fun i => 1-f i) (g:=fun i => a^k*(1-g i)+2*a^k*k*e)
    fun i => (b i).2
  rw [mean_add_const,mean_scale] at f₁
  rw [mean_sub,mean_add_const,mean_scale,mean_sub] at f₂
  exact ⟨f₁,f₂⟩

def fill (s : X → R) (v : ℕ → R) (r : Fin k → X) : ℕ → R :=
  fun i => if h : i < k then s (r ⟨i,h⟩) else v i

def batch (s : X → R) (f : (ℕ → R) → ℝ) (k : ℕ) (v : ℕ → R) :=
  mean (fun r : Fin k → X => f (fill s v r))

omit [Nonempty X] in
theorem batch_succ (s : X → R) (f : (ℕ → R) → ℝ) (v : ℕ → R) (k : ℕ) :
    batch s f (k+1) v =
      mean fun x => batch s f k (Function.update v k (s x)) := by
  let t : X × (Fin k → X) ≃ (Fin (k+1) → X) := Fin.snocEquiv (fun _ => X)
  rw [batch,mean_equiv t,mean_product]
  apply congrArg mean
  funext x; rw [batch]
  apply congrArg mean
  funext r;apply congrArg f
  funext i
  rcases lt_trichotomy i k with h|h|h
  · rw [fill,fill,dif_pos h,dif_pos (by omega)]
    exact congrArg s (Fin.snoc_castSucc (α:=fun _ : Fin (k+1) => X) x r ⟨i,h⟩)
  · subst i
    rw [fill,fill,dif_neg (lt_irrefl _),Function.update_self,dif_pos (by omega)]
    exact congrArg s (Fin.snoc_last (α:=fun _ : Fin (k+1) => X) x r)
  · rw [fill,fill,dif_neg (by omega),dif_neg (by omega),Function.update_of_ne h.ne']

omit [Fintype X] [Nonempty X] in
theorem fill_update (s : X → R) (r : Fin k → X) (v : ℕ → R) (y : R) :
    fill s (Function.update v k y) r = Function.update (fill s v r) k y := by
  funext i
  by_cases w : i=k
  · subst i;simp [fill]
  rw [Function.update_of_ne w,fill,fill,Function.update_of_ne w]

theorem hybrid (s : X → R) (t : Y → R) (f : (ℕ → R) → ℝ) (v : ℕ → R)
    (k : ℕ) (big : 1 ≤ a) (pos : 0 ≤ e)
    (bound : ∀ (v : ℕ → R) (i : ℕ), Compares a e 1
      (mean fun x => f (Function.update v i (s x)))
      (mean fun y => f (Function.update v i (t y)))) :
    Compares a e k (batch s f k v) (batch t f k v) := by
  induction k generalizing v with
  | zero =>
    have eq {Z : Type} [Fintype Z] [Nonempty Z] (g : Z → R) : batch g f 0 v = f v := by
      have l (z : Fin 0 → Z) : fill g v z = v := by funext i;simp [fill]
      simp only [batch,l,mean_const]
    simp [eq,Compares]
  | succ k ih =>
    rw [batch_succ,batch_succ]
    have first : Compares a e k
        (mean fun x => batch s f k (Function.update v k (s x)))
        (mean fun x => batch t f k (Function.update v k (s x))) :=
      Compares.avg fun _ => ih _
    refine first.trans ?_ big pos
    simp only [batch,fill_update]
    rw [mean_commute (fun x r => f (Function.update (fill t v r) k (s x))),
        mean_commute (fun y r => f (Function.update (fill t v r) k (t y)))]
    exact Compares.avg fun r => bound (fill t v r) k

#print axioms hybrid
end
end FinalT2.Path.Replay
