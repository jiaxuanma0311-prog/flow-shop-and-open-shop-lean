import T1.CostPrepare
import T1.CostTotal
import T1.Run
import T1.Encoding
import T1.Batches

/-! Uniform word sizes in the local trace. Big arithmetic inside the
external signing routine is charged by its own contract. -/
namespace FinalT1.Cost
open Finset
variable (s : Shop)

def Fits (x : ℕ) := x < 2^(256*input s)

theorem Fits.mono {s : Shop} {a b : ℕ} (hb : Fits s b) (h : a ≤ b) : Fits s a :=
  lt_of_le_of_lt h hb

theorem fits_pow {k x : ℕ} (hx : x ≤ 2^k) (hk : k < 256*input s) : Fits s x :=
  lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)

theorem m_cap : s.m ≤ 2^(input s) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.m).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold input; omega))

theorem n_cap : s.n ≤ 2^(input s) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold input; omega))

theorem N_cap : s.N+1 ≤ 2^(input s) := (input_N s).trans Nat.lt_two_pow_self.le

theorem workload_fits : Fits s ((s.N+1)*s.B) := by
  have h := Nat.mul_le_mul (N_cap s) (input_B s)
  rw [←pow_add] at h
  exact fits_pow s h (by have := input_pos s; omega)

theorem lookup_fits : Fits s (2^(s.q+8)*(2^s.q * 2^s.q)) := by
  rw [← pow_add,← pow_add]
  exact fits_pow s le_rfl (by have := input_q s; have := input_pos s; omega)

theorem position_fits : Fits s (160*s.m) := by
  have h := Nat.mul_le_mul (by decide : 160 ≤ 2^8) (m_cap s)
  rw [←pow_add] at h
  exact fits_pow s h (by have := input_pos s; omega)

theorem power_product_fits : Fits s (2^(s.q+1)*(s.B+s.m)) := by
  have a := Nat.add_le_add (input_B s) (m_cap s)
  rw [←two_mul,mul_comm,←pow_succ] at a
  have h := Nat.mul_le_mul_left (2^(s.q+1)) a
  rw [←pow_add] at h
  exact fits_pow s h (by have := input_q s; have := input_pos s; omega)

theorem digits_fit (v : Bool) (i : s.Op) (j : ℕ) (hj : j < s.q) :
    Fits s (s.digits v i j).1 ∧ Fits s (s.digits v i j).2 := by
  have q := input_q s
  have ep : s.e v i ≤ s.q := (s.lt_q v i).le
  have b (x : ℕ) (hx : x ≤ 8) : x^(j-s.e v i) ≤ 2^(3*input s) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (show x ≤ 2^3 from hx) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have a := Nat.mul_le_mul (b 3 (by decide))
    (Nat.mul_le_mul ((s.p_le i).trans (input_B s)) (m_cap s))
  have c := Nat.mul_le_mul_right 2 (Nat.mul_le_mul (b 5 (by decide))
    (Nat.mul_le_mul (input_B s) (Nat.pow_le_pow_right (by decide : 0 < 2) (ep.trans q))))
  rw [←pow_add,←pow_add] at a
  rw [←pow_add,←pow_add,←pow_succ] at c
  exact ⟨fits_pow s a (by omega),fits_pow s c (by omega)⟩

theorem prefix_fits : Fits s ((s.N+1)*den s) :=
  fits_pow s (prefix_capacity s).le (by have := input_pos s; omega)

theorem address_fits : Fits s (input s + 4096*(input s)^5) := by
  have h := Nat.mul_le_mul (by decide : 4096 ≤ 2^12)
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=input s)).le 5)
  rw [←pow_mul,←pow_add] at h
  have h' : input s ≤ 2^(12+input s*5) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have a := Nat.add_le_add h' h
  rw [←two_mul,mul_comm 2,←pow_succ] at a
  exact fits_pow s a (by have := input_pos s; omega)

/-- For all subcalls inside bisection the candidate and trial product
fit into one word. Both child intervals satisfy the same upper limit. -/
def Checks (s : Shop) (x y : ℕ) : ℕ → ℕ → Prop
  | 0,a => Fits s a
  | k+1,a =>
    let b := a+2^k
    Fits s b ∧ Fits s (b*y) ∧ Checks s x y k (if b*y ≤ x then b else a)

theorem checks_ok (x y : ℕ) (hy : y ≤ 2^s.q * 2^s.q) (k a : ℕ)
    (h : a+2^k ≤ 2^(s.q+8)) : Checks s x y k a := by
  have cap := lookup_fits s
  have one : 2^(s.q+8) ≤ 2^(s.q+8)*(2^s.q*2^s.q) := Nat.le_mul_of_pos_right _ (by positivity)
  induction k generalizing a with
  | zero =>
    rw [Checks]
    exact cap.mono ((Nat.le_add_right _ _).trans (h.trans one))
  | succ k ih =>
    rw [pow_succ] at h
    have b : a+2^k ≤ 2^(s.q+8) := by omega
    rw [Checks]
    refine ⟨cap.mono (b.trans one),cap.mono (Nat.mul_le_mul b hy),?_⟩
    apply ih
    split <;> omega

theorem key_fits (e : s.Op → ℕ) (j : ℕ) (hj : j < s.q) (i : s.Op) :
    Fits s (num s e j i) ∧ Fits s (blockPass s e j i).total ∧
    Fits s (((blockPass s e j i).key+1)*den s) := by
  obtain ⟨_,b,k,_⟩ := blockPass_ok s e hj i
  have h := prefix_fits s
  exact ⟨h.mono ((num_le s e hj i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))),
    h.mono (b.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))),
    h.mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ k))⟩

theorem instantiation (v : Bool) (li : Li) :
    Fits s s.n ∧ Fits s s.m ∧ Fits s s.B ∧ Fits s (input s + 4096*(input s)^5) ∧
    Fits s ((s.N+1)*den s) ∧ Fits s (2^(s.q+1)*(s.B+s.m)) ∧
    (∀ j < s.q, ∀ i : s.Op,
      Fits s (s.x v li j i).toNat ∧
      Fits s (s.digits v i j).1 ∧ Fits s (s.digits v i j).2 ∧
      ∀ d ≤ j, Checks s (s.x v li (j+1) i).toNat (2^d*2^s.e v i) (s.q+8) 0) ∧
    Fits s (s.span (s.e v) (s.z v li)) ∧
    (∀ i : Fin s.N, Fits s (s.start (s.e v) (s.z v li) i + s.p i)) := by
  have h : input s < 256*input s := by have := input_pos s; omega
  have time := (workload_fits s).mono
    ((s.span_le (s.e v) (s.z v li)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  refine ⟨fits_pow s (n_cap s) h,fits_pow s (m_cap s) h,fits_pow s (input_B s) h,
    address_fits s,prefix_fits s,power_product_fits s,?_,time,?_⟩
  · intro j hj i
    have d := digits_fit s v i j hj
    refine ⟨(position_fits s).mono (s.x_max v li j hj.le i),d.1,d.2,?_⟩
    intro a ha
    exact checks_ok s _ _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (ha.trans hj.le))
      (Nat.pow_le_pow_right (by decide) (s.lt_q v i).le)) _ _ (by simp)
  · intro i
    have b := ((s.integral (s.e v) (s.z v li) (s.route v li)).times i trivial).2
    exact time.mono (by exact_mod_cast b)

end FinalT1.Cost

namespace FinalT1.Cost

/-- The displayed univariate polynomial can also be bounded by a
single monomial whose degree and coefficient depend only on Li. -/
theorem uniform_polynomial (C d L : ℕ) (h : 1 ≤ L) :
    polynomial C d L ≤ (4096*(2+4097*256)^3+C*64^d)*L^(23+4*d) := by
  have h₁ : L ≤ L^5 := by simpa using Nat.pow_le_pow_right h (by decide : 1 ≤ 5)
  have h₂ : 1 ≤ L^6 := one_le_pow₀ h
  have a : 2 + (L + 4096*L^5)*(256*L) ≤ (2+4097*256)*L^6 := by
    have b := Nat.mul_le_mul_right L h₁
    nlinarith only [b,h₂]
  have localBound : localBits L (4096*L^5) ≤ 4096*(2+4097*256)^3*L^23 := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 3)).trans_eq ?_
    ring
  have oracleBound : L*(C*(64*L^4)^d) = C*64^d*L^(1+4*d) := by
    rw [mul_pow,pow_add,pow_mul]
    ring
  unfold polynomial
  rw [oracleBound,add_mul]
  exact Nat.add_le_add (localBound.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right h (by omega)))) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by omega)))

end FinalT1.Cost

namespace FinalT1.Cost
open Finset
variable (s : Shop) (e : s.Op → ℕ)

/-- A sweep in input order needs only the preceding record of the
same job. The predecessor query scans positive IDs, and all its data
have been stored when reached. -/
theorem predecessor (i : s.Op) (h : (s.before i).Nonempty) :
    ((s.before i).max' h).val < i.val ∧ source s ((s.before i).max' h) = s.before i := by
  let r := (s.before i).max' h
  have mr : r ∈ s.before i := max'_mem _ _
  obtain ⟨eq,lt⟩ := (mem_filter.mp mr).2
  refine ⟨lt,?_⟩
  change insert r (s.before r) = s.before i
  ext t
  constructor
  · intro ht
    rcases mem_insert.mp ht with rfl|p
    · exact mr
    obtain ⟨u,v⟩ := (mem_filter.mp p).2
    exact mem_filter.mpr ⟨mem_univ _,u.trans eq,v.trans lt⟩
  · intro ht
    have le : t ≤ r := le_max' _ _ ht
    rcases le.eq_or_lt with a|a
    · exact mem_insert.mpr (.inl a)
    exact mem_insert.mpr (.inr (mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp ht).2.1.trans eq.symm,a⟩))

def bump (j : ℕ) (i : s.Op) (a : Acc) : Acc :=
  let u := a.total + num s e j i
  ⟨u,if (a.key+1)*den s ≤ u then a.key+1 else a.key,a.visits+1⟩

theorem onePass {j : ℕ} (hj : j < s.q) (i : s.Op) :
    blockPass s e j i = bump s e j i
      (if h : (s.before i).Nonempty then blockPass s e j ((s.before i).max' h)
        else ⟨0,0,0⟩) := by
  let tail := (s.before i).toList
  have eq : (if h : (s.before i).Nonempty then blockPass s e j ((s.before i).max' h)
      else ⟨0,0,0⟩) = readPrefix s e j tail := by
    split
    next h => rw [blockPass,(predecessor s i h).2]
    next h => simp [tail,not_nonempty_iff_eq_empty.mp h,readPrefix]
  rw [eq]
  change readPrefix s e j (source s i).toList = readPrefix s e j (i :: tail)
  have absent : i ∉ s.before i := by simp [Shop.before]
  have sumEq : ((source s i).toList.map (num s e j)).sum =
      ((i :: tail).map (num s e j)).sum := by
    simp [source,Finset.sum_map_toList,sum_insert absent,tail]
  have lenEq : (source s i).toList.length = (i :: tail).length := by
    simp [source,card_insert_of_not_mem absent,tail]
  obtain ⟨x,a,b,_,_,c⟩ := readPrefix_ok s e hj (source s i).toList
  obtain ⟨y,d,f,_,_,g⟩ := readPrefix_ok s e hj (i :: tail)
  have total := x.trans (sumEq.trans y.symm)
  have count := c.trans (lenEq.trans g.symm)
  have same (v w : Acc) (t : v.total = w.total) (r : v.visits = w.visits)
      (p : v.key*den s ≤ v.total) (q : v.total < (v.key+1)*den s)
      (u : w.key*den s ≤ w.total) (z : w.total < (w.key+1)*den s) : v = w := by
    have le : v.key ≤ w.key := by
      apply le_of_not_gt; intro h
      have := Nat.mul_le_mul_right (den s) (Nat.succ_le_of_lt h)
      exact (not_le_of_gt z) (this.trans (p.trans_eq t))
    have ge : w.key ≤ v.key := by
      apply le_of_not_gt; intro h
      have := Nat.mul_le_mul_right (den s) (Nat.succ_le_of_lt h)
      exact (not_le_of_gt q) (this.trans (u.trans_eq t.symm))
    cases v
    cases w
    simp only [Acc.mk.injEq]
    exact ⟨t,le_antisymm le ge,r⟩
  exact same _ _ total count a b d f

end FinalT1.Cost



