import T2.PathTrace
namespace FinalT2.Path
set_option exponentiation.threshold 1000
variable {P n j : ℕ}

theorem cap_bounds (hp : 2 ≤ P) (hn : 0 < n) (j : ℕ) :
    0 < capInput P j n ∧ capInput P j n ≤ n := by
  unfold capInput
  refine ⟨Nat.le_findGreatest (show 1 ≤ n from hn) ?_,Nat.findGreatest_le _⟩
  change (1*(2^24)^j)^denominator ≤ P*((2^24+1)^j)^denominator
  rw [one_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ _) _) _).trans
    (Nat.le_mul_of_pos_left _ (by omega))

theorem work_bounds (hp : 2 ≤ P) (hn : 0 < n) (v : Node) (u : ℕ) (go : ¬v.stop) :
    let c := work P hp v u n
    (∀ a ∈ c, 0 < a.count) ∧ (c.map Call.count).sum * P^300 ≤ n*P^300 + P*n := by
  intro c
  obtain ⟨hN,le⟩ := cap_bounds hp hn v.zeros
  have trail := decode_trail hp u (capInput P v.zeros n) go
  have bound := trail.run_cost hp (Nat.sub_lt hN (by decide)) (decode P hp v u (capInput P v.zeros n)).finalPort 0 le_rfl
  rw [Nat.zero_mul,Nat.add_zero] at bound
  have ticks : (decode P hp v u (capInput P v.zeros n)).events.length ≤ P := by
    apply Nat.le_trans (Nat.le_of_succ_le trail.count)
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self P.log2 denominator)).trans
    exact Nat.log2_self_le (by omega)
  exact ⟨trail.positive_count hp (Nat.sub_lt hN (by decide)) _ 0 le_rfl,bound.trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul ticks le))⟩

theorem work_real (hp : 2 ≤ P) (hn : 0 < n) (v : Node) (u : ℕ) (go : ¬v.stop) :
    (((work P hp v u n).map Call.count).sum : ℝ) ≤ n*(1+1/(P:ℝ)^90) := by
  have h := (work_bounds hp hn v u go).2
  have fit : P*P^90 ≤ P^300 := by rw [←pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide)
  let S := ((work P hp v u n).map Call.count).sum
  have bd : (S:ℝ)*(P:ℝ)^300 ≤ n*(P:ℝ)^300+P*n := by exact_mod_cast h
  have large : (P:ℝ)*(P:ℝ)^90 ≤ (P:ℝ)^300 := by exact_mod_cast fit
  change (S:ℝ) ≤ _
  rw [mul_add,mul_one,←mul_div_assoc,mul_one,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(P:ℝ)^300)
  linarith [mul_le_mul_of_nonneg_right bd (by positivity : (0:ℝ) ≤ (P:ℝ)^90),
    mul_le_mul_of_nonneg_right large (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem flat_bound (xs : List Call) (f : Call → List ℕ) (B : ℝ)
    (h : ∀ x ∈ xs, ((f x).length:ℝ) ≤ x.count * B) :
    ((xs.flatMap f).length:ℝ) ≤ ((xs.map Call.count).sum:ℝ) * B := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    exact add_le_add (h x (by simp)) (ih fun y m => h y (List.mem_cons_of_mem _ m))

theorem traversal_length (hp : 2 ≤ P) (port : PortMap) (k : ℕ) (v : Node) (u : ℕ) (hn : 0 < n) :
    ((traverse P hp port k v u n).length : ℝ) ≤ n*(1+1/(P:ℝ)^90)^k := by
  have leaf_bound (v : Node) (u m k : ℕ) (hm : 0 < m) :
      ((leaf v u).length : ℝ) ≤ (m:ℝ)*(1+1/(P:ℝ)^90)^k := by
    have a : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    have b : (1:ℝ) ≤ (1+1/(P:ℝ)^90)^k := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    have c := one_le_mul_of_one_le_of_one_le a b
    unfold leaf; split <;> simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_succ] <;> linarith
  induction k generalizing v u n with
  | zero => exact leaf_bound v u n 0 hn
  | succ k ih =>
    rw [traverse]
    split
    · exact leaf_bound _ _ _ _ hn
    · rename_i go
      refine le_trans (flat_bound _ _ ((1+1/(P:ℝ)^90)^k) ?_) ?_
      · intro a m
        exact ih _ _ ((work_bounds hp hn v u go).1 a m)
      · rw [pow_succ' _ k,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (work_real hp hn _ _ go) (by positivity)

theorem growth (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : 2*k*x ≤ 1) :
    (1+x)^k ≤ 1+2*k*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at h ⊢
    rw [pow_succ]
    have p : 2*k*x ≤ 1 := by linarith
    apply le_trans (mul_le_mul_of_nonneg_right (ih p) (show 0 ≤ 1+x by positivity))
    linarith [mul_le_mul_of_nonneg_right p hx]

theorem low_expansion (hp : 2 ≤ P) :
    (1+1/(P:ℝ)^90)^(blocks P) ≤ 2 := by
  have h : 2*blocks P ≤ P^90 := calc
    _ ≤ 2*(treeFactor+1)*P := by
      unfold blocks depth
      have fit := Nat.div_le_self (treeFactor*P) (g P)
      rw [Nat.mul_assoc,Nat.add_mul,one_mul]
      omega
    _ ≤ P^89*P := Nat.mul_le_mul_right _
      ((by decide : 2*(treeFactor+1) ≤ 2^89).trans (Nat.pow_le_pow_left hp _))
    _ = P^90 := by rw [←pow_succ]
  have le : (2:ℝ)*blocks P*(1/(P:ℝ)^90) ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact_mod_cast h
  exact (growth _ _ (by positivity) le).trans (by linarith)

theorem raw_length (hp : 2 ≤ P) (port : PortMap) (s u : ℕ) (hs : 2 ≤ s) :
    (raw P hp port s u).length ≤ s := by
  unfold raw
  split
  · simp
  · rename_i v h
    have bound := traversal_length (n:=s/2) hp port (blocks P) v (u/2^(P.log2+depth P))
      (by omega)
    have a := bound.trans (mul_le_mul_of_nonneg_left (low_expansion hp)
      (Nat.cast_nonneg _))
    have r : (traverse P hp port (blocks P) v (u/2^(P.log2+depth P)) (s/2)).length ≤ s/2*2 :=
      by exact_mod_cast a
    exact r.trans (Nat.div_mul_le_self _ _)

#print axioms raw_length
end FinalT2.Path

