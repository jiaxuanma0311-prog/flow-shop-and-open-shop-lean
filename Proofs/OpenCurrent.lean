import OpenGeneralReal
import RunOpenQuartic
import RunOpenMonotone

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current
open Padding
open Six
open FlowShop.OpenShop.Global.Assembly.Construction.Work
variable {m n : Nat}
variable (i j k : Cl n → Var m)

noncomputable def originalVertices : List Vertex := (nodes i j k).map (net i j k).address

theorem mem_orig (z : Vertex) : z ∈ originalVertices i j k ↔ Used i j k z := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact live_active i j k (nodes_spec.mp hx)
  · rintro ⟨e,te,pe⟩
    obtain ⟨x,_,hx,_,a⟩ := (net i j k).incident i j k te pe
    exact List.mem_map.mpr ⟨x,nodes_spec.mpr a.left,hx.symm⟩

noncomputable def original : Six.Graph (graph i j k) where
  vertices := originalVertices i j k
  distinct := injective_list _ (nodes_nd i j k) (fun _ _ _ _ h => (net i j k).address_inj h)
  support := fun z e t p => (mem_orig i j k z).mpr ⟨e,t,p⟩
  adjacent := (net i j k).edgesAt i j k
  simple := (net i j k).edgesAt_nodup i j k
  incidence := fun _ _ => (net i j k).edgesAt_spec i j k
  bounds := by
    intro z hz
    have h := (net i j k).active_bounds i j k (heavy i j k z ((mem_orig i j k z).mp hz))
    exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem axes_eq : (original i j k).axes = indices i j k := by
  unfold Six.Graph.axes
  change (originalVertices i j k).flatMap _ = distinctList (copyIndices (nodes i j k))
  rw [already_distinct (copies_nd i j k)]
  rw [originalVertices,List.flatMap_map]
  rfl

theorem cells_eq : (original i j k).cells = makeSquare i j k := by
  have heq : (original i j k).fill = padLoad i j k := by
    funext z
    have hv : z ∈ (original i j k).vertices ↔ Used i j k z := mem_orig i j k z
    by_cases hu : Used i j k z
    · rw [Six.Graph.fill,if_pos (hv.mpr hu),on_used i j k hu]
      rfl
    · rw [Six.Graph.fill,if_neg (fun h => hu (hv.mp h)),padLoad,if_neg hu]
  rw [Six.Graph.cells,heq,makeSquare_eq]
  rfl

theorem original_opt {t : Nat} (ht : t = 6 ∧ Sat i j k ∨ t = 8 ∧ ¬Sat i j k) :
    Optimal (graph i j k) (t : ℝ) := by
  have fact : ∀ D : Nat, (∃ r, Base (graph i j k) D r) ↔ t ≤ D := by
    intro D
    rw [matrix_gap]
    rcases ht with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · simp [h]
    · simp only [h,false_or]
      omega
  obtain ⟨_,h⟩ := (fact t).mpr (Nat.le_refl t)
  refine ⟨⟨_,cast_input h⟩,?_⟩
  intro D s hs
  have w := (fact _).mp ⟨_,round_input hs⟩
  have nn : 0 ≤ D := by
    by_cases hn : D ≤ 0
    · have hz : ⌊D⌋₊ ≤ 0 := Nat.floor_le_of_le (by simpa using hn)
      rcases ht with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
    · exact le_of_not_ge hn
  exact le_trans (Nat.cast_le.mpr w) (Nat.floor_le nn)

theorem via_padding {t : Nat} (ht : t = 6 ∧ Sat i j k ∨ t = 8 ∧ ¬Sat i j k) :
    FiniteBest (array (indices i j k) (makeSquare i j k)) (t : ℝ) := by
  have six : 6 ≤ (t:ℝ) := by rcases ht with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  have result := ((original i j k).lemma9 (original_opt i j k ht) six).2.2.2.2
  rw [axes_eq, cells_eq] at result
  exact result

theorem theorem3 (used : Reduced i j k) :
    ∃ (d : Nat) (Q : Array2 d), d = 9*m + 813*(n+1) ∧ d ≤ 840*(n+1) ∧ FiniteBalanced Q ∧
      (emit i j k).1 = rows Q ∧ (emit i j k).2 ≤ 872*(280*(n+1))^4 ∧
      (Sat i j k → FiniteBest Q 6) ∧ (¬ Sat i j k → FiniteBest Q 8) := by
  refine ⟨_, array (indices i j k) (makeSquare i j k), exact_dimension i j k,
    dimension_reduced i j k used, finite_balanced (balanced i j k),
    (emit_spec i j k).1.trans (rows_eq _ _),monotone_work i j k used,?_,?_⟩
  · intro sat
    simpa using via_padding i j k (t:=6) (Or.inl ⟨rfl,sat⟩)
  · intro h
    simpa using via_padding i j k (t:=8) (Or.inr ⟨rfl,h⟩)


theorem cnf_gap (a b c : Cl n → Literal m) :
    ∃ (d : Nat) (Q : Array2 d), d = 831*m + 2457*n + 3288 ∧ FiniteBalanced Q ∧
      (fromFormula a b c).1 = rows Q ∧ (fromFormula a b c).2 ≤ 872*(1096*(m+n+1))^4 ∧
      (Satisfiable a b c → FiniteBest Q 6) ∧ (¬Satisfiable a b c → FiniteBest Q 8) := by
  obtain ⟨d,Q,sz,_,bal,out,_,yes,no⟩ := theorem3 _ _ _ (used_all a b c)
  exact ⟨d,Q,by omega,bal,out,cnf_work a b c,
    fun h => yes ((reduce a b c).mpr h),fun h => no (fun t => h ((reduce a b c).mp t))⟩

theorem poly_gap {judge : Dense → Timed Bool} {c d : Nat} (ok : FiniteGap judge c d) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ a b e : Cl n → Literal m,
      ((runJudge judge a b e).1 = true ↔ Satisfiable a b e) ∧
      (runJudge judge a b e).2 ≤ A*(m+n+1)^B := by
  obtain ⟨A,B,h⟩ := poly_cnf c d
  refine ⟨A,B,?_⟩
  intro m n a b e
  obtain ⟨r,Q,hr,bal,out,_,yes,no⟩ := cnf_gap a b e
  have promise : FiniteBest Q 6 ∨ FiniteBest Q 8 := (em (Satisfiable a b e)).imp yes no
  obtain ⟨left,right,w⟩ := ok r Q bal promise
  constructor
  · simp only [runJudge,out]
    refine ⟨?_,fun t => left (yes t)⟩
    intro t
    by_contra bad
    exact Bool.noConfusion (t.symm.trans (right (no bad)))
  · apply Nat.le_trans _ (h m n)
    have sz : r + 1 ≤ 3 * nodeBound (dimensions m n).1 (dimensions m n).2 + 1 := by
      unfold dimensions nodeBound
      dsimp only
      omega
    rw [←out] at w
    exact Nat.add_le_add_right (Nat.add_le_add (cnf_output a b e).2
      (Nat.le_trans w (Nat.mul_le_mul_left c (Nat.pow_le_pow_left sz d)))) 1

theorem poly_from_approx {solve : Dense → Timed ℝ} {ρ : ℝ} {c d : Nat}
    (ok : FiniteApprox solve ρ c d) (strict : ρ < 4/3) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ a b e : Cl n → Literal m,
      ((runJudge (threshold solve) a b e).1 = true ↔ Satisfiable a b e) ∧
      (runJudge (threshold solve) a b e).2 ≤ A*(m+n+1)^B :=
  poly_gap (threshold_test ok strict)


/- Paper model. This includes all zero operations and real half-open intervals. -/
structure Schedule {r : Nat} (Q : Array2 r) (D : ℝ) (s : Fin r → Fin r → ℝ) : Prop where
  nonnegative : ∀ i j, 0 ≤ s i j
  finish : ∀ i j, s i j + Q i j ≤ D
  disjoint : ∀ i j x y, (i = x ∨ j = y) → (i ≠ x ∨ j ≠ y) → ∀ t : ℝ,
    s i j ≤ t → t < s i j + Q i j → s x y ≤ t → t < s x y + Q x y → False

def Opt {r : Nat} (Q : Array2 r) (T : ℝ) : Prop :=
  ∀ D : ℝ, (∃ s, Schedule Q D s) ↔ T ≤ D

theorem delete_zero {r : Nat} {Q : Array2 r} {D : ℝ} {s} (h : Schedule Q D s) :
    FiniteSchedule Q D s := by
  refine ⟨fun i j _ => h.nonnegative i j, fun i j _ => h.finish i j,?_⟩
  intro i j x y p q u v
  have hp : (0:ℝ) < (Q i j:ℝ) := Nat.cast_pos.mpr p
  have hq : (0:ℝ) < (Q x y:ℝ) := Nat.cast_pos.mpr q
  by_contra! bad
  rcases le_total (s i j) (s x y) with a | a
  · exact h.disjoint i j x y u v (s x y) a bad.1 le_rfl (by linarith)
  · exact h.disjoint i j x y u v (s i j) le_rfl (by linarith) a bad.2

theorem restore_zero {r : Nat} {Q : Array2 r} {D : ℝ} {s}
    (hD : 0 ≤ D) (h : FiniteSchedule Q D s) :
    Schedule Q D (fun i j => if Q i j = 0 then 0 else s i j) := by
  constructor
  · intro i j
    split
    · exact le_rfl
    · rename_i p
      exact h.nonnegative i j (Nat.pos_of_ne_zero p)
  · intro i j
    split
    · rename_i p
      simpa only [p,Nat.cast_zero,add_zero] using hD
    · rename_i p
      exact h.finish i j (Nat.pos_of_ne_zero p)
  · intro i j x y u v t a b c e
    by_cases p : Q i j = 0
    · simp only [p,if_true,Nat.cast_zero,add_zero] at a b
      exact (not_lt.mpr a) b
    by_cases q : Q x y = 0
    · simp only [q,if_true,Nat.cast_zero,add_zero] at c e
      exact (not_lt.mpr c) e
    simp only [if_neg p,if_neg q] at a b c e
    rcases h.separate i j x y (Nat.pos_of_ne_zero p) (Nat.pos_of_ne_zero q) u v with l | l
    · exact (not_lt.mpr (l.trans c)) b
    · exact (not_lt.mpr (l.trans a)) e

theorem full_opt {r : Nat} {Q : Array2 r} {T : ℝ} (t : 0 ≤ T)
    (h : FiniteBest Q T) : Opt Q T := by
  intro D
  constructor
  · rintro ⟨s,hs⟩
    exact h.2 D s (delete_zero hs)
  · intro le
    obtain ⟨s,hs⟩ := (feasible_iff h D).mpr le
    exact ⟨_,restore_zero (t.trans le) hs⟩

theorem theorem3_full (used : Reduced i j k) :
    ∃ (d : Nat) (Q : Array2 d), d = 9*m + 813*(n+1) ∧ d ≤ 840*(n+1) ∧ FiniteBalanced Q ∧
      (emit i j k).1 = rows Q ∧ (emit i j k).2 ≤ 872*(280*(n+1))^4 ∧
      (Sat i j k → Opt Q 6) ∧ (¬Sat i j k → Opt Q 8) := by
  obtain ⟨d,Q,sz,bd,bal,out,w,yes,no⟩ := theorem3 i j k used
  exact ⟨d,Q,sz,bd,bal,out,w,fun h => full_opt (by norm_num) (yes h),
    fun h => full_opt (by norm_num) (no h)⟩

theorem cnf_full (a b c : Cl n → Literal m) :
    ∃ (d : Nat) (Q : Array2 d), d = 831*m + 2457*n + 3288 ∧ FiniteBalanced Q ∧
      (fromFormula a b c).1 = rows Q ∧ (fromFormula a b c).2 ≤ 872*(1096*(m+n+1))^4 ∧
      (Satisfiable a b c → Opt Q 6) ∧ (¬Satisfiable a b c → Opt Q 8) := by
  obtain ⟨d,Q,sz,bal,out,w,yes,no⟩ := cnf_gap a b c
  exact ⟨d,Q,sz,bal,out,w,fun h => full_opt (by norm_num) (yes h),
    fun h => full_opt (by norm_num) (no h)⟩

def Approximation (solve : Dense → Timed ℝ) (ρ : ℝ) (c d : Nat) : Prop :=
  ∀ (r : Nat) (Q : Array2 r), FiniteBalanced Q → (Opt Q 6 ∨ Opt Q 8) →
    let u := solve (rows Q)
    (∃ s, Schedule Q u.1 s) ∧ (∀ T, Opt Q T → u.1 ≤ ρ*T) ∧ u.2 ≤ c * (r+1)^d

theorem theorem3_ratio {solve : Dense → Timed ℝ} {ρ : ℝ} {c d : Nat}
    (ok : Approximation solve ρ c d) (strict : ρ < 4/3) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ a b e : Cl n → Literal m,
      ((runJudge (threshold solve) a b e).1 = true ↔ Satisfiable a b e) ∧
      (runJudge (threshold solve) a b e).2 ≤ A*(m+n+1)^B := by
  apply poly_from_approx (c:=c) (d:=d) _ strict
  intro r Q bal promise
  obtain ⟨⟨s,hs⟩,ratio,lim⟩ := ok r Q bal
    (promise.imp (full_opt (by norm_num)) (full_opt (by norm_num)))
  refine ⟨⟨s,delete_zero hs⟩,?_,lim⟩
  intro T h
  have nn : 0 ≤ T := by
    rcases promise with y | n
    · exact le_trans (by norm_num : (0:ℝ) ≤ 6) ((feasible_iff y T).mp h.1)
    · exact le_trans (by norm_num : (0:ℝ) ≤ 8) ((feasible_iff n T).mp h.1)
  exact ratio T (full_opt nn h)

def Distinguishes (judge : Dense → Timed Bool) (c d : Nat) : Prop :=
  ∀ (r : Nat) (Q : Array2 r), FiniteBalanced Q → (Opt Q 6 ∨ Opt Q 8) →
    let u := judge (rows Q)
    (Opt Q 6 → u.1 = true) ∧ (Opt Q 8 → u.1 = false) ∧ u.2 ≤ c * (r+1)^d

theorem theorem3_distinguish {judge : Dense → Timed Bool} {c d : Nat}
    (ok : Distinguishes judge c d) :
    ∃ A B : Nat, ∀ m n : Nat, ∀ a b e : Cl n → Literal m,
      ((runJudge judge a b e).1 = true ↔ Satisfiable a b e) ∧
      (runJudge judge a b e).2 ≤ A*(m+n+1)^B := by
  apply poly_gap (c:=c) (d:=d)
  intro r Q bal promise
  obtain ⟨yes,no,lim⟩ := ok r Q bal
    (promise.imp (full_opt (by norm_num)) (full_opt (by norm_num)))
  exact ⟨fun h => yes (full_opt (by norm_num) h), fun h => no (full_opt (by norm_num) h),lim⟩

#print axioms theorem3_distinguish
#print axioms theorem3_full
#print axioms cnf_full
#print axioms theorem3_ratio
#print axioms cnf_gap
#print axioms poly_gap
#print axioms poly_from_approx
#print axioms theorem3
#print axioms via_padding
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current

