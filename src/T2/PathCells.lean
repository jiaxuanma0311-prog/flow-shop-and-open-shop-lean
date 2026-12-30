import T2.PathGenerator

namespace FinalT2.Path
set_option exponentiation.threshold 1100
variable {P n j c N i : ℕ}

theorem ceil_sandwich (hc : 0 < c) (x : ℕ) :
    x ≤ ((x+c-1)/c)*c ∧ ((x+c-1)/c)*c < x+c := by
  have a := Nat.div_mul_le_self (x+c-1) c
  have b := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self ((x+c-1)/c))
  rw [Nat.succ_mul] at b
  omega

theorem bin_cover (hc : 0 < c) (hN : 0 < N) (hj : 0 < j)
    (hi : i = (j-1)*c/N) :
    let l := (i*N+c-1)/c+1
    let r := ((i+1)*N+c-1)/c
    l ≤ j ∧ j ≤ r ∧ (r-l)*c ≤ N := by
  intro l r
  have a : i*N ≤ (j-1)*c := by rw [hi]; exact Nat.div_mul_le_self _ _
  have b : (j-1)*c < (i+1)*N := by
    rw [hi]
    exact (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_self _)
  have d := ceil_sandwich hc (i*N)
  have e := ceil_sandwich hc ((i+1)*N)
  have t : (j-1)*c+c = j*c := by rw [←Nat.succ_mul,show (j-1).succ=j by omega]
  have u : l*c = ((i*N+c-1)/c)*c+c := Nat.succ_mul _ _
  have v : r*c = (((i+1)*N+c-1)/c)*c := rfl
  have ll : l ≤ j := (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  have rr : j ≤ r := by
    by_contra! bad
    have k := Nat.mul_le_mul_right c (Nat.le_sub_one_of_lt bad)
    omega
  refine ⟨ll,rr,?_⟩
  rw [Nat.sub_mul]
  rw [Nat.succ_mul i N] at e v
  omega

theorem cell_cover (hp : 2 ≤ P) (hj : 0 < j) (_jn : j < n) :
    (cell P n j).lo ≤ j ∧ j ≤ (cell P n j).hi ∧
      ((cell P n j).hi-(cell P n j).lo)*P^300 ≤ n := by
  unfold cell; simp only
  split
  · simp
  · have u := bin_cover (show 0 < P^300 by positivity) (show 0 < n-1 by omega) hj rfl
    exact ⟨u.1,u.2.1,u.2.2.trans (Nat.sub_le _ _)⟩

theorem endpoint_depth {h v x} (e : Endpoint h v x) :
    v.depth ≤ x.depth + h := by
  induction e with
  | floor _ => omega
  | terminal _ => omega
  | left _ _ ih => simp only [Node.l] at ih; omega
  | right _ _ ih => simp only [Node.r] at ih; omega

inductive Trail (P n : ℕ) (v : Node) : ℕ → Node → List Change → ℕ → Node → Prop
  | nil {x a b} : Endpoint (g P) v x → a ≤ b → Trail P n v a x [] b x
  | cons {x a j y r ys b z} : Endpoint (g P) v x → a < j → x.edge ≤ y.base →
      Trail P n v j y ys b z → Trail P n v a x (⟨y,cell P n j,r⟩::ys) b z

namespace Trail
variable {v x y z : Node} {a b d : ℕ} {ys zs : List Change}

theorem bounds (e : Trail P n v a x ys b y) :
    a ≤ b ∧ Endpoint (g P) v x ∧ Endpoint (g P) v y := by
  induction e with
  | nil h l => exact ⟨l,h,h⟩
  | cons h l _ _ ih => exact ⟨l.le.trans ih.1,h,ih.2.2⟩

theorem start (e : Trail P n v a x ys b y) (h : d ≤ a) :
    Trail P n v d x ys b y := by
  cases e with
  | nil p q => exact .nil p (h.trans q)
  | cons p q k t => exact .cons p (h.trans_lt q) k t

theorem append (e : Trail P n v a x ys b y) (f : Trail P n v b y zs d z) :
    Trail P n v a x (ys++zs) d z := by
  induction e with
  | nil _ q => exact f.start q
  | cons p q k _ ih => exact .cons p q k (ih f)

theorem span (e : Trail P n v a x ys b y) :
    x.base + (ys.length+1)*2^(v.depth-g P) ≤ y.edge := by
  have size (x) (ex : Endpoint (g P) v x) : 2^(v.depth-g P) ≤ 2^x.depth :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_iff_le_add.mpr (endpoint_depth ex))
  induction e with
  | @nil x _ _ h _ => simpa [Node.edge] using Nat.add_le_add_left (size x h) x.base
  | @cons x a j y r ys b z h _ l _ ih =>
    have u := size x h
    simp only [Node.edge] at l
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem count (e : Trail P n v a x ys b y) : ys.length+1 ≤ 2^g P := by
  have q := e.span
  have l := e.bounds.2.1.range.1
  have r := e.bounds.2.2.range.2.1
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(v.depth-g P))
  rw [←pow_add]
  have v1 : 2^v.depth ≤ 2^(g P+(v.depth-g P)) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold Node.edge at q r
  omega

theorem run_cost (hp : 2 ≤ P) (e : Trail P n v a x ys b y) (bn : b < n)
    (port low : ℕ) (sm : low ≤ a) :
    ((runs n port x low ys).map Call.count).sum * P^300 + low * P^300 ≤
      n*P^300 + ys.length*n := by
  induction e generalizing low with
  | nil _ u =>
    simp only [runs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,List.length_nil,Nat.zero_mul]
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  | @cons x a j y r ys b z h q l tail ih =>
    have jn := tail.bounds.1.trans_lt bn
    obtain ⟨lo,hi,gap⟩ := cell_cover hp (by omega : 0 < j) jn
    have recu := ih bn _ lo
    have u : low ≤ (cell P n j).hi := sm.trans (q.le.trans hi)
    simp only [runs,List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.add_mul,Nat.succ_mul,Nat.sub_mul]
    rw [Nat.sub_mul] at gap
    have t := Nat.mul_le_mul_right (P^300) u
    omega

theorem positive_count (hp : 2 ≤ P) (e : Trail P n v a x ys b y) (bn : b < n)
    (port low : ℕ) (sm : low ≤ a) :
    ∀ r ∈ runs n port x low ys, 0 < r.count := by
  induction e generalizing low with
  | nil _ u => simp [runs]; omega
  | @cons x a j y r ys b z h q l tail ih =>
    have jn := tail.bounds.1.trans_lt bn
    obtain ⟨lo,hi,_⟩ := cell_cover hp (by omega : 0 < j) jn
    intro p m
    rw [runs] at m
    rcases List.mem_cons.mp m with rfl|m
    · simp only; omega
    · exact ih bn _ lo p m
end Trail

#print axioms cell_cover
#print axioms Trail.count
#print axioms Trail.run_cost
end FinalT2.Path

