import Balance

/-! Section 3.4, the counting argument for the NO case, on the doubled
integral time scale. The graph is indexed by natural numbers below V. -/
namespace FlowShop.Independent
open FlowShop.Balance

theorem tot_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem tot_eq {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total f n = total g n :=
  Nat.le_antisymm (tot_le fun i hi => Nat.le_of_eq (h i hi))
    (tot_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem tot_const (a n : Nat) : total (fun _ => a) n = n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem tot_mul (f : Nat → Nat) (k n : Nat) :
    total (fun i => k * f i) n = k * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.mul_add]

theorem tot_shift (f : Nat → Nat) (a n : Nat) :
    total f (a+n) = total f a + total (fun i => f (a+i)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total f (a+n) + f (a+n) = total f a +
      (total (fun i => f (a+i)) n + f (a+n))
    rw [ih, Nat.add_assoc]

theorem subrange (f : Nat → Nat) {a n N : Nat} (h : a+n ≤ N) :
    total (fun i => f (a+i)) n ≤ total f N := by
  have hh := prefix_mono f h
  rw [tot_shift] at hh
  omega

open Classical in
noncomputable def bit (p : Prop) : Nat := if p then 1 else 0

@[simp] theorem yes {p : Prop} (h : p) : bit p = 1 := by
  unfold bit
  exact if_pos h

@[simp] theorem no {p : Prop} (h : ¬p) : bit p = 0 := by
  unfold bit
  exact if_neg h

theorem singleton {n a : Nat} (ha : a < n) :
    total (fun i => bit (i = a)) n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases hn : n = a
    · have zero : total (fun i => bit (i = a)) n = total (fun _ => 0) n :=
        tot_eq fun i hi => no (by omega)
      rw [zero, sum_zero, yes hn]
    · rw [ih (by omega), no hn]

theorem at_most_one (f : Nat → Prop) {n : Nat}
    (h : ∀ i j, i < n → j < n → f i → f j → i = j) :
    total (fun i => bit (f i)) n ≤ bit (∃ i, i < n ∧ f i) := by
  by_cases ex : ∃ i, i < n ∧ f i
  · rw [yes ex]
    obtain ⟨a, ha, fa⟩ := ex
    rw [← singleton ha]
    apply tot_le
    intro i hi
    by_cases fi : f i
    · rw [yes fi, yes (h i a hi ha fi fa)]; omega
    · rw [no fi]; exact Nat.zero_le _
  · rw [no ex, ← sum_zero n]
    exact tot_le fun i hi => Nat.le_of_eq (no (p:=f i) (fun fi => ex ⟨i, hi, fi⟩))

/-- Charge bad gaps to elapsed time instead of integrating. -/
def good (z : Nat → Nat) (x d k : Nat) : Prop :=
  4*z (k+1) ≤ 4*(z k+x) + (d*d)*x

noncomputable def goodWork (z : Nat → Nat) (x d k : Nat) :=
  bit (good z x d k) * x

theorem charge (z : Nat → Nat) (x d n : Nat)
    (seq : ∀ k, k < n → z k+x ≤ z (k+1)) :
    d*d*(n*x) ≤ d*d*total (goodWork z x d) n + 4*z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have pre := ih (fun i hi => seq i (by omega))
    have last := seq n (by omega)
    rw [Nat.succ_mul, Nat.mul_add, total, Nat.mul_add]
    by_cases h : good z x d n
    · have w : goodWork z x d n = x := by unfold goodWork; rw [yes h, Nat.one_mul]
      rw [w]
      omega
    · unfold good at h
      omega

theorem more_than_half {z : Nat → Nat} {x d n Q C : Nat}
    (hd : 8 ≤ d) (xpos : 0 < x) (smin : d*d ≤ n+1)
    (len : (n+1)*x = Q) (cap : z n + x ≤ C)
    (seq : ∀ k, k < n → z k+x ≤ z (k+1)) (deadline : 16*C ≤ d*Q) :
    Q < 2 * total (goodWork z x d) n := by
  have cc := charge z x d n seq
  have pay := Nat.mul_le_mul_right x smin
  have dQ := Nat.mul_le_mul_right Q hd
  have ddQ := Nat.mul_le_mul_right (d*Q) hd
  have hpos : 0 < Q := len ▸ Nat.mul_pos (by omega) xpos
  rw [Nat.succ_mul] at len pay
  have dt : d*d*Q = d*d*(n*x) + d*d*x := by rw [← len, Nat.mul_add]
  rw [← Nat.mul_assoc d d Q] at ddQ
  apply Nat.lt_of_not_ge
  intro h
  have small := Nat.mul_le_mul_left (d*d) h
  rw [Nat.mul_left_comm] at small
  omega

/-- The compulsory unit visit blocks two adjacent vertices from
occupying first halves of good principal operations at the same time. -/
theorem forbid {z w u Z x y d t : Nat}
    (hd : 8 ≤ d) (scale : d*d*x ≤ y)
    (first : 2*z ≤ t ∧ t < 2*z+x) (second : 2*w ≤ t ∧ t < 2*w+y)
    (visit : z+x ≤ u ∧ u+1 ≤ Z)
    (machine : u+1 ≤ w ∨ w+y ≤ u)
    (ontime : 4*Z ≤ 4*(z+x) + d*d*x) : False := by
  have h1 := Nat.mul_le_mul_right d hd
  have h2 := Nat.mul_le_mul_right x (show 8 ≤ d*d by omega)
  omega

def Small (edge : Nat → Nat → Prop) (V d : Nat) : Prop :=
  ∀ I : Nat → Prop, (∀ v u, I v → I u → ¬ edge v u) →
    d * total (fun i => bit (I i)) V < 2*V

/-- Counting jobs through their vertices is legitimate even if a vertex
has many jobs. This proves the injection step in the averaging argument. -/
theorem count_active {edge : Nat → Nat → Prop} {V d m : Nat}
    (small : Small edge V d) (f : Nat → Prop) (v : Nat → Nat)
    (hv : ∀ j, j < m → v j < V)
    (uniq : ∀ j l, j < m → l < m → f j → f l → v j = v l → j = l)
    (indep : ∀ j l, j < m → l < m → f j → f l → ¬ edge (v j) (v l)) :
    d * total (fun j => bit (f j)) m ≤ 2*V := by
  let I := fun u => ∃ j, j < m ∧ f j ∧ u = v j
  have hi : d * total (fun u => bit (I u)) V < 2*V := by
    apply small
    rintro _ _ ⟨j,hj,aj,rfl⟩ ⟨l,hl,al,rfl⟩
    exact indep j l hj hl aj al
  let w := fun j u => bit (f j ∧ u = v j)
  have rowSum : total (fun j => bit (f j)) m = total (fun j => total (w j) V) m := by
    apply tot_eq
    intro j hj
    by_cases h : f j
    · simp only [w, h, true_and, yes (show True from trivial)]
      exact (singleton (hv j hj)).symm
    · simp only [w, h, false_and, no (show ¬False from fun h => h), sum_zero]
  rw [rowSum, sum_swap w]
  apply Nat.le_trans _ (Nat.le_of_lt hi)
  apply Nat.mul_le_mul_left
  apply tot_le
  intro u _
  apply at_most_one (fun j => f j ∧ u = v j)
  rintro j l hj hl ⟨aj,ej⟩ ⟨al,el⟩
  exact uniq j l hj hl aj al (ej.symm.trans el)

/-- Row and job facts of the initial instance, independent of a schedule.
The edge relation uses only the orientation from larger to smaller part. -/
structure Pattern (p : Matrix) (edge : Nat → Nat → Prop) (m V R Q d : Nat) where
  v : Nat → Nat
  first : Nat → Nat
  last : Nat → Nat
  x : Nat → Nat
  machine : Nat → Nat → Nat
  vertex : ∀ j, j < m → v j < V
  groups : ∀ j, j < m → first j + (last j+1) ≤ R
  many : ∀ j, j < m → d*d ≤ last j+1
  positive : ∀ j, j < m → 0 < x j
  workload : ∀ j, j < m → (last j+1)*x j = Q
  index : ∀ g u, g < R → u < V → machine g u < m
  order : ∀ g u w, g+1 < R → u < V → w < V → machine g u < machine (g+1) w
  principal : ∀ j k, j < m → k ≤ last j → p (machine (first j+k) (v j)) j = x j
  scale : ∀ j l, j < m → l < m → edge (v j) (v l) → d*d*x j ≤ x l
  later : ∀ g a b, g < R → a < V → b < V → edge a b → machine g a < machine g b
  unit : ∀ j k u, j < m → k ≤ last j → u < V → edge (v j) u →
    p (machine (first j+k) u) j = 1

variable {p : Matrix} {edge : Nat → Nat → Prop} {m V R Q d : Nat}

def z (P : Pattern p edge m V R Q d) (s : Matrix) (j k : Nat) :=
  s (P.machine (P.first j+k) (P.v j)) j

def Active (P : Pattern p edge m V R Q d) (s : Matrix) (g t j : Nat) :=
  let k := g - P.first j
  P.first j ≤ g ∧ k < P.last j ∧ good (z P s j) (P.x j) d k ∧
    2*z P s j k ≤ t ∧ t < 2*z P s j k + P.x j

theorem no_shared_machine {s : Matrix} {C i j l : Nat} (h : Fits p s m C)
    (hi : i < m) (hj : j < m) (hl : l < m) (hne : j ≠ l)
    (pj : 0 < p i j) (pl : 0 < p i l) :
    s i j + p i j ≤ s i l ∨ s i l + p i l ≤ s i j := by
  rcases Nat.lt_or_gt_of_ne hne with x|x
  · exact h.2.2 i j l hi x hl pj pl
  · exact (h.2.2 i l j hi x hj pl pj).symm

theorem active_facts (P : Pattern p edge m V R Q d) {s : Matrix} {g t j : Nat}
    (hj : j < m) (hg : g < R) (a : Active P s g t j) :
    let i := P.machine g (P.v j)
    i < m ∧ p i j = P.x j ∧ 0 < p i j ∧ 2*s i j ≤ t ∧ t < 2*s i j + p i j := by
  intro i
  obtain ⟨start,lk,_,left,right⟩ := a
  have idx : P.first j + (g - P.first j) = g := by omega
  have proc := P.principal j (g-P.first j) hj (by omega)
  rw [idx] at proc
  unfold z at left right
  rw [idx] at left right
  have pos := P.positive j hj
  exact ⟨P.index g _ hg (P.vertex _ hj), proc, proc.symm ▸ pos, left, by unfold i; omega⟩

theorem active_independent (P : Pattern p edge m V R Q d) {s : Matrix} {C g t : Nat}
    (hd : 8 ≤ d) (h : Fits p s m C) (hg : g < R) (j l : Nat)
    (hj : j < m) (hl : l < m) (aj : Active P s g t j) (al : Active P s g t l)
    (bad : edge (P.v j) (P.v l)) : False := by
  obtain ⟨start, lk, timely, left, right⟩ := aj
  have idx : P.first j + (g - P.first j) = g := by omega
  have next : P.first j + (g - P.first j + 1) = g+1 := by omega
  have vi := P.vertex j hj
  have vl := P.vertex l hl
  have ord := P.later g _ _ hg vi vl bad
  have ne : j ≠ l := by intro e; subst l; omega
  have pj := P.principal j (g - P.first j) hj (by omega)
  have unit := P.unit j (g - P.first j) _ hj (by omega) vl bad
  rw [idx] at pj unit
  have range := P.groups j hj
  have hg' : g+1 < R := by omega
  obtain ⟨hi,pl,pos,st,fin⟩ := active_facts P hl hg al
  have mach := no_shared_machine h hi hj hl ne (by omega) pos
  have after := h.2.1 _ _ j ord hi hj
  have before := h.2.1 _ _ j (P.order g _ _ hg' vl vi) (P.index _ _ hg' vi) hj
  unfold good z at timely
  unfold z at left right
  rw [idx] at left right
  rw [idx, next] at timely
  exact forbid (x:=P.x j) (y:=P.x l) (z:=s (P.machine g (P.v j)) j)
    (w:=s (P.machine g (P.v l)) l) (u:=s (P.machine g (P.v l)) j)
    (Z:=s (P.machine (g+1) (P.v j)) j) (t:=t)
    hd (P.scale j l hj hl bad) ⟨left,right⟩ ⟨st, by omega⟩ (by omega) (by omega) timely

noncomputable def wt (P : Pattern p edge m V R Q d) (s : Matrix) (g t j : Nat) :=
  bit (Active P s g t j)

theorem frame (P : Pattern p edge m V R Q d) {s : Matrix} {C g t : Nat}
    (hd : 8 ≤ d) (h : Fits p s m C) (hg : g < R) (small : Small edge V d) :
    d * total (wt P s g t) m ≤ 2*V := by
  apply count_active small (Active P s g t) P.v P.vertex _ (active_independent P hd h hg)
  intro j l hj hl aj al ev
  obtain ⟨hi,_,pj,sj,ej⟩ := active_facts P hj hg aj
  obtain ⟨_,_,pl,sl,el⟩ := active_facts P hl hg al
  rw [← ev] at pl sl el
  by_cases hne : j = l
  · exact hne
  · have := no_shared_machine h hi hj hl hne pj pl
    omega

theorem job_area (P : Pattern p edge m V R Q d) {s : Matrix} {C j : Nat}
    (hd : 8 ≤ d) (h : Fits p s m C) (hj : j < m) (deadline : 16*C ≤ d*Q) :
    Q < 2 * total (fun g => total (fun t => wt P s g t j) (2*C)) R := by
  have vi := P.vertex j hj
  have range := P.groups j hj
  have fin : ∀ k, k ≤ P.last j → z P s j k + P.x j ≤ C := by
    intro k hk
    have hc := h.1 _ j (P.index (P.first j+k) (P.v j) (by omega) vi) hj
    rw [P.principal j k hj hk] at hc
    exact hc
  have seq : ∀ k, k < P.last j → z P s j k + P.x j ≤ z P s j (k+1) := by
    intro k hk
    have ord := P.order (P.first j+k) _ _ (by omega) vi vi
    have r := h.2.1 _ _ j ord (P.index _ _ (by omega) vi) hj
    rw [P.principal j k hj (by omega)] at r
    exact r
  have goodTotal := more_than_half hd (P.positive _ hj) (P.many _ hj)
    (P.workload _ hj) (fin _ (Nat.le_refl _)) seq deadline
  refine Nat.lt_of_lt_of_le goodTotal (Nat.mul_le_mul_left 2 ?_)
  apply Nat.le_trans _ (subrange _ (a:=P.first j) (n:=P.last j) (by omega))
  apply tot_le
  intro k hk
  by_cases gd : good (z P s j) (P.x j) d k
  · have cp := fin k (by omega)
    unfold goodWork
    rw [yes gd, Nat.one_mul]
    apply Nat.le_trans _ (subrange _ (a:=2*z P s j k) (n:=P.x j) (by omega))
    refine Nat.le_trans (Nat.le_of_eq (show P.x j = total (fun _ => 1) (P.x j) by
      rw [tot_const, Nat.mul_one])) ?_
    apply tot_le
    intro b hb
    apply Nat.le_of_eq
    symm
    apply yes
    unfold Active
    dsimp only
    rw [Nat.add_sub_cancel_left]
    exact ⟨by omega, hk, gd, by omega, by omega⟩
  · unfold goodWork
    rw [no gd, Nat.zero_mul]
    exact Nat.zero_le _

theorem tot_gt {n a : Nat} {f : Nat → Nat} (pos : 0 < n)
    (h : ∀ i, i < n → a < f i) : n*a < total f n := by
  have hh := tot_le (f:=fun _ => a+1) (g:=f) (n:=n) (fun i hi => h i hi)
  rw [tot_const, Nat.mul_succ] at hh
  omega

/-- The NO direction of Lemma 4, for every instance with the indicated
incidences, lengths and order. T need not be an integer, since the
threshold is cross-multiplied. -/
theorem lemma4 (P : Pattern p edge m V R Q d) (hd : 8 ≤ d)
    (hm : m = V*R) (pos : 0 < m) (small : Small edge V d)
    {C : Nat} (deadline : 16*C ≤ d*Q) : ¬ Sched p m C := by
  rintro ⟨s,h⟩
  let byJob := fun j g => total (fun t => wt P s g t j) (2*C)
  let byTime := fun g => total (fun t => total (wt P s g t) m) (2*C)
  have lo : m*Q < total (fun j => 2 * total (byJob j) R) m :=
    tot_gt pos (fun j hj => job_area P hd h hj deadline)
  rw [tot_mul, sum_swap byJob] at lo
  have sw : total (fun g => total (fun j => byJob j g) m) R = total byTime R := by
    apply tot_eq
    intro g _
    exact sum_swap (fun j t => wt P s g t j) m (2*C)
  rw [sw] at lo
  have hi : d * total byTime R ≤ R * (2*C * (2*V)) := by
    rw [← tot_mul, ← tot_const (2*C * (2*V)) R]
    apply tot_le
    intro g hg
    unfold byTime
    rw [← tot_mul, ← tot_const (2*V) (2*C)]
    apply tot_le
    intro t _
    exact frame P hd h hg small
  have bad := Nat.mul_lt_mul_of_pos_left lo (show 0 < d by omega)
  rw [Nat.mul_left_comm d 2] at bad
  have lim := Nat.mul_le_mul_left m deadline
  rw [Nat.mul_left_comm m d, Nat.mul_left_comm m 16] at lim
  have ident : R * (2*C * (2*V)) = 4 * (m*C) := by
    rw [hm, show (4:Nat) = 2*2 from rfl]
    ac_rfl
  omega

end FlowShop.Independent
