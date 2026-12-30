import Std

/- Finite lemmas for the positive-processing-time reduction, Sections 4--8.
   Time labels are natural numbers. Every interval is half open. -/
namespace FlowPositive

/- The compressed clock. A successor of an operation of duration W*q+1
   starts at least q labels later. q = 0 covers a unit operation. -/
theorem scaled_step {W q x y : Nat} (hw : 0 < W) (h : x + (W * q + 1) ≤ y) :
    x / W + q ≤ y / W := by
  apply (Nat.le_div_iff_mul_le hw).2
  rw [Nat.add_mul, Nat.mul_comm q W]
  have hb := Nat.div_mul_le_self x W
  omega

theorem processing_bound {n m q : Nat} (hn : n ≤ m) (hq : q ≤ m) :
    (n*m+1)*q+1 ≤ (m*m+1)*m+1 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_right m hn) 1) hq) 1

/-- For a path in the job and machine order DAG, each edge respects occupancy
    labels. Bound the sum of the scaled processing times on this path. -/
def Fits (T : Nat) : Nat → List (Nat × Nat) → Prop
  | t, [] => t ≤ T
  | t, (u,q) :: xs => t ≤ u ∧ Fits T (u+q) xs

def cost (W : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (_,q) :: xs => W*q + 1 + cost W xs

theorem path_cost (W T t : Nat) (xs : List (Nat × Nat)) (h : Fits T t xs) :
    W*t + cost W xs ≤ W*T + xs.length := by
  induction xs generalizing t with
  | nil =>
    simp only [Fits] at h
    simpa [cost] using Nat.mul_le_mul_left W h
  | cons x xs ih =>
    rcases x with ⟨u,q⟩
    simp only [Fits] at h
    have hc := ih (u+q) h.2
    rw [Nat.mul_add] at hc
    have ht := Nat.mul_le_mul_left W h.1
    simp only [cost, List.length_cons]
    omega

theorem path_bound {W R L n m : Nat} {xs : List (Nat × Nat)}
    (h : Fits (R*L) 0 xs) (hlen : xs.length ≤ n*m) :
    cost W xs ≤ W*R*L + n*m := by
  have h' := path_cost W (R*L) 0 xs h
  rw [Nat.mul_zero, Nat.zero_add, ← Nat.mul_assoc] at h'
  omega

structure Record where
  u : Nat
  e : Nat

def Intersects (s : Record) (q : Nat) (b : Record) (Q : Nat) : Prop :=
  s.u < b.u + Q ∧ b.u < s.u + q

/- s is the record of the earlier (shorter) machine. The same job performs a
   unit visit at label v on the later machine occupied by b. The disjunction
   follows from ordering the two strictly positive operations. -/
theorem forced_wait {s b : Record} {q Q v : Nat}
    (successor : s.u + q ≤ v) (machine : v ≤ b.u ∨ b.u + Q ≤ v)
    (exitAfter : v ≤ s.e) (hit : Intersects s q b Q) :
    b.u + Q ≤ s.e := by
  unfold Intersects at hit
  omega

theorem forced_wait_scaled {W q Q x y v e : Nat}
    (hw : 0 < W) (successor : x + (W*q+1) ≤ v)
    (machine : v+1 ≤ y ∨ y+(W*Q+1) ≤ v) (exitAfter : v+1 ≤ e)
    (hit : y/W < x/W + q) : y/W + Q ≤ e/W := by
  have hx := scaled_step hw successor
  have he : v/W ≤ e/W := (Nat.le_div_iff_mul_le hw).2 (Nat.le_trans (Nat.div_mul_le_self v W) (by omega))
  rcases machine with before | after
  · have h' : v/W ≤ y/W := (Nat.le_div_iff_mul_le hw).2 (Nat.le_trans (Nat.div_mul_le_self v W) (by omega))
    omega
  · exact Nat.le_trans (scaled_step hw after) he

theorem no_second_overlap {s s' b : Record} {q Q : Nat}
    (h : b.u + Q ≤ s.e) (ord : s.e ≤ s'.u) :
    ¬ Intersects s' q b Q := by
  unfold Intersects
  omega

/- Integer lengths of unions, restricted to the first d slots. -/
abbrev Mask := Nat → Bool
def join (f g : Mask) : Mask := fun t => f t || g t
def meet (f g : Mask) : Mask := fun t => f t && g t
def span (u q : Nat) : Mask := fun t => decide (u ≤ t ∧ t < u+q)

def mass (f : Mask) : Nat → Nat
  | 0 => 0
  | d+1 => mass f d + (if f d then 1 else 0)

theorem mass_bound (f : Mask) (d : Nat) : mass f d ≤ d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    rw [mass]
    split <;> omega

theorem mass_mono {f g : Mask} (d : Nat)
    (h : ∀ t, f t = true → g t = true) : mass f d ≤ mass g d := by
  induction d with
  | zero => exact Nat.le_refl 0
  | succ d ih =>
    simp only [mass]
    have hs := h d
    cases hf : f d <;> cases hg : g d <;> simp_all <;> omega

theorem mass_zero (d : Nat) : mass (fun _ => false) d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [mass, ih]

theorem mass_identity (f g : Mask) (d : Nat) :
    mass (join f g) d + mass (meet f g) d = mass f d + mass g d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [mass]
    cases h : f d <;> cases k : g d <;> simp [join, meet,h,k] at * <;> omega

theorem mass_subadd (f g : Mask) (d : Nat) :
    mass (join f g) d ≤ mass f d + mass g d := by
  have := mass_identity f g d
  omega

theorem mass_span (u q d : Nat) : mass (span u q) d = min d (u+q) - u := by
  induction d with
  | zero => simp [mass]
  | succ d ih =>
    rw [mass, ih]
    simp only [span, decide_eq_true_eq]
    split <;> omega

theorem meet_span (d u q : Nat) (f : Mask) :
    mass (meet (span u q) f) d ≤ q := by
  have h : mass (meet (span u q) f) d ≤ mass (span u q) d :=
    mass_mono d (fun t ht => (Bool.and_eq_true _ _ |>.mp ht).1)
  rw [mass_span] at h
  omega

theorem meet_distrib (f g k : Mask) :
    meet (join f g) k = join (meet f k) (meet g k) := by
  funext i
  cases a : f i <;> cases b : g i <;> simp [join,meet,a,b]

theorem meet_swap (f g : Mask) : meet f g = meet g f := by
  funext i
  exact Bool.and_comm _ _

def cover (q : Nat) : List Record → Mask
  | [] => fun _ => false
  | r :: rs => join (span r.u q) (cover q rs)

theorem cover_iff (rs : List Record) (q t : Nat) :
    cover q rs t = true ↔ ∃ r ∈ rs, r.u ≤ t ∧ t < r.u + q := by
  induction rs with
  | nil => simp [cover]
  | cons r rs ih => simp [cover,join,span,ih]

def Ordered : List Record → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, r.e ≤ s.u) ∧ Ordered rs

theorem mass_none {f : Mask} (d : Nat) (h : ∀ t, f t = true → False) :
    mass f d = 0 := by
  have hh := mass_mono (f := f) (g := fun _ => false) d
    (fun t ht => False.elim (h t ht))
  rw [mass_zero] at hh
  omega

theorem cover_length (q D : Nat) (rs : List Record) (ord : Ordered rs)
    (fits : ∀ r ∈ rs, r.u + q ≤ r.e ∧ r.e ≤ D) :
    mass (cover q rs) D = rs.length * q := by
  induction rs with
  | nil => simp [cover, mass_zero]
  | cons r rs ih =>
    have hr := fits r (by simp)
    have ih' := ih ord.2 (fun s hs => fits s (List.mem_cons_of_mem _ hs))
    have hm : mass (meet (span r.u q) (cover q rs)) D = 0 := by
      apply mass_none
      intro i hi
      simp only [meet, Bool.and_eq_true, span, decide_eq_true_eq, cover_iff] at hi
      obtain ⟨⟨_,hi⟩,s,hs,hlo,_⟩ := hi
      have := ord.1 s hs
      omega
    have h := mass_identity (span r.u q) (cover q rs) D
    rw [hm, ih', mass_span] at h
    rw [cover, List.length_cons, Nat.succ_mul]
    omega

/- In one group at most one record of a fixed shorter level can meet a
   fixed longer operation. We bound the total intersection directly. -/
theorem one_level_overlap (q Q D : Nat) (rs : List Record) (b : Record)
    (ord : Ordered rs)
    (waited : ∀ s ∈ rs, Intersects s q b Q → b.u + Q ≤ s.e) :
    mass (meet (cover q rs) (span b.u Q)) D ≤ q := by
  induction rs with
  | nil =>
    change mass (fun _ => false) D ≤ q
    simp [mass_zero]
  | cons s rs ih =>
    rw [cover, meet_distrib]
    apply Nat.le_trans (mass_subadd _ _ D)
    by_cases h : Intersects s q b Q
    · have endBound := waited s (by simp) h
      have emptyTail : mass (meet (cover q rs) (span b.u Q)) D = 0 := by
        apply mass_none
        intro t ht
        simp only [meet, Bool.and_eq_true, span, decide_eq_true_eq, cover_iff] at ht
        obtain ⟨⟨s',hs',hlo,_⟩,_,hu⟩ := ht
        have := ord.1 s' hs'
        omega
      rw [emptyTail, Nat.add_zero]
      exact meet_span _ _ _ _
    · have emptyHead : mass (meet (span s.u q) (span b.u Q)) D = 0 := by
        apply mass_none
        intro t ht
        simp only [meet, Bool.and_eq_true, span, decide_eq_true_eq] at ht
        unfold Intersects at h
        omega
      rw [emptyHead, Nat.zero_add]
      exact ih ord.2 (fun a ha => waited a (List.mem_cons_of_mem _ ha))

structure Block where
  q : Nat
  rs : List Record

def unionM : List Block → Mask
  | [] => fun _ => false
  | b :: bs => join (cover b.q b.rs) (unionM bs)

def work : List Block → Nat
  | [] => 0
  | b :: bs => b.rs.length * b.q + work bs

def lengths : List Block → Nat
  | [] => 0
  | b :: bs => b.q + lengths bs

def Visits (s : Record) (q : Nat) (b : Record) (Q : Nat) :=
  ∃ v, s.u+q ≤ v ∧ (v ≤ b.u ∨ b.u+Q ≤ v) ∧ v ≤ s.e

def Valid (D : Nat) (b : Block) :=
  Ordered b.rs ∧ ∀ s ∈ b.rs, s.u+b.q ≤ s.e ∧ s.e ≤ D

def Chains : List Block → Prop
  | [] => True
  | b :: bs => (∀ c ∈ bs, 4*c.q ≤ b.q ∧
      ∀ s ∈ c.rs, ∀ r ∈ b.rs, Visits s c.q r b.q) ∧ Chains bs

theorem geometric {bs : List Block} {Q : Nat} (h : Chains bs)
    (hQ : ∀ b ∈ bs, 4*b.q ≤ Q) : 3 * lengths bs ≤ Q := by
  induction bs generalizing Q with
  | nil => simp [lengths]
  | cons b bs ih =>
    have h' := ih (Q:=b.q) h.2 (fun c hc => (h.1 c hc).1)
    have hb := hQ b (by simp)
    rw [lengths]
    omega

theorem all_overlap {Q D : Nat} {r : Record} {bs : List Block}
    (valid : ∀ b ∈ bs, Valid D b)
    (vis : ∀ c ∈ bs, ∀ s ∈ c.rs, Visits s c.q r Q) :
    mass (meet (unionM bs) (span r.u Q)) D ≤ lengths bs := by
  induction bs with
  | nil =>
    change mass (fun _ => false) D ≤ 0
    simp [mass_zero]
  | cons b bs ih =>
    have h := one_level_overlap b.q Q D b.rs r (valid b (by simp)).1
      (fun s hs hit => by
        obtain ⟨v,h₁,h₂,h₃⟩ := vis b (by simp) s hs
        exact forced_wait h₁ h₂ h₃ hit)
    have h' := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
      (fun c hc => vis c (List.mem_cons_of_mem _ hc))
    rw [unionM, lengths, meet_distrib]
    exact Nat.le_trans (mass_subadd _ _ D) (Nat.add_le_add h h')

theorem block_overlap {Q D : Nat} {rs : List Record} {bs : List Block}
    (valid : ∀ b ∈ bs, Valid D b)
    (vis : ∀ c ∈ bs, ∀ s ∈ c.rs, ∀ r ∈ rs, Visits s c.q r Q) :
    mass (meet (cover Q rs) (unionM bs)) D ≤ rs.length * lengths bs := by
  induction rs with
  | nil =>
    change mass (fun _ => false) D ≤ 0 * lengths bs
    simp [mass_zero]
  | cons r rs ih =>
    have h := all_overlap (r:=r) (Q:=Q) valid
      (fun c hc s hs => vis c hc s hs r (by simp))
    have h' := ih (fun c hc s hs z hz => vis c hc s hs z (List.mem_cons_of_mem _ hz))
    rw [cover, meet_distrib, List.length_cons, Nat.succ_mul]
    apply Nat.le_trans (mass_subadd _ _ D)
    rw [meet_swap (span r.u Q)]
    omega

/-- Section 4.3, capacity. A group occupies at least two thirds of the sum
    of its nominal processing times. This includes all cross-level overlaps. -/
theorem union_capacity {D : Nat} {bs : List Block}
    (valid : ∀ b ∈ bs, Valid D b) (h : Chains bs) :
    2 * work bs ≤ 3 * mass (unionM bs) D := by
  induction bs with
  | nil => simp [work]
  | cons b bs ih =>
    have vb := valid b (by simp)
    have vs : ∀ c ∈ bs, Valid D c := fun c hc => valid c (List.mem_cons_of_mem _ hc)
    have ih' := ih vs h.2
    have geom := geometric (Q:=b.q) h.2 (fun c hc => (h.1 c hc).1)
    have hg := Nat.mul_le_mul_left b.rs.length geom
    rw [Nat.mul_left_comm b.rs.length 3] at hg
    have hlen := cover_length b.q D b.rs vb.1 vb.2
    have hcross := block_overlap (Q:=b.q) (rs:=b.rs) vs (fun c hc => (h.1 c hc).2)
    have hu := mass_identity (cover b.q b.rs) (unionM bs) D
    rw [unionM,work]
    omega

theorem window_capacity {u d : Nat} {bs : List Block}
    (valid : ∀ b ∈ bs, Valid (u+d) b) (h : Chains bs)
    (start : ∀ b ∈ bs, ∀ r ∈ b.rs, u ≤ r.u) :
    2 * work bs ≤ 3 * d := by
  have hu := union_capacity valid h
  have subset : ∀ t, unionM bs t = true → span u d t = true := by
    intro t ht
    clear hu h
    induction bs with
    | nil => simp [unionM] at ht
    | cons b bs ih =>
      simp only [unionM,join,Bool.or_eq_true,cover_iff] at ht
      rcases ht with ⟨r,hr,h₁,h₂⟩ | ht
      · have hv := (valid b (by simp)).2 r hr
        have hs := start b (by simp) r hr
        simp only [span,decide_eq_true_eq]
        omega
      · exact ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
          (fun c hc => start c (List.mem_cons_of_mem _ hc)) ht
  have hm := mass_mono (u+d) subset
  rw [mass_span] at hm
  omega

/- The earliest departure map from the finite list of records at one group. -/
def earliest (D t : Nat) : List Record → Nat
  | [] => D+1
  | r :: rs =>
    if t ≤ r.u then min r.e (earliest D t rs) else earliest D t rs

theorem earliest_le {D t : Nat} {rs : List Record} {r : Record}
    (mem : r ∈ rs) (ok : t ≤ r.u) : earliest D t rs ≤ r.e := by
  induction rs with
  | nil => simp at mem
  | cons s ss ih =>
    rw [earliest]
    rcases List.mem_cons.mp mem with he | hx
    · subst s
      simp [ok]
      omega
    · have := ih hx
      split <;> omega

theorem earliest_attained {D t : Nat} {rs : List Record}
    (h : earliest D t rs ≤ D) :
    ∃ r ∈ rs, t ≤ r.u ∧ r.e = earliest D t rs := by
  induction rs with
  | nil => simp [earliest] at h; omega
  | cons s ss ih =>
    rw [earliest] at h ⊢
    split at h
    · rename_i hs
      rw [if_pos hs]
      by_cases he : s.e ≤ earliest D t ss
      · exact ⟨s, by simp, hs, (Nat.min_eq_left he).symm⟩
      · obtain ⟨r,hr,hu,hv⟩ := ih (by omega)
        exact ⟨r,List.mem_cons_of_mem _ hr,hu,by omega⟩
    · rename_i hs
      rw [if_neg hs]
      obtain ⟨r,hr,hu,hv⟩ := ih h
      exact ⟨r,List.mem_cons_of_mem _ hr,hu,hv⟩

theorem earliest_cap (D t : Nat) (rs : List Record) : earliest D t rs ≤ D+1 := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih => rw [earliest]; split <;> omega

theorem earliest_mono {D s t : Nat} (rs : List Record) (hst : s ≤ t) :
    earliest D s rs ≤ earliest D t rs := by
  by_cases h : earliest D t rs ≤ D
  · obtain ⟨r,hr,h₁,h₂⟩ := earliest_attained h
    rw [← h₂]
    exact earliest_le hr (Nat.le_trans hst h₁)
  · have := earliest_cap D s rs
    omega

theorem earliest_advance {D t q : Nat} {rs : List Record}
    (fits : ∀ r ∈ rs, r.u + q ≤ r.e) :
    min (D+1) (t+q) ≤ earliest D t rs := by
  by_cases h : earliest D t rs ≤ D
  · obtain ⟨r,hr,h₁,h₂⟩ := earliest_attained h
    have := fits r hr
    omega
  · omega

def run (f : Nat → Nat) : Nat → Nat → Nat
  | 0, t => t
  | n+1, t => run f n (f t)

theorem run_advance {D q : Nat} {f : Nat → Nat}
    (adv : ∀ t, min (D+1) (t+q) ≤ f t) (n t : Nat) :
    min (D+1) (t+n*q) ≤ run f n t := by
  induction n generalizing t with
  | zero => simp [run]; omega
  | succ n ih =>
    have h := ih (f t)
    have := adv t
    rw [run,Nat.succ_mul]
    omega

def first (D : Nat) (rs : List Record) (t : Nat) := earliest D t rs

/-- A successful repeated traversal through groups of the same type yields
    a disjoint chain of records at any one of these groups. -/
theorem traversal {D t c q n : Nat} {rs : List Record}
    (fits : ∀ r ∈ rs, r.u+q ≤ r.e)
    (hc : c ≤ D) (win : run (first D rs) n t ≤ c) :
    ∃ xs : List Record, xs.length = n ∧ Ordered xs ∧
      ∀ r ∈ xs, r ∈ rs ∧ t ≤ r.u ∧ r.e ≤ c := by
  induction n generalizing t with
  | zero => exact ⟨[],rfl,True.intro,by simp⟩
  | succ n ih =>
    rw [run] at win
    have h := run_advance (D:=D) (q:=q) (f:=first D rs)
      (fun _ => earliest_advance fits) n (first D rs t)
    have he : earliest D t rs ≤ D := by change first D rs t ≤ D; omega
    obtain ⟨r,hr,hu,hv⟩ := earliest_attained he
    change r.e = first D rs t at hv
    have hfit := fits r hr
    obtain ⟨xs,len,ord,mem⟩ := ih win
    refine ⟨r :: xs, by simp [len], ⟨?_,ord⟩,?_⟩
    · intro s hs
      have := mem s hs
      omega
    · intro s hs
      rcases List.mem_cons.mp hs with h' | hs'
      · subst s
        exact ⟨hr,hu,by omega⟩
      · obtain ⟨a,b,e⟩ := mem s hs'
        exact ⟨a,by omega,e⟩

/-- If an actual job supplies the successive records, its last departure is
    no earlier than the result of applying the earliest-departure maps. -/
theorem actual_path {D t c : Nat} {rs xs : List Record}
    (ord : Ordered xs)
    (mem : ∀ r ∈ xs, r ∈ rs ∧ t ≤ r.u ∧ r.e ≤ c)
    (tc : t ≤ c) : run (first D rs) xs.length t ≤ c := by
  induction xs generalizing t with
  | nil => exact tc
  | cons r xs ih =>
    obtain ⟨hr,hu,hv⟩ := mem r (by simp)
    have h : first D rs t ≤ r.e := earliest_le hr hu
    rw [List.length_cons, run]
    apply ih ord.2 _ (Nat.le_trans h hv)
    intro s hs
    have hs' := mem s (List.mem_cons_of_mem _ hs)
    exact ⟨hs'.1, Nat.le_trans h (ord.1 s hs), hs'.2.2⟩

structure Level where
  q : Nat
  n : Nat
  rs : List Record

def Good (R : Nat) : List Level → Prop
  | [] => True
  | a :: ls =>
    a.n*a.q = R ∧ (∀ r ∈ a.rs, r.u+a.q ≤ r.e) ∧
    (∀ c ∈ ls, 4*c.q ≤ a.q ∧ ∀ s ∈ c.rs, ∀ r ∈ a.rs, Visits s c.q r a.q) ∧ Good R ls

def Represents (b : Block) (a : Level) :=
  b.q = a.q ∧ ∀ r ∈ b.rs, r ∈ a.rs

def arrival (D t : Nat) (a : Level) := run (first D a.rs) a.n t

theorem select_blocks {D t d R : Nat} {ls : List Level} (h : Good R ls)
    (hc : t+d ≤ D) (win : ∀ a ∈ ls, arrival D t a ≤ t+d) :
    ∃ bs, Chains bs ∧ work bs = ls.length * R ∧
      (∀ b ∈ bs, Valid (t+d) b) ∧ (∀ b ∈ bs, ∀ r ∈ b.rs, t ≤ r.u) ∧
      ∀ b ∈ bs, ∃ a ∈ ls, Represents b a := by
  induction ls with
  | nil => exact ⟨[],True.intro,by simp [work],by simp,by simp,by simp⟩
  | cons a ls ih =>
    obtain ⟨bs,chain,w,hv,hs,rep⟩ := ih h.2.2.2
      (fun k hk => win k (List.mem_cons_of_mem _ hk))
    obtain ⟨rs,len,ord,good⟩ := traversal h.2.1 hc (win a (by simp))
    let b : Block := ⟨a.q,rs⟩
    refine ⟨b :: bs,⟨?_,chain⟩,?_,?_,?_,?_⟩
    · intro c hcb
      obtain ⟨k,hk,hq,hinc⟩ := rep c hcb
      obtain ⟨hq',links⟩ := h.2.2.1 k hk
      change 4*c.q ≤ a.q ∧ ∀ s ∈ c.rs, ∀ r ∈ rs, Visits s c.q r a.q
      rw [hq]
      exact ⟨hq',fun s h₁ r h₂ => links s (hinc s h₁) r (good r h₂).1⟩
    · simp only [work,b,w,len,List.length_cons,Nat.succ_mul,h.1]
      omega
    · intro c hc'
      rcases List.mem_cons.mp hc' with h' | h'
      · subst c
        exact ⟨ord,fun r hr => ⟨h.2.1 r (good r hr).1, (good r hr).2.2⟩⟩
      · exact hv c h'
    · intro c hc'
      rcases List.mem_cons.mp hc' with h' | h'
      · subst c
        exact fun r hr => (good r hr).2.1
      · exact hs c h'
    · intro c hc'
      rcases List.mem_cons.mp hc' with h' | h'
      · subst c
        exact ⟨a,by simp,rfl,fun r hr => (good r hr).1⟩
      · obtain ⟨k,hk,rep'⟩ := rep c h'
        exact ⟨k,List.mem_cons_of_mem _ hk,rep'⟩

/-- Lemma 10, lines 1567--1576. The rows of one representative group are
    ordered from longest to shortest. This deduction does not use Lemma 6. -/
theorem missed_level {D t d R : Nat} {ls : List Level}
    (h : Good R ls) (hc : t+d ≤ D) (short : 3*d < 2*(ls.length*R)) :
    ∃ a ∈ ls, t+d < arrival D t a := by
  apply Classical.byContradiction
  intro hno
  have win : ∀ a ∈ ls, arrival D t a ≤ t+d := by
    intro a ha
    exact Nat.le_of_not_lt (fun h' => hno ⟨a,ha,h'⟩)
  obtain ⟨bs,chain,w,hv,hs,_⟩ := select_blocks h hc win
  have cap := window_capacity hv chain hs
  omega

theorem missed_in_64th {D t R : Nat} {ls : List Level}
    (h : Good R ls) (hc : t + ls.length*R/64 ≤ D) (nonempty : 0 < ls.length*R) :
    ∃ a ∈ ls, t + ls.length*R/64 < arrival D t a :=
  missed_level h hc (by omega)

/- Coarsening and the row-selection recurrence in Section 4. -/
def coarse (U d z : Nat) := if z ≤ U*d then z/U else d+1

theorem coarse_info {U d z t : Nat} (hu : 0 < U)
    (hz : min (U*d+1) (U*t + 2*U) ≤ z) :
    coarse U d z ≤ d+1 ∧ (coarse U d z ≤ d → t+2 ≤ coarse U d z) ∧
      (coarse U d z = d+1 ↔ U*d < z) := by
  unfold coarse
  split
  · rename_i h
    have h₁ : z/U ≤ d := by
      have hq : z/U < d+1 := by
        apply (Nat.div_lt_iff_lt_mul hu).2
        rw [Nat.succ_mul, Nat.mul_comm d U]
        omega
      omega
    have h₂ : t+2 ≤ z/U := by
      apply (Nat.le_div_iff_mul_le hu).2
      rw [Nat.add_mul, Nat.mul_comm t U]
      omega
    omega
  · omega

theorem coarse_lift {U d z t : Nat} (hu : 0 < U) (ht : t ≤ d)
    (ok : coarse U d z ≤ t) : z ≤ min (U*(t+1)) (U*d) := by
  unfold coarse at ok
  split at ok
  · have h : z/U < t+1 := by omega
    have h' := (Nat.div_lt_iff_lt_mul hu).1 h
    rw [Nat.mul_comm (t+1) U] at h'
    omega
  · omega

def prefer (high : Bool) (x y : Nat) := if high then x ≤ y else y ≤ x

def better (high : Bool) (x y : Nat) := if high then decide (x ≤ y) else decide (y ≤ x)

/-- An extremizer in the closed interval [s,s+k], maximizing if high. -/
def pick (high : Bool) (p : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => s
  | k+1 =>
    let i := pick high p s k
    if better high (p i) (p (s+k+1))
    then s+k+1 else i

theorem pick_spec (high : Bool) (p : Nat → Nat) (s k : Nat) :
    s ≤ pick high p s k ∧ pick high p s k ≤ s+k ∧
    ∀ i, s ≤ i → i ≤ s+k → prefer high (p i) (p (pick high p s k)) := by
  induction k with
  | zero =>
    refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
    intro i h h'
    rw [show i = s by omega]
    cases high <;> simp [prefer,pick]
  | succ k ih =>
    obtain ⟨hl,hr,hp⟩ := ih
    rw [pick]
    split
    · rename_i h
      refine ⟨by omega,by omega,?_⟩
      intro i hi hj
      by_cases eq : i = s+k+1
      · subst i; cases high <;> simp [prefer]
      · have old := hp i hi (by omega)
        cases high <;> simp [prefer,better] at old h ⊢ <;> omega
    · rename_i h
      refine ⟨hl,by omega,?_⟩
      intro i hi hj
      by_cases eq : i = s+k+1
      · subst i; cases high <;> simp [prefer,better] at h ⊢ <;> omega
      · exact hp i hi (by omega)

def Extremum (high : Bool) (p : Nat → Nat) (s d : Nat) :=
  pick high p s (d-s)

theorem extremum_spec (high : Bool) (p : Nat → Nat) {s d : Nat} (hs : s ≤ d) :
    s ≤ Extremum high p s d ∧ Extremum high p s d ≤ d ∧
    ∀ i, s ≤ i → i ≤ d → prefer high (p i) (p (Extremum high p s d)) := by
  unfold Extremum
  have h := pick_spec high p s (d-s)
  rwa [Nat.add_sub_of_le hs] at h

abbrev Rows := Nat → Nat → Nat
def GoodRows (d : Nat) (Z : Rows) :=
  ∀ t, t ≤ d → ∀ g, t ≤ g → g ≤ d → t < Z g t ∧ Z g t ≤ d+1

def score (Z : Rows) (t g : Nat) := if g < Z g t then Z g t else 0
def row (d : Nat) (Z : Rows) (t : Nat) := Extremum true (score Z t) t d
def rowMax (d : Nat) (Z : Rows) (t : Nat) :=
  if t ≤ d then score Z t (row d Z t) else d+1
def timeMap (d : Nat) (Z : Rows) (t : Nat) :=
  if t ≤ d then rowMax d Z (Extremum false (rowMax d Z) t d) else d+1

theorem row_spec {d t : Nat} {Z : Rows} (h : GoodRows d Z) (ht : t ≤ d) :
    t ≤ row d Z t ∧ row d Z t ≤ d ∧ row d Z t < rowMax d Z t ∧
    rowMax d Z t = Z (row d Z t) t ∧ rowMax d Z t ≤ d+1 ∧
    ∀ g, t ≤ g → g ≤ d → g < Z g t → Z g t ≤ rowMax d Z t := by
  obtain ⟨hl,hr,hh⟩ := extremum_spec true (score Z t) ht
  change t ≤ row d Z t at hl
  change row d Z t ≤ d at hr
  have good := h t ht t (Nat.le_refl _) ht
  have pos : score Z t t ≤ score Z t (row d Z t) := hh t (Nat.le_refl _) ht
  have eligible : row d Z t < Z (row d Z t) t := by
    apply Nat.lt_of_not_ge
    intro contra
    simp [score,good.1,Nat.not_lt.mpr contra] at pos
    omega
  have val : rowMax d Z t = Z (row d Z t) t := by simp [rowMax,ht,score,eligible]
  refine ⟨hl,hr,by rw [val]; exact eligible,val,by rw [val]; exact (h t ht _ hl hr).2,?_⟩
  intro g hg hd ok
  have h' : score Z t g ≤ score Z t (row d Z t) := hh g hg hd
  simpa [rowMax,ht,score,ok] using h'

theorem suffix_spec {d s : Nat} {Z : Rows} (hs : s ≤ d) :
    (∃ u, s ≤ u ∧ u ≤ d ∧ timeMap d Z s = rowMax d Z u) ∧
    ∀ u, s ≤ u → u ≤ d → timeMap d Z s ≤ rowMax d Z u := by
  obtain ⟨hl,hr,hp⟩ := extremum_spec false (rowMax d Z) hs
  simp only [timeMap,if_pos hs]
  exact ⟨⟨_,hl,hr,rfl⟩,hp⟩

theorem timeMap_info {d : Nat} {Z : Rows} (h : GoodRows d Z) (s : Nat) :
    min (d+1) (s+1) ≤ timeMap d Z s ∧ timeMap d Z s ≤ rowMax d Z s ∧
    rowMax d Z s ≤ d+1 := by
  by_cases hs : s ≤ d
  · obtain ⟨⟨u,hu,hd,he⟩,low⟩ := suffix_spec (Z:=Z) hs
    obtain ⟨hl,_,hr,_⟩ := row_spec h hd
    exact ⟨by omega,low s (Nat.le_refl _) hs,(row_spec h hs).2.2.2.2.1⟩
  · simp [timeMap,rowMax,hs]
    omega

theorem timeMap_mono {d s t : Nat} {Z : Rows} (h : GoodRows d Z) (hst : s ≤ t) :
    timeMap d Z s ≤ timeMap d Z t := by
  by_cases ht : t ≤ d
  · obtain ⟨u,hu,hd,he⟩ := (suffix_spec (Z:=Z) ht).1
    rw [he]
    exact (suffix_spec (Nat.le_trans hst ht)).2 _ (Nat.le_trans hst hu) hd
  · have := timeMap_info h s
    have e : timeMap d Z t = d+1 := by simp [timeMap,ht]
    omega

/-- Every row in the retained subwindow [u,F(s)) succeeds therein. -/
theorem retained_subwindow {d s t : Nat} {Z : Rows} (h : GoodRows d Z)
    (ht : t ≤ d) (ok : timeMap d Z s ≤ t) :
    ∃ u, s ≤ u ∧ u < timeMap d Z s ∧
      ∀ g, u ≤ g → g < timeMap d Z s → Z g u ≤ timeMap d Z s := by
  have bound := timeMap_info h s
  obtain ⟨u,hu,hd,he⟩ := (suffix_spec (Z:=Z) (show s ≤ d by omega)).1
  obtain ⟨hl,_,hr,_,_,upper⟩ := row_spec h hd
  refine ⟨u,hu,by omega,?_⟩
  intro g hg hg'
  by_cases hv : g < Z g u
  · rw [he]; exact upper g hg (by omega) hv
  · omega

/- Composition, including replacement of an entire segment by a finer one. -/
def applyMaps : List (Nat → Nat) → Nat → Nat
  | [], t => t
  | f :: fs, t => applyMaps fs (f t)

theorem compose_compare {α : Type} (f g : α → Nat → Nat) (xs : List α)
    (step : ∀ x ∈ xs, ∀ s t, s ≤ t → f x s ≤ g x t) {s t : Nat} (hst : s ≤ t) :
    applyMaps (xs.map f) s ≤ applyMaps (xs.map g) t := by
  induction xs generalizing s t with
  | nil => exact hst
  | cons x xs ih =>
    exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) (step x (by simp) s t hst)

theorem row_composition {d : Nat} {zs : List Rows} (hz : ∀ z ∈ zs, GoodRows d z)
    (s : Nat) :
    applyMaps (zs.map (timeMap d)) s ≤ applyMaps (zs.map (rowMax d)) s :=
  compose_compare (timeMap d) (rowMax d) zs
    (fun z h _ t he => Nat.le_trans (timeMap_mono (hz z h) he) (timeMap_info (hz z h) t).2.1)
    (Nat.le_refl _)

theorem rows_increase {d s : Nat} {z z' : Rows} (hz : GoodRows d z)
    (next : rowMax d z s ≤ d) :
    row d z s < row d z' (rowMax d z s) := by
  have hs : s ≤ d := by
    by_cases h : s ≤ d
    · exact h
    · simp [rowMax,h] at next; omega
  have hl := (row_spec hz hs).2.2.1
  exact Nat.lt_of_lt_of_le hl (extremum_spec true (score z' (rowMax d z s)) next).1


def SlowAt {α : Type} (f g : α → Nat → Nat) : List α → Nat → Prop
  | [], _ => True
  | x :: xs, t => f x t ≤ g x t ∧ SlowAt f g xs (f x t)

/-- Each replacement need only dominate its parent at the parent's original
    input. The input reached after earlier replacements may be later. -/
theorem expand_bound {α : Type} {f g : α → Nat → Nat}
    {xs : List α} {s t : Nat}
    (mono : ∀ x ∈ xs, ∀ a b, a ≤ b → g x a ≤ g x b)
    (slow : SlowAt f g xs s) (hst : s ≤ t) :
    applyMaps (xs.map f) s ≤ applyMaps (xs.map g) t := by
  induction xs generalizing s t with
  | nil => exact hst
  | cons x xs ih =>
    exact ih (fun y hy => mono y (List.mem_cons_of_mem _ hy)) slow.2
      (Nat.le_trans slow.1 (mono x (by simp) s t hst))

theorem applyMaps_append (fs gs : List (Nat → Nat)) (s : Nat) :
    applyMaps (fs ++ gs) s = applyMaps gs (applyMaps fs s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => exact ih (f s)

theorem flat_blocks {α : Type} (block : α → List (Nat → Nat)) (xs : List α) (s : Nat) :
    applyMaps (xs.flatMap block) s = applyMaps (xs.map (fun x => applyMaps (block x))) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,applyMaps_append,List.map_cons,applyMaps]
    exact ih _

theorem applyMaps_mono {fs : List (Nat → Nat)}
    (mono : ∀ f ∈ fs, ∀ a b, a ≤ b → f a ≤ f b) (a b : Nat) (hab : a ≤ b) :
    applyMaps fs a ≤ applyMaps fs b := by
  induction fs generalizing a b with
  | nil => exact hab
  | cons f fs ih =>
    exact ih (fun g hg => mono g (List.mem_cons_of_mem _ hg)) _ _ (mono f (by simp) _ _ hab)

theorem expand_timeout {α : Type} (f : α → Nat → Nat)
    (block : α → List (Nat → Nat)) (xs : List α) {s D : Nat}
    (mono : ∀ x ∈ xs, ∀ g ∈ block x, ∀ a b, a ≤ b → g a ≤ g b)
    (slow : SlowAt f (fun x => applyMaps (block x)) xs s)
    (late : D < applyMaps (xs.map f) s) :
    D < applyMaps (xs.flatMap block) s := by
  rw [flat_blocks]
  exact Nat.lt_of_lt_of_le late
    (expand_bound (fun x hx => applyMaps_mono (mono x hx)) slow (Nat.le_refl _))
/- The final contradiction in Lemma 10. At each position a job traverses
   n groups of one type. Only the records of these groups are needed. -/
def Job (D : Nat) : List Level → Nat → Prop
  | [], t => t ≤ D
  | a :: xs, t =>
    ∃ (rs : List Record) (c : Nat), rs.length = a.n ∧ Ordered rs ∧
      (∀ r ∈ rs, r ∈ a.rs ∧ t ≤ r.u ∧ r.e ≤ c) ∧ t ≤ c ∧ c ≤ D ∧ Job D xs c

def Misses (D d : Nat) : List Level → Nat → Prop
  | [], _ => True
  | a :: xs, t => t+d < arrival D t a ∧ Misses D d xs (t+d)

def Chosen : List Level → List (List Level) → Prop
  | [], [] => True
  | a :: xs, rowLevels :: rest => a ∈ rowLevels ∧ Chosen xs rest
  | _, _ => False

theorem designate {D t d R : Nat} {sections : List (List Level)}
    (good : ∀ ls ∈ sections, Good R ls ∧ 3*d < 2*(ls.length*R))
    (hcap : t + sections.length*d ≤ D) :
    ∃ xs, Chosen xs sections ∧ xs.length = sections.length ∧ Misses D d xs t := by
  induction sections generalizing t with
  | nil => exact ⟨[],True.intro,rfl,True.intro⟩
  | cons ls sections ih =>
    rw [List.length_cons, Nat.succ_mul] at hcap
    obtain ⟨h,h'⟩ := good ls (by simp)
    obtain ⟨a,ha,miss⟩ := missed_level (D:=D) (t:=t) h (by omega) h'
    obtain ⟨xs,chosen,len,late⟩ := ih (t:=t+d)
      (fun ys hys => good ys (List.mem_cons_of_mem _ hys)) (by omega)
    exact ⟨a :: xs,⟨ha,chosen⟩,by simp [len],⟨miss,late⟩⟩

theorem late_job {D d t u : Nat} {xs : List Level} (ne : xs ≠ [])
    (miss : Misses D d xs t) (job : Job D xs u) (htu : t ≤ u) :
    t + xs.length * d < D := by
  induction xs generalizing t u with
  | nil => exact False.elim (ne rfl)
  | cons a xs ih =>
    obtain ⟨rs,c,len,ord,mem,uc,cd,rest⟩ := job
    have bound : arrival D t a ≤ c := by
      unfold arrival
      rw [← len]
      exact actual_path ord
        (fun r hr => ⟨(mem r hr).1,Nat.le_trans htu (mem r hr).2.1,(mem r hr).2.2⟩)
        (Nat.le_trans htu uc)
    have hc := Nat.lt_of_lt_of_le miss.1 bound
    rw [List.length_cons,Nat.succ_mul]
    by_cases hx : xs = []
    · subst xs; simp; omega
    · have := ih hx miss.2 rest (Nat.le_of_lt hc)
      omega

theorem no_designated_job {D d : Nat} {xs : List Level}
    (nonempty : xs ≠ []) (miss : Misses D d xs 0)
    (deadline : D = xs.length*d) : ¬ Job D xs 0 := by
  intro job
  have := late_job nonempty miss job (Nat.le_refl _)
  omega

theorem missed_route {d R : Nat} {sections : List (List Level)}
    (nonempty : 0 < sections.length)
    (good : ∀ ls ∈ sections, Good R ls ∧ 3*d < 2*(ls.length*R)) :
    ∃ xs, Chosen xs sections ∧ ¬ Job (sections.length*d) xs 0 := by
  obtain ⟨xs,h,len,miss⟩ := designate (D:=sections.length*d) (t:=0) good (by simp)
  refine ⟨xs,h,no_designated_job ?_ miss (by rw [len])⟩
  intro contra
  simp [contra] at len
  omega

/- One choice per section (j,v), shared by every demand. The index j starts
   at zero. The level's record set is the type of the repeated groups. -/
def selected {β : Type} (b : Nat → β → Level) : Nat → List β → List Level
  | _, [] => []
  | j, v :: vs => b j v :: selected b (j+1) vs

theorem selected_length {β : Type} (b : Nat → β → Level) (j : Nat) (vs : List β) :
    (selected b j vs).length = vs.length := by
  induction vs generalizing j with
  | nil => rfl
  | cons v vs ih => simp only [selected,List.length_cons,ih]

theorem global_designation {β : Type} {ℓ d R : Nat} (pos : 0 < ℓ)
    (sections : Nat → β → List Level)
    (good : ∀ j, j < ℓ → ∀ v, Good R (sections j v) ∧ 3*d < 2*((sections j v).length*R)) :
    ∃ b : Nat → β → Level, (∀ j, j < ℓ → ∀ v, b j v ∈ sections j v) ∧
      ∀ vs : List β, vs.length = ℓ → ¬ Job (ℓ*d) (selected b 0 vs) 0 := by
  have chooseOne : ∀ j v, ∃ a : Level, j < ℓ →
      a ∈ sections j v ∧ j*d+d < arrival (ℓ*d) (j*d) a := by
    intro j v
    by_cases hj : j < ℓ
    · have bound : j*d+d ≤ ℓ*d := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right d hj
      obtain ⟨h,h'⟩ := good j hj v
      obtain ⟨a,ha,miss⟩ := missed_level h bound h'
      exact ⟨a,fun _ => ⟨ha,miss⟩⟩
    · exact ⟨⟨0,0,[]⟩,fun h => False.elim (hj h)⟩
  let b := fun j v => Classical.choose (chooseOne j v)
  have spec : ∀ j v, j < ℓ → b j v ∈ sections j v ∧ j*d+d < arrival (ℓ*d) (j*d) (b j v) :=
    fun j v => Classical.choose_spec (chooseOne j v)
  have allMiss : ∀ vs : List β, ∀ j, j+vs.length ≤ ℓ →
      Misses (ℓ*d) d (selected b j vs) (j*d) := by
    intro vs
    induction vs with
    | nil => exact fun _ _ => True.intro
    | cons v vs ih =>
      intro j hj
      rw [List.length_cons] at hj
      refine ⟨(spec j v (by omega)).2,?_⟩
      rw [← Nat.succ_mul]
      exact ih (j+1) (by omega)
  refine ⟨b,fun j hj v => (spec j v hj).1,?_⟩
  intro vs len
  have late := allMiss vs 0 (by omega)
  rw [Nat.zero_mul] at late
  have len' := selected_length b 0 vs
  apply no_designated_job _ late (by rw [len',len])
  intro h
  rw [h,List.length_nil] at len'
  omega

/- Sections 5--6 and 8. Deal with one fixed right-vertex index at a time. -/
theorem one_exception {I A B : Type} (S : I → A → Prop) (proj : I → A → B)
    (left : I → A) (right : B)
    (sat : ∀ i, proj i (left i) = right)
    (disjoint : ∀ i j, i ≠ j → ∀ x y, S i x → S j y → proj i x ≠ proj j y)
    {i j : I} (hi : S i (left i)) (hj : S j (left j)) : i = j := by
  by_cases eq : i = j
  · exact eq
  · exact False.elim (disjoint i j eq _ _ hi hj ((sat i).trans (sat j).symm))

/-- The final implication of Lemma 9. value i c is already translated by
    b_i-i. A label may read any coordinate specified by readAt. -/
theorem menu_witness {I C B K : Type} (value : I → C → B) (bad : C → Prop)
    (readAt : K → C)
    (agree : ∀ c, ¬ bad c → ∃ z, ∀ i, value i c = z)
    (available : ∃ k, ¬ bad (readAt k)) :
    ∃ z, ∀ i, ∃ k, value i (readAt k) = z := by
  obtain ⟨k,hk⟩ := available
  obtain ⟨z,hz⟩ := agree _ hk
  exact ⟨z,fun i => ⟨k,hz i⟩⟩

/-- Section 8, clearing the denominator in the p/(256L) gap. -/
theorem makespan_gap {p L W R d D n m : Nat}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 < R)
    (hw : W = n*m+1) (hd : 64*d = p*R) (deadline : D = p^2*d) :
    p * (3*L*W*R*p^2 + n*m) ≤ 256*L*(W*D) := by
  have hw' : n*m ≤ L*W*R*p^2 := by
    have h₁ := Nat.mul_le_mul_right W hL
    have h₂ := Nat.mul_le_mul_left (L*W) hR
    have h₃ := Nat.mul_le_mul_left (L*W*R) (Nat.pow_pos (n:=2) hp)
    simp only [Nat.one_mul,Nat.mul_one] at h₁ h₂ h₃
    omega
  have bound : 3*L*W*R*p^2 + n*m ≤ 4*(L*W*R*p^2) := by
    simp only [Nat.mul_assoc] at hw' ⊢
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left p bound)
  have eq : p * (4*(L*W*R*p^2)) = 4*L*W*p^2*(p*R) := by ac_rfl
  rw [eq,← hd,deadline,show 256 = 4*64 by decide]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms global_designation
#print axioms forced_wait_scaled
#print axioms path_bound
#print axioms retained_subwindow
#print axioms expand_timeout
#print axioms makespan_gap

end FlowPositive