import T4.SoundBase

/-! Lemma 8, decoding. Each main star has its leaves on J, and between
two consecutive main stars is the star centred at the job hub. -/
namespace FinalT4
variable {C V : Type} [Catalog C] [DecidableEq C] [DecidableEq V]
  {g : Formula C V} {s : Mac C V → Job C V → Nat} {T : Nat}

def chainValue (s : Mac C V → Job C V → Nat) (v : V) :=
  early (s (.main v 0) (.port v true 0))

private theorem main_ends (v : V) {r : Nat} (hr : r ≤ 4*k g v) :
    Edge g (.main v r) (posEnd v r) 3 ∧ Edge g (.main v r) (negEnd g v r) 3 ∧
    posEnd v r ≠ negEnd g v r := by
  simp [Edge,edges,mLive,hr,posEnd,negEnd]
  split <;> split <;> simp

theorem times_lower [Nonempty V] (h : Times g s T) : 6 ≤ T := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨a,b,ne⟩ := main_ends (g:=g) v (Nat.zero_le _)
  exact star_lower (h.row a b ne) (h.fin a) (h.fin b)

/-- The four kinds of machine belonging to a single variable. -/
def Owns (v : V) : Mac C V → Prop
  | .main w _ | .flip w _ _ | .fan w _ _ | .tail w _ _ => w = v
  | _ => False

structure ChainTimes (g : Formula C V) (s : Mac C V → Job C V → Nat) (v : V) (T : Nat) : Prop where
  fin : ∀ {m j p}, Edge g m j p → Owns v m → s m j + p ≤ T
  row : ∀ {m j k p q}, Edge g m j p → Edge g m k q → j ≠ k → Owns v m →
    Apart (s m j) p (s m k) q
  col : ∀ {m n j p q}, Edge g m j p → Edge g n j q → m ≠ n → Owns v m → Owns v n →
    Apart (s m j) p (s n j) q

theorem Times.chain (h : Times g s T) (v : V) : ChainTimes g s v T :=
  ⟨fun a _ => h.fin a, fun a b ne _ => h.row a b ne, fun a b ne _ _ => h.col a b ne⟩

theorem times_main (v : V) (h : ChainTimes g s v 7) {r : Nat} (hr : r ≤ 4*k g v) :
    Star (s (.main v r) (posEnd v r)) (s (.main v r) (negEnd g v r)) := by
  obtain ⟨a,b,ne⟩ := main_ends v hr
  exact ⟨h.fin a rfl,h.fin b rfl,h.row a b ne rfl⟩

theorem times_flip (v : V) (h : ChainTimes g s v 7) {r : Nat} (hr : r < 4*k g v) :
    Star (s (.flip v false r) (.hub v r)) (s (.flip v true r) (.hub v r)) := by
  have a : Edge g (.flip v false r) (.hub v r) 3 := by simp [Edge,edges,mLive,hr]
  have b : Edge g (.flip v true r) (.hub v r) 3 := by simp [Edge,edges,mLive,hr]
  exact ⟨h.fin a rfl,h.fin b rfl,h.col a b (by simp) rfl rfl⟩

private theorem chain_tap_edge (v : V) (a : Bool) {r : Nat} (hr : r < 4*k g v) :
    Edge g (partner v a r) (.tap v a r) 3 := by
  cases a <;> simp [Edge,edges,mLive,partner,negEnd,posEnd, Nat.ne_of_lt hr,hr.le,hr]
  omega

private theorem chain_tap_leaf (v : V) (h : ChainTimes g s v 7) (a : Bool)
    {r : Nat} (hr : r < 4*k g v) :
    Leaf (s (partner v a r) (.tap v a r)) := by
  cases a
  · simpa [partner,negEnd,Nat.ne_of_lt hr] using (star_shape (times_main v h hr.le)).2.1
  · simpa [partner,posEnd] using (star_shape (times_main v h (Nat.succ_le_of_lt hr))).1

theorem times_link (v : V) (h : ChainTimes g s v 7) (a : Bool) {r : Nat} (hr : r < 4*k g v) :
    early (s (partner v a r) (.tap v a r)) = early (s (.flip v a r) (.hub v r)) := by
  have f : Edge g (.flip v a r) (.hub v r) 3 := by simp [Edge,edges,mLive,hr]
  have t : Edge g (.flip v a r) (.tap v a r) 2 := by simp [Edge,edges,mLive,hr]
  have l : Leaf (s (.flip v a r) (.hub v r)) := by
    cases a
    · exact (star_shape (times_flip v h hr)).1
    · exact (star_shape (times_flip v h hr)).2.1
  exact link_two (chain_tap_leaf v h a hr) l
    ⟨h.fin t rfl,h.col t (chain_tap_edge v a hr) (by simp [partner]) rfl rfl,h.row t f (by simp) rfl⟩

theorem times_main_value (v : V) (h : ChainTimes g s v 7) {r : Nat} (hr : r ≤ 4*k g v) :
    early (s (.main v r) (posEnd v r)) = chainValue s v ∧
    early (s (.main v r) (negEnd g v r)) = !chainValue s v := by
  have step : early (s (.main v r) (posEnd v r)) = chainValue s v := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have lt : r < 4*k g v := hr
      have neg := (star_shape (times_main v h lt.le)).2.2
      rw [ih lt.le] at neg
      have turn := (star_shape (times_flip v h lt)).2.2
      rw [← times_link v h true lt, ← times_link v h false lt] at turn
      simp only [partner, Bool.false_eq_true, ↓reduceIte] at turn
      rw [negEnd,if_neg (Nat.ne_of_lt lt)] at neg
      simpa [posEnd,neg] using turn
  exact ⟨step, by rw [(star_shape (times_main v h hr)).2.2,step]⟩

theorem times_tap (v : V) (h : ChainTimes g s v 7) (a : Bool)
    {r : Nat} (hr : r < 4*k g v) :
    Leaf (s (partner v a r) (.tap v a r)) ∧
    early (s (partner v a r) (.tap v a r)) = if a then chainValue s v else !chainValue s v := by
  refine ⟨chain_tap_leaf v h a hr,?_⟩
  cases a
  · simpa [partner,negEnd,Nat.ne_of_lt hr] using (times_main_value v h hr.le).2
  · simpa [partner,posEnd] using (times_main_value v h (Nat.succ_le_of_lt hr)).1



private theorem two_units_ne {u v : Nat} (h : Apart u 1 v 1) : u ≠ v := by
  unfold Apart at h
  omega

/- Induction includes the last unused J end at i = 2k. -/
set_option maxHeartbeats 600000 in
theorem chain_port (v : V) (h : ChainTimes g s v 7) (a : Bool)
    {i : Nat} (hi : i ≤ 2*k g v) :
    Leaf (s (src g v a i) (.port v a i)) ∧
    early (s (src g v a i) (.port v a i)) = if a then chainValue s v else !chainValue s v := by
  induction i with
  | zero =>
    cases a
    · have hh := times_main v h (Nat.le_refl (4*k g v))
      have e := times_main_value v h (Nat.le_refl (4*k g v))
      simpa [src,negEnd] using And.intro (star_shape hh).2.1 e.2
    · exact ⟨(star_shape (times_main v h (Nat.zero_le _))).1,rfl⟩
  | succ i ih =>
    have lt : i < 2*k g v := hi
    have h0 : 2*i < 4*k g v := by omega
    have h1 : 2*i+1 < 4*k g v := by omega
    have f : Edge g (.fan v a i) (.inner v a i) 3 := by simp [Edge,edges,mLive,lt]
    have t : Edge g (.tail v a i) (.inner v a i) 3 := by simp [Edge,edges,mLive,lt]
    have e : Edge g (.tail v a i) (.port v a (i+1)) 3 := by simp [Edge,edges,mLive,lt]
    have p : Edge g (.fan v a i) (.port v a i) 1 := by simp [Edge,edges,mLive,lt]
    have u : Edge g (.fan v a i) (.tap v a (2*i)) 1 := by simp [Edge,edges,mLive,lt]
    have w : Edge g (.fan v a i) (.tap v a (2*i+1)) 1 := by simp [Edge,edges,mLive,lt]
    have ft := star_shape ⟨h.fin f rfl,h.fin t rfl,h.col f t (by simp) rfl rfl⟩
    have te := star_shape ⟨h.fin t rfl,h.fin e rfl,h.row t e (by simp) rfl⟩
    obtain ⟨lp,ep⟩ := ih lt.le
    obtain ⟨lu,eu⟩ := times_tap v h a h0
    obtain ⟨lw,ew⟩ := times_tap v h a h1
    have fan := three_units ft.1 lp lu lw (ep.trans eu.symm) (ep.trans ew.symm)
      ⟨h.fin p rfl,h.row p f (by simp) rfl,h.col p (src_edge g v a i lt.le) (by unfold src; split <;> simp)
        rfl (by unfold src; split <;> rfl)⟩
      ⟨h.fin u rfl,h.row u f (by simp) rfl,h.col u (chain_tap_edge v a h0) (by simp [partner]) rfl rfl⟩
      ⟨h.fin w rfl,h.row w f (by simp) rfl,h.col w (chain_tap_edge v a h1) (by simp [partner]) rfl rfl⟩
      (two_units_ne (h.row p u (by simp) rfl)) (two_units_ne (h.row p w (by simp) rfl))
      (two_units_ne (h.row u w (by simp) rfl))
    refine ⟨te.2.1,?_⟩
    simp only [src,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,te.2.2,ft.2.2,
      Bool.not_not,fan]
    exact ep

theorem times_port (h : Times g s 7) (v : V) (a : Bool)
    {i : Nat} (hi : i ≤ 2*k g v) :
    Leaf (s (src g v a i) (.port v a i)) ∧
    early (s (src g v a i) (.port v a i)) = if a then chainValue s v else !chainValue s v :=
  chain_port v (h.chain v) a hi

theorem times_inputs (h : Times g s 7) : ∃ x, Inputs g s x := by
  refine ⟨chainValue s, fun o d => ?_⟩
  obtain ⟨l,z⟩ := times_port h (g o.1 o.2).1 (sign g o d) (index_lt g o d).le
  refine ⟨l, z.trans ?_⟩
  cases d <;> cases hv : (g o.1 o.2).2 <;> simp [sign,lit,hv]

end FinalT4



