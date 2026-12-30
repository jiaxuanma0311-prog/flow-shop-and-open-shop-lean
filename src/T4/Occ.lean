import T4.Base

/-! Seven-slot constraints for the three-star occurrence gadget of §6.
All names below refer to integral *start* times. -/

namespace FinalT4

theorem early_true {x : Nat} : early x = true ↔ x ≤ 1 := by simp [early]
theorem early_false {x : Nat} (h : Leaf x) : early x = false ↔ 3 ≤ x ∧ x ≤ 4 := by
  simp [early]
  unfold Leaf at h
  omega

theorem star_shape {a b : Nat} (h : Star a b) :
    Leaf a ∧ Leaf b ∧ early b = !early a := by
  unfold Star Apart at h
  unfold Leaf
  refine ⟨by omega, by omega, ?_⟩
  by_cases e : a ≤ 1
  · simp [early, e]
    omega
  · simp [early, e]
    omega

theorem link_symm {n a b u : Nat} (h : Link n a b u) : Link n b a u :=
  ⟨h.1, h.2.2, h.2.1⟩

theorem link_two {a b t : Nat} (ha : Leaf a) (hb : Leaf b) (h : Link 2 a b t) :
    early a = early b := by
  unfold Leaf at ha hb
  unfold Link Apart at h
  have eq : (a ≤ 1) = (b ≤ 1) := propext (by omega)
  simp [early, eq]

/- The pairs of possible mixed slots depend on the incident length-three
operation, even when the opposite endpoints differ. -/
theorem mixed_slots {e l u : Nat} (he : e ≤ 1) (hl : 3 ≤ l ∧ l ≤ 4)
    (h : Link 1 e l u) :
    (u = 6 ∨ u + 3 * e = 3) ∧ (u = 0 ∨ u + 3 * l = 15) := by
  unfold Link Apart at h
  omega

theorem forced_six {e l m u v : Nat} (he : e ≤ 1) (hl : 3 ≤ l ∧ l ≤ 4)
    (hm : 3 ≤ m ∧ m ≤ 4) (hu : Link 1 e l u) (hv : Link 1 e m v) (hd : u ≠ v) :
    u = 6 ∨ v = 6 := by
  have a := (mixed_slots he hl hu).1
  have b := (mixed_slots he hm hv).1
  omega

theorem forced_zero {l e f u v : Nat} (hl : 3 ≤ l ∧ l ≤ 4) (he : e ≤ 1)
    (hf : f ≤ 1) (hu : Link 1 l e u) (hv : Link 1 l f v) (hd : u ≠ v) :
    u = 0 ∨ v = 0 := by
  have a := (mixed_slots he hl (link_symm hu)).2
  have b := (mixed_slots hf hl (link_symm hv)).2
  omega

theorem three_units {x a b c u v w : Nat} (hx : Leaf x) (ha : Leaf a)
    (hb : Leaf b) (hc : Leaf c) (ab : early a = early b) (ac : early a = early c)
    (hu : Link 1 x a u) (hv : Link 1 x b v) (hw : Link 1 x c w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : early x = early a := by
  by_contra bad
  cases ht : early x
  · have ax : early a = true := by simpa [ht] using bad
    have ea := early_true.mp ax
    have eb := early_true.mp (ab.symm.trans ax)
    have ec := early_true.mp (ac.symm.trans ax)
    have lx := (early_false hx).mp ht
    have u0 := forced_zero lx ea eb hu hv uv
    have v0 := forced_zero lx ea ec hu hw uw
    have w0 := forced_zero lx eb ec hv hw vw
    omega
  · have ax : early a = false := by simpa [ht] using bad
    have la := (early_false ha).mp ax
    have lb := (early_false hb).mp (ab.symm.trans ax)
    have lc := (early_false hc).mp (ac.symm.trans ax)
    have ex := early_true.mp ht
    have u6 := forced_six ex la lb hu hv uv
    have v6 := forced_six ex la lc hu hw uw
    have w6 := forced_six ex lb lc hv hw vw
    omega

theorem at_most_two {x a b c u v w : Nat} (hx : Leaf x) (ha : Leaf a)
    (hb : Leaf b) (hc : Leaf c) (xa : early x ≠ early a)
    (xb : early x ≠ early b) (xc : early x ≠ early c)
    (hu : Link 1 x a u) (hv : Link 1 x b v) (hw : Link 1 x c w)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : False := by
  have ab : early a = early b := by cases h : early x <;> simp_all
  have ac : early a = early c := by cases h : early x <;> simp_all
  exact xa (three_units hx ha hb hc ab ac hu hv hw uv uw vw)


/- At a wrong exit the two supply leaves each use the forced slot at
one exit, and they cannot use it at the same exit. -/
private theorem wrong_exits_early {x y v w a b c d : Nat}
    (hx : x ≤ 1) (hy : y ≤ 1) (hv : 3 ≤ v ∧ v ≤ 4) (hw : 3 ≤ w ∧ w ≤ 4)
    (ha : Link 1 v x a) (hb : Link 1 v y b) (hc : Link 1 w x c) (hd : Link 1 w y d)
    (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (bd : b ≠ d) : x = 1 ∧ y = 1 := by
  have f := forced_zero hv hx hy ha hb ab
  have g := forced_zero hw hx hy hc hd cd
  have fa := (mixed_slots hx hv (link_symm ha)).1
  have fb := (mixed_slots hy hv (link_symm hb)).1
  have fc := (mixed_slots hx hw (link_symm hc)).1
  have fd := (mixed_slots hy hw (link_symm hd)).1
  omega

private theorem wrong_exits_late {x y v w a b c d : Nat}
    (hx : 3 ≤ x ∧ x ≤ 4) (hy : 3 ≤ y ∧ y ≤ 4) (hv : v ≤ 1) (hw : w ≤ 1)
    (ha : Link 1 v x a) (hb : Link 1 v y b) (hc : Link 1 w x c) (hd : Link 1 w y d)
    (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (bd : b ≠ d) : x = 3 ∧ y = 3 := by
  have f := forced_six hv hx hy ha hb ab
  have g := forced_six hw hx hy hc hd cd
  have fa := (mixed_slots hv hx ha).2
  have fb := (mixed_slots hv hy hb).2
  have fc := (mixed_slots hw hx hc).2
  have fd := (mixed_slots hw hy hd).2
  omega

private theorem neg_eq_of_ne {x y : Bool} (h : x ≠ y) : (!x) = y := by
  cases x <;> cases y <;> simp_all

theorem occ_sound {u v w a0 b0 a1 b1 a2 b2 t01 t12 u0 u2 v0 v2 w0 w2 : Nat}
    (hu : Leaf u) (hv : Leaf v) (hw : Leaf w)
    (ev : early v = !early u) (ew : early w = !early u)
    (s0 : Star a0 b0) (s1 : Star a1 b1) (s2 : Star a2 b2)
    (h01 : Link 1 b0 a1 t01) (h12 : Link 2 b1 a2 t12)
    (hu0 : Link 1 u a0 u0) (hu2 : Link 1 u a2 u2)
    (hv0 : Link 1 v b0 v0) (hv2 : Link 1 v b2 v2)
    (hw0 : Link 1 w b0 w0) (hw2 : Link 1 w b2 w2)
    (du : u0 ≠ u2) (dv : v0 ≠ v2) (dw : w0 ≠ w2)
    (d0 : v0 ≠ w0) (d2 : v2 ≠ w2) (dtv : t01 ≠ v0) (dtw : t01 ≠ w0) :
    early a0 = early u := by
  by_contra bad
  obtain ⟨la0, lb0, eb0⟩ := star_shape s0
  obtain ⟨la1, lb1, eb1⟩ := star_shape s1
  obtain ⟨la2, lb2, eb2⟩ := star_shape s2
  have x : early b0 = early u := eb0.trans (neg_eq_of_ne bad)
  have y : early a1 = early u := by
    by_contra h
    have a : early a1 = !early u := (neg_eq_of_ne (Ne.symm h)).symm
    have r := three_units lb0 la1 hv hw (a.trans ev.symm) (a.trans ew.symm)
      h01 (link_symm hv0) (link_symm hw0) dtv dtw d0
    exact h (r.symm.trans x)
  have z : early a2 = !early u := by
    rw [← link_two lb1 la2 h12, eb1, y]
  have t : early b2 = early u := by rw [eb2, z, Bool.not_not]
  have r : early a0 = !early u := (neg_eq_of_ne (Ne.symm bad)).symm
  cases val : early u
  · rw [val] at x t ev ew r z
    have out := wrong_exits_late ((early_false lb0).mp x) ((early_false lb2).mp t)
      (early_true.mp ev) (early_true.mp ew) hv0 hv2 hw0 hw2 dv dw d0 d2
    have unit := forced_zero ((early_false hu).mp val) (early_true.mp r)
      (early_true.mp z) hu0 hu2 du
    unfold Star Apart at s0 s2
    unfold Link Apart at hu0 hu2
    omega
  · rw [val] at x t ev ew r z
    have out := wrong_exits_early (early_true.mp x) (early_true.mp t)
      ((early_false hv).mp ev) ((early_false hw).mp ew) hv0 hv2 hw0 hw2 dv dw d0 d2
    have unit := forced_six (early_true.mp val) ((early_false la0).mp r)
      ((early_false la2).mp z) hu0 hu2 du
    unfold Star Apart at s0 s2
    unfold Link Apart at hu0 hu2
    omega

def Window (p : Bool) (f : Nat) :=
  (p = true → f + 2 ≤ 5) ∧ (p = false → 2 ≤ f) ∧ f + 2 ≤ 7

theorem alternating {a b c d e f : Nat} (s : Star a b)
    (hc : c+2 ≤ 7) (hd : d+4 ≤ 7) (he : e+2 ≤ 7) (hf : f+2 ≤ 7)
    (ac : Apart a 3 c 2) (cd : Apart c 2 d 4) (de : Apart d 4 e 2)
    (ef : Apart e 2 f 2) :
    (early a = true →
      a+3 ≤ b ∧ a+3 ≤ c ∧ d+4 ≤ c ∧ d+4 ≤ e ∧ f+2 ≤ e ∧ f+2 ≤ 5) ∧
    (early a = false →
      b+3 ≤ a ∧ c+2 ≤ a ∧ c+2 ≤ d ∧ e+2 ≤ d ∧ e+2 ≤ f ∧ 2 ≤ f) := by
  unfold Star Apart at s
  unfold Apart at ac cd de ef
  simp only [early, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem path_sound {a b c d e f : Nat} (s : Star a b)
    (hc : c+2 ≤ 7) (hd : d+4 ≤ 7) (he : e+2 ≤ 7) (hf : f+2 ≤ 7)
    (ac : Apart a 3 c 2) (cd : Apart c 2 d 4) (de : Apart d 4 e 2)
    (ef : Apart e 2 f 2) : Window (early a) f := by
  obtain ⟨u, v⟩ := alternating s hc hd he hf ac cd de ef
  exact ⟨fun h => (u h).2.2.2.2.2, fun h => (v h).2.2.2.2.2, hf⟩

theorem clause_sound {p q r : Bool} {x y z : Nat}
    (hx : Window p x) (hy : Window q y) (hz : Window r z)
    (xy : Apart x 2 y 2) (xz : Apart x 2 z 2) (yz : Apart y 2 z 2) :
    ¬(p = q ∧ q = r) := by
  rintro ⟨rfl, rfl⟩
  unfold Apart at xy xz yz
  cases p <;> simp [Window] at hx hy hz <;> omega

theorem star_lower {T x y : Nat} (h : Apart x 3 y 3) (a : x + 3 ≤ T) (b : y + 3 ≤ T) :
    6 ≤ T := by
  unfold Apart at h
  omega

end FinalT4

