import JobShop.Extract
namespace JS.Route
open Finset Overlap
noncomputable section
variable {J T : Type} [Fintype J] [DecidableEq J] [DecidableEq T]
variable {q D A g R m C k : ℕ}
variable {X : System J T D A g q m} {S : Starts ℕ J D A g q R m}

/-- Semantics of the equality of two tags. -/
structure TagLaw (X : System J T D A g q m) (edge : (J → ℕ) → Finset (J × J)) : Prop where
  pass : ∀ i j r s, X.tag i r = X.tag j s → r.2.1 = s.2.1
  edge_of : ∀ i j r s, i ≠ j → X.tag i r = X.tag j s → ∀ z,
    z i = r.1.val → z j = s.1.val → (i,j) ∈ edge z
  meet : ∀ i j r s r' s', i ≠ j → X.tag i r = X.tag j s → X.tag i r' = X.tag j s' →
    r.2.2 = r'.2.2

theorem meetTrace [Nonempty (Block D A g q R)] (h : Schedule X S C) (ha : 0 < A)
    {edge} (law : TagLaw X edge) : (trace X S).Meetings edge := by
  let x := trace X S
  let r := fun i t => (pick X S i t).1
  have info (e : ℕ × J × J) (he : e ∈ x.same) :
      x.hit e.2.1 e.1 ∧ x.hit e.2.2 e.1 ∧ e.2.1 ≠ e.2.2 ∧
      X.tag e.2.1 (r e.2.1 e.1) = X.tag e.2.2 (r e.2.2 e.1) := by
    have h1 := mem_filter.mp he
    have h2 := mem_clashes.mp h1.1
    exact ⟨h2.1,h2.2.1,h2.2.2,h1.2⟩
  constructor
  · intro e he
    obtain ⟨a,b,_,d⟩ := info e he
    rw [(cand_pass h ha a).2,(cand_pass h ha b).2]
    exact congrArg Fin.val (law.pass _ _ _ _ d)
  · intro e he z ha' hb
    obtain ⟨a,b,c,d⟩ := info e he
    exact law.edge_of _ _ _ _ c d z (ha'.trans (cand_pass h ha a).1) (hb.trans (cand_pass h ha b).1)
  · rintro ⟨t,p⟩ ht ⟨l,u⟩ hl e c a
    change p = u at e
    subst u
    obtain ⟨b,_,d,f⟩ := info _ ht
    obtain ⟨b',_,_,f'⟩ := info _ hl
    rw [(cand_pass h ha b).1,(cand_pass h ha b').1] at c
    rw [(cand_pass h ha b).2,(cand_pass h ha b').2] at a
    exact congrArg idx (show r p.1 t = r p.1 l from
      Prod.ext (Fin.ext c) (Prod.ext (Fin.ext a) (law.meet _ _ _ _ _ _ d f f')))

def target (D A g q R : ℕ) := D*A*g^2*(q*R^(q+1))

theorem no_int [Nonempty (Block D A g q R)] {η : ℝ}
    (h : Schedule X S C) (hd : 0 < D) (ha : 0 < A) (hη : 0 < η)
    (hA : A = Fintype.card J) (hg : A = m*g)
    (hR : 1 ≤ R) (hr : 4*(A:ℝ) ≤ η*R) (hq : q = R*k)
    (hc : ∀ a b, a ≠ b → Code.Apart k (X.code a) (X.code b))
    {edge} (hm : TagLaw X edge)
    (dense : ∀ z, (∀ j, z j < D) → ((edge z).card : ℝ) ≤ (η*g)^2) :
    (1-3*η)*m*target D A g q R ≤ (C:ℝ) := by
  let x := trace X S
  have oh := projected h hd ha
  have diff : (x.diff.card : ℝ) ≤ 2*η*m*target D A g q R := by
    have d := Trace.diffTotal oh hR hq hc
    rw [←hA] at d
    apply (Nat.cast_le (α:=ℝ) |>.mpr d).trans
    unfold target
    rw [hq]
    push_cast
    have h' : (A:ℝ) = m*(g:ℝ) := by exact_mod_cast hg
    rw [h'] at hr ⊢
    have a := mul_le_mul_of_nonneg_right hr
      (show 0 ≤ (m:ℝ)^2*g^3*D*k*R^(R*k+1) by positivity)
    nlinarith only [a, show 0 ≤ (m:ℝ)^3*g^4*D*k*R^(R*k+1) by positivity]
  have same : (x.same.card : ℝ) ≤ 2*η*m*target D A g q R := by
    apply (Trace.sameTotal (by positivity : 0 ≤ η*g) oh hA edge (meetTrace h ha hm) dense).trans
    unfold target
    rw [hg]
    push_cast
    exact le_of_eq (by ring)
  have work : x.w.card = m * target D A g q R := by
    change (active X S).card = _
    rw [active_volume h,←hA,hg,target];ring
  have part : (clashes x.w).card = x.same.card + x.diff.card :=
    by simpa [Trace.same,Trace.diff] using (sum_filter_add_sum_filter_not (clashes x.w)
      (fun e => x.tag e.2.1 e.1 = x.tag e.2.2 e.1) (fun _ => (1:ℕ))).symm
  have z := packing x.w C oh.hor
  rw [work,part] at z
  have z' := (Nat.cast_le (α:=ℝ)).mpr z
  push_cast at z'
  nlinarith only [z',same,diff, show 0 ≤ η*m*target D A g q R by positivity]

theorem no [Nonempty (Block D A g q R)] {η L : ℝ} {s : Starts ℝ J D A g q R m}
    (h : Schedule X s L) (nonneg : 0 ≤ L) (hd : 0 < D) (ha : 0 < A) (hη : 0 < η)
    (hA : A = Fintype.card J) (hg : A = m*g)
    (hR : 1 ≤ R) (hr : 4*(A:ℝ) ≤ η*R) (hq : q = R*k)
    (hc : ∀ a b, a ≠ b → Code.Apart k (X.code a) (X.code b))
    {edge} (hm : TagLaw X edge)
    (dense : ∀ z, (∀ j, z j < D) → ((edge z).card : ℝ) ≤ (η*g)^2) :
    (1-3*η)*m*target D A g q R ≤ L :=
  (no_int (integral X h) hd ha hη hA hg hR hr hq hc hm dense).trans (Nat.floor_le nonneg)
end
end JS.Route
