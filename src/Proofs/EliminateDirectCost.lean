import EliminateDirect

namespace SharpFlow.Advice.Eliminate.Sampling
noncomputable section
variable {α : ℕ}
open FlowShop.OpenShop.Global.Assembly.Construction (Cl Var)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal meaning Satisfiable)

structure Budget (A : Direct α) (d : Nat) : Prop where
  rows : ∀ r q, q ≤ 2^r → (A.widths q).sum ≤ (r+2)^d
  gates : ∀ r q, q ≤ 2^r → (A.decision q).size ≤ 2^((r+2)*d)

theorem search_cost {A : Direct α} {d r : Nat} (spec : A.Spec) (B : Budget A d)
    (c : Net Port) (a n : Nat)
    (s : c.size ≤ 2^r) (m : n ≤ 2^r)
    (q : (encode c n).q a (n+c.size) 0 ≤ 2^queryLog r) :
    (combined (encode c n).check (n+c.size)
      (A.family spec (encode c n) a (n+c.size)).plans).size + 1 ≤ 2^nextLog d r := by
  let F := encode c n
  let D := A.family spec F a (n+c.size)
  have z := D.gates (2^((queryLog r+2)*d)) (by
    intro t _ k _
    change (A.ask F a (n+c.size) t k).size ≤ _
    rw [Direct.ask_size]
    apply B.gates
    exact Nat.le_trans (Nat.sub_le _ _) (by simpa [Formula.q,F] using q))
  have y : D.widths.sum ≤ (queryLog r + 2)^d := B.rows _ _ q
  change (combined F.check (n+c.size) D.plans).size + 1 ≤ _
  have y' := Nat.pow_le_pow_right (by decide : 0 < 2) y
  apply Nat.le_trans (Nat.add_le_add_right z 1)
  dsimp [F]
  rw [encoded_size]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ y') 1)
    (gate_arithmetic s m)

namespace Direct

variable (A : Direct α) (s : A.Spec)

def firstFamily (i : Nat) : (A.table i).First :=
  let T := A.table i
  A.family s (encode T.V T.b) T.a (T.b + T.V.size)

def secondFamily (i : Nat) : (A.table i).Second (A.firstFamily s i) :=
  let T := A.table i
  let D := A.firstFamily s i
  A.family s (encode (T.accept D) T.a) 0 (T.width D)

/-- Register verifier, witness and table dimensions at a fixed row. -/
structure Small (i r : Nat) : Prop where
  tableSize : A.width i ≤ 2^r
  witnessSize : A.cert i ≤ 2^r
  validator : (A.verifier i).size ≤ 2^r

theorem first_length {i r : Nat} (h : A.Small i r) :
    (encode (A.table i).V (A.table i).b).q (A.table i).a
      ((A.table i).b + (A.table i).V.size) 0 ≤ 2^queryLog r := by
  apply max_query _ _ (by simpa [table] using h.validator) h.tableSize h.witnessSize
  simp only [encode,table,lower_rename,Net.size_rename]
  apply lower_size _ _ _ _ _ (limit_bound h.tableSize h.witnessSize)

  have := h.validator
  have := h.witnessSize
  omega

theorem first_cost {i r d : Nat} (B : Budget A d) (h : A.Small i r) :
    ((A.table i).accept (A.firstFamily s i)).size ≤ 2^nextLog d r := by
  rw [Test.accept,Net.size_rename,Net.size_neg]
  exact search_cost s B _ _ _ (by simpa [table] using h.validator)
    h.witnessSize (A.first_length h)

theorem second_length {i r d : Nat} (B : Budget A d) (h : A.Small i r) :
    let T := A.table i
    let D := A.firstFamily s i
    (encode (T.accept D) T.a).q 0 (T.width D) 0 ≤ 2^queryLog (nextLog d r) := by
  have y : (A.table i).a ≤ 2^nextLog d r :=
    Nat.le_trans h.tableSize (Nat.pow_le_pow_right (by decide) (grow d r))
  have z := A.first_cost s B h
  dsimp only [Test.width]
  apply max_query _ _ z (Nat.zero_le _) y
  simp only [encode,Test.accept,lower_rename,Net.size_rename]
  apply lower_size _ _ _ _ _ (switch_bound y)
  rw [Test.accept,Net.size_rename] at z
  omega

theorem second_cost {i r d : Nat} (B : Budget A d) (h : A.Small i r) :
    let T := A.table i
    let D := A.firstFamily s i
    (combined (T.target D) (T.width D) (A.secondFamily s i).plans).size + 1 ≤
      2^nextLog d (nextLog d r) := by
  have y : (A.table i).a ≤ 2^nextLog d r :=
    Nat.le_trans h.tableSize (Nat.pow_le_pow_right (by decide) (grow d r))
  exact search_cost s B _ _ _ (A.first_cost s B h) y (A.second_length s B h)

end Direct

def Direct.totalCharge (A : Direct α) (s : A.Spec) (i : Nat) : Nat :=
  let T := A.table i
  let D := A.firstFamily s i
  (T.accept D).size + extractionCharge (T.target D) (T.width D) (A.secondFamily s i).plans

theorem Direct.total_bound {A : Direct α} {i r d : Nat} (s : A.Spec)
    (B : Budget A d) (h : A.Small i r) :
    A.totalCharge s i ≤ 2^(nextLog d (nextLog d r)+1) := by
  have h1 := A.first_cost s B h
  have h2 := A.second_cost s B h
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (grow d (nextLog d r))
  simp only [Direct.totalCharge,extraction_gates,Nat.pow_succ]
  dsimp only at h2
  omega

theorem subpower {A : Direct α} {d : Nat} (s : A.Spec) (B : Budget A d)
    (c k : Nat) :
    ∃ j₀, ∀ j : Nat, j₀ ≤ j → ∀ i q : Nat, 2^(2^j) ≤ q →
    A.Small i ((j+2)^c) → (A.totalCharge s i)^k ≤ q := by
  have h : Moderate (fun j => (j+2)^c) := ⟨c,fun _ => Nat.le_refl _⟩
  obtain ⟨j₀,hj⟩ := ((((h.next d).next d).add (Moderate.const 1)).mul
    (Moderate.const k)).negligible
  refine ⟨j₀, fun j l i q hq H => ?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (Direct.total_bound s B H) k)
  rw [← Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (hj j l)) hq

/-- Include the final advised computation on the original instance. -/
def Direct.charge (A : Direct α) (s : A.Spec) (q : Nat) :=
  A.totalCharge s (A.row q) + (A.decision q).size

/-- When q has at most 2^(j+1) bits, a polynomial-size verifier in log q
satisfies this hypothesis for some c. -/
def RowBound (A : Direct α) (c : Nat) : Prop :=
  ∀ q j : Nat, q < 2^(2^(j+1)) → A.Small (A.row q) ((j+2)^c)

theorem Direct.decision_bound {A : Direct α} {d : Nat} (B : Budget A d) (q : Nat) :
    (A.decision q).size ≤ (8*(q+1))^d := by
  obtain ⟨r,l,h⟩ := dyadic_cover q
  have u := B.gates r q l
  rw [Nat.pow_mul,Nat.pow_add] at u
  apply Nat.le_trans u
  apply Nat.pow_le_pow_left
  omega

theorem row_subpower {A : Direct α} {c d : Nat} (s : A.Spec)
    (B : Budget A d) (H : RowBound A c) (k : Nat) :
    ∃ cutoff, ∀ q, cutoff ≤ q → (A.totalCharge s (A.row q))^k ≤ q := by
  obtain ⟨j₀,h⟩ := subpower s B c k
  refine ⟨2^(2^j₀),fun q hq => ?_⟩
  obtain ⟨j,hj,h1,h2⟩ := dyadic_max q j₀ hq
  exact h j hj _ q h1 (H q j h2)

theorem Direct.charge_bound {A : Direct α} {c d : Nat} (s : A.Spec)
    (B : Budget A d) (H : RowBound A c) :
    ∃ C, ∀ q, A.charge s q ≤ C + q + (8*(q+1))^d := by
  obtain ⟨j₀,h⟩ := subpower s B c 1
  refine ⟨2^(nextLog d (nextLog d ((j₀+2)^c))+1),fun q => ?_⟩
  apply Nat.add_le_add _ (Direct.decision_bound B q)
  by_cases hq : 2^(2^j₀) ≤ q
  · obtain ⟨j,hj,h1,h2⟩ := dyadic_max q j₀ hq
    have := h j hj _ q h1 (H q j h2)
    rw [Nat.pow_one] at this
    exact Nat.le_trans this (Nat.le_add_left _ _)
  · have lt : q < 2^(2^(j₀+1)) := Nat.lt_of_lt_of_le (by exact Nat.lt_of_not_le hq)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    exact Nat.le_trans (Direct.total_bound s B (H q j₀ lt)) (Nat.le_add_right _ _)

structure SourceBounds (A : Direct α) (c : Nat) : Prop where
  slots : ∀ r q, q ≤ 2^r → A.slots q ≤ (r+2)^c
  table : ∀ i, A.width i ≤ (i+2)^c
  certificate : ∀ i, A.cert i ≤ (i+2)^c
  validation : ∀ i, (A.verifier i).size ≤ (i+2)^c
  decision : ∀ q, (A.decision q).size ≤ (q+2)^c

theorem SourceBounds.budget {A : Direct α} {c : Nat} (H : SourceBounds A c) :
    Budget A (degree c) := by
  constructor
  · intro r q small
    have u := H.slots r q small
    have h (i) (hi : i < A.slots q) : A.width i ≤ (r+2)^((c+2)*c) := by
      apply Nat.le_trans (H.table i)
      rw [Nat.pow_mul]
      apply Nat.pow_le_pow_left
      exact Nat.le_trans (by omega) (add_two_bound r c)
    rw [degree,Nat.pow_add]
    exact Nat.le_trans (bit_sum _ h) (Nat.mul_le_mul_right _ u)
  · intro r q small
    have h := exponent_add_two r
    apply Nat.le_trans (H.decision q)
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (show q+2 ≤ 2^(r+2) by omega) c)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by unfold degree;omega))

theorem SourceBounds.row {A : Direct α} {c : Nat} (H : SourceBounds A c) :
    ∃ r, RowBound A r := by
  have poly : Moderate (fun j => (((j+1)+2)*c+2)*c) :=
    ((((Moderate.var.add (Moderate.const 1)).add (Moderate.const 2)).mul
        (Moderate.const c)).add (Moderate.const 2)).mul (Moderate.const c)
  obtain ⟨r,hr⟩ := poly
  refine ⟨r, fun q j h => ?_⟩
  have u := H.slots _ q (Nat.le_of_lt h)
  have v := A.fits q q (Nat.le_refl _)
  have z := Nat.pow_le_pow_left (exponent_add_two (j+1)) c
  rw [← Nat.pow_mul] at z
  have y := exponent_add_two (((j+1)+2)*c)
  have l : A.row q + 2 ≤ 2^(((j+1)+2)*c+2) := by omega
  have p : (A.row q + 2)^c ≤ 2^((j+2)^r) := by
    have p := Nat.pow_le_pow_left l c
    rw [← Nat.pow_mul] at p
    exact Nat.le_trans p (Nat.pow_le_pow_right (by decide) (hr j))
  exact ⟨Nat.le_trans (H.table _) p, Nat.le_trans (H.certificate _) p,
    Nat.le_trans (H.validation _) p⟩

theorem SourceBounds.subpower {A : Direct α} {c : Nat} (H : SourceBounds A c) (s : A.Spec)
    (k : Nat) : ∃ q₀, ∀ q, q₀ ≤ q → (A.totalCharge s (A.row q))^k ≤ q := by
  obtain ⟨_,h⟩ := H.row
  exact row_subpower s H.budget h k

variable {m n : Nat}

def decideCNF (A : Direct α) (s : A.Spec) (a b c : Cl n → Literal m) : Bool :=
  A.solve s (cnf a b c) [] [] (m + (cnfNet a b c).size)

theorem decideCNF_iff (A : Direct α) (s : A.Spec) (a b c : Cl n → Literal m) :
    decideCNF A s a b c = true ↔ Satisfiable a b c := by
  rw [decideCNF,Direct.sat_without_advice,cnf,encode_correct]
  have h (w : Bits) : read [] w ∘ Advised.limit 0 = read [] w := Advised.limit_read [] w
  simp only [cnfNet,Net.run_rename,h,raw_ok]

def cnfCharge (A : Direct α) (s : A.Spec) (a b c : Cl n → Literal m) :=
  (raw a b c).size + cnfLength a b c + A.charge s (cnfLength a b c)

/-- This only counts the described gates and bits.  A uniform compiler
for the supplied length-indexed programs is a separate requirement. -/
theorem cnf_poly {A : Direct α} {r d : Nat} (s : A.Spec)
    (B : Budget A d) (H : RowBound A r) :
    ∃ C, ∀ m n : Nat, ∀ a b c : Cl n → Literal m,
      (decideCNF A s a b c = true ↔ Satisfiable a b c) ∧
      cnfCharge A s a b c ≤ C * (m+n+1)^(2*d+2) := by
  obtain ⟨C,h⟩ := Direct.charge_bound s B H
  refine ⟨C+2011+8008^d,fun m n a b c => ⟨decideCNF_iff A s a b c,?_⟩⟩
  let w := m+n+1
  have pos : 1 ≤ w := by unfold w; omega
  have sq : w ≤ w^2 := by rw [Nat.pow_two]; simpa using Nat.mul_le_mul_left w pos
  have big : w^2 ≤ w^(2*d+2) := Nat.pow_le_pow_right pos (by omega)
  have Big : 1 ≤ w^(2*d+2) := Nat.le_trans pos (Nat.le_trans sq big)
  have hs : (raw a b c).size ≤ 11*w :=
    Nat.le_trans (raw_size a b c) (Nat.mul_le_mul_left _ (by unfold w;omega))
  have z : cnfLength a b c ≤ 1000*w^2 := cnf_quadratic a b c
  have hh := h (cnfLength a b c)
  have y := Nat.pow_le_pow_left (show 8*(cnfLength a b c+1) ≤ 8008*w^2 by omega) d
  rw [Nat.mul_pow 8008,← Nat.pow_mul] at y
  have y' := Nat.le_trans y
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (show 2*d ≤ 2*d+2 by omega)))
  have hC : C ≤ C * w^(2*d+2) := by simpa using Nat.mul_le_mul_left C Big
  change (raw a b c).size + cnfLength a b c + A.charge s (cnfLength a b c) ≤
    (C+2011+8008^d)*w^(2*d+2)
  rw [Nat.add_mul,Nat.add_mul]
  omega

end

end SharpFlow.Advice.Eliminate.Sampling
