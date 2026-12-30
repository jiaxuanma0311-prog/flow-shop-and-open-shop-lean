import JobShop.Reduction
/-! Counts of finite tests, comparison pairs, and output symbols.
    These are algorithmic counts, not a formal Turing-machine simulation. -/
namespace JS
noncomputable section
open scoped Classical
open Assign Asympt BoolSys Greedy Finset Route
variable {V E : Type} [Fintype V] [Fintype E] {φ : E → Clause V}
variable {m g d Δ : ℕ} [NeZero g] {η : ℝ}

def listTests (φ : E → Clause V) (Δ d : ℕ) (hg : ∃ t, g = 1 + t * m.factorial) :=
  ∑ c : Copy m, allTests reads (Fintype.card E) (deg Δ) relR relB
    (delegates hg (lhs c) (rhsGroup c) (apart c))
    (fun _ : Row φ ⊕ Bit φ => fun _ : Fin d => (0 : ZMod g))

theorem listWork (hg : ∃ t, g = 1 + t * m.factorial)
    (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (hm : 2 * deg Δ * (g ^ d)^6 ≤ Fintype.card E) :
    listTests φ Δ d hg ≤ Fintype.card (Copy m) * 5078214 * (Fintype.card E)^4 := by
  rw [mul_assoc]
  unfold listTests
  apply le_trans (b:=∑ _ : Copy m, 5078214*(Fintype.card E)^4)
  · apply sum_le_sum
    intro c _
    exact allTests_bound reads relR relB _ _ (deg_pos Δ)
      (by simpa [ZMod.card] using hm) (card_rows φ)
      (fun r => (mem_Icc.mp (reads_card r)).2) (occurs_all cover)
  · simp

def scanCharge (φ : E → Clause V) (Δ d : ℕ) (hg : ∃ t, g = 1 + t * m.factorial)
    (k q : ℕ) :=
  let f := lists φ Δ d hg
  let Y := palette f Δ hg
  let U := Tag m g (Query f)
  listTests φ Δ d hg + Y.trials + Y.pairs + (codes U k q).trials + orderChecks U k q

def scanFactor (m d Δ : ℕ) :=
  let L := 4 * Fintype.card (Copy m)
  let H := digitsBound (deg Δ) m d
  Fintype.card (Copy m)*5078214 + L*H + L^2*H + 1 + 2

theorem scan_bound (hg : ∃ t, g = 1 + t * m.factorial)
    (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (hm : 2 * deg Δ * (g ^ d)^6 ≤ Fintype.card E)
    (hgM : g ≤ Fintype.card E) (k q T D : ℕ) :
    scanCharge φ Δ d hg k q ≤ scanFactor m d Δ *
      (Size.pool (Fintype.card E) T D q (Fintype.card (Tag m g (Query (lists φ Δ d hg)))))^6 := by
  let M := Fintype.card E
  let f := lists φ Δ d hg
  let U := Tag m g (Query f)
  let K := Fintype.card U
  let P := Size.pool M T D q K
  let L := 4 * Fintype.card (Copy m)
  let H := digitsBound (deg Δ) m d
  obtain ⟨p0,pM,_,_,pf,pK⟩ := Size.covers M T D q K
  have caps (n : ℕ) (hn : n ≤ 6) : M^n ≤ P^6 :=
    (Nat.pow_le_pow_left pM n).trans (Nat.pow_le_pow_right p0 hn)
  have a := (listWork hg cover hm).trans (Nat.mul_le_mul_left _ (caps 4 (by decide)))
  obtain ⟨b,c⟩ := palette_cost f hg cover hgM Δ
  have b' := b.trans (Nat.mul_le_mul_left _ (caps 2 (by decide)))
  have c' := c.trans (Nat.mul_le_mul_left _ (caps 3 (by decide)))
  obtain ⟨e,_,_,z⟩ := code_counts U k q
  have e' : (codes U k q).trials ≤ 1*P^6 := by
    rw [e,one_mul]
    apply (Nat.mul_le_mul pK pf).trans
    rw [←pow_two]
    exact Nat.pow_le_pow_right p0 (by decide)
  have z' := z.trans (covered_by_pool M T D q K)
  unfold scanFactor
  dsimp only
  rw [add_mul,add_mul,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b') c') e') z'

def scans (φ : E → Clause V) (m d Δ : ℕ) (η : ℝ) :=
  let M := Fintype.card E
  let g := gridSize m d M
  letI : NeZero g := ⟨(grid_pos _ _ _).ne'⟩
  let k := depth M g
  scanCharge φ Δ d (grid_congr m d M) k (nextPower ⌈scaleR m η*g⌉₊ * k)

theorem actual_scans (rot : Bool) (hm : 0 < m) (hd : 0 < d) (hη : 0 < η) (h1 : η ≤ 1)
    (cover : ∀ v : V, ∃ e i, (φ e).name i = v)
    (large : limit m d Δ η ≤ Fintype.card E) :
    scans φ m d Δ η ≤ scanFactor m d Δ * ((construct φ m d Δ η rot).cost (Fintype.card E))^6 := by
  let M := Fintype.card E
  have hM : 2 ≤ M := (le_max_left _ _).trans large
  have h0 : 0 < M := by omega
  let g := gridSize m d M
  haveI : NeZero g := ⟨(grid_pos _ _ _).ne'⟩
  have hA : 1 ≤ scaleR m η := by
    have v : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    exact (le_div_iff₀ hη).mpr (by linarith)
  have data := parameters hd h0 hA
    (show cutoff m d Δ (scaleR m η) ≤ M from (le_max_right _ _).trans large)
  obtain ⟨_,_,_,z,hpow,_,_⟩ := data
  let I := construct φ m d Δ η rot
  exact scan_bound (grid_congr m d M) cover z
    ((Nat.le_self_pow (by omega : 12*d ≠ 0) g).trans hpow) (depth M g) I.q I.scale I.D

/-- Each written operation contributes at least one unary symbol. -/
theorem op_count {T : Type} {q D R : ℕ} (rot : Bool)
    (X : System (Job m g) T D (m*g) g q m) (h : Restricted rot X R) :
    Fintype.card (Job m g) * Fintype.card (Block D (m*g) g q R) * 2*m ≤ unary X R := by
  have z (j : Job m g) (u : Block D (m*g) g q R) (b i) : 1 ≤ dur X j u b i := by
    obtain ⟨r,e⟩ := h.1 j u b i
    rw [e]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have a := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun u _ =>
    sum_le_sum (s:=univ) fun b _ => sum_le_sum (s:=univ) fun i _ => z j u b i
  simpa only [sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,smul_eq_mul,
    mul_one,mul_assoc,unary] using a
end
end JS
