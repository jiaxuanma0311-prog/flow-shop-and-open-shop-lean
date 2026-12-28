import CheckWorkSteps

namespace SharpFlow.Advice.Eliminate.CheckWork.Code

/-- In addition to every nested expression, record all partial layer
tables, including those that do not contribute to the final entry.
Natural-number sums also dominate each partial sum and summand. -/
def Inside (i : Nat) (x w : Bits) (L : Nat) : Code → List Nat → Prop
  | .num d, _ => Fits (d.val i) L
  | .idx j, s => Fits (s[j]?.getD 0) L
  | .bit t a, s => Fits (eval i x w (.bit t a) s) L ∧ Inside i x w L a s
  | .op o a b, s => Fits (eval i x w (.op o a b) s) L ∧
      Inside i x w L a s ∧ Inside i x w L b s
  | .zero a b c, s => Fits (eval i x w (.zero a b c) s) L ∧ Inside i x w L a s ∧
      Inside i x w L b s ∧ Inside i x w L c s
  | .power a b, _ => ∀ j, j ≤ b.val i → Fits (a.val i ^ j) L
  | .sum d a, s => Fits (eval i x w (.sum d a) s) L ∧
      ∀ j, j < d.val i → Inside i x w L a (j::s)
  | .mat n m a c z, s => Fits (eval i x w (.mat n m a c z) s) L ∧
      (∀ j, j < m.val i → Inside i x w L a (j::s)) ∧
      (∀ k q j, k < n.val i → q < m.val i → j < m.val i →
        Inside i x w L c (j::q::k::s)) ∧
      (∀ j, j < m.val i → Inside i x w L z (j::s)) ∧
      ∀ k, k ≤ n.val i → ∀ q, q < m.val i →
        Fits ((layers (m.val i) (fun q => eval i x w a (q::s))
          (fun r p j => eval i x w c (j::p::r::s)) k)[q]?.getD 0) L

theorem inside (e : Code) (i : Nat) (x w : Bits) {s : List Nat} {v L : Nat}
    (h : Scope s v) (hl : width i v e ≤ L) : Inside i x w L e s := by
  have out := (e.fits i x w h).mono hl
  induction e generalizing s v with
  | num _ => exact out
  | idx _ => exact out
  | bit _ a ha =>
    rw [Inside]
    rw [width] at hl
    exact ⟨out,ha h (by omega) ((a.fits i x w h).mono (by omega))⟩
  | op _ a b ha hb =>
    rw [Inside]
    rw [width] at hl
    exact ⟨out,ha h (by omega) ((a.fits i x w h).mono (by omega)),
      hb h (by omega) ((b.fits i x w h).mono (by omega))⟩
  | zero a b c ha hb hc =>
    rw [Inside]
    rw [width] at hl
    exact ⟨out,ha h (by omega) ((a.fits i x w h).mono (by omega)),
      hb h (by omega) ((b.fits i x w h).mono (by omega)),
      hc h (by omega) ((c.fits i x w h).mono (by omega))⟩
  | power a b =>
    intro j hj
    rw [width] at hl
    exact (Fits.power (a.val i) j).mono (Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hj)) _) hl)
  | sum d a ha =>
    rw [Inside]
    rw [width] at hl
    refine ⟨out,fun j hj => ?_⟩
    have h1 := h.push (w:=v+d.val i) j (by omega) (by omega)
    exact ha h1 (by omega) ((a.fits i x w h1).mono (by omega))
  | mat n m a c z ha hc hz =>
    rw [Inside]
    rw [width,Nat.succ_mul] at hl
    let b := v+n.val i+m.val i
    have push1 (j : Nat) (hj : j < m.val i) : Scope (j::s) (v+m.val i) :=
      h.push j (by omega) (by omega)
    have push3 (k q j : Nat) (hk : k < n.val i) (hq : q < m.val i) (hj : j < m.val i) :
        Scope (j::q::k::s) b := by
      have h1 := h.push (w:=b) k (by unfold b;omega) (by unfold b;omega)
      have h2 := h1.push (w:=b) q (by unfold b;omega) (Nat.le_refl _)
      exact h2.push j (by unfold b;omega) (Nat.le_refl _)
    refine ⟨out,?_,?_,?_,?_⟩
    · exact fun j hj => ha (push1 j hj) (by omega)
        ((a.fits i x w (push1 j hj)).mono (by omega))
    · intro k q j hk hq hj
      have low : width i b c ≤ L := by unfold b; omega
      exact hc (push3 k q j hk hq hj) low ((c.fits i x w (push3 k q j hk hq hj)).mono low)
    · exact fun j hj => hz (push1 j hj) (by omega)
        ((z.fits i x w (push1 j hj)).mono (by omega))
    · intro k hk q hq
      refine (Fits.layers_at (fun j => eval i x w a (j::s))
        (fun r p j => eval i x w c (j::p::r::s))
        (fun j hj => a.fits i x w (push1 j hj))
        (fun r p j hr hp hj => c.fits i x w (push3 r p j hr hp hj)) k hk q hq).mono ?_
      unfold b
      have := Nat.mul_le_mul_right (width i (v+n.val i+m.val i) c + m.val i + 1) hk
      omega

theorem all_inside (e : Code) (i : Nat) (x w : Bits) :
    Inside i x w (e.width i 0) e [] :=
  e.inside i x w (by intro j; simp [Fits]) (Nat.le_refl _)
end SharpFlow.Advice.Eliminate.CheckWork.Code
