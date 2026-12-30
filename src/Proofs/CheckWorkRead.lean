import CheckWorkOrdered

namespace SharpFlow.Advice.Eliminate.CheckWork
open FlowShop.CurrentPaths.Joint.Forest
set_option exponentiation.threshold 3000
set_option maxRecDepth 2000
set_option maxHeartbeats 260000

/-- Addresses can be supplied directly by a traversal with any row
numbering. Reading an entry requires just an input scan per letter. -/
def fetchBits (i : ℕ) := fetch.width i (R i + W i) + fetch.work i (numX i+2) +
  R i + W i + numX i + i + 4
def fetchCharge (i : ℕ) := (fetch.work i (numX i+2) + 4) * (16 * fetchBits i ^ 2)

theorem fetch_bound (i : ℕ) (x : Bits) (hx : x.length = numX i)
    (r : Fin (R i)) (k : Fin (W i)) :
    Code.Inside i x [] (fetch.width i (R i + W i)) fetch [r.val,k.val] ∧
    (fetch.steps i x [] [r.val,k.val] + 4) * (16 * fetchBits i ^ 2) ≤ fetchCharge i := by
  have h0 : Scope [] 0 := by intro j; simp [Fits]
  have h1 := h0.push (w:=W i) k (Nat.le_of_lt k.isLt) (Nat.zero_le _)
  have h2 := h1.push (w:=R i + W i) r (by omega) (by omega)
  refine ⟨fetch.inside i x [] h2 le_rfl,?_⟩
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (fetch.steps_le i x [] [r.val,k.val]
    (numX i+2) (by rw [hx]; exact le_rfl)) _)

theorem polyR : Small R := by
  obtain ⟨n,hn⟩ := dR.small
  exact ⟨n,fun i => by rw [←dimR]; exact hn i⟩

theorem polyW : Small W := by
  obtain ⟨n,hn⟩ := dW.small
  exact ⟨n,fun i => by rw [←dimW]; exact hn i⟩

theorem polyA : Small A := by
  obtain ⟨n,hn⟩ := dA.small
  exact ⟨n,fun i => by rw [←dimA]; exact hn i⟩

theorem fetch_small : Small fetchCharge := by
  have hx : Small numX := ⟨2641,fun i => (lengths i).1⟩
  have p := fetch.work_small (hx.add (Small.const 2))
  have v := fetch.width_small (polyR.add polyW)
  have s : Small fetchBits :=
    (((((v.add p).add polyR).add polyW).add hx).add
      (Small.par.mono (show ∀ i : ℕ, i ≤ i+2 by intro i;omega))).add (Small.const 4)
  exact (p.add (Small.const 4)).mul ((Small.const 16).mul (s.pow 2))

/-- The quotient encodes the branch and the low base-8192 digits encode
the ports. The two equalities eliminate any opaque enumeration from the
interpretation of the symbol. -/
def radix (i : ℕ) := (2^13)^turns (i+2)

theorem branch_number (i : ℕ) (a : Fin (A i)) :
    (coinIndex ((letterIndex i).symm a).1).val = a.val / radix i := by
  change (coinIndex (coinIndex.symm ((finProdFinEquiv.symm (show Fin (2^26 * radix i) from a)).1))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem port_number (i : ℕ) (a : Fin (A i)) (j : Fin (turns (i+2))) :
    (((letterIndex i).symm a).2 j).val =
      (a.val % radix i / (2^13)^j.val) % (2^13) := rfl

theorem radix_bound (i : ℕ) (j : Fin (turns (i+2))) :
    (2^13)^j.val ≤ radix i ∧ radix i ≤ A i :=
  ⟨Nat.pow_le_pow_right (by decide) j.isLt.le,
    Nat.le_mul_of_pos_left _ (show 0 < 2^26 by decide)⟩

theorem turns_bound (i : ℕ) : turns (i+2) ≤ (i+2)^60+1 := by
  unfold turns
  exact Nat.succ_le_succ ((Nat.log2_le_self _).trans (Nat.sub_le _ _))

/-- The fee includes a fresh evaluation of the radix and of each digit
power by repeated multiplication, quotient and remainder by binary long
division, the two branch comparisons, and storage of the expanded row.
The bound is deliberately loose and covers a complete copy per entry. -/
def unpackFee (i : ℕ) :=
  (turns (i+2)+1) * ((turns (i+2)+16) * (64 * (A i + (i+2)^60 + 30)^2))
def emitFee (i : ℕ) := (R i + 1) * ((W i + 1) * (fetchCharge i + unpackFee i + 16))

theorem emit_small : Small emitFee := by
  have t : Small (fun i => turns (i+2)) :=
    ((Small.par.pow 60).add (Small.const 1)).mono turns_bound
  have u : Small unpackFee := (t.add (Small.const 1)).mul ((t.add (Small.const 16)).mul
    ((Small.const 64).mul (((polyA.add (Small.par.pow 60)).add (Small.const 30)).pow 2)))
  exact (polyR.add (Small.const 1)).mul ((polyW.add (Small.const 1)).mul
    ((fetch_small.add u).add (Small.const 16)))

#print axioms ordered_good
#print axioms fetch_bound
#print axioms emit_small
end SharpFlow.Advice.Eliminate.CheckWork
