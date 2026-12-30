import JointClaims
import JointReplaceCost
import JointPrefixEntropy
namespace SharpFlow.Advice.Eliminate.Traversal
open FlowShop.CurrentPaths
open Joint Joint.Family Joint.Forest Joint.Records Joint.Records.Sample Joint.Endpoints
open Joint.Table Reveal Finset Real
open scoped Classical
noncomputable section
variable {I K U : Type} [Fintype K] {P L d : ℕ}
def θ : ℝ := 1/8192
def β : ℝ := 1/2^26
def cost (B H : ℝ) :=
  2*((log 2+1+B+8+θ*(776*H+129*3+8*β))+776*θ*(log 13+8))
def Fits (B H : ℝ) (d : ℕ) := 6 ≤ d ∧ 6 ≤ d*exp (-(20*(cost B H+log 2)))

/-- The denominator depends only on the local information bounds,
not on the length, the selected table, or the prime. -/
theorem denominator_exists (B H : ℝ) : ∃ d, Fits B H d := by
  let x := exp (-(20*(cost B H+log 2)))
  have p : 0 < x := exp_pos _
  obtain ⟨d,h⟩ := exists_nat_ge (6/x)
  exact ⟨max 6 d,le_max_left _ _,(div_le_iff₀ p).mp
    (h.trans (by exact_mod_cast le_max_right 6 d))⟩

variable {B H : ℝ}
def Local (g : Generator (2^d) L P I U) (A : Finset (ℕ × ℕ)) (sel : K → I) (B H : ℝ) :=
  ∃ (small : g.c.β ≤ 1/4) (r : ℕ) (f c : K → Reveal (Table.Cell (2^d) (L*P))),
    (∀ k, full (f k)) ∧ (∀ k, full (c k)) ∧ (∀ k, Refines (f k) (c k)) ∧
    (∀ k, Reveal.fair (product (Forest.cap g.c g.j)) (f k)) ∧
    (∀ k, let a := g.sample A (sel k)
      (∑ z, Occupancy.charge a z) ≤ B + J a small θ (scale a r)) ∧
    (∀ k, let a := g.sample A (sel k)
      readsJ a (scale a (r+rounds g.c.β P)) ≤ charge a.F (f k)) ∧
    (∀ k, charge (g.sample A (sel k)).F (c k) ≤ H) ∧
    √(P:ℝ) * (∑ k, G (f k) (c k) (refLaw A (Forest.cap g.c g.j))) ≤ (Fintype.card K:ℝ)

def Comparisons (R : Raw P (2^(D 26 P)) (Ω 26 P)) (B H : ℝ) :=
  ∀ e (he : e < P) (A : Finset (ℕ × ℕ)),
    (∀ z ∈ A, z.1 < 2^(D 26 P) ∧ 0 < z.2 ∧ z.2 ≤ Window.lengthAt P e*P) →
    let g := R.gen e he
    (A.card:ℝ) / (↑(2^(D 26 P):ℕ):ℝ) < Forest.cap g.c g.j →
    (Fintype.card R.I:ℝ)/2 ≤ Fintype.card (Good A (R.family.path e) R.split) →
    Local g A (fun k : Good A (R.family.path e) R.split => k.val) B H

variable {hp : 2 ≤ P} {R : Raw P (2^(D 26 P)) (Ω 26 P)}
theorem Ready.capacity (v : Ready (by decide : 2 ≤ 26) hp R)
    (large : 240*depthFactor (2^26) ≤ P)
    (fits : Fits B H d) (input : Comparisons R B H) : CapacityInput R 1 d := by
  intro e he A ha g short many
  obtain ⟨small,r,f,c,ff,fc,rf,ok,grouping,readCharge,coarse,overlap⟩ :=
    input e he A ha short many
  have hb : g.c.β = β := by unfold g; rw [v.cfg]; rfl
  have heta : g.c.η = 1/(P:ℝ)^100 := by unfold g; rw [v.cfg]; rfl
  have replace (k : Good A (R.family.path e) R.split) :
      let a := g.sample A k.val
      C a small (scale a (r+rounds g.c.β P)) ≤ 8*charge a.F (f k)+3 := by
    intro a
    obtain ⟨num,idx⟩ := v.idx
    have hk : a.k < P := by
      change (R.gen e he).index k.val < P
      rw [idx]
      exact (num k.val).isLt.trans_le (Nat.log2_self_le (by omega))
    have dep : a.d = D 26 P := v.depth e he
    have bound : a.d ≤ P^2 := dep.le.trans (depth_square large)
    apply (replace_reads a hp dep bound (v.height e he) hk heta small _).trans
    have j := (reads_info a (scale a (r+rounds g.c.β P))).trans
      (mul_le_mul_of_nonneg_left (readCharge k) (by norm_num))
    exact add_le_add j (by norm_num)
  let E := g.measured A (fun k : Good A (R.family.path e) R.split => k.val)
    (v.depth e he) (v.label e he) hp (by unfold Window.lengthAt; exact Nat.one_le_pow _ _ (by decide))
    (depth_square large) heta (by rw [hb]; norm_num [β]) small
    (show 0 < θ by norm_num [θ]) (by rw [hb]; norm_num [θ,β])
    (by norm_num [θ]) short r f c ff fc rf ok B H grouping replace coarse overlap
  have h : E.limit = cost B H := by
    change 2*((log 2+1+B+8+θ*(776*H+129*3+8*g.c.β))+776*θ*(log 13+8)) = _
    rw [hb]; rfl
  exact ⟨E,by rw [h,Nat.cast_one,one_mul]; exact fits.2⟩

theorem Ready.paths_of_comparisons (v : Ready (by decide : 2 ≤ 26) hp R)
    (large : 240*depthFactor (2^26) ≤ P) (fits : Fits B H d) (input : Comparisons R B H)
    (e : ℕ) (he : e < P) : Window.PathBound (R.family.path e) 1 d (2^(D 26 P)) P :=
  v.as_paths (v.capacity large fits input) (by decide) (by simpa using fits.1) e he
end
end SharpFlow.Advice.Eliminate.Traversal
