import JointTagCost
import SearchWorkComplete
import CheckWorkProgram
namespace SharpFlow.Advice.Eliminate.Wiring
open CheckWork Sampling.Flexible Sampling.Flexible.Tagged
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 2400

theorem subst_small {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) :
    Small (fun n => f (g n)) := by
  obtain ⟨r,h⟩ := hf
  exact ((hg.add (Small.const 2)).pow r).mono (fun i => h (g i))

theorem row_small : Small Prime.Search.rowIndex := by
  refine ⟨2,fun q => ?_⟩
  rw [(Prime.Search.query q).2.1]
  have h := Prime.fits q q le_rfl
  unfold Prime.slots Prime.bits at h
  nlinarith [Nat.log2_le_self (q-1), Nat.sub_le q 1]

/-- The input length and trial count are bounded even when q=0 or 1. -/
def rowCost (q : ℕ) := 8*(q+2) + (Prime.Search.select (Prime.bits q)).2

theorem row_work : Small rowCost := by
  have t : Small (fun q => Prime.bits q + 1) := Small.par.mono (by
    intro q; unfold Prime.bits; have := Nat.log2_le_self (q-1);omega)
  exact ((Small.const 8).mul Small.par).add
    (((Small.const 40).mul (t.pow 2)).mono (fun i => (Prime.Search.query i).2.2))

def prep (time : ℕ → ℕ) (u n : ℕ) := u + (n+2) + time n + (n+2)*(time n+1)
theorem prep_small {time u n : ℕ → ℕ} (ht : Small time) (hu : Small u) (hn : Small n) :
    Small (fun q => prep time (u q) (n q)) := by
  have t := subst_small ht hn
  have l := hn.add (Small.const 2)
  exact ((hu.add l).add t).add (l.mul (t.add (Small.const 1)))

/-- Reserve the pass over the tagged input pins and a complete scan of
the pin table for each gate record, in addition to generation itself. -/
def prices (S : Format) (time : ℕ → ℕ) : Work.Rates where
  row := rowCost
  slots := fun i => 8*(i+2)
  width := fun i => Dim.work i dX
  cert := fun i => Dim.work i dY
  verifier := fun i => prep time (Dim.work i dX + Dim.work i dY) (span i (S.tables i) (S.proofs i))
  decision := fun q => prep time (rowCost q + Dim.work (Prime.Search.rowIndex q) dX)
      (span q 0 (q+S.tables (Prime.Search.rowIndex q)))

theorem prices_small {S : Format} {k : ℕ} (h : S.bounds k)
    {time : ℕ → ℕ} (t : Small time) :
    ∃ e, (prices S time).Poly e := by
  have x := Dim.work_small dX
  have y := Dim.work_small dY
  have v : Small (fun i => span i (S.tables i) (S.proofs i)) :=
    ⟨_,fun i => (Format.spans h i).1⟩
  have w : Small (fun q => span q 0 (q+S.tables (Prime.Search.rowIndex q))) :=
    ⟨_,fun q => (Format.spans h q).2⟩
  exact ((((row_work.add ((Small.const 8).mul Small.par)).add x).add y).add
    (prep_small t (x.add y) v)).add (prep_small t (row_work.add (subst_small (f:=fun j => Dim.work j dX) (g:=Prime.Search.rowIndex) x row_small)) w)

end
end SharpFlow.Advice.Eliminate.Wiring
