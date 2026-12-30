import JointPacked
import JointAction
namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open Sampling.Flexible.Tagged
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-- i is P-2. The public length is presented in unary, without the SAT instance. -/
def Good (i : ℕ) := ValidTable format CheckWork.run i
def Extendible (i : ℕ) (v : Bits) :=
  v.length ≤ CheckWork.numX i ∧
  ∃ u : Bits, u.length = CheckWork.numX i - v.length ∧
    ∀ y : Bits, y.length = CheckWork.numY i → CheckWork.run i (v ++ u) y = false

theorem extend_iff (i : ℕ) (v : Bits) :
    Extendible i v ↔ ∃ u : Bits, Good i (v ++ u) := by
  constructor
  · rintro ⟨h,u,hu,clear⟩
    refine ⟨u,?_,?_⟩
    · change (v++u).length = CheckWork.numX i
      rw [List.length_append]
      omega
    · rintro ⟨y,l,hit⟩
      rw [clear y l] at hit
      contradiction
  · rintro ⟨u,e,cert⟩
    change (v++u).length = CheckWork.numX i at e
    rw [List.length_append] at e
    refine ⟨by omega,u,by omega,fun y hy => ?_⟩
    exact Bool.eq_false_iff.mpr (fun h => cert ⟨y,hy,h⟩)

theorem start (i : ℕ) : Extendible i [] := by
  obtain ⟨w,hw⟩ := exists_table i
  exact (extend_iff i []).mpr ⟨w,hw⟩

/-- Runtime code has access only to answers for the prefixes it queries. -/
def extract (ask : ℕ → Bits → Bool) (i : ℕ) :=
  recover (fun v _ => ask i v) [] (CheckWork.numX i)

theorem extract_ok (ask : ℕ → Bits → Bool)
    (ok : ∀ i v, v.length ≤ CheckWork.numX i → (ask i v = true ↔ Extendible i v))
    (i : ℕ) : Good i (extract ask i) := by
  classical
  let test := fun v => decide (Good i v)
  have eq (v : Bits) (k : ℕ) (size : v.length+k=CheckWork.numX i) :
      ask i v = true ↔ extension test v k := by
    rw [ok i v (by omega),extend_iff]
    simp only [extension,test,decide_eq_true_eq]
    refine exists_congr fun y => ⟨fun h => ⟨?_,h⟩,And.right⟩
    have e : (v++y).length = CheckWork.numX i := h.1
    rw [List.length_append] at e
    omega
  obtain ⟨w,hw⟩ := exists_table i
  have startOK : extension test [] (CheckWork.numX i) :=
    ⟨w,hw.1,decide_eq_true (show Good i ([]++w) from hw)⟩
  exact of_decide_eq_true (succeeds (ask:=fun v _ => ask i v) eq
    (v:=[]) (k:=CheckWork.numX i) (Nat.zero_add _) startOK)

end SharpFlow.Advice.Eliminate.Wiring.Padding
