import PathWorkFinish
import PathWorkTime
import JointInstance
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open SharpFlow SharpFlow.Advice.Eliminate SharpFlow.Tests.Ports.Numbered

/-- Place the third index in an array as well, so the reduction can read
    a path coordinate without replaying the traversal. -/
abbrev Paths := Array (Array (Array ℕ))

def flatten (u : Array (Array (List ℕ))) : Paths :=
  u.map fun row => row.map List.toArray

def readPath (u : Paths) (e z j : ℕ) :=
  (u[e]?.bind fun row => row[z]?.bind fun xs => xs[j]?)

def compilePaths (H : Provider) (b P : ℕ) (t : Ordered b P) : Paths :=
  flatten (enumerate (cached H b P t) b P).1

def bill (H : Provider) (b P : ℕ) (t : Ordered b P) :=
  inputFee H b P + (enumerate (cached H b P t) b P).2 + copyFee b P

theorem bill_bound (H : Provider) (b P : ℕ) (hp : 2 ≤ P) (t : Ordered b P) :
    bill H b P t ≤ 2^((Exp.complete H b).c*P) :=
  (Nat.add_le_add_right (Nat.add_le_add (fee_inputs H b P hp)
    (enumerate_fee (cached H b P t) b P hp)) _).trans ((Exp.complete H b).ok P hp)

theorem flatten_at (u : Array (Array (List ℕ))) (e z j : ℕ) :
    readPath (flatten u) e z j = ((u[e]?.bind fun row => row[z]?).bind fun xs => xs[j]?) := by
  simp only [readPath,flatten,Array.getElem?_map]
  cases h : u[e]? with
  | none => rfl
  | some row =>
    change ((row.map List.toArray)[z]?.bind fun xs => xs[j]?) =
      (row[z]?.bind fun xs => xs[j]?)
    rw [Array.getElem?_map]
    cases row[z]? with
    | none => rfl
    | some xs => exact List.getElem?_toArray

theorem dimensions (H : Provider) (b P : ℕ) (t : Ordered b P) :
    (compilePaths H b P t).size = P ∧ ∀ e < P,
      ((compilePaths H b P t)[e]?.getD #[]).size = 2^seedSize b P := by
  constructor
  · simp [compilePaths,flatten,enumerate]
  intro e he
  have eq : (List.range P)[e]? = some e := by
    rw [List.getElem?_eq_getElem (by simpa using he),List.getElem_range]
  simp only [compilePaths,flatten,Array.getElem?_map,enumerate,List.getElem?_toArray,
    List.getElem?_map,eq]
  change ((line (cached H b P t) b P e).1.map List.toArray).size = _
  simp [line]

noncomputable section
def ordered {b P : ℕ} (t : Deck b P) : Ordered b P :=
  fun w j => t ((endCode _).symm w) j.val

theorem ordered_good {b P : ℕ} {t : Deck b P} (v : Valid t) : Valid (tableOf (ordered t)) := by
  intro Q _ size p x
  have same (w : Bits (rowsize b P)) :
      onRow p (tableOf (ordered t) w) (width P.log2) x = onRow p (t w) (width P.log2) x := by
    apply row_ext
    intro i hi
    simp [tableOf,ordered,hi]
  simp_rw [same]
  exact v Q size p x

theorem checked_advice {b i : ℕ} (hb : 2 ≤ b) (w : SharpFlow.Advice.Bits)
    (ok : ¬ ∃ y : SharpFlow.Advice.Bits, y.length = (shapeFor i hb).proofBits ∧
      (shapeFor i hb).check w y = true) :
    Valid (tableOf (ordered (b:=b) (P:=i+2) ((shapeFor i hb).table w))) :=
  ordered_good (((shapeFor i hb).check_complete w).mp ok).2

/-- A single denominator works for all b, all sufficiently large P, all
    accepted ordered advice tables, and every uniform graph provider. -/
theorem result :
    ∃ d : ℕ, 6 ≤ d ∧ ∀ (H : Provider) (b : ℕ), 26 ≤ b →
    ∀ P, 240*depthFactor (2^b) ≤ P → Orders.threshold b ≤ P →
    ∀ t : Ordered b P, Valid (tableOf t) →
    bill H b P t ≤ 2^((Exp.complete H b).c*P) ∧
    seedSize b P ≤ coeff b*P ∧
    ∃ f : Tests.Family P (ID b P), f.size = 2^D b P ∧ FamilyData f 1 d ∧
      ∀ e, e < P →
        Window.PathBound (f.path e) 1 d (2^D b P) P ∧
        ∀ z : ID b P, ∀ j : Fin (Window.lengthAt P e),
          readPath (compilePaths H b P t) e z.val j.val = some (f.path e z j) := by
  obtain ⟨d,fit⟩ := denominator_exists 501 100
  refine ⟨d,fit.1,?_⟩
  intro H b hb P large big t ok
  have hb' : 2 ≤ b := by omega
  have hp : 2 ≤ P := by unfold depthFactor at large;omega
  let v := instantiate H t ok
  let f := family v hb' hp large
  have good : FamilyData f 1 d := actual v hb' hp large hb big fit
  refine ⟨bill_bound _ _ _ hp _,linear _ _ hp,f,rfl,good,fun e he =>
    ⟨good.path (by decide) (by simpa using fit.1) e he,?_⟩⟩
  intro z j
  rw [compilePaths,flatten_at]
  exact printed v hb' hp large e he z j

#print axioms result
#print axioms checked_advice
end
end PathWork
