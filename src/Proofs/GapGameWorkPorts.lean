import GapGameWorkIndex

namespace FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered
namespace Ports
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] (H : Provider)
    (E : Index X) (Z : Index Y) (f : X → Y) (u : ℕ)

abbrev fibre (y : Y) := E.fibre f y
abbrev slots (y : Y) := (fibre E f y).prod (Index.fin (degreeOf u))

def moveAt (y : Y) (x : {x // f x = y}) (k : Port u) : {x // f x = y} :=
  walk H (fibre E f y).rank (degreeOf u) x k

/-- Matrix compilation occurs outside the port loop. All fibres
    have the same output type, even though their lengths differ. -/
def block (y : Y) : Array X × ℕ :=
  let F := fibre E f y
  let n := F.items.length
  let A := compile H n (degreeOf u)
  let R := slots E f u y
  (R.load (fun p => (move F.rank A.1 p.1 p.2).val),
    A.2 + 16*(E.items.length+1) + R.items.length * (16*(n+1)))

def build : Array (Array X) × ℕ :=
  let rows := Z.items.map (block H E f u)
  ((rows.map Prod.fst).toArray,(rows.map Prod.snd).sum + 8*Z.items.length+1)

def lookup (T : Array (Array X)) (x : X) (k : Port u) : Option X := do
  let row ← Z.read T (f x)
  (slots E f u (f x)).read row (⟨x,rfl⟩,k)

theorem stored (x : X) (k : Port u) :
    lookup E Z f u (build H E Z f u).1 x k =
      some (moveAt H E f u (f x) ⟨x,rfl⟩ k).val := by
  have e : (build H E Z f u).1 = Z.load (fun y => (block H E f u y).1) := by
    simp [build,Index.load,Function.comp_def]
  rw [e]
  unfold lookup
  rw [Index.reads]
  simp only [Option.some_bind,block]
  exact Index.reads _ _ _

variable {u}
theorem correct [Fintype X] (hu : 16 ≤ u) (y : Y) :
    (∀ k, Function.Injective (fun x => moveAt H E f u y x k)) ∧
    (∀ (g : {x // f x = y} → ℝ), avg g = 0 →
      avg (fun x => avg (fun k => g (moveAt H E f u y x k)) ^2) ≤
        1 / ((u:ℝ)^8)^2 * avg (fun x => g x ^2)) :=
  SharpFlow.Tests.Ports.Numbered.reduced H (fibre E f y).rank hu

def fee (H : Provider) (e z d : ℕ) :=
  z * ((H.constant + 136)*(e+d+1)^(H.exponent+8) +
    16*(e+1) + (e*d)*(16*(e+1))) + 8*z+1

theorem bound (hu : 16 ≤ u) :
    (build H E Z f u).2 ≤ fee H E.items.length Z.items.length (degreeOf u) := by
  simp only [build,List.map_map,Function.comp_def,fee]
  refine Nat.add_le_add (Nat.add_le_add (Z.sum_bound _ ?_) le_rfl) le_rfl
  intro y
  have small := E.fibre_le f y
  have ok := degreeOk hu
  have core := SharpFlow.Tests.Ports.Numbered.fee H ok.1 ok.2 (fibre E f y).items.length
  have size : (slots E f u y).items.length = (fibre E f y).items.length * degreeOf u := by
    simp only [slots,Index.prod,Index.fin,List.length_product,List.length_finRange]
  simp only [block,size]
  unfold fibre at core
  gcongr
  exact core.trans (by gcongr)
end Ports
end FlowShop.Game.Projection.Bundle.Apply.Work

