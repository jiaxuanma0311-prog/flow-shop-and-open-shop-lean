import CurrentCostOpenMass
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

/-- Total binary size of the evaluation tree. This counts both sides
of a conditional even if the evaluator short-circuits. Each loop body
is charged once per actual input record. -/
def P.steps (n : Nat) : P → W → Nat
  | .arg,x => n+x.mass+(P.go n (.arg) x).mass+1 + (0)
  | .dim,x => n+x.mass+(P.go n (.dim) x).mass+1 + (0)
  | .lit k,x => n+x.mass+(P.go n (.lit k) x).mass+1 + (0)
  | .flag u,x => n+x.mass+(P.go n (.flag u) x).mass+1 + (0)
  | .nil,x => n+x.mass+(P.go n (.nil) x).mass+1 + (0)
  | .rangeN k extra,x => n+x.mass+(P.go n (.rangeN k extra) x).mass+1 + (0)
  | .l a,x => n+x.mass+(P.go n (.l a) x).mass+1 + (a.steps n x)
  | .r a,x => n+x.mass+(P.go n (.r a) x).mass+1 + (a.steps n x)
  | .neg a,x => n+x.mass+(P.go n (.neg a) x).mass+1 + (a.steps n x)
  | .len a,x => n+x.mass+(P.go n (.len a) x).mass+1 + (a.steps n x)
  | .rangeL a k extra,x => n+x.mass+(P.go n (.rangeL a k extra) x).mass+1 + (a.steps n x)
  | .sum a,x => n+x.mass+(P.go n (.sum a) x).mass+1 + (a.steps n x)
  | .dedup a,x => n+x.mass+(P.go n (.dedup a) x).mass+1 + (a.steps n x)
  | .pair a b,x => n+x.mass+(P.go n (.pair a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .add a b,x => n+x.mass+(P.go n (.add a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .sub a b,x => n+x.mass+(P.go n (.sub a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .mul a b,x => n+x.mass+(P.go n (.mul a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .div a b,x => n+x.mass+(P.go n (.div a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .mod a b,x => n+x.mass+(P.go n (.mod a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .eq a b,x => n+x.mass+(P.go n (.eq a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .lt a b,x => n+x.mass+(P.go n (.lt a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .le a b,x => n+x.mass+(P.go n (.le a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .both a b,x => n+x.mass+(P.go n (.both a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .either a b,x => n+x.mass+(P.go n (.either a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .pos a b,x => n+x.mass+(P.go n (.pos a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .mem a b,x => n+x.mass+(P.go n (.mem a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .cat a b,x => n+x.mass+(P.go n (.cat a b) x).mass+1 + (a.steps n x + b.steps n x)
  | .branch a b c,x => n+x.mass+(P.go n (.branch a b c) x).mass+1 + (a.steps n x + b.steps n x + c.steps n x)
  | .index a b c,x => n+x.mass+(P.go n (.index a b c) x).mass+1 + (a.steps n x + b.steps n x + c.steps n x)
  | .map a b,x => n+x.mass+(P.go n (.map a b) x).mass+1 + (a.steps n x + ((a.go n x).list.map (fun y => b.steps n (.pair x y))).sum)
  | .flat a b,x => n+x.mass+(P.go n (.flat a b) x).mass+1 + (a.steps n x + ((a.go n x).list.map (fun y => b.steps n (.pair x y))).sum)
  | .keep a b,x => n+x.mass+(P.go n (.keep a b) x).mass+1 + (a.steps n x + ((a.go n x).list.map (fun y => b.steps n (.pair x y))).sum)
  | .bind a b,x => n+x.mass+(P.go n (.bind a b) x).mass+1 + (a.steps n x + b.steps n (a.go n x))

theorem covered (p : P) (n : Nat) (x : W) :
    n+x.mass+(p.go n x).mass+1 ≤ p.steps n x := by
  cases p <;> rw [P.steps] <;> exact Nat.le_add_right _ _

theorem result (p : P) (n : Nat) (x : W) :
    (p.go n x).mass ≤ p.steps n x := by
  have h := covered p n x
  omega

/-- Positive-coefficient polynomials in one size variable, written
with composition as a convenience. -/
inductive Poly : (Nat → Nat) → Prop where
  | lit (c : Nat) : Poly (fun _ => c)
  | arg : Poly (fun x => x)
  | add {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x * g x)
  | plug {f g} : Poly f → Poly g → Poly (fun x => f (g x))

def Fits (p : P) := ∃ f, Poly f ∧ ∀ m n (x : W), n+x.mass ≤ m → p.steps n x ≤ f m

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
