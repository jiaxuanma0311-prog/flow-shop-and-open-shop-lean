import CurrentCostOpenPoly
import CurrentCostOpenSource
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

theorem fit (p : P) : Fits p := by
  induction p with
  | arg =>
    apply immediate 0 (by intros;rw [P.steps])
    intro n x
    rw [P.go]; omega
  | lit k =>
    apply immediate (k.log2+2) (by intros;rw [P.steps])
    intro n x
    rw [P.go,W.mass];omega
  | dim =>
    apply immediate 2 (by intros;rw [P.steps])
    intro n x
    have h := Nat.log2_le_self n
    rw [P.go,W.mass];omega
  | nil | flag _ =>
    apply immediate 1 (by intros;rw [P.steps])
    intro n x
    rw [P.go,W.mass];omega
  | rangeN k l => exact rangeN_fit k l
  | rangeL _ k l ih => exact rangeL_fit ih k l
  | bind _ _ ha hb => exact bind_fit ha hb
  | map a b ha hb | flat a b ha hb | keep a b ha hb =>
    apply loop_fit ha hb (by intros;rw [P.steps];rfl)
    intro n x
    have v := sweep (a.go n x).list (fun y => b.go n (.pair x y))
      (fun y => b.steps n (.pair x y)) (fun y => result b _ _)
    rw [P.go]
    first | exact v.1 | exact v.2.1 | exact v.2.2
  | branch a b c ha hb hc =>
    apply ternary ha hb hc (by intros;rw [P.steps])
    intro n x
    rw [P.go]
    split <;> omega
  | index a b c ha hb hc =>
    apply ternary ha hb hc (by intros;rw [P.steps])
    intro n x
    rw [P.go]
    have v := (a.go n x).select (b.go n x).num (c.go n x)
    omega
  | neg a ha =>
    apply unary ha (by intros;rw [P.steps])
    intro n x
    rw [P.go,W.mass];omega
  | l a ha | r a ha =>
    apply unary ha (by intros;rw [P.steps])
    intro n x
    rw [P.go]
    have y := (a.go n x).fst_bound
    have z := (a.go n x).snd_bound
    omega
  | len a ha =>
    apply unary ha (by intros;rw [P.steps])
    intro n x
    have y := (Nat.log2_le_self _).trans (a.go n x).len_bound
    rw [P.go,W.mass]
    omega
  | dedup a ha =>
    apply unary ha (by intros;rw [P.steps])
    intro n x
    have y := (distinct_bound _).trans (a.go n x).seq_bound
    rw [P.go]
    omega
  | sum a ha =>
    apply unary ha (by intros;rw [P.steps])
    intro n x
    have y := sum_bound (a.go n x).list
    have z := (a.go n x).seq_bound
    rw [P.go,W.mass]
    omega
  | pair a b ha hb | eq a b ha hb | lt a b ha hb | le a b ha hb |
      both a b ha hb | either a b ha hb | mem a b ha hb =>
    apply binary ha hb (by intros;rw [P.steps])
    intro n x
    rw [P.go,W.mass]
    omega
  | pos a b ha hb =>
    apply binary ha hb (by intros;rw [P.steps])
    intro n x
    rw [P.go,W.mass]
    have h := (Nat.log2_le_self _).trans ((rank_le (a.go n x) _).trans (b.go n x).len_bound)
    omega
  | cat a b ha hb =>
    apply binary ha hb (by intros;rw [P.steps])
    intro n x
    have u := append_bound (a.go n x).list (b.go n x).list
    have v := (a.go n x).seq_bound
    have w := (b.go n x).seq_bound
    rw [P.go]
    omega
  | add a b ha hb | mul a b ha hb =>
    apply binary ha hb (by intros;rw [P.steps])
    intro n x
    rw [P.go,W.mass]
    have u := log_add (a.go n x).num (b.go n x).num
    have v := log_mul (a.go n x).num (b.go n x).num
    have s := (a.go n x).numeric
    have t := (b.go n x).numeric
    omega
  | sub a b ha hb | div a b ha hb | mod a b ha hb =>
    apply binary ha hb (by intros;rw [P.steps])
    intro n x
    rw [P.go,W.mass]
    have u := log_up (Nat.sub_le (a.go n x).num (b.go n x).num)
    have v := log_up (Nat.div_le_self (a.go n x).num (b.go n x).num)
    have w := log_up (Nat.mod_le (a.go n x).num (b.go n x).num)
    have s := (a.go n x).numeric
    omega

def Algorithm.steps (p : Algorithm) (x : W) :=
  p.header.steps 0 x + p.program.steps (p.header.go 0 x).list.length x

/-- The evaluation tree has polynomial total bit volume, including the
unary header and the size of every intermediate value and loop input. -/
theorem size_control (p : Algorithm) :
    ∃ f, Poly f ∧ ∀ x : W, (p.eval x).mass ≤ p.steps x ∧ p.steps x ≤ f x.mass := by
  obtain ⟨f,hf,u⟩ := fit p.header
  obtain ⟨g,hg,v⟩ := fit p.program
  refine ⟨_,hf.add (hg.plug (hf.add .arg)),?_⟩
  intro x
  have hx := u x.mass 0 x (by omega)
  have n := (p.header.go 0 x).len_bound.trans ((result _ _ _).trans hx)
  refine ⟨(result _ _ _).trans (Nat.le_add_left _ _),Nat.add_le_add hx ?_⟩
  exact v _ _ _ (Nat.add_le_add_right n _)

#print axioms size_control

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
