import UniformWorkCheckEval

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open CheckWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D : Class} {m : Native D}

namespace Checker

theorem decide_eq {a b : W → Nat} (ha : m.poly (fun s => W.nat (a s)))
    (hb : m.poly (fun s => W.nat (b s))) :
    m.poly (fun s => W.bit (decide (a s = b s))) := by
  have e := m.eq ha hb
  simp only [W.nat.injEq] at e
  exact e

theorem computed_op (o : Op) {a b : W → Nat} (ha : m.poly (fun s => W.nat (a s)))
    (hb : m.poly (fun s => W.nat (b s))) :
    m.poly (fun s => W.nat (o.run (a s) (b s))) := by
  cases o with
  | add => exact m.add ha hb
  | mul => exact m.mul ha hb
  | lt =>
    have e := m.branch (m.lt ha hb) (m.const (.nat 1)) (m.const (.nat 0))
    simp only [Op.run,apply_ite W.nat,W.ok,W.num,decide_eq_true_eq] at e ⊢
    exact e
  | ne =>
    have e := m.branch (decide_eq ha hb) (m.const (.nat 0)) (m.const (.nat 1))
    simp only [Op.run,apply_ite W.nat,W.ok,decide_eq_true_eq] at e ⊢
    exact e

theorem bit_at (x : W) (j : Nat) :
    atBit (x.list.map W.ok) j = (x.list[j]?.getD (.bit false)).ok := by
  rw [atBit,List.getElem?_map]
  cases x.list[j]? <;> rfl

theorem computed_bit {x : W → W} {j : W → Nat} (hx : m.poly x)
    (hj : m.poly (fun s => W.nat (j s))) :
    m.poly (fun s => W.nat (input ((x s).list.map W.ok) (j s))) := by
  have a := m.key hx hj (m.const (.bit false))
  have e := m.branch a (m.const (.nat 1)) (m.const (.nat 0))
  simp only [CheckWork.input,apply_ite W.nat,bit_at,W.num] at e ⊢
  exact e

theorem eval (h : CheckOps m) (e : Code) : Computes m e := by
  induction e with
  | num d =>
    intro u x w env hu _ _ _
    exact check_dim h hu d
  | idx j =>
    intro u x w env _ _ _ he
    exact select_num he (m.const (.nat j))
  | bit b _ a =>
    intro u x w env hu hx hw he
    cases b
    · exact computed_bit hx (a hu hx hw he)
    · exact computed_bit hw (a hu hx hw he)
  | op o _ _ a b =>
    intro u x w env hu hx hw he
    exact computed_op o (a hu hx hw he) (b hu hx hw he)
  | zero _ _ _ a b c =>
    intro u x w env hu hx hw he
    have test := decide_eq (a hu hx hw he) (m.const (.nat 0))
    have e := m.branch test (b hu hx hw he) (c hu hx hw he)
    simp only [values,List.nil_append,CheckWork.Code.eval,apply_ite W.nat,W.ok,decide_eq_true_eq] at e ⊢
    exact e
  | power a b =>
    intro u x w env hu _ _ _
    have e := check_power h (check_dim h hu a) (check_indices h hu b)
    simp only [W.num,list_seq,List.length_map,List.length_range] at e
    exact e
  | sum d a ia =>
    intro u x w env hu hx hw he
    have left := m.left m.identity
    exact sum h hu d (fun s j => values u x w env a s [j])
      (ia (m.compose left hu) (m.compose left hx) (m.compose left hw)
        (m.pair (m.right m.identity) (m.compose left he)))
  | mat n l _ _ _ a c z => exact computed_product h n l a c z

end Checker

theorem check_eval (h : CheckOps m) (e : Code) {u x w env : W → W}
    (hu : m.poly u) (hx : m.poly x) (hw : m.poly w) (he : m.poly env) :
    m.poly (fun s => W.nat (e.eval (u s).list.length ((x s).list.map W.ok)
      ((w s).list.map W.ok) ((env s).list.map W.num))) :=
  Checker.eval h e hu hx hw he

theorem check_run (h : CheckOps m) {u x w : W → W}
    (hu : m.poly u) (hx : m.poly x) (hw : m.poly w) :
    m.poly (fun s => W.bit (CheckWork.run (u s).list.length
      ((x s).list.map W.ok) ((w s).list.map W.ok))) :=
  Checker.decide_eq (check_eval h CheckWork.verifier hu hx hw (m.const .nil)) (m.const (.nat 1))

#print axioms check_run


end SharpFlow.Advice.Eliminate.UniformWork
