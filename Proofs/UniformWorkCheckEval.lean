import UniformWorkCheckMatrix

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open CheckWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D : Class} {m : Native D}


namespace Checker

def Computes (m : Native D) (e : Code) :=
  ∀ {u x w env : W → W}, m.poly u → m.poly x → m.poly w → m.poly env →
    m.poly (fun s => W.nat (values u x w env e s []))

theorem select_num {u j : W → W} (hu : m.poly u) (hj : m.poly j) :
    m.poly (fun s => W.nat ((numbers (u s))[(j s).num]?.getD 0)) := by
  simp only [nth_num]
  have a := m.add (m.key hu hj (m.const (.nat 0))) (m.const (.nat 0))
  simp only [W.num,Nat.add_zero] at a
  exact a

theorem computed_layers (h : CheckOps m) (n l : Dim) {a c : Code}
    (ha : Computes m a) (hc : Computes m c) {u x w env : W → W}
    (hu : m.poly u) (hx : m.poly x) (hw : m.poly w) (he : m.poly env) :
    m.poly (fun s => seq ((stripes u x w env l a c s (n.val (u s).list.length)).map W.nat)) := by
  let F := fun s i => seq ((stripes u x w env l a c s i).map W.nat)
  have left := m.left m.identity
  have init : m.poly (fun s => F s 0) := by
    apply table h hu l (fun s q => values u x w env a s [q])
    exact ha (m.compose left hu) (m.compose left hx) (m.compose left hw)
      (m.pair (m.right m.identity) (m.compose left he))
  let update := fun (t : W) q => total (l.val (u t.fst.fst).list.length)
    (fun j => values u x w env c t.fst.fst [j,q,t.fst.snd.num] * (numbers t.snd)[j]?.getD 0)
  have two := m.left left
  have three := m.left two
  have four := m.left three
  have step := table h (m.compose two hu) l update (by
    apply sum h (m.compose three hu) l
      (fun t j => values u x w env c t.fst.fst.fst [j,t.snd.num,t.fst.fst.snd.num] *
        (numbers t.fst.snd)[j]?.getD 0)
    have coeff := hc (m.compose four hu) (m.compose four hx) (m.compose four hw)
      (m.pair (m.right m.identity) (m.pair (m.right left)
         (m.pair (m.right three) (m.compose four he))))
    exact m.mul coeff (select_num (m.right two) (m.right m.identity)))
  refine h.loop (n:=fun s => n.val (u s).list.length) (F:=F) (budget_small n l a c)
    (m.pair hu he) (check_dim h hu n) init step ?_ (stripe_bound u x w env n l a c)
  intro s i _
  simp only [update,W.fst,W.snd,W.num,F,num_array]
  rfl

theorem computed_product (h : CheckOps m) (n l : Dim) {a c z : Code}
    (ha : Computes m a) (hc : Computes m c) (hz : Computes m z) :
    Computes m (.mat n l a c z) := by
  intro u x w env hu hx hw he
  have left := m.left m.identity
  have rows := computed_layers h n l ha hc hu hx hw he
  have last := hz (m.compose left hu) (m.compose left hx) (m.compose left hw)
    (m.pair (m.right m.identity) (m.compose left he))
  have read := select_num (m.compose left rows) (m.right m.identity)
  simp only [num_array] at read
  apply sum h hu l (fun s j => values u x w env z s [j] *
    (stripes u x w env l a c s (n.val (u s).list.length))[j]?.getD 0)
  exact m.mul last read

end Checker

end SharpFlow.Advice.Eliminate.UniformWork
