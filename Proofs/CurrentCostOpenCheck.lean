import CurrentCostOpenNodes
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n : Nat} {x : W} {a b c d e f : P}

theorem bar_inj : Function.Injective codeBar := by
  intro p q
  cases p <;> cases q <;> simp [codeBar]

theorem node_inj {m l} : Function.Injective (@codeNode m l) := by
  intro s t
  cases s <;> cases t <;> simp [codeNode,injIdx.eq_iff,bar_inj.eq_iff]

theorem event_inj {m l} : Function.Injective (@codeEvent m l) := by
  intro s t
  cases s <;> cases t <;> simp [codeEvent,injIdx.eq_iff]

def weightP (a b : P) :=
  let check01 (s t : P) := (s.r.r.r.eq (.lit 0)).both (t.r.r.r.eq (.lit 1))
  ((a.test 0).either (b.test 0)).branch (.lit 3) <|
  (((a.test 2).both (b.test 2)).both ((check01 a b).either (check01 b a))).branch (.lit 4) <|
  ((a.test 2).either (b.test 2)).branch (.lit 2) <|
  (((a.test 1).both (b.test 1)).both ((a.r.r.l.test 0).both (b.r.r.l.test 0))).branch
    (.lit 2) (.lit 1)

theorem weight_at {s t : Site n} (h : a.go n x = codeNode s) (g : b.go n x = codeNode t) :
    (weightP a b).go n x = .nat (weight s t) := by
  cases s <;> cases t
  case path.path u p i v q j =>
    rcases i with _|_|i <;> rcases j with _|_|j <;>
      simp [weightP,P.test,P.go,h,g,codeNode,W.snd,W.fst,W.ok,weight]
  case leaf.leaf v z r w y s =>
    cases z <;> cases y <;>
      simp [weightP,P.test,P.go,h,g,codeNode,codeBar,W.snd,W.fst,W.ok,weight]
  all_goals simp [weightP,P.test,P.go,h,g,codeNode,W.snd,W.fst,W.ok,weight]

def checkP (s e t b es z : P) :=
  ((sideP s).eq (.flag false)).both <| ((sideP t).eq (.flag true)).both <|
  (b.eq (.flag true)).both <| (e.mem es).both <| (z.eq s).both <|
  ((lengthP e).eq (weightP s t)).both <| ((lengthP e).eq (weightP t s)).both <|
  (P.lit 0).lt (lengthP e)

theorem check_at {s t z : Site n} {j : Ev n} {u : Bool} {es : List (Ev n)}
    (h : a.go n x = codeNode s) (g : b.go n x = codeEvent j)
    (v : c.go n x = codeNode t) (y : d.go n x = .bit u)
    (w : e.go n x = codeList codeEvent es) (r : f.go n x = codeNode z) :
    (checkP a b c d e f).go n x = W.bit (Instr.check.eval n (s,j,t,u,es,z)) := by
  have mem : codeEvent j ∈ es.map codeEvent ↔ j ∈ es := by simp [event_inj.eq_iff]
  simp [checkP,P.go,side_at h,side_at v,g,y,w,r,h,length_at g,weight_at h v,weight_at v h,
    W.ok,W.num,node_inj.eq_iff,mem,Instr.eval]

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
