import CurrentCostOpenSide
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n : Nat} {x : W} {a b c d f : P} {s : Site n}

def starOtherP (s r : P) :=
  (s.test 0).branch (lf s.r.l s.r.r (r.eq (entryP s.r.r))) <|
  (s.test 1).branch (.tag 0 (s.r.l.pair s.r.r.l)) s

def mainOtherP (s : P) :=
  ((s.test 1).both (s.r.r.l.test 0)).branch
    (lf s.r.l (mainB (shiftP s.r.r.l.r s.r.r.r)) s.r.r.r.neg) s

def pathOne (t o s v : P) :=
  ((s.test 1).both (s.r.r.l.test 2)).branch (pathN o.l o.r (.lit 0)) <|
    (s.test 2).branch (lf v (occB t (.lit 0)) (.flag true)) s

def pathStep (s : P) (j : Nat) :=
  (s.test 2).branch
    (pathN s.r.l s.r.r.l ((s.r.r.r.eq (.lit j)).branch (.lit (j+1)) (.lit j))) s

def readP (s e : P) := (s.test 3).branch (pathN e.r.l e.r.r (.lit 2)) <|
  (s.test 2).branch (.tag 3 e.r.l) s

def otherP (q t o s e : P) :=
  (e.test 0).branch s <|
  (e.test 1).branch (starOtherP s e.r.r) <|
  (e.test 2).branch (mainOtherP s) <|
  (e.test 3).branch (middleP q s) <|
  (e.test 4).branch (sideOtherP s e.r.r.r) <|
  (e.test 5).branch (pathOne t o s e.r) <|
  (e.test 6).branch (pathStep s 0) <|
  (e.test 7).branch (pathStep s 1) (readP s e)

theorem other_at {q t : Nat} {o : Loc n} {e : Ev n}
    (qa : a.go n x = .nat q) (tb : b.go n x = .nat t) (oc : c.go n x = spot o)
    (sd : d.go n x = codeNode s) (ef : f.go n x = codeEvent e) :
    (otherP a b c d f).go n x = codeNode (other q t o s e) := by
  cases e with
  | empty => simp [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok,sd,other]
  | middle v r =>
    simp only [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok,W.nat.injEq,decide_eq_true_eq]
    exact middle_at qa sd
  | side v r u =>
    have hu : f.r.r.r.go n x = .bit u := by simp only [P.go,ef]; rfl
    simp [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok]
    exact side_other_at sd hu
  | star v r =>
    simp [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok]
    cases s with
    | center z bar =>
      have hb : d.r.r.go n x = codeBar bar := by simp only [P.go,sd]; rfl
      simp [starOtherP,P.go,P.test,lf,P.tag,ref_at hb,sd,ef,codeEvent,codeNode,W.snd,
        W.fst,W.ok,other]
      cases r <;> cases refEntry bar <;> rfl
    | _ => simp [starOtherP,P.go,P.test,P.tag,sd,codeNode,W.snd,W.fst,W.ok,other]
  | main v r u =>
    simp [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok]
    cases s with
    | leaf v bar b =>
      cases bar <;> cases b <;>
        simp [mainOtherP,P.go,P.test,sd,codeNode,codeBar,W.fst,W.snd,W.ok,W.num,
          lf,mainB,P.tag,shiftP,up,down,other]
    | _ => simp [mainOtherP,P.go,P.test,sd,codeNode,W.fst,W.ok,other]
  | path1 v =>
    simp [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok]
    cases s with
    | leaf v bar b =>
      cases bar <;> simp [pathOne,P.go,P.test,sd,codeNode,codeBar,W.fst,W.snd,W.ok,
          pathN,P.tag,oc,spot,codePair,other]
    | _ => simp [pathOne,P.go,P.test,sd,codeNode,W.fst,W.snd,W.ok,other,
        lf,occB,P.tag,tb,ef,codeEvent,codeBar]
  | path2 v | path3 v =>
    simp [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok]
    cases s <;> simp [pathStep,P.go,P.test,sd,codeNode,W.fst,W.snd,W.ok,
      P.tag,pathN,other]
    all_goals split <;> rfl
  | readout c p =>
    simp [otherP,P.go,P.test,ef,codeEvent,W.fst,W.ok]
    cases s <;> simp [readP,P.go,P.test,sd,codeNode,W.fst,W.snd,W.ok,P.tag,pathN,
      ef,codeEvent,other]

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
