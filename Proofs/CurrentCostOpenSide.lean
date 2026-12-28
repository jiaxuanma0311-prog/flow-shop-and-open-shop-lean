import CurrentCostOpenFrame
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n : Nat} {x : W} {a b c d f : P} {s : Site n}

def lf (v z e : P) := P.tag 1 (v.pair (z.pair e))
def mainB (q : P) := P.tag 0 q
def armB (q e : P) := P.tag 1 (q.pair e)
def occB (q r : P) := P.tag 2 (q.pair r)
def pathN (u p e : P) := P.tag 2 (u.pair (p.pair e))
def up (t : P) := t.add (.lit 1)
def down (t : P) := t.sub (.lit 1)
def shiftP (u e : P) := e.branch (down u) (up u)
def nowP (q v t u : P) :=
  (t.eq (.lit 0)).branch (u.branch
    (lf v (mainB ((P.lit 4).mul ((P.lit 4).mul q))) (.flag false))
    (lf v (mainB (.lit 0)) (.flag true))) (lf v (armB (down t) u) (.flag false))
def middleP (q s : P) :=
  let v := s.r.l
  let z := s.r.r.l
  let e := s.r.r.r
  (s.test 1).branch
    ((z.test 0).branch (lf v (armB (.lit 0) e.neg) (.flag true))
     ((z.test 1).branch
        (e.branch (nowP q v z.r.l z.r.r)
          (lf v (armB (up z.r.l) z.r.r) (.flag true)))
        (lf v (occB z.r.l (shiftP z.r.r e)) e.neg))) s

theorem middle_at {q : Nat} {o : Loc n} {t : Nat} {v : V n} {r : Bool}
    (h : a.go n x = .nat q) (g : b.go n x = codeNode s) :
    (middleP a b).go n x = codeNode (other q t o s (.middle v r)) := by
  cases s with
  | leaf u bar e =>
    cases bar <;> cases e <;>
      simp [middleP,P.test,P.go,P.tag,lf,armB,occB,mainB,shiftP,up,down,nowP,h,g,
        codeNode,codeBar,W.fst,W.snd,W.ok,W.num,other,now,Sparse.links,Sparse.steps]
    all_goals repeat' first | rfl | split
  | _ => simp [middleP,P.test,P.go,g,codeNode,W.fst,W.ok,other]

def crossP (a b : P) := b.branch a a.neg
def donateP (v j : P) :=
  (j.odd.eq (j.div (.lit 4)).odd).branch (lf v (mainB j) (.flag false))
    (lf v (mainB (up j)) (.flag true))
def sourceP (t a u : P) :=
  (((P.lit 4).mul t).add ((P.lit 2).mul u.digit)).add (crossP t.odd a).digit
def supplyP (o r e u : P) :=
  let member := (e.branch (.lit 3) (.lit 2)).le r
  (((P.lit 4).mul o).add ((P.lit 2).mul (crossP member u).digit)).add r.odd.digit
def destP (t a u : P) :=
  (t.odd.digit.add ((P.lit 2).mul (crossP (t.div (.lit 2)).odd u).digit)).add
    ((a.both t.odd.neg).branch (.lit 2) (.lit 0))

def sideOtherP (s u : P) :=
  let v := s.r.l
  let z := s.r.r.l
  let e := s.r.r.r
  let j := e.branch (down z.r) z.r
  let t := z.r.l
  let b := z.r.r
  (s.test 1).branch
    ((z.test 0).branch (lf v (armB (j.div (.lit 4)) (j.odd.eq (j.div (.lit 4)).odd))
      (.flag true)) <|
     (z.test 1).branch
      (e.branch (donateP v (sourceP t b u))
        (lf v (occB (t.div (.lit 4)) (destP t b u)) b))
      (lf v (armB (supplyP t b e u) e) (.flag false))) s

theorem digit_eval {u : Bool} (h : a.go n x = .bit u) :
    a.digit.go n x = .nat (digit u) := digit_at h
theorem cross_at {u v : Bool} (h : a.go n x = .bit u) (g : b.go n x = .bit v) :
    (crossP a b).go n x = .bit (phase u v) := by
  cases v <;> simp [crossP,P.go,h,g,phase,W.ok]

theorem source_at {t : Nat} {u v : Bool} (h : a.go n x = .nat t) (g : b.go n x = .bit u)
    (w : c.go n x = .bit v) :
    (sourceP a b c).go n x = .nat (donorIndex t u v) := by
  have hr := digit_at (cross_at (odd_at h) g)
  simp only [sourceP,P.go,hr,digit_at w,W.num,h]
  rfl

theorem supply_at {o r : Nat} {e u : Bool} (h : a.go n x = .nat o) (g : b.go n x = .nat r)
    (w : c.go n x = .bit e) (y : d.go n x = .bit u) :
    (supplyP a b c d).go n x = .nat (supplyIndex o r e u) := by
  have r1 : ((c.branch (.lit 3) (.lit 2)).le b).go n x = .bit (memberBit r e) := by
    cases e <;> simp [P.go,W.ok,W.num,w,g,memberBit]
  have r2 := digit_at (cross_at r1 y)
  simp only [supplyP,P.go,r2,digit_at (odd_at g),W.num,h]
  rfl

theorem dest_at {t : Nat} {u v : Bool} (h : a.go n x = .nat t) (g : b.go n x = .bit u)
    (w : c.go n x = .bit v) :
    (destP a b c).go n x = .nat (destination t u v) := by
  have r1 : (a.div (.lit 2)).go n x = .nat (t/2) := by simp only [P.go,h];rfl
  have hr := digit_at (cross_at (odd_at r1) w)
  simp only [destP,P.go,hr,digit_at (odd_at h),odd_at h,W.num,W.ok,g,destination]
  by_cases hit : (u && !odd t) = true <;> simp only [hit,if_true,if_false]
  all_goals rfl

theorem donate_at {q : Nat} {v : V n} (h : a.go n x = idx v) (g : b.go n x = .nat q) :
    (donateP a b).go n x = codeNode (n:=N n) (donor v q) := by
  simp [donateP,P.go,P.odd,h,g,W.ok,W.num,lf,mainB,P.tag,up,donor,odd]
  split <;> rfl

theorem side_other_at {q : Nat} {o : Loc n} {t : Nat} {v : V n} {r u : Bool}
    (h : a.go n x = codeNode s) (g : b.go n x = .bit u) :
    (sideOtherP a b).go n x = codeNode (other q t o s (.side v r u)) := by
  cases s with
  | leaf z bar e =>
    have hv : a.r.l.go n x = idx z := by simp only [P.go,h];rfl
    have he : a.r.r.r.go n x = .bit e := by simp only [P.go,h];rfl
    cases bar with
    | main m =>
      cases e <;> simp [sideOtherP,P.test,P.go,P.tag,lf,armB,P.odd,h,g,down,
        codeNode,codeBar,W.fst,W.snd,W.ok,W.num,other,linkAt,odd]
    | arm t l =>
      have ht : a.r.r.l.r.l.go n x = .nat t := by simp only [P.go,h];rfl
      have hl : a.r.r.l.r.r.go n x = .bit l := by simp only [P.go,h];rfl
      have h1 := donate_at hv (source_at ht hl g)
      have h2 := dest_at ht hl g
      cases e <;>
        simp [sideOtherP,P.test,P.go,P.tag,lf,occB,h,h1,h2,
          codeNode,codeBar,W.fst,W.snd,W.ok,W.num,other]
    | occ y l =>
      have ht : a.r.r.l.r.l.go n x = .nat y := by simp only [P.go,h];rfl
      have hl : a.r.r.l.r.r.go n x = .nat l := by simp only [P.go,h];rfl
      have h2 := supply_at ht hl he g
      simp [sideOtherP,P.test,P.go,P.tag,lf,armB,h,h2,
        codeNode,codeBar,W.fst,W.snd,W.ok,W.num,other]
  | _ => simp [sideOtherP,P.test,P.go,h,codeNode,W.fst,W.ok,other]

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
