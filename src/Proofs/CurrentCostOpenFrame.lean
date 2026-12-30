import CurrentCostOpenProbe
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {n : Nat} {x : W} {a b c : P} {i j k : Col n}

def eventsP (d f : P) :=
  let v := f.r
  let u := f.r.l
  let t := f.r.r
  let p := f.r.r.l
  let q := f.r.r.r
  let star (z r : P) := P.tag 1 (z.pair r)
  let slot (z r : P) := P.tag 8 (z.pair r)
  let spoke (z r e : P) := P.tag 4 (z.pair (r.pair e))
  (f.test 0).branch .nil <|
  (f.test 1).branch ((star v (.flag true)).two (star v (.flag false))) <|
  (f.test 2).branch ((star u p).three (.tag 2 v) (spoke u p q)) <|
  (f.test 3).branch ((star u t).four (spoke u t (.flag true)) (.tag 3 v)
    (spoke u t (.flag false))) <|
  (f.test 4).branch ((star v (.flag true)).two (.tag 5 v)) <|
  (f.test 5).branch ((P.tag 5 v).two (.tag 6 v)) <|
  (f.test 6).branch ((P.tag 6 v).two (.tag 7 v)) <|
  (f.test 7).branch ((P.tag 7 (readZ d u t)).two (slot u t)) <|
  (slot v (.lit 0)).three (slot v (.lit 1)) (slot v (.lit 2))

theorem events_at {f : Row n} (h : a.go n x = dat (i,j,k)) (hf : b.go n x = codeFrame f) :
    (eventsP a b).go n x = codeList codeEvent (pattern i j k f) := by
  cases f with
  | endpoint z p =>
    have hz : b.r.l.go n x = idx z := by simp only [P.go,hf];rfl
    have hp : b.r.r.go n x = idx p := by simp only [P.go,hf];rfl
    simp [eventsP,P.go,P.test,P.one,P.two,P.three,P.four,P.tag,hf,
      codeFrame,W.snd,W.fst,W.ok,read_at h hz hp]
    rfl
  | _ =>
    simp [eventsP,P.go,P.test,P.one,P.two,P.three,P.four,P.tag,hf,
      codeFrame,W.snd,W.fst,W.ok]
    rfl

def validP (q v : P) :=
  (v.test 0).branch (v.r.le ((P.lit 4).mul ((P.lit 4).mul q)))
  ((v.test 1).branch (v.r.l.lt ((P.lit 4).mul q))
    ((v.r.l.lt q).both (v.r.r.le (.lit 4))))

theorem valid_at {t : Nat} {z : Bar} (h : a.go n x = .nat t) (g : b.go n x = codeBar z) :
    (validP a b).go n x = .bit (decide (Sparse.valid t z)) := by
  cases z <;> simp [validP,P.go,P.test,h,g,codeBar,W.fst,W.snd,W.ok,W.num,Sparse.valid,
    Sparse.links,Sparse.steps]

def aliveP (q s : P) := (s.test 0).branch (validP q s.r.r)
  ((s.test 1).branch (validP q s.r.r.l)
    ((s.test 2).branch (s.r.r.r.le (.lit 2)) (.flag true)))

theorem alive_at {s : Site n} {t : Nat} (h : a.go n x = .nat t) (g : b.go n x = codeNode s) :
    (aliveP a b).go n x = .bit (decide (Sparse.alive t s)) := by
  cases s with
  | center v bar =>
    have hv : b.r.r.go n x = codeBar bar := by simp only [P.go,g];rfl
    simp [aliveP,P.go,P.test,g,codeNode,W.fst,W.ok,valid_at h hv,Sparse.alive]
  | leaf v bar f =>
    have hv : b.r.r.l.go n x = codeBar bar := by simp only [P.go,g];rfl
    simp [aliveP,P.go,P.test,g,codeNode,W.fst,W.ok,valid_at h hv,Sparse.alive]
  | _ => simp [aliveP,P.go,P.test,g,codeNode,W.fst,W.snd,W.ok,W.num,Sparse.alive]

def entryP (v : P) := (v.test 0).branch v.r.odd.neg <|
  (v.test 1).branch (v.r.r.branch v.r.l.odd v.r.l.odd.neg) v.r.r.odd.neg

theorem ref_at {z : Bar} (g : b.go n x = codeBar z) :
    (entryP b).go n x = .bit (refEntry z) := by
  cases z with
  | arm t f =>
    cases f <;> simp [entryP,P.go,P.test,P.odd,g,codeBar,W.fst,W.snd,W.ok,
        W.num,refEntry,armRef,odd]
  | _ =>
    simp [entryP,P.go,P.test,P.odd,g,codeBar,W.fst,W.snd,W.ok,W.num,refEntry,odd]

def frameP (d t s : P) :=
  let v := s.r.l
  let bar := s.r.r.l
  let e := s.r.r.r
  let r := e.branch (entryP bar) (entryP bar).neg
  let fan := P.tag 3 (v.pair r)
  let refpos := e.branch (bar.r.sub (.lit 1)) bar.r
  let boundary := (e.both (bar.r.eq (.lit 0))).either
    (e.neg.both (bar.r.eq ((P.lit 4).mul ((P.lit 4).mul t))))
  (s.test 0).branch (.tag 1 v) <|
  (s.test 1).branch
    ((bar.test 0).branch (boundary.branch fan
      (.tag 2 (v.pair (r.pair (refpos.div (.lit 2)).odd)))) <|
     (bar.test 1).branch fan (((bar.r.r.eq (.lit 0)).both e).branch (.tag 4 v) fan)) <|
  (s.test 2).branch ((e.eq (.lit 0)).branch (.tag 5 (readZ d v bar))
    ((e.eq (.lit 1)).branch (.tag 6 (readZ d v bar)) (.tag 7 (v.pair bar)))) <|
  .tag 8 s.r

theorem frame_at {s : Site n} {t : Nat} (h : a.go n x = dat (i,j,k))
    (r : b.go n x = .nat t) (g : c.go n x = codeNode s) :
    (frameP a b c).go n x = codeFrame (shape i j k t s) := by
  cases s with
  | path z p u =>
    have hz : c.r.l.go n x = idx z := by simp only [P.go,g];rfl
    have hp : c.r.r.l.go n x = idx p := by simp only [P.go,g];rfl
    simp [frameP,P.go,P.test,P.tag,g,codeNode,W.fst,W.snd,W.ok,read_at h hz hp,shape]
    split <;> first | rfl | split <;> rfl
  | leaf v bar f =>
    have hb : c.r.r.l.go n x = codeBar bar := by simp only [P.go,g];rfl
    have refp := ref_at hb
    cases bar <;> cases f <;>
      simp [frameP,P.go,P.test,P.tag,P.odd,g,codeNode,codeBar,W.fst,W.snd,W.ok,W.num,
        refp,r,shape,Sparse.links,Sparse.steps,codeFrame,ref,linkAt,odd] <;>
      first | rfl | split <;> rfl
  | _ => simp [frameP,P.go,P.test,P.tag,g,codeNode,W.fst,W.snd,W.ok,shape,codeFrame]

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
