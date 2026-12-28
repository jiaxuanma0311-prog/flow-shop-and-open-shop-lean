import RoutePolyGateScalar
namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}
namespace Gate
open FlowShop.Game.Projection.Bundle.Apply.Work
open Rows
open MatrixWork (Gates)
variable {I J : Type} {t : ℕ}


def assemble (p o xs C pins u : W) : W :=
  let E := spine xs o
  let bit := single xs C.fst (fun i =>
    mapW E (diff p (orderedPair i i) (orderedPair o i)))
  let band := three xs C.snd.fst (fun i j k =>
    mapW E (diff p (orderedPair o k) (orderedPair i j)))
  let bnot := two xs C.snd.snd.fst (fun i j =>
    mapW E (neg p (orderedPair o j) (W.pair o o) (orderedPair o i)))
  let copy := two xs C.snd.snd.snd.fst (fun i j =>
    mapW E (diff p (orderedPair o j) (orderedPair o i)))
  let one := single xs C.snd.snd.snd.snd.fst (fun i =>
    mapW E (diff p (orderedPair o i) (W.pair o o)))
  let zero := single xs C.snd.snd.snd.snd.snd (fun i =>
    mapW E (oneAt (orderedPair o i)))
  let check := mapW xs (fun a => mapW E (extra p o pins u a))
  cat (cat (cat (cat (cat (cat bit band) bnot) copy) one) zero) check

def program (s : W) : W :=
  assemble s.fst s.snd.fst (ord s.snd.snd.fst.fst) s.snd.snd.fst s.snd.snd.snd.fst s.snd.snd.snd.snd

section
variable {p o xs C pins u E a b c : W → W}
theorem pre {g : W → W} (hg : m.poly g) : m.poly fun s => g s.fst :=
  m.compose (f:=W.fst) (g:=g) (m.left m.identity) hg

theorem diff_vec (he : m.poly E) (hp : m.poly p) (ha : m.poly a) (hb : m.poly b) :
    m.poly (fun s => mapW (E s) (diff (p s) (a s) (b s))) :=
  map_poly (v:=fun s => diff (p s) (a s) (b s)) he
    (diff_poly (pre hp) (pre ha) (pre hb) (m.right m.identity))

theorem neg_vec (he : m.poly E) (hp : m.poly p) (ha : m.poly a) (hb : m.poly b)
    (hc : m.poly c) :
    m.poly (fun s => mapW (E s) (neg (p s) (a s) (b s) (c s))) :=
  map_poly (v:=fun s => neg (p s) (a s) (b s) (c s)) he
    (neg_poly (pre hp) (pre ha) (pre hb) (pre hc) (m.right m.identity))

theorem one_vec (he : m.poly E) (ha : m.poly a) :
    m.poly (fun s => mapW (E s) (oneAt (a s))) :=
  map_poly (v:=fun s => oneAt (a s)) he (oneAt_poly (pre ha) (m.right m.identity))

theorem extra_vec (he : m.poly E) (hp : m.poly p) (ho : m.poly o) (hc : m.poly pins)
    (hu : m.poly u) (ha : m.poly a) :
    m.poly (fun s => mapW (E s) (extra (p s) (o s) (pins s) (u s) (a s))) :=
  map_poly (v:=fun s => extra (p s) (o s) (pins s) (u s) (a s)) he
    (extra_poly (pre hp) (pre ho) (pre hc) (pre hu) (pre ha) (m.right m.identity))

theorem assemble_poly (hp : m.poly p) (ho : m.poly o) (hx : m.poly xs)
    (hc : m.poly C) (hi : m.poly pins) (hu : m.poly u) :
    m.poly (fun s => assemble (p s) (o s) (xs s) (C s) (pins s) (u s)) := by
  let e := fun s => spine (xs s) (o s)
  have he : m.poly e := spine_poly hx ho
  have r := m.right m.identity
  have oo := m.pair ho ho
  have a := single_poly (f:=fun s i => mapW (e s)
      (diff (p s) (orderedPair i i) (orderedPair (o s) i))) hx (m.left hc)
    (diff_vec (pre he) (pre hp) (orderedPair_poly r r) (orderedPair_poly (pre ho) r))
  have b := three_poly (f:=fun s i j k => mapW (e s)
      (diff (p s) (orderedPair (o s) k) (orderedPair i j))) hx (m.left (m.right hc))
    (diff_vec (pre (pre (pre he))) (pre (pre (pre hp)))
      (orderedPair_poly (pre (pre (pre ho))) r) (orderedPair_poly (pre (pre r)) (pre r)))
  have d := two_poly (f:=fun s i j => mapW (e s)
      (neg (p s) (orderedPair (o s) j) (W.pair (o s) (o s)) (orderedPair (o s) i)))
    hx (m.left (m.right (m.right hc))) (neg_vec (pre (pre he)) (pre (pre hp))
      (orderedPair_poly (pre (pre ho)) r) (pre (pre oo))
      (orderedPair_poly (pre (pre ho)) (pre r)))
  have f := two_poly (f:=fun s i j => mapW (e s)
      (diff (p s) (orderedPair (o s) j) (orderedPair (o s) i)))
    hx (m.left (m.right (m.right (m.right hc)))) (diff_vec (pre (pre he)) (pre (pre hp))
      (orderedPair_poly (pre (pre ho)) r) (orderedPair_poly (pre (pre ho)) (pre r)))
  have z := m.right (m.right (m.right (m.right hc)))
  have g := single_poly (f:=fun s i => mapW (e s)
      (diff (p s) (orderedPair (o s) i) (W.pair (o s) (o s)))) hx (m.left z)
    (diff_vec (pre he) (pre hp) (orderedPair_poly (pre ho) r) (pre oo))
  have y := single_poly (f:=fun s i => mapW (e s)
      (oneAt (orderedPair (o s) i))) hx (m.right z)
    (one_vec (pre he) (orderedPair_poly (pre ho) r))
  have w := map_poly (v:=fun s a => mapW (e s) (extra (p s) (o s) (pins s) (u s) a)) hx
    (extra_vec (pre he) (pre hp) (pre ho) (pre hi) (pre hu) r)
  exact cat_poly (cat_poly (cat_poly (cat_poly (cat_poly (cat_poly a b) d) f) g) y) w

theorem program_poly (m : Native D) : m.poly program := by
  have r := m.right m.identity
  have c := m.left (m.right r)
  have y := m.right (m.right r)
  exact assemble_poly (m.left m.identity) (m.left r) (ord_poly (m.left c)) c (m.left y) (m.right y)
end

open FlowShop.Game
section
variable [LinearOrder I] [DecidableEq J] [Fact (t+1).Prime]
  (x : Index I) (o : I)

def coordinates := MatrixWork.axis (MatrixWork.optional (MatrixWork.slots x o))

omit [Fact (t+1).Prime] in
theorem map_spine (h : Ordered x) {v : W → W} {r : Row (ZMod (t+1)) (Slot o)}
    (hz : ∀ z, v (label x o z) = field (r z)) :
    mapW (spine (ids x) (ident x o)) v = row (coordinates x o) r := by
  rw [spine_eq x o h,mapW,codeList_read,row]
  unfold codeList
  rw [List.map_map]
  exact congrArg seq (List.map_congr_left fun z _ => hz z)

theorem gate_eq (h : Ordered x) (y : Index J) (C : Gates I) (idx : J → I)
    (u : Seed (ZMod (t+1)) J) :
    program (data t o x y C idx u) =
      codeList (row (coordinates x o)) (MatrixWork.gateRows o C idx u x y) := by
  have ord_bit : ord (tab x fun i => .bit (C.bit i)) = ids x := ord_eq x _
  have base : W.pair (ident x o) (ident x o) = label x o none := rfl
  simp only [program,data,assemble,table,ord_bit,
    show ∀ a b : W, (a.pair b).snd = b from fun _ _ => rfl,
    show ∀ a b : W, (a.pair b).fst = a from fun _ _ => rfl,
    MatrixWork.gateRows,← cat_eq]
  apply congrArg₂ cat
  · apply congrArg₂ cat
    · apply congrArg₂ cat
      · apply congrArg₂ cat
        · apply congrArg₂ cat
          · apply congrArg₂ cat
            · apply single_eq
              intro i
              apply map_spine x o h
              intro z
              simp only [diff,← pair_label x o h,one_eq (t:=t),minus_eq (Project.unary_len t)]
              rfl
            · apply three_eq
              intro i j k
              apply map_spine x o h
              intro z
              simp only [diff,← pair_label x o h,one_eq (t:=t),minus_eq (Project.unary_len t)]
              rfl
          · apply two_eq
            intro i j
            apply map_spine x o h
            intro z
            simp only [neg,diff,base,← pair_label x o h,one_eq (t:=t),minus_eq (Project.unary_len t)]
            rfl
        · apply two_eq
          intro i j
          apply map_spine x o h
          intro z
          simp only [diff,← pair_label x o h,one_eq (t:=t),minus_eq (Project.unary_len t)]
          rfl
      · apply single_eq
        intro i
        apply map_spine x o h
        intro z
        simp only [diff,base,← pair_label x o h,one_eq (t:=t),minus_eq (Project.unary_len t)]
        rfl
    · apply single_eq
      intro i
      apply map_spine x o h
      intro z
      rw [← pair_label x o h,one_eq (t:=t)]
  · rw [ids]
    apply map_list
    intro a _
    apply map_spine x o h
    exact extra_eq (Project.unary_len t) h y idx u a

theorem program_eq (h : Ordered x) (y : Index J) (C : Gates I) (idx : J → I)
    (u : Seed (ZMod (t+1)) J) :
    program (data t o x y C idx u) =
      codeList (row (coordinates x o)) (MatrixWork.cached o x y C idx u) := by
  have cache : (MatrixWork.axis (MatrixWork.optional (MatrixWork.slots x o))).cache
      (K:=ZMod (t+1)) = id :=
    funext fun _ => Elimination.Layout.cache_eq _ (MatrixWork.axis_ok _) _
  simp only [MatrixWork.cached,cache,List.map_id]
  exact gate_eq x o h y C idx u
end
end Gate
end SharpFlow.RoutePoly
