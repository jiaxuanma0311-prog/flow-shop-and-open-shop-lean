import PathWorkTraversal
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open SharpFlow Joint.Kernel
noncomputable section
variable {a : Input} {b P e : ℕ}

def gen (a : Input) (hb : 2 ≤ b) (hp : 2 ≤ P) (large : 240*depthFactor (2^b) ≤ P)
    (e : ℕ) (he : e < P) :
    Generator (2^D b P) (Window.lengthAt P e) P (Fin (2^P.log2)) (Rng b P) where
  c := dyadic b P hb hp
  block := marks P.log2
  d := D b P
  j := search b (P-e) (2*(2^b)*P)
  index := Fin.val
  label := Forest.index (D b P)
  δ := 2/(P:ℝ)^50
  dp := by positivity
  small := dyadic_small _ _ hb hp
  err := fun k => Forest.error
    (search_spec hb hp (by omega : 1 ≤ P-e) (Nat.sub_le P e)).1
    (k.isLt.trans_le (Nat.log2_self_le (by omega))) large
  enough := by
    simpa [Window.lengthAt] using
      (search_spec hb hp (by omega : 1 ≤ P-e) (Nat.sub_le P e)).2.1.le
  raw := fun k u => (produce a b P e (number b P (k,u)).val).xs

variable     {hb : 2 ≤ b} {hp : 2 ≤ P}
    {large : 240*depthFactor (2^b) ≤ P}

abbrev Last (b P : ℕ) := Vertex b P (blocks b P)
def printTree (a : Input) (b P : ℕ) {cfg : Config} {s : ℝ} (tr : Tree cfg Word s) :=
  blockOut a b P P.log2 (blocks b P) (syntaxOf tr)

theorem direct {he : e < P} (x : Ω b P) :
    let g := gen a hb hp large e he
    g.raw x.1 x.2 =
      printTree a b P (select g.c g.block g.j g.d x.1.val [] x.2.1) x.2.2 := by
  intro g
  obtain ⟨m,n,r⟩ := number_split b P x
  change (produce a b P e (number b P x).val).xs = _
  simp only [produce,Work.add,m,n,r,printTree,head_code]
  rfl

structure Bounds (g : Generator (2^D b P) (Window.lengthAt P e) P
    (Fin (2^P.log2)) (Rng b P)) : Prop where
  valid : ∀ k u, Interval 0 (2^D b P) (g.raw k u)
  short : ∀ k, (draw (Rng b P)).E (fun u => ((g.raw k u).length:ℝ)) ≤
      (Window.lengthAt P e:ℝ)*(3/10:ℝ)
  close : ∀ k, (draw (Rng b P)).E (fun u => ((g.raw k u).length:ℝ)) ≤
      (Window.lengthAt P e:ℝ)/4*(1+1/(P:ℝ))
  align : ∀ H k, Nonempty (g.Alignment H k)

theorem bounds (v : Data a b P) (he : e < P) : Bounds (e:=e) (gen a hb hp large e he) := by
  let g := gen a hb hp large e he
  have h4 : 4 ≤ P := by unfold depthFactor at large;omega
  have dd : 2 ≤ D b P := hp.trans (Nat.le_mul_of_pos_left _ (by unfold depthFactor; omega))
  obtain ⟨h,w,sz,room,fit⟩ := boundaries h4 _ dd
  have sound' : Sound a b P P.log2 (blocks b P) (Window.lengthAt P e * P) (dyadic b P hb hp) := by
    obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show P.log2 ≠ 0 by omega)
    rw [eq] at w sz ⊢
    exact sound v hp (toss hb hp) w sz eq le_rfl le_rfl
  let sel := fun k => select g.c g.block g.j g.d (g.index k) []
  have ok (k x) : Realizes g.d (Window.lengthAt P e * P)
      (Forest.inflation P P.log2 (blocks b P)) 0 (2^g.d) (sel k x)
      (printTree a b P (sel k x)) :=
    selected_run sound' room _ _ [] (by simp [depth,D,depthFactor,g,gen]) x
  have eq (k) (u : Rng b P) : g.raw k u = printTree a b P (sel k u.1) u.2 :=
    direct (hb:=hb) (hp:=hp) (large:=large) (he:=he) (k,u)
  have reach (k) (H : Finset (ℕ × ℕ)) :=
    g.reachable (V:=Last b P) (W:=width P.log2) k H (Equiv.refl _)
      (printTree a b P) (fun x y => eq k (x,y)) (by
        intro x
        obtain ⟨p,impl,clock⟩ := (ok k x).2.2 H
        exact ⟨(ok k x).2.1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) fit)
          (Forest.positive _ _).le),p,impl,clock 0⟩)
  have hi : Forest.cap g.c g.j ≤ (Window.lengthAt P e:ℝ)/4 := by
    simpa [Window.lengthAt] using (search_spec hb hp (by omega : 1 ≤ P-e) (Nat.sub_le P e)).2.2.1
  refine ⟨?_,short_from_growth g hp w (depth_square large) hi (fun k => (reach k ∅).1),
    fun k => (reach k ∅).1.trans (mul_le_mul hi (small_growth hp w (depth_square large))
      (by positivity) (by positivity)),fun H k => (reach k H).2⟩
  intro k u
  change Interval _ _ (g.raw k u)
  rw [eq]
  exact (ok k u.1).1 u.2

def concrete (v : Data a b P) (hb : 2 ≤ b) (hp : 2 ≤ P)
    (large : 240*depthFactor (2^b) ≤ P) : Raw P (2^D b P) (Ω b P) where
  I := Fin (2^P.log2)
  U := Rng b P
  split := Equiv.refl _
  pos := by positivity
  room := fun e _ => space (Nat.sub_le P e) b
  gen := gen a hb hp large
  inc := fun _ he k u => ((bounds (hb:=hb) (hp:=hp) (large:=large) v he).valid k u).1
  inside := fun _ he k u x hx =>
    (((bounds (hb:=hb) (hp:=hp) (large:=large) v he).valid k u).2 x hx).2

theorem ready (v : Data a b P) : Ready hb hp (concrete v hb hp large) := by
  have h := fun (e) (he : e < P) => bounds (hb:=hb) (hp:=hp) (large:=large) v he
  exact ⟨fun e he => (search_spec hb hp (by omega : 1 ≤ P-e) (Nat.sub_le P e)).1,
    fun e he => (search_spec hb hp (by omega : 1 ≤ P-e) (Nat.sub_le P e)).2.2.1,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,⟨Equiv.refl _,fun _ _ _ => rfl⟩,
    fun _ _ => rfl,(Fintype.card_fin _).le,(body_size _ _ _).le,
    fun e he => (h e he).short,fun e he => (h e he).close,fun e he => (h e he).align⟩

end
end PathWork
