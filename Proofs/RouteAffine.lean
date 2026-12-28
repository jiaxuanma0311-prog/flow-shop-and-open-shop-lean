import RouteTable
import GameRows

namespace SharpFlow
open FlowShop.Game
noncomputable section

variable {I J : Type} [LinearOrder I] [Fintype I] [Fintype J]
variable {P n : ℕ} [Fact P.Prime]

/-- One job per enumerated outer walk. The row R comes from the
    corresponding inner letter and lies in the span of the test rows.
    The height coordinate of a row is the component indexed by none. -/
structure Affine (n P : ℕ) [Fact P.Prime] (o : I) (J : Type) [Fintype J] where
  hn : 2 ≤ n
  B : ℕ
  C : ℕ → Circuit I
  left : ℕ → ℕ → ℕ
  left_lt : ∀ j i, left j i < B
  idx : ℕ → ℕ → J → I
  test : ℕ → Seed (ZMod P) J
  start : ℕ → ℕ → Row (ZMod P) (Slot o)
  R : ℕ → ℕ → ℕ → Row (ZMod P) (Slot o)
  rows : ∀ j i k, j < n → i < P → k < P →
    R j i k ∈ W o (C (left j i)) (idx j i) (test j)
  varies : ∃ c, ∀ t : ZMod P, ∃ j, j < n ∧ start j 0 none = t ∧ R j 0 0 none = c

namespace Affine
variable {o : I} (a : Affine n P o J)

def sample (j i k : ℕ) := a.start j i + a.R j i k
def exponent (j i k : ℕ) := (-(a.sample j i k none)).val
def tag (z : Slot o → ZMod P) := (Fintype.equivFin _ z).val
theorem tag_inj : Function.Injective (tag (P:=P) (o:=o)) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

def shift (j i k : ℕ) := tag (fun x => a.sample j i k (some x))

def width := a.B + Fintype.card (Slot o → ZMod P)
theorem left_ok (j i) : a.left j i < a.width := (a.left_lt j i).trans_le (Nat.le_add_right _ _)
theorem shift_ok (j i k) : a.shift j i k < a.width :=
  lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_left _ _)

/-- Paths have already been generated from the selected seed. -/
structure Paths (a : Affine n P o J) where
  size : ℕ
  pos : ℕ → ℕ → ℕ → ℕ → ℕ
  bound : ∀ j i k t, pos j i k t < size
  inc : ∀ j i k t u, t < u → u < 4^(P-a.exponent j i k) → pos j i k t < pos j i k u

def choices (q : a.Paths) : Choices n P where
  hp := Nat.pos_of_ne_zero (NeZero.ne _)
  hn := a.hn
  B := a.width
  J := q.size
  left := a.left
  shift := a.shift
  exp := a.exponent
  path := q.pos
  left_lt := a.left_ok
  shift_lt := a.shift_ok
  exp_lt := fun _ _ _ => ZMod.val_lt _
  path_lt := q.bound
  increasing := q.inc

theorem spectrum (q : a.Paths) : (a.choices q).fullSpectrum := by
  intro e he
  obtain ⟨c,h⟩ := a.varies
  obtain ⟨j,hj,x,y⟩ := h (-(e : ZMod P) - c)
  refine ⟨j,hj,?_⟩
  change (-(a.start j 0 none + a.R j 0 0 none)).val = e
  rw [x,y,sub_add_cancel,neg_neg,ZMod.val_natCast_of_lt he]

def matrix (q : a.Paths) := ((a.choices q).routes (a.spectrum q)).matrix

def source (line : ℕ) := line / a.width / P % a.width
def decode (line : ℕ) : Slot o → ZMod P :=
  Function.invFun tag (line % a.width)

private theorem div_digit {x b y : ℕ} (h : y < b) : (x*b+y)/b = x := by
  rw [Nat.mul_comm x b,Nat.mul_add_div (by omega : b > 0),Nat.div_eq_of_lt h,Nat.add_zero]

theorem recover (q : a.Paths) (j i k : ℕ) (hk : k < P) :
    let l := (a.choices q).line ⟨j,i,k,0⟩
    a.source l = a.left j i ∧ a.decode l = fun x => a.sample j i k (some x) := by
  simp only [Choices.line,choices,source,decode]
  rw [div_digit (a.shift_ok _ _ _),div_digit hk,Nat.mul_add_mod_of_lt (a.left_ok _ _),
    Nat.mul_add_mod_of_lt (a.shift_ok _ _ _)]
  exact ⟨rfl,Function.leftInverse_invFun tag_inj _⟩

def cost (d z : Slot o → ZMod P) := ∑ x, z x * d x

theorem eval_split (d : Slot o → ZMod P) (r : Row (ZMod P) (Slot o)) :
    eval d r = r none + cost d (fun x => r (some x)) := by
  rw [eval,Fintype.sum_option]
  simp only [column,mul_one,cost]

variable (X : ℕ → I → ZMod P) (Y : ℕ → J → ZMod P)
def xi (j : ℕ) := -lin (Y j) (a.test j)
def label (j i : ℕ) := pack o (X (a.left j i)) (a.xi Y j)
def phi (j i : ℕ) := eval (a.label X Y j i) (a.start j i)
def predict (l x y : ℕ) :=
  (cost (pack o (X (a.source l)) (x:ZMod P)) (a.decode l) - (y:ZMod P)).val

variable (valid : ∀ j i, j < n → i < P → Valid (a.C (a.left j i)) o (X (a.left j i)))
  (consistent : ∀ j i, j < n → i < P → (X (a.left j i)) ∘ (a.idx j i) = Y j)

include valid consistent in
theorem read (q : a.Paths) (j i k : ℕ) (hj : j < n) (hi : i < P) (hk : k < P) :
    a.exponent j i k =
      a.predict X ((a.choices q).line ⟨j,i,k,0⟩) (a.xi Y j).val (a.phi X Y j i).val := by
  obtain ⟨r,t⟩ := a.recover q j i k hk
  have ortho := FlowShop.Game.complete o _ (a.idx j i) (a.test j) (valid j i hj hi) (a.xi Y j)
    (by rw [consistent j i hj hi,xi,neg_add_cancel])
  have h : eval (a.label X Y j i) (a.sample j i k) = a.phi X Y j i := by
    rw [sample,eval_add,label,ortho _ (a.rows _ _ _ hj hi hk),add_zero]
    rfl
  rw [eval_split] at h
  unfold predict
  rw [r,t,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← h]
  unfold exponent label
  rw [sub_add_eq_sub_sub,sub_right_comm,sub_self,zero_sub]

include valid consistent in
theorem has_layout (q : a.Paths) :
    Nonempty (Routes.Layout ((a.choices q).routes (a.spectrum q))) := by
  exact ⟨(a.choices q).layout (a.spectrum q)
    (fun j => (a.xi Y j).val) (fun j i => (a.phi X Y j i).val) (a.predict X)
    (fun _ _ => ZMod.val_lt _) (fun _ _ _ _ => ZMod.val_lt _)
    (a.read X Y valid consistent q)⟩

include valid consistent in
theorem schedule (q : a.Paths) :
    let m := (a.choices q).count
    ∃ s, FlowShop.Compose.Schedule (a.matrix q) s m n ((2*P-1)^2*volume m n P+m*n) ∧
      (2*P-1)^2*volume m n P+m*n ≤ 5*P^2*volume m n P := by
  obtain ⟨layout⟩ := a.has_layout X Y valid consistent q
  exact layout.complete
end Affine
end
end SharpFlow

