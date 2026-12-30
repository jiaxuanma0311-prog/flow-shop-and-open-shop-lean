import CurrentCostOpenNative
import JointAdjExternal

namespace SharpFlow.Advice.Eliminate.SearchPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
universe u

/-- The step receives the original word, the index and the previous state.
All inputs, including malformed words, have a hard cap on stored states. -/
def clocked (step : W → W) (x start : W) (limit : ℕ) : ℕ → W
  | 0 => if start.mass ≤ limit then start else .nil
  | i+1 =>
    let y := step (.pair x (.pair (.nat i) (clocked step x start limit i)))
    if y.mass ≤ limit then y else .nil

/-- Ordinary string primitives on explicit binary records. The only iterative
primitive consumes one item of an explicit fuel array per update. -/
structure Machine (D : Class) extends Native D where
  tape : poly (fun x => seq (List.replicate x.mass .nil))
  logTape : poly (fun x => W.nat x.num.log2)
  highTape : poly (fun x => W.nat (2^(x.num.log2+1)))
  firstN : poly (fun x => seq (x.fst.list.take x.snd.num))
  skipN : poly (fun x => seq (x.fst.list.drop x.snd.num))
  rev : poly (fun x => seq x.list.reverse)
  iterate : ∀ {fuel limit start step}, poly fuel → poly limit → poly start → poly step →
    poly (fun x => clocked step x (start x) (limit x).list.length (fuel x).list.length)

abbrev Ref := Port ⊕ ℕ
abbrev Flat := List (Ref × Ref) × Ref

def dump {α : Type} : Net α → (α → Ref) → ℕ → Flat
  | .ret a,f,_ => ([],f a)
  | .gate a b d,f,i =>
    let t := dump d (push (.inr i) f) (i+1)
    ((f a,f b)::t.1,t.2)

def flat (g : Net Port) := dump g Sum.inl 0

def port : Port → W
  | .lit b => .pair (.nat 0) (.bit b)
  | .key i => .pair (.nat 1) (.nat i)
  | .bit i => .pair (.nat 2) (.nat i)

def ref : Ref → W
  | .inl p => .pair (.nat 0) (port p)
  | .inr i => .pair (.nat 1) (.nat i)

abbrev node := codePair ref ref
abbrev flatCode := codePair (codeList node) ref

def Can {D : Class} (M : Machine D) {X : Type u} (c f : X → W) :=
  ∃ p, M.poly p ∧ ∀ x, p (c x) = f x

def Bound {D : Class} (M : Machine D) {X : Type u} (c : X → W) (n : X → ℕ) :=
  ∃ f, Can M c f ∧ ∀ x, n x ≤ (f x).list.length

structure Item {X : Type u} {A : Type} (xs : X → List A) where
  x : X
  a : A
  mem : a ∈ xs x

structure Step {X : Type u} (n : X → ℕ) where
  x : X
  k : ℕ
  lt : k < n x

variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}

variable {A B : Type} {xs ys : X → List A} {e : A → W}
  {f g : X → W} {n m : X → ℕ} {v w : X → Bool}

def Item.ctx {xs : X → List A} (c : X → W) (e : A → W) (i : Item xs) :=
  W.pair (c i.x) (e i.a)

def Step.ctx {n : X → ℕ} (c : X → W) (s : X → ℕ → W) (i : Step n) :=
  W.pair (c i.x) (.pair (.nat i.k) (s i.x i.k))

theorem Can.input (M : Machine D) (c : X → W) : Can M c c :=
  ⟨_,M.identity,fun _ => rfl⟩

theorem Can.const (M : Machine D) (c : X → W) (a : W) : Can M c (fun _ => a) :=
  ⟨_,M.const a,fun _ => rfl⟩

theorem Can.congr (h : Can M c f) (eq : ∀ x, f x = g x) : Can M c g := by
  rw [←funext eq]
  exact h

theorem Can.comp (h : Can M c f) {p : W → W} (hp : M.poly p) :
    Can M c (fun x => p (f x)) := by
  obtain ⟨q,hq,eq⟩ := h
  exact ⟨_,M.compose hq hp,fun x => congrArg p (eq x)⟩

theorem Can.pair (h : Can M c f) (j : Can M c g) :
    Can M c (fun x => W.pair (f x) (g x)) := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := j
  exact ⟨_,M.pair hp hq,fun x => congrArg₂ W.pair (a x) (b x)⟩

theorem Can.fst (h : Can M c f) : Can M c (fun x => (f x).fst) :=
  h.comp (M.left M.identity)
theorem Can.snd (h : Can M c f) : Can M c (fun x => (f x).snd) :=
  h.comp (M.right M.identity)
theorem Can.left (h : Can M c (fun x => W.pair (f x) (g x))) : Can M c f := h.fst
theorem Can.right (h : Can M c (fun x => W.pair (f x) (g x))) : Can M c g := h.snd

theorem Can.num (h : Can M c f) : Can M c (fun x => W.nat (f x).num) :=
  h.comp (M.add M.identity (M.const (.nat 0)))
theorem Can.ok (h : Can M c f) : Can M c (fun x => W.bit (f x).ok) := by
  apply (h.comp (M.neg (M.neg M.identity))).congr
  simp [W.ok]

theorem Can.branch (h : Can M c (fun x => W.bit (v x))) (a : Can M c f) (b : Can M c g) :
    Can M c (fun x => if v x then f x else g x) :=
  (h.pair (a.pair b)).comp (M.branch (M.left M.identity)
    (M.left (M.right M.identity)) (M.right (M.right M.identity)))

theorem Can.eq (h : Can M c f) (j : Can M c g) :
    Can M c (fun x => W.bit (decide (f x = g x))) :=
  (h.pair j).comp (M.eq (M.left M.identity) (M.right M.identity))

theorem Can.neg (h : Can M c (fun x => W.bit (v x))) :
    Can M c (fun x => W.bit (!(v x))) := h.comp (M.neg M.identity)

theorem Can.add (h : Can M c (fun x => W.nat (n x))) (j : Can M c (fun x => W.nat (m x))) :
    Can M c (fun x => W.nat (n x + m x)) :=
  (h.pair j).comp (M.add (M.left M.identity) (M.right M.identity))

theorem Can.sub (h : Can M c (fun x => W.nat (n x))) (j : Can M c (fun x => W.nat (m x))) :
    Can M c (fun x => W.nat (n x - m x)) :=
  (h.pair j).comp (M.sub (M.left M.identity) (M.right M.identity))

theorem Can.mul (h : Can M c (fun x => W.nat (n x))) (j : Can M c (fun x => W.nat (m x))) :
    Can M c (fun x => W.nat (n x * m x)) :=
  (h.pair j).comp (M.mul (M.left M.identity) (M.right M.identity))

theorem Can.div (h : Can M c (fun x => W.nat (n x))) (j : Can M c (fun x => W.nat (m x))) :
    Can M c (fun x => W.nat (n x / m x)) :=
  (h.pair j).comp (M.div (M.left M.identity) (M.right M.identity))

theorem Can.mod (h : Can M c (fun x => W.nat (n x))) (j : Can M c (fun x => W.nat (m x))) :
    Can M c (fun x => W.nat (n x % m x)) :=
  (h.pair j).comp (M.mod (M.left M.identity) (M.right M.identity))

theorem Can.lt (h : Can M c (fun x => W.nat (n x))) (j : Can M c (fun x => W.nat (m x))) :
    Can M c (fun x => W.bit (decide (n x < m x))) :=
  (h.pair j).comp (M.lt (M.left M.identity) (M.right M.identity))

theorem Can.le (h : Can M c (fun x => W.nat (n x))) (j : Can M c (fun x => W.nat (m x))) :
    Can M c (fun x => W.bit (decide (n x ≤ m x))) :=
  (h.pair j).comp (M.le (M.left M.identity) (M.right M.identity))

theorem Can.both (h : Can M c (fun x => W.bit (v x))) (j : Can M c (fun x => W.bit (w x))) :
    Can M c (fun x => W.bit (v x && w x)) :=
  (h.pair j).comp (M.both (M.left M.identity) (M.right M.identity))

theorem Can.either (h : Can M c (fun x => W.bit (v x))) (j : Can M c (fun x => W.bit (w x))) :
    Can M c (fun x => W.bit (v x || w x)) :=
  (h.pair j).comp (M.either (M.left M.identity) (M.right M.identity))

theorem Can.log2 (h : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => W.nat (n x).log2) := h.comp M.logTape
theorem Can.cover (h : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => W.nat (2^((n x).log2+1))) := h.comp M.highTape

theorem Can.reindex {Y : Type u} {d : Y → W} (h : Can M c f) (j : Y → X)
    (a : Can M d (fun y => c (j y))) : Can M d (fun y => f (j y)) := by
  obtain ⟨p,hp,b⟩ := h
  exact (a.comp hp).congr (fun y => b (j y))

theorem Bound.reindex {Y : Type u} {d : Y → W} (h : Bound M c n) (j : Y → X)
    (a : Can M d (fun y => c (j y))) : Bound M d (fun y => n (j y)) := by
  obtain ⟨f,hf,b⟩ := h
  exact ⟨_,hf.reindex j a,fun y => b (j y)⟩

theorem Can.lift (h : Can M c f) (xs : X → List A) (e : A → W) :
    Can M (Item.ctx (xs:=xs) c e) (fun i => f i.x) :=
  h.reindex Item.x (Can.input M _).fst

theorem Can.weaken (h : Can M c f) (l : X → ℕ) (s : X → ℕ → W) :
    Can M (Step.ctx (n:=l) c s) (fun i => f i.x) :=
  h.reindex Step.x (Can.input M _).fst

theorem Bound.lift (h : Bound M c n) (xs : X → List A) (e : A → W) :
    Bound M (Item.ctx (xs:=xs) c e) (fun i => n i.x) :=
  h.reindex Item.x (Can.input M _).fst

theorem Bound.weaken (h : Bound M c n) (l : X → ℕ) (s : X → ℕ → W) :
    Bound M (Step.ctx (n:=l) c s) (fun i => n i.x) :=
  h.reindex Step.x (Can.input M _).fst

theorem Can.item (M : Machine D) (c : X → W) (xs : X → List A) (e : A → W) :
    Can M (Item.ctx (xs:=xs) c e) (fun i => e i.a) := (input M _).snd
theorem Can.prev (M : Machine D) (c : X → W) (n : X → ℕ) (s : X → ℕ → W) :
    Can M (Step.ctx (n:=n) c s) (fun i => s i.x i.k) := (input M _).snd.snd
theorem Can.index (M : Machine D) (c : X → W) (n : X → ℕ) (s : X → ℕ → W) :
    Can M (Step.ctx (n:=n) c s) (fun i => W.nat i.k) := (input M _).snd.fst

theorem Can.map (h : Can M c (fun x => codeList e (xs x))) (d : B → W)
    (g : X → A → B) (body : Can M (Item.ctx (xs:=xs) c e) (fun i => d (g i.x i.a))) :
    Can M c (fun x => codeList d ((xs x).map (g x))) := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := body
  refine ⟨_,M.map hp hq,fun x => ?_⟩
  simp only [a,codeList_read,codeList,List.map_map,list_seq]
  exact congrArg seq (List.map_congr_left fun y hy => b ⟨x,y,hy⟩)

theorem Can.keep (h : Can M c (fun x => codeList e (xs x)))
    (g : X → A → Bool) (body : Can M (Item.ctx (xs:=xs) c e) (fun i => W.bit (g i.x i.a))) :
    Can M c (fun x => codeList e ((xs x).filter (g x))) := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨q,hq,b⟩ := body
  refine ⟨_,M.keep hp hq,fun x => ?_⟩
  simp only [a,codeList,list_seq,List.filter_map]
  apply congrArg seq
  apply congrArg (List.map e)
  exact List.filter_congr fun y hy => congrArg W.ok (b ⟨x,y,hy⟩)

theorem Can.len (h : Can M c (fun x => codeList e (xs x))) :
    Can M c (fun x => W.nat (xs x).length) := by
  apply (h.comp (M.len M.identity)).congr
  simp

theorem Can.append (h : Can M c (fun x => codeList e (xs x)))
    (j : Can M c (fun x => codeList e (ys x))) :
    Can M c (fun x => codeList e (xs x ++ ys x)) := by
  apply ((h.pair j).comp (M.cat (M.left M.identity) (M.right M.identity))).congr
  simp [W.fst,W.snd,codeList]

theorem Can.key (h : Can M c (fun x => codeList e (xs x)))
    (j : Can M c (fun x => W.nat (n x))) {d : X → A} (k : Can M c (fun x => e (d x))) :
    Can M c (fun x => e ((xs x)[n x]?.getD (d x))) := by
  apply ((h.pair (j.pair k)).comp (M.key (M.left M.identity)
    (M.left (M.right M.identity)) (M.right (M.right M.identity)))).congr
  intro x
  simp only [W.fst,W.snd,W.num,codeList_read,List.getElem?_map]
  cases (xs x)[n x]? <;> rfl

theorem Can.sum {xs : X → List ℕ} (h : Can M c (fun x => codeList W.nat (xs x))) :
    Can M c (fun x => W.nat (xs x).sum) := by
  apply (h.comp (M.sum M.identity)).congr
  simp [Function.comp_def,W.num]

theorem Can.flatten {ls : X → List (List A)}
    (h : Can M c (fun x => codeList (codeList e) (ls x))) :
    Can M c (fun x => codeList e (ls x).flatten) := by
  apply (h.comp (M.flatten M.identity)).congr
  simp [codeList,List.flatMap_map,Function.comp_def,List.flatMap_def]

theorem Can.reverse (h : Can M c (fun x => codeList e (xs x))) :
    Can M c (fun x => codeList e (xs x).reverse) := by
  apply (h.comp M.rev).congr
  simp [codeList]


theorem Can.take (h : Can M c (fun x => codeList e (xs x)))
    (j : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => codeList e ((xs x).take (n x))) := by
  apply ((h.pair j).comp M.firstN).congr
  simp [W.fst,W.snd,W.num,codeList]

theorem Can.drop (h : Can M c (fun x => codeList e (xs x)))
    (j : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => codeList e ((xs x).drop (n x))) := by
  apply ((h.pair j).comp M.skipN).congr
  simp [W.fst,W.snd,W.num,codeList]


theorem Can.mass (h : Can M c f) : Bound M c (fun x => (f x).mass) :=
  ⟨_,h.comp M.tape,by simp⟩

theorem Can.length (h : Can M c (fun x => codeList e (xs x))) :
    Bound M c (fun x => (xs x).length) := ⟨_,h,by simp⟩

theorem Bound.mono (h : Bound M c m) (a : ∀ x, n x ≤ m x) : Bound M c n := by
  obtain ⟨_,p,b⟩ := h
  exact ⟨_,p,fun x => (a x).trans (b x)⟩

theorem Bound.const (M : Machine D) (c : X → W) (k : ℕ) :
    Bound M c (fun _ => k) := ⟨_,Can.const M c (seq (List.replicate k .nil)),by simp⟩

theorem Bound.add (h : Bound M c n) (j : Bound M c m) :
    Bound M c (fun x => n x + m x) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,j⟩ := j
  refine ⟨_,(hf.pair hg).comp (M.cat (M.left M.identity) (M.right M.identity)),fun x => ?_⟩
  simpa [W.fst,W.snd] using Nat.add_le_add (h x) (j x)

theorem Bound.mul (h : Bound M c n) (j : Bound M c m) :
    Bound M c (fun x => n x * m x) := by
  obtain ⟨f,⟨r,hr,er⟩,h⟩ := h
  obtain ⟨g,⟨p,hp,ep⟩,j⟩ := j
  have a := M.flatten (M.map hr (M.compose (M.left M.identity) hp))
  refine ⟨_,(Can.input M c).comp a,fun x => ?_⟩
  simp only [list_seq,List.flatMap_map,Function.comp_def,W.fst,er,ep,List.length_flatMap,
    List.map_const',List.map_replicate,List.sum_replicate,smul_eq_mul]
  exact Nat.mul_le_mul (h x) (j x)

theorem Bound.pow (h : Bound M c n) (k : ℕ) : Bound M c (fun x => n x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Bound.const _ _ _
  | succ k ih => simp only [pow_succ]; exact ih.mul h

theorem Bound.small {f : ℕ → ℕ} (h : Bound M c n) (hf : CheckWork.Small f) :
    Bound M c (fun x => f (n x)) := by
  obtain ⟨k,b⟩ := hf
  exact ((h.add (Bound.const _ _ 2)).pow k).mono (fun x => b (n x))

theorem Can.range (h : Can M c (fun x => W.nat (n x))) (b : Bound M c n) :
    Can M c (fun x => codeList W.nat (List.range (n x))) := by
  obtain ⟨f,hf,le⟩ := b
  apply ((((hf.comp (M.tabs M.identity 1 0)).pair h).comp M.firstN)).congr
  intro x
  simp [W.fst,W.snd,W.num,codeList,← List.map_take,List.take_range,min_eq_left (le x)]

theorem Can.loop {budget : X → ℕ} (s : X → ℕ → W)
    (hn : Can M c (fun x => W.nat (n x))) (bn : Bound M c n) (bb : Bound M c budget)
    (cap : ∀ x i, i ≤ n x → (s x i).mass ≤ budget x)
    (init : Can M c (fun x => s x 0))
    (step : Can M (Step.ctx (n:=n) c s) (fun i => s i.x (i.k+1))) :
    Can M c (fun x => s x (n x)) := by
  obtain ⟨p,hp,ep⟩ := hn.range bn
  obtain ⟨f,⟨q,hq,eq⟩,b⟩ := bb
  obtain ⟨a,ha,ea⟩ := init
  obtain ⟨t,ht,et⟩ := step
  refine ⟨_,M.iterate hp hq ha ht,fun x => ?_⟩
  rw [ep,codeList_read,List.length_map,List.length_range,eq,ea]
  suffices ∀ k ≤ n x, clocked t (c x) (s x 0) (f x).list.length k = s x k from this _ le_rfl
  intro k hk
  have ok := (cap x k hk).trans (b x)
  induction k with
  | zero => rw [clocked,if_pos ok]
  | succ k ih =>
    have y : t (.pair (c x) (.pair (.nat k) (s x k))) = s x (k+1) := et ⟨x,k,hk⟩
    have z := (cap x k (by omega)).trans (b x)
    simp only [clocked,ih (by omega) z,y,if_pos ok]

end SharpFlow.Advice.Eliminate.SearchPoly

