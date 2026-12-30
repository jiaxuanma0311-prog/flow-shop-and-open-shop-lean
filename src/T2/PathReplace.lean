import T2.PathReplay

namespace FinalT2.Path.Replay
open FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence FlowShop.CurrentPaths.Joint

variable {P T : ℕ} {hp : 2 ≤ P}

abbrev Row (P : ℕ) (hp : 2 ≤ P) := Index P hp → Letter P
abbrev Matrix (P : ℕ) (hp : 2 ≤ P) := ℕ → Row P hp

structure Block where
  v : Node
  seed : ℕ
  n : ℕ
  children : Call → List ℕ

def combine (P : ℕ) (f : ℕ → ℕ) :=
  (List.range cols).foldr (fun c z => f c + letters P*z) 0

def focus (b : Block) (M : Matrix P hp) (c : ℕ) : Fixed P hp :=
  ⟨b.v,b.seed,b.n,fun i a => combine P fun j => if j=c then a.val else (M j i.rev).val,b.children⟩

def advanceBlock (b : Block) (M : Matrix P hp) (H : History) (i : Index P hp) : History :=
  let lo := tick P hp b.n i.val
  let hi := tick P hp b.n (i.val+1)
  let law := segmentLaw P b.n lo (hi-lo) b.v H.now (decide (i.val+1=segments P hp))
  let a := pick (2^recordBits P) law (combine P fun j => (M j i.rev).val)
  ⟨a.1.now,H.events++a.1.rev.reverse,a.2⟩

def output (b : Block) (M : Matrix P hp) :=
  let x := first (g P) b.v b.seed
  let H := (List.finRange (segments P hp)).foldl (advanceBlock b M) ⟨x,[],0⟩
  (runs b.n H.finalPort x 0 H.events).flatMap b.children

def selected (P : ℕ) (hp : 2 ≤ P) (u : ℕ) : Matrix P hp := fun c =>
  let k := u / 2^(25*g P + 13*walk P*c) % countRows P
  constructed P hp ⟨k,Nat.mod_lt _ (by unfold countRows; positivity)⟩

def child (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (k u n : ℕ) (v : Node) : Block :=
  ⟨v,u,capInput P v.zeros n,fun a =>
    traverse P hp port k a.node (childSeed P port k u a.port) a.count⟩

theorem output_actual (P : ℕ) (hp : 2 ≤ P) (port : PortMap) (k u n : ℕ) (v : Node) (go : ¬v.stop) :
    output (child P hp port k u n v) (selected P hp u) =
      traverse P hp port (k+1) v u n := by
  rw [traverse,if_neg go];rfl

noncomputable section
def pass (b : Block) (A : Finset (ℕ × ℕ)) (u t : Clock T) (M : Matrix P hp) : ℝ :=
  if Greedy.run A (output b M) t < u then 1 else 0

theorem replace (b : Block) (M : Matrix P hp) (c : ℕ) (r : Row P hp)
    (A : Finset (ℕ × ℕ)) (u t : Clock T) :
    replay (focus b M c) A u t (extend r) = pass b A u t (Function.update M c r) := by
  have eq : push (focus b M c) (extend r) = advanceBlock b (Function.update M c r) := by
    funext H i
    have letters_eq : (fun j => if j=c then (extend r i.rev.val).val else (M j i.rev).val) =
        (fun j => (Function.update M c r j i.rev).val) := by
      funext j
      by_cases e : j = c
      · simp only [e,if_true,Function.update_self,extend,dif_pos i.rev.isLt,Fin.eta]
      · simp [e,Function.update_of_ne]
    simp only [push,record,focus,advanceBlock,letters_eq]
  unfold replay tail;rw [eq]
  rfl

theorem replace_bound (b : Block) (go : ¬b.v.stop) (M : Matrix P hp) (c : ℕ)
    (A : Finset (ℕ × ℕ)) (u t : Clock T) (large : 3000 ≤ g P) :
    let e := Rounding.eps P
    let a := (1+Rounding.gamma P hp)^(segments P hp+1)
    let p := mean (fun r : Row P hp => pass b A u t (Function.update M c r))
    let q := mean (fun i => pass b A u t (Function.update M c (constructed P hp i)))
    q+e ≤ a*(p+e)+e ∧ 1-p+e ≤ a*(1-q+e+e) := by
  have h := one_column (focus b M c) go A u t large
  simp only [replace] at h
  exact h

#print axioms output_actual
#print axioms replace_bound
end
end FinalT2.Path.Replay
