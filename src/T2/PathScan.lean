import T2.PathRelative
import T2.PathTrace
import JointGreedy

namespace FinalT2.Path.Replay
open Finset FlowShop.CurrentPaths.Seed FlowShop.CurrentPaths.Seed.Existence
open FlowShop.CurrentPaths.Joint

variable {P n h : ℕ} {hp : 2 ≤ P} {x v : Node}

def ends : ℕ → Node → Finset Node
  | 0,v => {v}
  | j+1,v => if v.stop then {v} else ends j v.l ∪ ends j v.r

theorem belongs (e : Endpoint h v x) : x ∈ ends h v := by
  induction e with
  | floor => simp [ends]
  | terminal stop => simp [ends,stop]
  | left go _ ih => simp [ends,go,ih]
  | right go _ ih => simp [ends,go,ih]

theorem card_ends (h : ℕ) (v : Node) : (ends h v).card ≤ 2^h := by
  induction h generalizing v with
  | zero => simp [ends]
  | succ j ih =>
    rw [ends]; split
    · rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide)
    · exact (card_union_le _ _).trans (by rw [pow_succ]; have := ih v.l; have := ih v.r; omega)

abbrev Index (P : ℕ) (hp : 2 ≤ P) := Fin (segments P hp)
abbrev Letter (P : ℕ) := Fin (letters P)
abbrev Memory (P : ℕ) (hp : 2 ≤ P) (v : Node) :=
  Option (Index P hp × ↥(ends (g P) v) × Letter P)

theorem small (hp : 2 ≤ P) (v : Node) :
    Fintype.card (Memory P hp v) ≤ Rounding.controls P hp := by
  unfold Memory Index Letter Rounding.controls
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_coe,add_comm,mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_ends _ _))) _

structure Fixed (P : ℕ) (hp : 2 ≤ P) where
  root : Node
  init : ℕ
  len : ℕ
  symbol : Index P hp → Letter P → ℕ
  children : Call → List ℕ

def record (d : Fixed P hp) (x : Node) (i : Index P hp) (a : Letter P) :=
  let lo := tick P hp d.len i.val
  let hi := tick P hp d.len (i.val+1)
  let law := segmentLaw P d.len lo (hi-lo) d.root x (decide (i.val+1=segments P hp))
  pick (2^recordBits P) law (d.symbol i a)

theorem valid (d : Fixed P hp) (go : ¬d.root.stop) (e : Endpoint (g P) d.root x)
    (i : Index P hp) (a : Letter P) :
    let y := (record d x i a).1
    Trail P d.len d.root (tick P hp d.len i.val) x y.rev.reverse
      (tick P hp d.len i.val+(tick P hp d.len (i.val+1)-tick P hp d.len i.val)) y.now := by
  unfold record; simp only
  obtain ⟨w,m⟩ := pick_support (2^recordBits P)
    (segmentLaw P d.len (tick P hp d.len i.val)
      (tick P hp d.len (i.val+1)-tick P hp d.len i.val) d.root x
      (decide (i.val+1=segments P hp))) (d.symbol i a) (final_total go e)
  obtain ⟨q,k⟩ := final_support (r:=_) (p:=_) m
  exact segment_trail go e k

abbrev Cursor := Node × ℕ

def point (a : Change) : Cursor := (a.next,a.bin.lo)

def shift (p : Cursor) (ys : List Change) : Cursor :=
  (ys.reverse.head?.map point).getD p

def closed : Cursor → List Change → List Call
  | _,[] => []
  | p,a::xs => ⟨p.1,a.bin.hi-p.2,a.port⟩::closed (point a) xs

theorem shift_cons (p : Cursor) (a : Change) (ys : List Change) :
    shift p (a::ys) = shift (point a) ys := by
  unfold shift
  rw [List.reverse_cons]
  cases ys.reverse <;> rfl

theorem runs_cat (n k : ℕ) (p : Cursor) (ys zs : List Change) :
    runs n k p.1 p.2 (ys++zs) =
      closed p ys ++ runs n k (shift p ys).1 (shift p ys).2 zs := by
  induction ys generalizing p with
  | nil => rfl
  | cons a ys ih =>
    rw [List.cons_append,closed,runs,shift_cons,List.cons_append]
    exact congrArg _ (ih (point a))

theorem shifted {n a b : ℕ} {y : Node} {ys : List Change} (z : ℕ)
    (t : Trail P n v a x ys b y) : (shift (x,z) ys).1 = y := by
  induction t generalizing z with
  | nil => rfl
  | cons _ _ _ _ ih => rw [shift_cons]; exact ih _

def sample (d : Fixed P hp) : Memory P hp d.root → Cursor
  | none => (first (g P) d.root d.init,0)
  | some (i,x,a) =>
    let s := (record d x.val i a).1
    (s.rev.head?.map point).getD (s.now,0)

def move (d : Fixed P hp) (m : Memory P hp d.root) (i : Index P hp) (a : Letter P) :
    Memory P hp d.root :=
  let x := (sample d m).1
  if (record d x i a).1.rev = [] then m else
    if h : x ∈ ends (g P) d.root then some (i,⟨x,h⟩,a) else none

theorem moved (d : Fixed P hp) (m : Memory P hp d.root) (i : Index P hp) (a : Letter P)
    (e : Endpoint (g P) d.root (sample d m).1) :
    sample d (move d m i a) =
      shift (sample d m) (record d (sample d m).1 i a).1.rev.reverse := by
  simp only [move,dif_pos (belongs e),shift,List.reverse_reverse]
  split
  · rename_i eq; rw [eq];rfl
  · rename_i ne
    rw [sample]
    simp only
    cases h : (record d (sample d m).1 i a).1.rev with
    | nil => contradiction
    | cons => rfl

noncomputable section
variable {T : ℕ}

def emit (d : Fixed P hp) (m : Memory P hp d.root) (i : Index P hp) (a : Letter P) :=
  let p := sample d m
  let r := record d p.1 i a
  if i.val+1 = segments P hp then runs d.len r.2 p.1 p.2 r.1.rev.reverse
  else closed p r.1.rev.reverse

def scan (d : Fixed P hp) (A : Finset (ℕ × ℕ)) (u : Clock T) :
    Scan (Letter P) (Memory P hp d.root) (Clock T) where
  control k m a := if e : k < segments P hp then move d m (Fin.rev ⟨k,e⟩) a else m
  clock k m a := if e : k < segments P hp then
    Greedy.run A ((emit d m (Fin.rev ⟨k,e⟩) a).flatMap d.children) else id
  mono k m a := by
    split
    · exact fun _ _ le => Greedy.sublist A (List.Sublist.refl _) le
    · exact monotone_id
  deadline := u

theorem read_append (A : Finset (ℕ × ℕ)) (xs ys : List ℕ) (t : Clock T) :
    Greedy.run A (xs++ys) t = Greedy.run A ys (Greedy.run A xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,Greedy.run,ih]
end
end FinalT2.Path.Replay

