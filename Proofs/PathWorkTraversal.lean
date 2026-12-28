import PathWorkInput
import PathWorkSemantic
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

noncomputable section
variable {a : Input} {b P d i T : ℕ} {cfg : Config}

def runner (a : Input) (b P g i : ℕ) :=
  traverse a g (turnsCount P) (depth b P) (rowsize b P) i

def blockOut (a : Input) (b P g i : ℕ) (p : Plan) (x : Vertex b P i) :=
  (runner a b P g i p (rank b P i x).val).xs

def scan (a : Input) (b P g i d : ℕ) (p : Plan) (w : Bits (rowsize b P))
    (u : Vertex b P i) (off : ℕ) :=
  (tile (a.get (endCode _ w).val) (a.move i) (rank b P i u).val (turnsCount P)
    (runner a b P g i) d off p).xs

variable (v : Data a b P) {g : ℕ}

theorem scan_zero (hi : i < blocks b P) (p : Plan) :
    scan a b P g i 0 p = fun w u off =>
      blockOut a b P g i p (v.port hi u (v.t w (off+(width 0-1))).2) := by
  funext w u off
  simp only [scan,tile,Work.add,v.walk hi,blockOut,show width 0-1=0 from rfl,Nat.add_zero]

theorem scan_leaf (hi : i < blocks b P) (n x : ℕ) :
    scan a b P g i (d+1) (.leaf n x) = fun w u off =>
      (simple (.leaf n x) (rank b P i (v.port hi u (v.t w (off+(width (d+1)-1))).2)).val).xs := by
  funext w u off
  rw [width_step,Nat.add_sub_cancel]
  simp only [scan,tile,Work.add,v.walk hi,Nat.add_assoc]
  rfl

theorem scan_fork (l r : Plan) :
    scan a b P g i (d+1) (.fork l r) =
      forkOut (pick _) v.t d (scan a b P g i d l) (scan a b P g i d r) := by
  funext w u off
  simp only [scan,tile,Work.add,Work.join,v.branch,forkOut,width]

theorem block_fork (l r : Plan) :
    blockOut a b P (d+1) (i+1) (.fork l r) =
      fun z : Vertex b P i × Bits (rowsize b P) =>
      forkOut (pick _) v.t d (scan a b P (d+1) i d l) (scan a b P (d+1) i d r) z.2 z.1 0 := by
  funext ⟨u,w⟩
  rw [← scan_fork]
  simp only [blockOut,runner,traverse,Work.add,rank,(code_split i u w).1,(code_split i u w).2]
  rfl

def Sound (a : Input) (b P g i T : ℕ) (cfg : Config) :=
  ∀ n j (w : Word) k, n ≤ g*i → w.length+n = depth b P → marks g k = true →
    Realizes (depth b P) T (inflation P g i) (left w n) (past w n)
      (grow cfg (marks g) n j w k) (blockOut a b P g i (plant n j (idx w)))

theorem block_leaf (n : ℕ) (w : Word) (full : w.length+n = depth b P) :
    Realizes (depth b P) T (inflation P g i) (left w n) (past w n)
      (.leaf (uniform n w) : Tree cfg Word 1)
      (blockOut a b P g i (.leaf n (idx w))) := by
  have e : blockOut a b P g i (.leaf n (idx w)) = fun u =>
      (simple (.leaf n (idx w)) (rank b P i u).val).xs := by
    cases i <;> rfl
  rw [e]
  exact Realizes.leaf _ _ _ full (by omega) (rank b P i) (inflation_ge _ _ _)

theorem block_cut {s : ℝ} (pos : 0 < s) (l r : ℕ) :
    Realizes (depth b P) T (inflation P g i) l r (.cut pos : Tree cfg Word s)
      (blockOut a b P g i .cut) := by
  have e : blockOut a b P g i .cut = fun _ => [] := by cases i <;> rfl
  rw [e]
  exact Realizes.cut pos (zero_le_one.trans (inflation_ge _ _ _))

theorem inside_block (hi : i < blocks b P)
    (coins : Coins cfg (pick (2^(b-1))))
    (prev : Sound a b P g i T cfg)
    (n j : ℕ) (w : Word) (k : ℕ)
    (bound : n ≤ g*i+d) (full : w.length+n = depth b P) (waits : Countdown (marks g) k d) :
    Plays (depth b P) T (inflation P g i) d (left w n) (past w n)
      (grow cfg (marks g) n j w k) (v.port hi) v.t (scan a b P g i d (plant n j (idx w))) := by
  induction d generalizing n j w k with
  | zero =>
    rw [scan_zero v hi]
    exact (prev n j w k bound full waits.1).place (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | succ d ih =>
    have lr : left w n ≤ past w n := Nat.mul_le_mul_right _ (Nat.le_succ _)
    cases j with
    | zero =>
      rw [grow,plant,scan_leaf v hi]
      exact (Realizes.leaf _ _ _ full (by omega) (rank b P i) (inflation_ge _ _ _)).place lr
    | succ j =>
      cases n with
      | zero =>
        rw [grow,plant]
        exact (Realizes.cut (U:=Vertex b P i) _ (zero_le_one.trans (inflation_ge _ _ _))).place lr
      | succ n =>
        have child (z : Bool) : (w ++ [z]).length+n = depth b P := by simp;omega
        have hl := ih n j (w ++ [false]) (k+1) (by omega) (child _) waits.next
        have hr := ih n (j+1) (w ++ [true]) (k+1) (by omega) (child _) waits.next
        obtain ⟨x,y,z⟩ := range_step w n
        rw [y] at hl
        simp only [idx_append,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at hl hr
        rw [grow,x,z,show marks g k = false from waits.2 0 (by omega),plant,scan_fork v]
        exact Plays.combine coins rfl hl hr

include v in
theorem sound (hp : 2 ≤ P) (coins : Coins cfg (pick (2^(b-1))))
    (w : width (d+1) < 2*P) (sz : 4^(d+1) ≤ P^4) (e : P.log2 = d+1)
    (η : 1/(P:ℝ)^100 ≤ cfg.η) (hi : i ≤ blocks b P) :
    Sound a b P (d+1) i T cfg := by
  induction i with
  | zero =>
    intro n j x k h full _
    have : n = 0 := by omega
    subst n
    cases j with
    | zero => rw [grow,plant]; exact block_leaf _ _ full
    | succ j => rw [grow,plant];exact block_cut _ _ _
  | succ i ih =>
    intro n j x k h full first
    cases j with
    | zero => rw [grow,plant];exact block_leaf _ _ full
    | succ j =>
      cases n with
      | zero => rw [grow,plant];exact block_cut _ _ _
      | succ n =>
        rw [Nat.mul_succ] at h
        have bound : n ≤ (d+1)*i+d := by omega
        have child (z : Bool) : (x ++ [z]).length+n = depth b P := by simp;omega
        have prev := ih (by omega)
        have hl := inside_block v hi coins prev n j _ _ bound (child false) (countdown _ _ first)
        have hr := inside_block v hi coins prev n (j+1) _ _ bound (child true) (countdown _ _ first)
        obtain ⟨l,m,r⟩ := range_step x n
        rw [m] at hl
        simp only [idx_append,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at hl hr
        rw [grow,l,r,first,plant,block_fork v]
        have rows := v.ok
        unfold Valid at rows
        rw [e] at rows
        exact Plays.close coins rfl hp w sz η (v.perm hi) (v.mix hi hp) rows hl hr

theorem selected_run (valid : Sound a b P g i T cfg) (room : depth b P ≤ g*i)
    {j : ℕ} (n k : ℕ) (w : Word) (h : w.length+n = depth b P) (x : Bits n) :
    let tr := select cfg (marks g) j n k w x
    Realizes (depth b P) T (inflation P g i) 0 (2^depth b P) tr
      (blockOut a b P g i (syntaxOf tr)) := by
  have stop (n : ℕ) (y : Word) (e : y.length+n = depth b P) :
      let tr := grow cfg (marks g) n j y 0
      Realizes (depth b P) T (inflation P g i) 0 (2^depth b P) tr
        (blockOut a b P g i (syntaxOf tr)) := by
    dsimp only
    rw [grow_code]
    refine (valid n j y 0 (by omega) e (by simp [marks])).whole ?_
    unfold past
    rw [←e,pow_add]
    exact Nat.mul_le_mul_right _ (below y)
  induction n generalizing k w with
  | zero =>
    cases k with
    | zero => rw [select];exact stop _ _ h
    | succ k => rw [select];exact block_cut _ _ _
  | succ n ih =>
    cases k with
    | zero => rw [select];exact stop _ _ h
    | succ k =>
      rw [select]
      split <;> exact ih _ _ (by simp;omega) _

end
end PathWork
