import PathWorkCode
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000


inductive Height : ℕ → Plan → Prop where
  | cut (h) : Height h .cut
  | leaf (h x) : Height h (.leaf h x)
  | fork {h l r} : Height h l → Height h r → Height (h+1) (.fork l r)

theorem plant_height (h j x : ℕ) : Height h (plant h j x) := by
  induction h generalizing j x with
  | zero => cases j <;> constructor
  | succ h ih =>
    cases j with
    | zero => exact .leaf _ _
    | succ j => exact .fork (ih _ _) (ih _ _)

theorem prefix_height (h j k x y : ℕ) :
    ∃ n ≤ h, Height n (prefixPlan j h k x y) := by
  induction h generalizing k x y with
  | zero =>
    cases k with
    | zero => exact ⟨0,le_rfl,plant_height _ _ _⟩
    | succ => exact ⟨0,le_rfl,.cut _⟩
  | succ h ih =>
    cases k with
    | zero => exact ⟨_,le_rfl,plant_height _ _ _⟩
    | succ k =>
      rw [prefixPlan]
      split
      · obtain ⟨n,le,v⟩ := ih (k+1) (2*x+1) (y/2); exact ⟨n,by omega,v⟩
      · obtain ⟨n,le,v⟩ := ih k (2*x) (y/2);exact ⟨n,by omega,v⟩

variable {D t g B n h r : ℕ} {p : Plan}
def Envelope (D B extra : ℕ) (run : Plan → ℕ → Work) :=
  ∀ {h p}, h ≤ D → Height h p → ∀ u,
    (run p u).xs.length ≤ 2^h ∧ (run p u).fee + extra ≤ 2^h*(4*B)

theorem simple_ok (bound : D+12 ≤ B) : Envelope D B (3*B) simple := by
  intro h p hd height u
  have small := Nat.one_le_pow h 2 (by decide)
  have high := Nat.le_mul_of_pos_left (4*B) small
  cases height <;> simp only [simple,List.length_nil,List.length_singleton] <;> constructor <;> omega

def charge (d B : ℕ) := if d = 0 then 2*B else 3*B

theorem tile_ok (row : ℕ → Symbol) (step : ℕ → ℕ → ℕ) (u : ℕ)
    {next : Plan → ℕ → Work} (prev : Envelope D B (2*B+16*t+16) next)
    (cost : 16*t+g+D+4*2^D+100 ≤ B)
    (d : ℕ) (dg : d ≤ g) (a : ℕ) (hd : h ≤ D) (height : Height h p) :
    let w := tile row step u t next d a p
    w.xs.length ≤ 2^h ∧ w.fee + charge d B ≤ 2^h*(4*B) := by
  induction d generalizing a h p with
  | zero =>
    have h := prev hd height (walk step (row a).2 t 0 u)
    simp only [tile,Work.add,charge,if_true]
    exact ⟨h.1,by omega⟩
  | succ d ih =>
    have small := Nat.one_le_pow h 2 (by decide)
    have high := Nat.le_mul_of_pos_left (4*B) small
    cases height with
    | cut =>
      simp only [tile,Work.add,simple,List.length_nil,charge,Nat.succ_ne_zero,if_false]
      constructor <;> omega
    | leaf =>
      simp only [tile,Work.add,simple,List.length_singleton,charge,Nat.succ_ne_zero,if_false]
      constructor <;> omega
    | @fork j l r hl hr =>
      let m := 2^(d+1)-1
      let L := tile row step u t next d (a+m) l
      let R := tile row step u t next d a r
      let k := (row (a+m+m)).1
      obtain ⟨ll,fl⟩ := ih (by omega) (a+m) (by omega) hl
      obtain ⟨lr,fr⟩ := ih (by omega) a (by omega) hr
      have lm : (if k.1 then L.xs else []).length ≤ 2^j := by split; exact ll; simp
      have rm : (if k.2 then R.xs else []).length ≤ 2^j := by split; exact lr; simp
      have low : 2*B ≤ charge d B := by unfold charge; split <;> omega
      have jl : 2^j ≤ 2^D := Nat.pow_le_pow_right (by decide) (by omega)
      change ((if k.1 then L.xs else []) ++ (if k.2 then R.xs else [])).length ≤ 2^(j+1) ∧
        L.fee + R.fee + 4*(if k.1 then L.xs else []).length + 20 + (d+32) +
          charge (d+1) B ≤ 2^(j+1)*(4*B)
      change L.fee + charge d B ≤ _ at fl
      change R.fee + charge d B ≤ _ at fr
      rw [List.length_append,pow_succ' _ j,Nat.mul_assoc,
        show charge (d+1) B = 3*B by simp [charge]]
      constructor <;> omega

theorem traverse_ok (a : Input)
    (pos : 1 ≤ g) (cost : 16*t+g+D+n*r+4*2^D+100 ≤ B) :
    Envelope D B (2*B+16*t+16) (traverse a g t D r n) := by
  induction n with
  | zero =>
    intro h p hd ht u
    obtain ⟨l,f⟩ := simple_ok (B:=B) (by omega) hd ht u
    rw [traverse]
    exact ⟨l,by omega⟩
  | succ n ih =>
    rw [Nat.succ_mul n r] at cost
    have prev : Envelope D B (2*B+16*t+16) (traverse a g t D r n) := by
      intro h p hd ht u
      exact ih (by omega) hd ht u
    intro h p hd ht u
    have small := Nat.one_le_pow h 2 (by decide)
    have high := Nat.le_mul_of_pos_left (4*B) small
    cases p with
    | cut =>
      simp only [traverse,simple,Work.add,List.length_nil];constructor <;> omega
    | leaf j x =>
      cases ht
      simp only [traverse,simple,Work.add,List.length_singleton];constructor <;> omega
    | fork l r' =>
      let q := 2^(D+n*r)
      obtain ⟨l',f⟩ := tile_ok (a.get (u/q)) (a.move n) (u%q) prev
        (g:=g) (by omega) g le_rfl 0 hd ht
      rw [charge,if_neg (by omega)] at f
      simp only [traverse,Work.add]
      exact ⟨l',by unfold q at f; omega⟩

def unit (b P : ℕ) :=
  16*turnsCount P+P.log2+depth b P+blocks b P*rowsize b P+4*2^depth b P+100

def rawFee (b P : ℕ) :=
  let h := depth b P
  let r := rowsize b P
  let n := blocks b P
  let N := 2*(2^b)*P
  2^h*(4*unit b P) + (128*(b+P+h+n*r+2000) + N*(2*b+P+2*N+32) + 32*2^(h+1))

theorem produce_fee (a : Input) (b P e z : ℕ) (hp : 2 ≤ P) :
    (produce a b P e z).xs.length ≤ 2^depth b P ∧ (produce a b P e z).fee ≤ rawFee b P := by
  have pos : 1 ≤ P.log2 := by
    by_contra! u
    have q := (Nat.log2_lt (by omega : P ≠ 0)).mp u
    norm_num at q;omega
  let h := depth b P
  let n := blocks b P
  let r := rowsize b P
  let q := 2^(h+n*r)
  let j := search b (P-e) (2*2^b*P)
  obtain ⟨m,mh,ht⟩ := prefix_height h j (z/q/2^h) 0 (z/q%2^h)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) mh
  obtain ⟨l,f⟩ := traverse_ok (n:=n) (r:=r) (t:=turnsCount P) (B:=unit b P)
    a pos le_rfl mh ht (z%q)
  exact ⟨l.trans le,Nat.add_le_add_right
    ((Nat.le_add_right _ _).trans (f.trans (Nat.mul_le_mul_right _ le))) _⟩

end PathWork
