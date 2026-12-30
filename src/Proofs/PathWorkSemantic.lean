import PathWorkEncoding
import PathWorkReplay
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Joint.Kernel
noncomputable section
variable {cfg : Config} {s F : ℝ} {D T l r : ℕ}
theorem outcomes (d : ℕ) (w : Word) : Fintype.card (uniform d w).Ω = 3^d := by
  induction d generalizing w with
  | zero => simp [uniform,Law.pt]
  | succ d ih =>
    simp only [uniform,fair,Law.fork,Fintype.card_sum,ih,pow_succ]
    omega

theorem label_eq {d h : ℕ} {w v : Word} (eq : uniform d w = uniform h v) :
    (d,idx w) = (h,idx v) := by
  have u := outcomes d w
  rw [eq,outcomes] at u
  have e : h = d := (pow_right_strictMono₀ (by decide : (1:ℕ) < 3)).injective u
  subst h
  have same (n : ℕ) (y : Word) (i : (uniform n y).Ω) :
      idx ((uniform n y).read i) / 2^n = idx y := by
    have b := Forest.interval n y i
    exact Nat.div_eq_of_lt_le b.1 b.2
  have hold : ∀ i : (uniform d w).Ω, idx ((uniform d w).read i) / 2^d = idx w := same _ _
  rw [eq] at hold
  have ne : 0 < Fintype.card (uniform d v).Ω := by rw [outcomes]; positivity
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ne
  exact Prod.ext rfl ((hold i).symm.trans (same _ _ i))

open scoped Classical in
def labelOf (p : Law Word) :=
  if e : ∃ z : ℕ × Word, p = uniform z.1 z.2 then (e.choose.1,idx e.choose.2) else (0,0)

theorem labelOf_uniform (d : ℕ) (w : Word) : labelOf (uniform d w) = (d,idx w) := by
  have e : ∃ z : ℕ × Word, uniform d w = uniform z.1 z.2 := ⟨(d,w),rfl⟩
  rw [labelOf,dif_pos e]
  exact (label_eq e.choose_spec).symm

/-- Proof-only decoder of the reference syntax. The algorithm constructs
    exactly this syntax from integers and never inspects a probability law. -/
def syntaxOf : {t : ℝ} → Tree cfg Word t → Plan
  | _, .cut _ => .cut
  | _, .leaf p => .leaf (labelOf p).1 (labelOf p).2
  | _, .node _ _ L R => .fork (syntaxOf L) (syntaxOf R)

theorem grow_code (b : ℕ → Bool) (d j : ℕ) (w : Word) (a : ℕ) :
    syntaxOf (grow cfg b d j w a) = plant d j (idx w) := by
  induction d generalizing j w a with
  | zero => cases j <;> simp only [grow,syntaxOf,labelOf_uniform,plant]
  | succ d ih =>
    cases j <;>
      simp only [grow,syntaxOf,labelOf_uniform,plant,ih,idx_append,Bool.toNat_true,
        Bool.toNat_false,Nat.add_zero]

theorem head_code (b : ℕ → Bool) (d j k : ℕ) (w : Word) (x : Bits d) :
    syntaxOf (select cfg b j d k w x) = prefixPlan j d k (idx w) (headCode d x).val := by
  induction d generalizing k w with
  | zero =>
    cases k <;> simp only [select,prefixPlan,grow_code,syntaxOf]
  | succ d ih =>
    cases k with
    | zero => rw [select,prefixPlan,grow_code]
    | succ k =>
      rw [select,prefixPlan,head_step,Nat.add_mul_div_left _ _ (by decide),
        Nat.add_mul_mod_self_left]
      cases e : x 0 <;> simp [ih,idx_append]

theorem Realizes.cut (p : 0 < s) (h : 0 ≤ F) {U : Type} [Fintype U] [Nonempty U] :
    Realizes D T F l r (.cut p : Tree cfg Word s) (fun _ : U => []) := by
  refine ⟨fun _ => empty_interval _ _,?_,fun _ => ⟨Law.pt,.cut p,?_⟩⟩
  · simp;exact mul_nonneg p.le h
  · intro t f; simp [Greedy.run]

theorem Realizes.leaf (n h : ℕ) (w : Word) (full : w.length+h = D) (hb : h ≤ n)
    {U : Type} [Fintype U] [Nonempty U] (e : U ≃ Fin (2^n)) (one : 1 ≤ F) :
    Realizes D T F (left w h) (past w h) (.leaf (uniform h w) : Tree cfg Word 1)
      (fun u => (simple (.leaf h (idx w)) (e u).val).xs) := by
  refine ⟨?_,?_,?_⟩
  · intro u
    have lt := Nat.mod_lt (e u).val (show 0 < 2^h by positivity)
    simp only [Interval,simple,left,past,Nat.add_mul,one_mul,List.mem_singleton]
    exact ⟨List.pairwise_singleton _ _,fun _ eq => by subst_vars;omega⟩
  · simpa [simple] using one
  · intro H
    refine ⟨_,.leaf _,?_⟩
    intro t f
    rw [Law.mapE,drawE,←extendE]
    refine (low_mean e hb (fun i => f (Greedy.step H (idx w*2^h+i) t))).trans ?_
    apply congrArg mean
    funext x
    have small := below (Forest.extend h w x)
    rw [(extendI h w x).2.2,full,appended] at small
    simp only [Forest.step,Forest.index,Nat.mod_eq_of_lt small,appended]

theorem Realizes.whole {U : Type} [Fintype U] [Nonempty U] {f : U → List ℕ}
    {tr : Tree cfg Word s} (h : Realizes D T F l r tr f) (hi : r ≤ 2^D) :
    Realizes D T F 0 (2^D) tr f :=
  ⟨fun u => ⟨(h.1 u).1,fun i e => ⟨Nat.zero_le _,lt_of_lt_of_le ((h.1 u).2 i e).2 hi⟩⟩,h.2⟩

theorem search_spec {P b a : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ P) (ha : 1 ≤ a) (ap : a ≤ P) :
    let c := dyadic b P hb hp
    let j := search b a (2*(2^b)*P)
    j < 2*(2^b)*P ∧ (4:ℝ)^a/6 < cap c j ∧ cap c j ≤ (4:ℝ)^a/4 ∧
      ∀ i, cap c i ≤ (4:ℝ)^a/4 → i ≤ j := by
  intro c j
  have small : c.β ≤ 1/4 := by
    change 1/(2:ℝ)^b ≤ _
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  obtain ⟨m,hm,lo,hi,mx⟩ := Forest.budget (c:=c) (doubling (b:=b) rfl) small ha ap
  have test (n) : 4*(2^b+2)^n ≤ 4^a*(2^b)^n ↔ cap c n ≤ (4:ℝ)^a/4 := by
    have factor : 1+2*c.β = ((2:ℝ)^b+2)/2^b := by
      change 1+2*(1/(2:ℝ)^b) = _
      field_simp
    rw [cap_power,factor,div_pow,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (4:ℝ)]
    exact_mod_cast Iff.rfl
  have found (n) (lt : m < n) : search b a n = m := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [search]
      split
      · rename_i h;exact le_antisymm (mx n ((test n).mp h)) (by omega)
      · rename_i h
        exact ih (by by_cases e : n = m;exact (h ((test n).mpr (e.symm ▸ hi))).elim;omega)
  rw [show j = m from found _ hm]
  exact ⟨hm,lo,hi,mx⟩
end
end PathWork
