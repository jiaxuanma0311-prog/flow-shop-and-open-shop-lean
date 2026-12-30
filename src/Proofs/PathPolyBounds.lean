import PathPolyEncoded
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}


open PathWork
variable (e : Env)

def fits (B : ℕ) : Cell → Prop
  | .initial h k x y j n u => h ≤ B ∧ k.log2 ≤ B ∧ x.log2 ≤ B ∧ y.log2 ≤ B ∧
      j.log2 ≤ B ∧ n.log2 ≤ B ∧ u.log2 ≤ B ∧ e.h+n*e.r ≤ B
  | .block h j x n u => h ≤ B ∧ j.log2 ≤ B ∧ x.log2 ≤ B ∧ n.log2 ≤ B ∧
      u.log2 ≤ B ∧ e.h+n*e.r ≤ B
  | .inner h j x i w u d a => h ≤ B ∧ j.log2 ≤ B ∧ x.log2 ≤ B ∧ i.log2 ≤ B ∧
      w.log2 ≤ B ∧ u.log2 ≤ B ∧ d ≤ e.g ∧ d ≤ B ∧ a.log2 ≤ B ∧ e.h+i*e.r ≤ B

theorem jump_bound (w i u off : ℕ) :
    (jump e w i u off).log2 ≤ u.log2 + (world e).mass + 12 := by
  have h := congrArg W.num (jump_eq e w i u off)
  dsimp only [foldWalk,W.num] at h
  rw [←h]
  apply (trajectory_bound _ _).trans
  have ga := W.select (cube e.data.graphs) i .nil
  change (rel (cube e.data.graphs) i).mass ≤ _ at ga
  rw [cube_key] at ga
  have a := W.select (rows e.data.advice) w .nil
  have v := W.select (rel (rows e.data.advice) w) off (symbol ((true,true),#[]))
  change (key _ _ _).mass ≤ _ at v
  rw [symbol_at] at v
  change (rel _ _).mass ≤ _ at a
  have b : (symbol ((true,true),#[])).mass = 5 := by rfl
  rw [b] at v
  simp only [walkInput,world,encode,W.mass,symbol] at *
  omega

theorem cell_bound {B : ℕ} {c : Cell} (h : fits e B c) :
    (code e c).mass ≤ 10*B+40 := by
  have h₀ := Nat.log2_le_self 0
  have h₁ := Nat.log2_le_self 1
  have h₂ := Nat.log2_le_self 2
  cases c <;> simp only [fits,code,packet,W.mass,Nat.log2_two_pow] at * <;> omega

theorem initial_fit (h k x y j n u : ℕ) :
    fits e (code e (.initial h k x y j n u)).mass (.initial h k x y j n u) := by
  simp only [fits,code,packet,W.mass,Nat.log2_two_pow]
  omega

theorem twice (x : ℕ) : (2*x).log2 ≤ x.log2+2 ∧ (2*x+1).log2 ≤ x.log2+5 := by
  have a := log_mul 2 x
  have b := log_add (2*x) 1
  have c : Nat.log2 2 = 1 := by change Nat.log2 (2^1) = 1; rw [Nat.log2_two_pow]
  have d := Nat.log2_le_self 1
  omega

theorem fit_step {B : ℕ} {c v : Cell} (h : fits e B c) (hv : v ∈ advance e c) :
    fits e (B+((world e).mass+12)) v := by
  have worldLarge : e.g ≤ (world e).mass := by
    simp only [world,W.mass,Nat.log2_two_pow];omega
  have z := Nat.log2_le_self 0
  cases c with
  | initial a k x y j n u =>
    cases k with
    | zero =>
      simp only [advance,List.mem_singleton] at hv
      subst v
      simp only [fits] at h ⊢
      omega
    | succ k =>
      cases a with
      | zero => simp [advance] at hv
      | succ a =>
        have hk := log_up (Nat.le_add_right k 1)
        have hy := log_up (Nat.div_le_self y 2)
        have hx := twice x
        rw [advance] at hv
        split at hv <;> simp only [List.mem_singleton] at hv <;> subst v <;>
          simp only [fits] at h ⊢ <;> omega
  | block a j x n u =>
    cases j with
    | zero =>
      simp only [advance,List.mem_singleton] at hv
      subst v
      simp only [fits] at h ⊢
      omega
    | succ j =>
      cases a with
      | zero => simp [advance] at hv
      | succ a =>
        cases n with
        | zero => simp [advance] at hv
        | succ n =>
          simp only [advance,List.mem_singleton] at hv
          subst v
          have hw := log_up (Nat.div_le_self u (2^(e.h+n*e.r)))
          have hm := log_up (Nat.mod_le u (2^(e.h+n*e.r)))
          have hn := log_up (Nat.le_add_right n 1)
          simp only [fits,Nat.succ_mul] at h ⊢
          omega
  | inner a j x i w u d off =>
    cases d with
    | zero =>
      simp only [advance,List.mem_singleton] at hv
      subst v
      have := jump_bound e w i u off
      simp only [fits] at h ⊢
      omega
    | succ d =>
      cases j with
      | zero =>
        simp only [advance,List.mem_singleton] at hv
        subst v
        have := jump_bound e w i u (off+(2^(d+1)-1)+(2^(d+1)-1))
        simp only [fits] at h ⊢
        omega
      | succ j =>
        cases a with
        | zero => simp [advance] at hv
        | succ a =>
          have hx := twice x
          have hj := log_up (Nat.le_add_right j 1)
          have ho := log_add off (2^(d+1)-1)
          have hd := log_up (Nat.sub_le (2^(d+1)) 1)
          rw [Nat.log2_two_pow] at hd
          simp only [advance,List.mem_append] at hv
          rcases hv with hv|hv <;> split at hv <;> simp only [List.mem_singleton,List.not_mem_nil] at hv
          all_goals first | contradiction | subst v; simp only [fits] at h ⊢; omega

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
