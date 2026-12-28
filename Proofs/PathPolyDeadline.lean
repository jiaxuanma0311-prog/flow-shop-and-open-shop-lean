import PathPolyLayer
namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}


variable (e : Env)

theorem descent {c v : Cell} (h : v ∈ advance e c) : rank v ≤ rank c - 1 := by
  cases c with
  | initial a k x y j n u =>
    cases k with
    | zero =>
      simp only [advance,List.mem_singleton] at h
      subst v
      cases j <;> simp only [rank] <;> omega
    | succ k =>
      cases a with
      | zero => simp [advance] at h
      | succ a =>
        rw [advance] at h
        split at h <;> simp only [List.mem_singleton] at h <;> subst v <;> simp only [rank] <;> omega
  | block a j x n u =>
    cases j with
    | zero =>
      simp only [advance,List.mem_singleton] at h
      subst v;exact le_rfl
    | succ j =>
      cases a with
      | zero => simp [advance] at h
      | succ a =>
        cases n with
        | zero => simp [advance] at h
        | succ n =>
          simp only [advance,List.mem_singleton] at h
          subst v; simp only [rank];omega
  | inner a j x i w u d off =>
    cases d with
    | zero =>
      simp only [advance,List.mem_singleton] at h
      subst v
      cases j <;> simp only [rank] <;> omega
    | succ d =>
      cases j with
      | zero =>
        simp only [advance,List.mem_singleton] at h
        subst v; exact Nat.zero_le _
      | succ j =>
        cases a with
        | zero => simp [advance] at h
        | succ a =>
          simp only [advance,List.mem_append] at h
          rcases h with h|h <;> split at h <;> simp only [List.mem_singleton,List.not_mem_nil] at h
          all_goals first | contradiction | subst v; simp only [rank];omega

theorem deadline (c : Cell) (t : ℕ) : ∀ v ∈ levels e c t, rank v ≤ rank c - t := by
  induction t with
  | zero => simp [levels]
  | succ t ih =>
    intro v hv
    obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp hv
    have hh' := ih u hu
    have := descent e hh
    omega

def extract : Cell → ℕ
  | .block h _ x _ u => x*2^h+u%2^h
  | _ => 0

theorem done (c : Cell) (h : rank c = 0) : answer e c = [extract c] := by
  cases c with
  | initial | inner => simp only [rank] at h; omega
  | block a j x n u =>
    cases j with
    | zero => rw [answer,PathWork.plant,extract,trivial_leaf]
    | succ => simp only [rank] at h; omega

theorem projected (c : Cell) (k : ℕ) (ok : rank c ≤ k) :
    (levels e c k).map extract = answer e c := by
  have all : ∀ v ∈ levels e c k, answer e v = [extract v] :=
    fun v hv => done e v (Nat.eq_zero_of_le_zero ((deadline e c k _ hv).trans (by omega)))
  rw [←conserve e c k]
  suffices ∀ xs : List Cell, (∀ v ∈ xs, answer e v = [extract v]) →
      xs.map extract = xs.flatMap (answer e) from this _ all
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro h
    rw [List.map_cons,List.flatMap_cons,h _ (by simp),ih (fun _ z => h _ (List.mem_cons_of_mem _ z))]
    rfl

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
