import SeedExistConserve

namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Seed.Existence Kernel ScanLaw
open scoped Classical
noncomputable section
namespace Meter
variable {A C U V R : Type} {T : ℕ}

variable [Fintype U] [Nonempty U]
def Within (S F : ℝ) (x : Cell A C U T) : Prop :=
  0 ≤ x.budget ∧ x.budget ≤ S ∧
  mean (fun u => ((x.output u).length:ℝ)) ≤ x.budget * F

def safe (S F : ℝ) (xs : Book A C U T) := ∀ x ∈ xs, Within S F x

omit [Nonempty U] in
theorem inside {S F : ℝ} {xs : Book A C U T} (ok : safe S F xs)
    (i : ℕ) (hi : i < xs.length) : Within S F (annotate xs i) := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [annotate]
    split
    · exact ok x List.mem_cons_self
    · simp only [List.length_cons] at hi
      exact ih (fun a h => ok a (List.mem_cons_of_mem _ h)) (by omega)

theorem terminal_safe (g : Source U T) {s F : ℝ} (out : U → List ℕ) (d : ℕ)
    (sp : 0 ≤ s) (len : mean (fun u => ((out u).length:ℝ)) ≤ s*F) :
    safe s F (terminal (A:=A) (C:=C) g s out d) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq|hv
  · subst x
    exact ⟨sp,le_rfl,len⟩
  · have eq := (List.mem_replicate.mp hv).2
    subst x
    exact ⟨le_rfl,sp,by simp [blank,mean_const]⟩

theorem branch_safe (coin : A → Mode) {xs ys : Book A C U T} {l s F : ℝ}
    (sp : 0 ≤ s) (ls : l ≤ s) (a : safe l F xs) (b : safe s F ys) :
    safe s F (branch coin xs ys) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq|hv
  · subst x
    exact ⟨le_rfl,sp,by simp [mean_const]⟩
  rcases List.mem_append.mp hv with u|v
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp u
    obtain ⟨nn,le,h⟩ := a y hy
    exact ⟨nn,le.trans ls,h⟩
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
    exact b y hy

variable [Fintype A] [Nonempty A]

structure Verified (xs : Book A C U T) (d : ℕ) (p : K T) (S F : ℝ) : Prop where
  len : xs.length = width d
  law : Computes (xs.map Cell.gate) p
  mass : ∀ c, budget xs c = S
  all : safe S F xs
  pos : 0 ≤ S

theorem checked_call (g : Source U T) {s F : ℝ} (out : U → List ℕ) (d : ℕ)
    (sp : 0 ≤ s) (len : mean (fun u => ((out u).length:ℝ)) ≤ s*F) :
    Verified (terminal (A:=A) (C:=C) g s out d) d g.law s F := by
  refine ⟨?_,?_,terminal_mass _ _ _ _,terminal_safe _ _ _ sp len,sp⟩
  · have h : 2 ≤ 2^(d+1) := Nat.le_self_pow (by omega) _
    simp only [terminal,List.length_cons,List.length_replicate,width]
    omega
  · intro f c t
    simp only [terminal,List.map_cons,List.map_replicate,blank,test,idle_test,Source.gate,
      mean_const,Source.law,Law.mapE,drawE]

theorem checked_fork {cfg : Config} {coin : A → Mode} (coins : Coins cfg coin)
    {xs ys : Book A C U T} {l s F : ℝ} {d : ℕ} {p q : K T}
    (h : (1+2*cfg.β)*l = s) (a : Verified xs d p l F) (b : Verified ys d q s F) :
    Verified (branch coin xs ys) (d+1) (Kernel.split cfg p q) s F := by
  have ls : l ≤ s := by nlinarith [mul_nonneg cfg.lo a.pos]
  refine ⟨?_,?_,conserve coins xs ys h a.mass b.mass,branch_safe _ b.pos ls a.all b.all,b.pos⟩
  · simp only [branch,List.length_cons,List.length_append,List.length_map,a.len,b.len,width_step]
  · rw [branch_tape]
    exact cat_test coins a.law b.law

variable [Fintype V] [Nonempty V] [Fintype R] [Nonempty R] [Fintype C]

omit [Nonempty U] in
theorem Verified.length {xs : Book A C U T} {n d m : ℕ} {p : K T} {S δ : ℝ}
    (h : Verified xs n p S ((1+width n*δ)^d)) (c : C) (port : U → V → U)
    (perm : ∀ v, Function.Bijective (fun u => port u v)) (table : R → ℕ → A × V)
    (dn : 0 ≤ δ) (size : Fintype.card C * 2 ≤ m)
    (g : good table (width n) m δ) :
    mean (fun r => mean (fun u => ((raw (annotate xs) port (table r) u xs.length c).length:ℝ))) ≤
      S * (1+width n*δ)^(d+1) := by
  have each (i) (hi : i < xs.length) := inside h.all i hi
  have len := h.len
  rw [←len] at g ⊢
  exact block_length xs c port perm table dn size g (h.mass c).le
    (fun i hi => ⟨(each i hi).1,(each i hi).2.1⟩)
    (fun i hi => by rw [len]; exact (each i hi).2.2)

#print axioms Verified.length

end Meter
end
end FlowShop.CurrentPaths.Joint.Preorder
