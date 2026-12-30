import SeedExistVerified

namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Seed.Existence Kernel ScanLaw
open scoped Classical
noncomputable section
namespace Meter
variable {A C U V R : Type} {T : ℕ}

variable (H : Finset (ℕ × ℕ))

def tracks (x : Cell A C U T) : Prop :=
  ∀ c a u t, x.gate.tick c a u t =
    Greedy.run H (if x.active c then x.output u else []) t

def tracksAll (xs : Book A C U T) : Prop := ∀ x ∈ xs, tracks H x

def source (T : ℕ) (out : U → List ℕ) : Source U T where
  use i := Greedy.run H (out i)
  mono i := fun _ _ h => Greedy.sublist H (List.Sublist.refl (out i)) h
  adv i := Greedy.after H (out i)

theorem terminal_tracks (s : ℝ) (out : U → List ℕ) (d : ℕ) :
    tracksAll H (terminal (A:=A) (C:=C) (source H T out) s out d) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq|hv
  · subst x; exact fun _ _ _ _ => rfl
  · have eq := (List.mem_replicate.mp hv).2
    subst x; exact fun _ _ _ _ => rfl

theorem lifted {x : Cell A C U T} (h : tracks H x) (on : Mode → Bool) :
    tracks H (guarded on x) := by
  intro c a u t
  cases eq : on c.1 <;> simp [guarded,lift,eq,Greedy.run,h _ a u t]

theorem branch_tracks (coin : A → Mode) {xs ys : Book A C U T}
    (a : tracksAll H xs) (b : tracksAll H ys) :
    tracksAll H (branch coin xs ys) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq|hv
  · subst x; exact fun _ _ _ _ => rfl
  rcases List.mem_append.mp hv with u|v
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp u
    exact lifted H (a y hy) _
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
    exact lifted H (b y hy) _

theorem follows (xs : Book A C U T) (h : tracksAll H xs) (i : ℕ) :
    tracks H (annotate xs i) := by
  induction xs with
  | nil => exact fun _ _ _ _ => rfl
  | cons x xs ih =>
    rw [annotate]
    split
    · exact h x List.mem_cons_self
    · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem greedy_append (xs ys : List ℕ) (t : Clock T) :
    Greedy.run H (xs ++ ys) t = Greedy.run H ys (Greedy.run H xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Pointwise for the actual, shared seed and row. -/
theorem clock (xs : Book A C U T) (h : tracksAll H xs)
    (port : U → V → U) (table : R → ℕ → A × V) (u : U) (r : R)
    (n : ℕ) (c : C) (t : Clock T) :
    Greedy.run H (raw (annotate xs) port (table r) u n c) t =
    ScanLaw.run (asBlock (xs.map Cell.gate) 0) port table u r n c t := by
  induction n generalizing c t with
  | zero => rfl
  | succ n ih =>
    rw [raw,greedy_append,ih,ScanLaw.run]
    simp only [asBlock,←gate_eq]
    rw [follows H xs h n _ _ _ _]

variable [Fintype R] [Nonempty R] [Fintype U] [Nonempty U]
theorem align_block (xs : Book A C U T) (h : tracksAll H xs)
    (port : U → V → U) (table : R → ℕ → A × V) (c : C)
    (t : Clock T) (f : Clock T → ℝ) :
    (draw (U × R)).E (fun z =>
      f (Greedy.run H (raw (annotate xs) port (table z.2) z.1 xs.length c) t)) =
      (generated (asBlock (xs.map Cell.gate) 0) port table xs.length c t).E f := by
  simp only [drawE,mean_product,clock H xs h port table,generated,Law.bindE,Law.mapE]

#print axioms align_block

end Meter
end
end FlowShop.CurrentPaths.Joint.Preorder
