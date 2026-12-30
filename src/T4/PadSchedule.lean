import T4.PadShape
import T4.PadSlots

namespace FinalT4
namespace Padding

variable {M J : Type}
variable (s : M → J → Nat) (f : M → Nat → Nat) (g : J → Nat → Nat)

def starts : PadIndex M J → PadIndex M J → Nat
  | (.inl m, i), (.inl _, k) => f m (shift i k)
  | (.inr j, i), (.inr _, k) => g j (shift i k)
  | (.inl m, _), (.inr j, _) => s m j
  | (.inr j, _), (.inl m, _) => s m j

variable [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J]
variable (P : M → J → Nat)

theorem rowL (m : M) (i : Fin 3) :
    Line (P m) (s m) (f m) (fun j => (.inr j,i)) (fun k => (.inl m,k)) (shift i)
      (pad P (.inl m,i)) (starts s f g (.inl m,i)) := by
  rintro ⟨n|j,k⟩ hx <;> simp only [pad] at hx
  · split at hx
    · rename_i h
      obtain ⟨rfl,hk⟩ := h
      exact Or.inr ⟨k,rfl,if_pos ⟨rfl,hk⟩,rfl,hk⟩
    · omega
  · split at hx
    · rename_i h
      subst k
      exact Or.inl ⟨j,rfl,if_pos rfl,rfl⟩
    · omega

theorem rowR (j : J) (i : Fin 3) :
    Line (fun m => P m j) (fun m => s m j) (g j)
      (fun m => (.inl m,i)) (fun k => (.inr j,k)) (shift i)
      (pad P (.inr j,i)) (starts s f g (.inr j,i)) := by
  rintro ⟨m|l,k⟩ hx <;> simp only [pad] at hx
  · split at hx
    · rename_i h
      subst k
      exact Or.inl ⟨m,rfl,if_pos rfl,rfl⟩
    · omega
  · split at hx
    · rename_i h
      obtain ⟨rfl,hk⟩ := h
      exact Or.inr ⟨k,rfl,if_pos ⟨rfl,hk⟩,rfl,hk⟩
    · omega

theorem colL (m : M) (i : Fin 3) :
    Line (P m) (s m) (f m) (fun j => (.inr j,i)) (fun k => (.inl m,k)) (fun k => shift k i)
      (fun x => pad P x (.inl m,i)) (fun x => starts s f g x (.inl m,i)) := by
  rintro ⟨n|j,k⟩ hx <;> simp only [pad] at hx
  · split at hx
    · rename_i h
      obtain ⟨rfl,hk⟩ := h
      exact Or.inr ⟨k,rfl,if_pos ⟨rfl,hk⟩,rfl,hk⟩
    · omega
  · split at hx
    · rename_i h
      subst k
      exact Or.inl ⟨j,rfl,if_pos rfl,rfl⟩
    · omega

theorem colR (j : J) (i : Fin 3) :
    Line (fun m => P m j) (fun m => s m j) (g j)
      (fun m => (.inl m,i)) (fun k => (.inr j,k)) (fun k => shift k i)
      (fun x => pad P x (.inr j,i)) (fun x => starts s f g x (.inr j,i)) := by
  rintro ⟨m|l,k⟩ hx <;> simp only [pad] at hx
  · split at hx
    · rename_i h
      subst k
      exact Or.inl ⟨m,rfl,if_pos rfl,rfl⟩
    · omega
  · split at hx
    · rename_i h
      obtain ⟨rfl,hk⟩ := h
      exact Or.inr ⟨k,rfl,if_pos ⟨rfl,hk⟩,rfl,hk⟩
    · omega

end Padding

open Padding
variable {M J : Type} [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J]
variable {P : M → J → Nat} {T : Nat}

theorem pad_extend (ht : 6 ≤ T) (h : Feasible P T) : Feasible (pad P) T := by
  obtain ⟨s,hs⟩ := h
  let rows := fun m => slots (P m) (s m) ht
  let cols := fun j => slots (fun m => P m j) (fun m => s m j) ht
  let f := fun m => (rows m).choose
  let g := fun j => (cols j).choose
  refine ⟨starts s f g,?_,?_,?_⟩
  · rintro ⟨m|j,i⟩
    · exact (rowL s f g P m i).fin (rows m).choose_spec (hs.fin m)
    · exact (rowR s f g P j i).fin (cols j).choose_spec (fun m => hs.fin m j)
  · rintro ⟨m|j,i⟩
    · exact (rowL s f g P m i).sep (rows m).choose_spec (shift_row i) (hs.row m)
    · exact (rowR s f g P j i).sep (cols j).choose_spec (shift_row i) (hs.col j)
  · rintro ⟨m|j,i⟩
    · exact (colL s f g P m i).sep (rows m).choose_spec (shift_col i) (hs.row m)
    · exact (colR s f g P j i).sep (cols j).choose_spec (shift_col i) (hs.col j)

theorem pad_restrict (h : Feasible (pad P) T) : Feasible P T := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun m j => s (.inl m,0) (.inr j,0),?_,?_,?_⟩
  · intro m j
    simpa only [pad,if_true] using hs.fin (.inl m,0) (.inr j,0)
  · intro m j k ne
    simpa only [pad,if_true] using hs.row (.inl m,0) (.inr j,0) (.inr k,0) (by simp [ne])
  · intro j m n ne
    simpa only [pad,if_true] using hs.col (.inr j,0) (.inl m,0) (.inl n,0) (by simp [ne])

theorem pad_iff (P : M → J → Nat) {T : Nat} (h : 6 ≤ T) :
    Feasible (pad P) T ↔ Feasible P T := ⟨pad_restrict, pad_extend h⟩

theorem pad_best (ht : 6 ≤ T) (h : Best P T) : Best (pad P) T :=
  ⟨pad_extend ht h.1, fun t ht' => h.2 t (pad_restrict ht')⟩

end FinalT4
