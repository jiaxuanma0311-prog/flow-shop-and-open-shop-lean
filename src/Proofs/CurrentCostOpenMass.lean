import CurrentCostOpenWire
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

/-- Encoding length up to an absolute factor. A pair costs one tag
plus both children. A numeral costs a tag and its binary length. -/
def W.mass : W → Nat
  | .nil | .bit _ => 1
  | .nat v => v.log2 + 2
  | .pair u v => u.mass + v.mass + 1

theorem log_up {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst a; exact (Nat.log2_le_self 0).trans (Nat.zero_le _)
  exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self))

theorem log_mul (a b : Nat) : (a*b).log2 ≤ a.log2 + b.log2 + 1 := by
  by_cases ha : a*b = 0
  · rw [ha];exact (Nat.log2_le_self 0).trans (Nat.zero_le _)
  have u := Nat.mul_lt_mul'' (Nat.lt_log2_self (n:=a)) (Nat.lt_log2_self (n:=b))
  rw [← Nat.pow_add] at u
  have v := (Nat.log2_lt ha).mpr u
  omega

theorem log_add (a b : Nat) : (a+b).log2 ≤ a.log2 + b.log2 + 2 := by
  have u := log_up (show a+b ≤ max a b * 2 by omega)
  have v := log_mul (max a b) 2
  have t : Nat.log2 2 < 2 := (Nat.log2_lt (by decide : 2 ≠ 0)).mpr (by decide)
  rcases le_total a b with h|h
  · rw [max_eq_right h] at u v
    omega
  · rw [max_eq_left h] at u v
    omega

theorem W.numeric (x : W) : x.num.log2 ≤ x.mass := by
  cases x <;> simp [W.num,W.mass]

theorem W.fst_bound (x : W) : x.fst.mass ≤ x.mass := by
  cases x <;> simp [W.fst,W.mass]
  all_goals omega

theorem W.snd_bound (x : W) : x.snd.mass ≤ x.mass := by
  cases x <;> simp [W.snd,W.mass]
  all_goals omega

theorem W.seq_bound (x : W) : (seq x.list).mass ≤ x.mass := by
  induction x with
  | pair u v _ ih => simpa [W.list,seq,W.mass] using ih
  | _ => simp [seq,W.mass,W.list]

theorem W.len_bound (x : W) : x.list.length ≤ x.mass := by
  induction x with
  | pair u v _ ih => simp only [W.list,List.length_cons,W.mass];omega
  | _ => simp [W.mass,W.list]

theorem W.member (x y : W) (h : y ∈ x.list) : y.mass ≤ x.mass := by
  induction x with
  | pair u v _ ih =>
    rcases List.mem_cons.mp h with he | h
    · subst y; simp only [W.mass];omega
    · have t := ih h
      simp only [W.mass];omega
  | _ => simp [W.list] at h

theorem W.select (x : W) (k : Nat) (y : W) :
    (x.list[k]?.getD y).mass ≤ x.mass+y.mass := by
  cases h : x.list[k]? with
  | none => exact Nat.le_add_left _ _
  | some u =>
    obtain ⟨p,rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact (x.member _ (List.getElem_mem p)).trans (Nat.le_add_right _ _)

theorem rank_le (w : W) (xs : List W) : rank w xs ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    simp only [rank,List.length_cons]
    split <;> omega

theorem distinct_bound (xs : List W) : (seq (distinctList xs)).mass ≤ (seq xs).mass := by
  induction xs with
  | nil => exact le_rfl
  | cons u xs ih =>
    rw [distinctList]
    split
    · simp only [seq,W.mass];omega
    · simp only [seq,W.mass];omega

theorem sum_bound (xs : List W) : (xs.map W.num).sum.log2 ≤ 2*(seq xs).mass := by
  induction xs with
  | nil => exact (Nat.log2_le_self 0).trans (Nat.zero_le _)
  | cons u xs ih =>
    have h := log_add u.num (xs.map W.num).sum
    have x := u.numeric
    simp only [List.map_cons,List.sum_cons,seq,W.mass]
    omega

theorem append_bound (xs ys : List W) :
    (seq (xs++ys)).mass ≤ (seq xs).mass+(seq ys).mass := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.cons_append,seq,W.mass];omega

theorem range_bound (r : Nat) :
    (seq ((List.range r).map W.nat)).mass ≤ 1 + r*(r+3) := by
  have step (xs : List Nat) (h : ∀ x ∈ xs, x < r) :
      (seq (xs.map W.nat)).mass ≤ 1 + xs.length*(r+3) := by
    induction xs with
    | nil => simp [seq,W.mass]
    | cons u xs ih =>
      have m := h u (by simp)
      have k := Nat.log2_le_self u
      have s := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,seq,W.mass,List.length_cons,Nat.succ_mul]
      omega
  simpa only [List.length_range] using step (List.range r) (fun _ h => List.mem_range.mp h)

theorem sweep (xs : List W) (out : W → W) (charge : W → Nat)
    (h : ∀ y, (out y).mass ≤ charge y) :
    (seq (xs.map out)).mass ≤ (seq xs).mass + (xs.map charge).sum ∧
    (seq (xs.flatMap (fun y => (out y).list))).mass ≤ (seq xs).mass + (xs.map charge).sum ∧
    (seq (xs.filter (fun y => (out y).ok))).mass ≤ (seq xs).mass + (xs.map charge).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    have p := h u
    have q := (out u).seq_bound
    have a := append_bound (out u).list (xs.flatMap (fun y => (out y).list))
    simp only [List.filter_cons,List.map_cons,List.sum_cons,List.flatMap_cons,seq,W.mass]
    split
    · simp only [seq,W.mass];omega
    · omega

theorem charges (xs : List W) (g : W → Nat) (b : Nat) (h : ∀ u ∈ xs, g u ≤ b) :
    (xs.map g).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have s := h u (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
