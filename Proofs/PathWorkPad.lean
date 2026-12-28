import PathWorkCode
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- Scan the ambient interval once in increasing order. Keep exactly the
    selected positions and the first k unselected positions. -/
def fill (r : List ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, x::xs =>
    if x ∈ r then x :: fill r k xs
    else if k = 0 then fill r 0 xs else x :: fill r (k-1) xs

def adjust (J L : ℕ) (xs : List ℕ) :=
  let r := xs.take L
  fill r (L-r.length) (List.range J)

theorem fill_sub (r : List ℕ) (k : ℕ) (xs : List ℕ) : (fill r k xs).Sublist xs := by
  induction xs generalizing k with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [fill]
    split
    · exact (ih _).cons₂ _
    · split
      · exact (ih _).cons _
      · exact (ih _).cons₂ _

theorem fill_in (r : List ℕ) (k : ℕ) (xs : List ℕ) :
    (xs.filter (fun x => decide (x ∈ r))).Sublist (fill r k xs) := by
  induction xs generalizing k with
  | nil => exact .slnil
  | cons x xs ih =>
    simp only [fill,List.filter_cons,decide_eq_true_eq]
    split
    · exact (ih _).cons₂ _
    · split
      · exact ih _
      · exact (ih _).cons _

theorem fill_size (r : List ℕ) (k : ℕ) (xs : List ℕ) :
    (fill r k xs).length =
      min xs.length ((xs.filter (fun x => decide (x ∈ r))).length+k) := by
  induction xs generalizing k with
  | nil => simp [fill]
  | cons x xs ih =>
    have t := (List.filter_sublist (p:=fun x => decide (x ∈ r)) (l:=xs)).length_le
    simp only [fill,List.filter_cons,decide_eq_true_eq]
    split
    · rw [List.length_cons,List.length_cons,List.length_cons,ih];omega
    · split
      · rw [List.length_cons,ih];omega
      · rw [List.length_cons,List.length_cons,ih];omega

theorem adjusted {J L : ℕ} {xs : List ℕ} (room : L ≤ J) (ok : Interval 0 J xs) :
    Interval 0 J (adjust J L xs) ∧ (adjust J L xs).length = L ∧
    (xs.take L).Sublist (adjust J L xs) ∧ (L ≤ xs.length → adjust J L xs = xs.take L) := by
  let r := xs.take L
  have sub : r.Sublist xs := List.take_sublist _ _
  have inc : List.Sorted (· < ·) r := ok.1.sublist sub
  have sorted : List.Sorted (· < ·) (List.range J) := List.sorted_lt_range J
  have all (x : ℕ) (h : x ∈ r) : x ∈ List.range J :=
    List.mem_range.mpr (ok.2 _ (sub.subset h)).2
  have exact_filter : (List.range J).filter (fun x => decide (x ∈ r)) = r := by
    have h : List.Sorted (· < ·) ((List.range J).filter (fun x => decide (x ∈ r))) :=
      sorted.sublist List.filter_sublist
    have a : r ⊆ (List.range J).filter (fun x => decide (x ∈ r)) := fun x hx =>
      List.mem_filter.mpr ⟨all x hx,decide_eq_true hx⟩
    have b : (List.range J).filter (fun x => decide (x ∈ r)) ⊆ r := fun _ hy =>
      of_decide_eq_true (List.mem_filter.mp hy).2
    have l := List.sublist_of_subperm_of_sorted (inc.nodup.subperm a) inc h
    have u := List.sublist_of_subperm_of_sorted (h.nodup.subperm b) h inc
    exact u.eq_of_length (le_antisymm u.length_le l.length_le)
  have len : (adjust J L xs).length = L := by
    change (fill r (L-r.length) (List.range J)).length = L
    rw [fill_size,exact_filter,List.length_range]
    have : r.length ≤ L := by simp [r]
    omega
  have inside : r.Sublist (adjust J L xs) := by
    have h := fill_in r (L-r.length) (List.range J)
    rw [exact_filter] at h;exact h
  have s : (adjust J L xs).Sublist (List.range J) := fill_sub _ _ _
  exact ⟨⟨sorted.sublist s,fun _ h => ⟨Nat.zero_le _,List.mem_range.mp (s.subset h)⟩⟩,
    len,inside,fun h => (inside.eq_of_length (by simp [len,r,min_eq_left h])).symm⟩

def finished (a : Input) (b P e z : ℕ) :=
  let v := produce a b P e z
  let J := 2^(depth b P)
  let L := 4^(P-e)
  Work.mk (adjust J L v.xs)
    (v.fee + 64*(b+P+depth b P+1) + 12*(v.xs.length+1)
      + (16+8*(v.xs.take L).length)*J)

def line (a : Input) (b P e : ℕ) :=
  let results := (List.range (2^seedSize b P)).map (finished a b P e)
  ((results.map Work.xs).toArray, (results.map Work.fee).sum +
    32*(2^seedSize b P) + 128*(seedSize b P+b+P+2000))

def enumerate (a : Input) (b P : ℕ) : Array (Array (List ℕ)) × ℕ :=
  let results := (List.range P).map (line a b P)
  ((results.map Prod.fst).toArray, (results.map Prod.snd).sum + 32*(P+1))

theorem entry (a : Input) (b P e z : ℕ) (he : e < P) (hz : z < 2^seedSize b P) :
    (enumerate a b P).1[e]?.bind (fun row => row[z]?) = some (finished a b P e z).xs := by
  have get (n i : ℕ) (h : i < n) : (List.range n)[i]? = some i := by
    rw [List.getElem?_eq_getElem (by simpa using h),List.getElem_range]
  simp only [enumerate,List.getElem?_toArray,List.getElem?_map,get _ _ he]
  change (line a b P e).1[z]? = _
  simp only [line,List.getElem?_toArray,List.getElem?_map,get _ _ hz]
  rfl

end PathWork
