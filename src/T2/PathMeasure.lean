import T2.PathRoot
import T2.SlotsTable
namespace FinalT2.Path.Reference
open FlowShop.CurrentPaths FlowShop.CurrentPaths.Joint FlowShop.CurrentPaths.Joint.Table
open Finset Real
noncomputable section
variable {J T L P s : ℕ}

def pair (z : Table.Cell J T) (e : Tick ℕ L) : ℝ :=
  if e.b.val < L+1 ∧ z.1.val=e.x ∧ z.2.val=e.b.val+1 then 1 else 0

theorem pair_event {A : Finset (ℕ × ℕ)} {u : Story L} {t : Clock L}
    (v : Trace.Valid (Greedy.step A) t u) (range : ∀ z ∈ A, z.1 < J)
    (h : L < T) (e : Tick ℕ L) (m : e ∈ u.book) (fin : e.b.val < L+1) :
    ∃ z ∈ Slots.event J T A, ∀ y, pair y e = if y=z then (1:ℝ) else 0 := by
  have b := (v.tick e m).2.1
  have ok : (e.x,e.b.val) ∈ A := by
    rw [b];exact (Greedy.valid A _ _ (b ▸ fin)).2
  have a : e.x < J := range _ ok
  let z : Fin J × Fin T := (⟨e.x,a⟩,⟨e.b.val,by omega⟩)
  refine ⟨Slots.embed z,mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_univ _,rfl⟩,?_⟩,?_⟩
  · simpa only [Slots.embed,z,Nat.add_sub_cancel] using ok
  intro y
  unfold pair
  rw [if_congr (show (e.b.val < L+1 ∧ y.1.val=e.x ∧ y.2.val=e.b.val+1) ↔
    y = Slots.embed z from ⟨fun r => Prod.ext (Fin.ext r.2.1) (Fin.ext r.2.2),
      by rintro rfl;exact ⟨fin,rfl,rfl⟩⟩) rfl rfl]

theorem total_pairs {A : Finset (ℕ × ℕ)} {u : Story L} {t : Clock L}
    (v : Trace.Valid (Greedy.step A) t u) (range : ∀ z ∈ A, z.1 < J)
    (h : L < T) (E : Finset (Table.Cell J T)) (inc : Slots.event J T A ⊆ E) :
    ∑ z ∈ E, u.count (pair z) = reads u := by
  have aux (l : List (Tick ℕ L)) (sub : l ⊆ u.book) :
      (∑ z ∈ E, (l.map (pair z)).sum) =
      ((l.filter fun x => decide (x.b.val < L+1)).length:ℝ) := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,sum_add_distrib,
        ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
      by_cases ef : e.b.val < L+1
      · obtain ⟨z,hz,eq⟩ := pair_event v range h e (sub (by simp)) ef
        simp [eq,inc hz,ef,add_comm]
      · simp [pair,ef]
  exact aux u.book (fun _ m => m)

def counts (p : Reader L) (n : ℕ) (z : Table.Cell J T) : ℝ :=
  (p n 0).E (fun u => u.count (pair z))

theorem counts_nn (p : Reader L) (n : ℕ) (z : Table.Cell J T) : 0 ≤ counts p n z := by
  refine ((p n 0).constE 0).symm.le.trans ((p n 0).mono ?_)
  intro i
  apply List.sum_nonneg
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  unfold pair;split <;> norm_num

theorem counts_sum {p : Reader L} {A : Finset (ℕ × ℕ)} (v : Valid A p)
    (range : ∀ z ∈ A, z.1 < J) (h : L < T)
    (E : Finset (Table.Cell J T)) (inc : Slots.event J T A ⊆ E) (n : ℕ) :
    ∑ z ∈ E, counts p n z = mass p n := by
  simp only [counts,mass,Law.E]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←mul_sum,total_pairs ((v n 0).1 i) range h E inc]

def lawF (s : ℕ) (p : Reader L) (z : Table.Cell J T) :=
  (1/S s)*(∑' n, geomAtom (1/S s) n * counts p n z) / zeta s p

theorem lawF_support {p : Reader L} {A : Finset (ℕ × ℕ)} (v : Valid A p)
    (range : ∀ z ∈ A, z.1 < J) (h : L < T) (hs : 4 ≤ s) (even : 2 ∣ s)
    (pos : 0 < zeta s p) :
    (∀ z : Table.Cell J T, 0 ≤ lawF s p z) ∧
    (∀ E : Finset (Table.Cell J T), Slots.event J T A ⊆ E → ∑ z ∈ E, lawF s p z = 1) := by
  obtain ⟨q,qp,_⟩ := parameter s hs even
  have nn (n : ℕ) : 0 ≤ geomAtom (1/S s) n :=
    mul_nonneg q.le (pow_nonneg (sub_nonneg.mpr qp) _)
  have sub (z : Table.Cell J T) (n : ℕ) : counts p n z ≤ n+1 := by
    refine (single_le_sum (f:=counts p n) (fun i _ => counts_nn p n i) (mem_univ z)).trans ?_
    rw [counts_sum v range h univ (subset_univ _) n]
    exact (bounds v n).2.2.2.2.2.1
  have good (z : Table.Cell J T) :
      Summable (fun n => geomAtom (1/S s) n * counts p n z) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (nn n) (counts_nn _ _ _))
      (fun n => mul_le_mul_of_nonneg_left (sub z n) (nn n)) (geo_mean q qp).summable
  refine ⟨fun z => div_nonneg (mul_nonneg q.le
    (tsum_nonneg fun n => mul_nonneg (nn n) (counts_nn _ _ _))) pos.le,?_⟩
  have sums (E : Finset (Table.Cell J T)) :
      HasSum (fun n => geomAtom (1/S s) n * ∑ z ∈ E, counts p n z)
        (∑ z ∈ E, ∑' n, geomAtom (1/S s) n * counts p n z) := by
    induction E using Finset.induction_on with
    | empty => simp; exact hasSum_zero
    | @insert a E h ih =>
      simp only [sum_insert h,mul_add]
      exact (good a).hasSum.add ih
  intro E inc
  have tot := (sums E).tsum_eq
  simp only [counts_sum v range h E inc] at tot
  simp only [lawF,←sum_div,←mul_sum,←tot]
  exact div_self pos.ne'

#print axioms lawF_support
end
end FinalT2.Path.Reference

