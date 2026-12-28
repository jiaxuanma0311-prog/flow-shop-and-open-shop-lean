import RunFlowPaint
import RunFlowCells

namespace FlowShop.RunFlow
open Finset FlowShop.Multiscale FlowShop.Compression FlowShop.Batching
open FlowShop.Whole FlowShop.Windows
noncomputable section
open scoped Classical

variable {s : Shop}


variable {t : Op s → ℕ}

def piecesOf (t : Op s → ℕ) (q : Frame) :=
  keySort leftKey (short t q).toList

theorem piecesOf_ok (t : Op s → ℕ) (q : Frame) :
    ((piecesOf t q).1).toFinset = short t q ∧
    (piecesOf t q).1.Nodup ∧ Increasing leftKey (piecesOf t q).1 ∧
    (piecesOf t q).2 ≤ (s.n*s.m)^2 := by
  obtain ⟨p,i,l⟩ := sorted_cost leftKey (short t q).toList
  have n : (short t q).card ≤ s.n*s.m :=
    (card_le_univ _).trans (op_count s)
  rw [length_toList] at l
  refine ⟨?_,p.nodup_iff.mpr (nodup_toList _),i,l.trans (Nat.pow_le_pow_left n _)⟩
  ext u
  exact List.mem_toFinset.trans (p.mem_iff.trans mem_toList)

theorem local_cap (h : (build s).Certificate t) (q : Frame) (i : ℕ) :
    ∑ o ∈ short t q, atMachine (v o) i ≤ W s C := by
  rcases (short t q).eq_empty_or_nonempty with e|⟨o,ho⟩
  · simp [e]
  obtain ⟨m,d⟩ := mem_filter.mp ho
  have eq : (build s).expn o = q.1 := congrArg Prod.fst (mem_filter.mp m).2
  have a := (v o).unit d
  rw [nominal,eq] at a
  have b := frame_load h q i
  rw [span,a,one_mul] at b
  exact le_trans (sum_le_sum_of_subset (filter_subset _ _)) b


def select (t : Op s → ℕ) (q : Frame) := recolor (piecesOf t q).1

theorem choose (h : (build s).Certificate t) (q : Frame) :
    (∀ o ∈ short t q, select t q o < A s) ∧
    ∀ i d, usage (short t q) v (select t q) i d ≤ step s := by
  obtain ⟨e,nd,inc,_⟩ := piecesOf_ok t q
  rw [← e]
  apply greedy_ok _ _ nd inc
  · rw [e]
    exact fun _ ho => (mem_filter.mp ho).2
  · rw [e]
    exact local_cap h q

def selected (h : (build s).Certificate t) : Colors t :=
  ⟨select t,fun q => (choose h q).1,fun q => (choose h q).2⟩

variable {ω M : ℝ}

def inspect (L : ℕ) (t : Op s → ℕ) (r : (build s).Row L) (u : Op s) : Bool × ℕ :=
  if (build s).expn u = r.1.val then
    (decide ((build s).rows L (key t) r.2.1 u = r.2.2),2)
  else (false,1)

def tested (L : ℕ) (t : Op s → ℕ) (r : (build s).Row L) :=
  ((univ : Finset (Op s)).filter (fun u => (inspect L t r u).1)).Nonempty

theorem test_rows (L : ℕ) (t : Op s → ℕ) (r : (build s).Row L) :
    tested L t r ↔ r ∈ live L t := by
  unfold tested
  rw [live,mem_filter]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨_,d⟩ := mem_filter.mp h
    refine ⟨mem_univ _,u,?_⟩
    unfold inspect at d
    split at d
    · exact ⟨by assumption,of_decide_eq_true d⟩
    · simp at d
  · rintro ⟨_,u,e,g⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,by simp [inspect,e,g]⟩⟩

def checking (s : Shop) (o : Oracle ω M) :=
  ∑ l : Round s, ∑ r : (build s).Row (l.val+1), ∑ u,
    (inspect (l.val+1) (clock s o l) r u).2

theorem test_cost (s : Shop) (o : Oracle ω M) (hn : 0 < s.n) :
    checking s o ≤ 80*(s.n*s.m)^4 := by
  let N := s.n*s.m
  have hm : s.m ≤ N := Nat.le_mul_of_pos_left _ hn
  have h : 1 ≤ N := Nat.mul_pos hn s.pos
  have a : Fintype.card (Op s) ≤ N := op_count s
  have u (l : Round s) (r) (x) :
      (inspect (l.val+1) (clock s o l) r x).2 ≤ 2 := by unfold inspect;split <;> simp
  have b (l : Round s) :
      (∑ r : (build s).Row (l.val+1), ∑ x, (inspect (l.val+1) (clock s o l) r x).2) ≤
      (build s).H * (N * (2*N)) * (N*2) := by
    apply le_trans (sum_le_sum (s:=univ) (fun r _ => sum_le_sum (s:=univ) (fun x _ => u l r x)))
    simp only [sum_const,card_univ,smul_eq_mul,Paths.Row,Paths.Label,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.mul_le_mul l.isLt (Nat.mul_le_mul hm
      (show Fintype.card (Op s) + 1 ≤ 2*N by omega))) (Nat.mul_le_mul_right _ a)
  apply le_trans (sum_le_sum (fun l _ => b l))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have sq := (levels s).1.trans (Nat.mul_le_mul_left _ hm)
  calc
    _ = (build s).H^2 * (4*N^3) := by ring
    _ ≤ (20*N) * (4*N^3) := Nat.mul_le_mul_right _ sq
    _ = _ := by unfold N;ring

end
end FlowShop.RunFlow

