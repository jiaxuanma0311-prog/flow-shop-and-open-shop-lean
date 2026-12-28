import PadLift

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}


/-- A general time-bounded subroutine call. Both machines are fixed.
    The time cap is required on *all* inputs of the calling machine. -/
def TimedCall (M : Rules m) : Prop :=
  ∀ {L t u}, M.dt t L → m.poly u → ∀ k : ℕ,
    (∀ s, t (u s).mass ≤ (s.mass+2)^k) →
    ∃ g, m.poly g ∧ ∀ s, (g s).ok = true ↔ L (u s)

def label (s : W) := Prime.row s.fst.list.length

def probe (s : W) : W :=
  prefixCode (label s) ((value s).take (CheckWork.numX (label s)))

theorem probe_poly (h : CheckOps m) : m.poly probe := by
  obtain ⟨r,hr,er⟩ := row_program h (m.left m.identity)
  have eq (s : W) : (r s).list.length = label s :=
    (er s).trans (Prime.Search.query _).2.1
  have left := m.map (m.tabs hr 1 2) (m.const (.bit true))
  have right := m.map (slice_take (m.right m.identity) (table_length h hr))
      (m.neg (m.neg (m.right m.identity)))
  apply native_congr (m.pair left right)
  intro s
  simp only [list_seq,eq,W.snd,W.num,W.ok,Bool.not_not,Nat.one_mul,
    probe,prefixCode,value,bits,codeList,List.map_take,List.map_map,Function.comp_def]
  congr 2
  simp

def cap (i : ℕ) := 2*(i+2)+2*(i+2)^2641+3

theorem cap_bound : Moderate cap :=
  (((Moderate.const 2).mul (Moderate.var.add (Moderate.const 2))).add
     ((Moderate.const 2).mul ((Moderate.var.add (Moderate.const 2)).pow 2641))).add
       (Moderate.const 3)

theorem probe_size (s : W) : (probe s).mass ≤ cap (label s) := by
  have h : CheckWork.numX (label s) ≤ (label s+2)^2641 := (available_bits (label s)).1
  simp only [probe,prefixCode,W.mass,bits_size,List.length_replicate,List.length_take,cap]
  omega

theorem prime_poly {f : ℕ → ℕ} (h : QBound f) :
    Moderate (fun n => f (Prime.row n)) := by
  obtain ⟨b,hb⟩ := h.subpower 1
  let t := ∑ j ∈ Finset.range b, f (Prime.row j)
  obtain ⟨k,hk⟩ := Moderate.var.add (Moderate.const t)
  refine ⟨k,fun n => le_trans ?_ (hk n)⟩
  by_cases le : b ≤ n
  · simpa only [pow_one] using (hb n le).trans (Nat.le_add_right _ t)
  have e : f (Prime.row n) ≤ t :=
    Finset.single_le_sum (f:=fun j => f (Prime.row j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (lt_of_not_ge le))
  exact e.trans (Nat.le_add_left _ _)

theorem prime_query {M : Rules m} (call : TimedCall M) (h : CheckOps m)
    (fast : QP M.dt query) :
    ∃ g, m.poly g ∧ ∀ (s : W) (v : Bits), v.length ≤ CheckWork.numX (Prime.row s.list.length) →
      ((g (.pair s (bits v))).ok = true ↔ Extendible (Prime.row s.list.length) v) := by
  obtain ⟨t,qt,run⟩ := fast
  obtain ⟨a,_,up⟩ := qt.envelope
  obtain ⟨k,bound⟩ := prime_poly ((QBound.clock_bound a).comp (poly_q cap_bound))
  have fit (s : W) : t (probe s).mass ≤ (s.mass+2)^k :=
    ((up _).trans (clock_mono a (probe_size s))).trans
      ((bound s.fst.list.length).trans (Nat.pow_le_pow_left
        (Nat.add_le_add_right (s.fst.len_bound.trans s.fst_bound) 2) k))
  obtain ⟨g,pg,ok⟩ := call run (probe_poly h) k fit
  refine ⟨g,pg,fun s v le => ?_⟩
  rw [ok,probe,correct_query]
  simp only [label,value,W.fst,W.snd,bits_back,List.take_of_length_le le]

end SharpFlow.Advice.Eliminate.Wiring.Padding
