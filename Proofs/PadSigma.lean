import PadTime
import UniformWorkDispatch

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

def prefixCode (i : ℕ) (v : Bits) := W.pair (bits (List.replicate (i+2) true)) (bits v)
def idx (s : W) := s.fst.snd.snd.list.length
def value (s : W) := s.snd.list.map W.ok

def test (s u y : W) :=
  let i := idx s
  let z := s.snd.list ++ u.list
  W.bit (decide (z.length = CheckWork.numX i) &&
    (!(decide (y.list.length = CheckWork.numY i)) ||
      !(CheckWork.run i (z.map W.ok) (y.list.map W.ok))))

theorem test_poly (h : CheckOps m) :
    m.poly (fun s => test s.fst s.snd.fst s.snd.snd) := by
  have x := m.left m.identity
  have i := m.right (m.right (m.left x))
  have y := m.right (m.right m.identity)
  have z := m.cat (m.right x) (m.left (m.right m.identity))
  have k := m.both (m.eq (m.len z) (table_length h i))
    (m.either (m.neg (m.eq (m.len y) (proof_length h i))) (m.neg (check_run h i z y)))
  simp only [list_seq,W.nat.injEq,W.ok] at k
  exact k

theorem index_ok (i : ℕ) (v : Bits) : idx (prefixCode i v) = i := by
  change (bits (List.replicate i true)).list.length = i
  rw [bits_length,List.length_replicate]

def query (s : W) := Extendible (idx s) (value s)

theorem correct_query (i : ℕ) (v : Bits) : query (prefixCode i v) ↔ Extendible i v := by
  rw [query,index_ok]
  simp only [value,prefixCode,W.snd,bits_back]

def SigmaTwo (m : Native D) (L : W → Prop) :=
  ∃ k : ℕ, ∃ g, m.poly g ∧ ∀ x : W, L x ↔
    ∃ u : Bits, u.length ≤ (x.mass+2)^k ∧
    ∀ y : Bits, y.length ≤ (x.mass+2)^k →
      (g (.pair x (.pair (bits u) (bits y)))).ok = true

theorem size_check (s : W) : CheckWork.numX (idx s) ≤ (s.mass+2)^2641 ∧
    CheckWork.numY (idx s) ≤ (s.mass+2)^2641 := by
  have r := s.fst.snd.snd.len_bound.trans
    (s.fst.snd.snd_bound.trans (s.fst.snd_bound.trans s.fst_bound))
  have cap := Nat.pow_le_pow_left (Nat.add_le_add_right r 2) 2641
  exact ⟨(available_bits (idx s)).1.trans cap,(available_bits (idx s)).2.trans cap⟩

theorem test_iff (s : W) (u y : Bits) :
    (test s (bits u) (bits y)).ok = true ↔
      ((value s)++u).length = CheckWork.numX (idx s) ∧
      (y.length = CheckWork.numY (idx s) →
        CheckWork.run (idx s) (value s++u) y = false) := by
  simp only [test,value,W.ok,List.map_append,bits_back,List.length_append,List.length_map,
    bits_length,Bool.and_eq_true]
  by_cases k : y.length = CheckWork.numY (idx s) <;> simp [k]

theorem query_sigma (h : CheckOps m) : SigmaTwo m query := by
  refine ⟨2641,_,test_poly h,?_⟩
  intro s
  obtain ⟨xcap,ycap⟩ := size_check s
  rw [query,extend_iff]
  constructor
  · rintro ⟨u,sz,safe⟩
    change (value s ++ u).length = CheckWork.numX (idx s) at sz
    refine ⟨u,by rw [List.length_append] at sz; omega,fun y _ => ?_⟩
    exact (test_iff s u y).mpr ⟨sz,fun e =>
      Bool.eq_false_iff.mpr (fun bad => safe ⟨y,e,bad⟩)⟩
  · rintro ⟨u,_,run⟩
    refine ⟨u,((test_iff s u []).mp (run [] (Nat.zero_le _))).1,?_⟩
    rintro ⟨y,eq,hit⟩
    change y.length = CheckWork.numY (idx s) at eq
    have miss := ((test_iff s u y).mp (run y (eq.trans_le ycap))).2 eq
    exact Bool.false_ne_true (miss.symm.trans hit)

end SharpFlow.Advice.Eliminate.Wiring.Padding
