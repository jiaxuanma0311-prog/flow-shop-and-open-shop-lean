import PadQuery
namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}


def build (g : W → W) (s : W) : ℕ → Bits
  | 0 => []
  | j+1 =>
    let v := build g s j
    v ++ [!(g (.pair s (bits (v ++ [false])))).ok]

theorem build_len (g : W → W) (s : W) (j : ℕ) : (build g s j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [build,ih]

def width (s : W) := CheckWork.numX (Prime.row s.list.length)

theorem build_good {g : W → W} (correct : ∀ (s : W) (v : Bits), v.length ≤ width s →
    ((g (.pair s (bits v))).ok = true ↔ Extendible (Prime.row s.list.length) v))
    (s : W) : Good (Prime.row s.list.length) (build g s (width s)) := by
  let i := Prime.row s.list.length
  have inv (j : ℕ) (hj : j ≤ width s) : Extendible i (build g s j) := by
    induction j with
    | zero => exact start i
    | succ j ih =>
      let v := build g s j
      have l : v.length = j := build_len _ _ _
      have ans := correct s (v ++ [false]) (by simpa only [List.length_append,
        List.length_cons,List.length_nil,l] using hj)
      rw [build]
      cases e : (g (.pair s (bits (v ++ [false])))).ok with
      | true => exact ans.mp e
      | false =>
        obtain ⟨u,hu⟩ := (extend_iff i v).mp (ih (by omega))
        cases u with
        | nil =>
          have eq : (v++[]).length = width s := hu.1
          simp only [List.append_nil,l] at eq
          omega
        | cons a u =>
          have h : Extendible i (v ++ [a]) :=
            (extend_iff i _).mpr ⟨u,by simpa only [List.append_assoc,List.cons_append,
              List.nil_append] using hu⟩
          cases a with
          | false => exact (Bool.false_ne_true (e.symm.trans (ans.mpr h))).elim
          | true => exact h
  obtain ⟨u,hu⟩ := (extend_iff i _).mp (inv (width s) le_rfl)
  have size : (build g s (width s) ++ u).length = width s := hu.1
  rw [List.length_append,build_len] at size
  rw [List.length_eq_zero_iff.mp (by omega : u.length = 0),List.append_nil] at hu
  exact hu

theorem width_bound : ∃ a : ℕ, ∀ s : W, width s ≤ (s.mass+2)^a := by
  obtain ⟨a,h⟩ := prime_poly (poly_q (f:=CheckWork.numX)
    (show Moderate CheckWork.numX from ⟨2641, fun i => (available_bits i).1⟩))
  exact ⟨a,fun s => (h s.list.length).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right s.len_bound 2) _)⟩

theorem build_poly (h : CheckOps m) {g : W → W} (pg : m.poly g) :
    m.poly (fun s => bits (build g s (width s))) := by
  obtain ⟨r,hr,er⟩ := row_program h m.identity
  have len : m.poly (fun s => W.nat (width s)) := by
    apply native_congr (table_length h hr)
    intro s
    rw [er,(Prime.Search.query _).2.1]
    rfl
  obtain ⟨a,ha⟩ := width_bound
  have sm : CheckWork.Small (fun n => (n+2)^a) := ⟨a,fun _ => le_rfl⟩
  have st := m.right m.identity
  have b := m.neg (m.compose (m.pair (m.left (m.left m.identity))
    (m.cat st (m.const (bits [false])))) pg)
  have step := m.cat st (m.pair b (m.const .nil))
  refine h.loop (n:=width) (F:=fun s i => bits (build g s i))
    (sm.add (((CheckWork.Small.const 2).mul sm).add (CheckWork.Small.const 1)))
    m.identity len (m.const .nil) step ?_ ?_
  · intro s i _
    simp only [W.snd,W.fst,W.list,build,bits,codeList,List.map_append,list_seq,
      List.map_cons,List.map_nil,seq]
  · intro s i hi
    have t := ha s
    simp only [bits_size,build_len]
    omega

theorem find_table {M : Rules m} (call : TimedCall M) (h : CheckOps m)
    (translation : Translation M) (fast : FastNP M) :
    ∃ p, m.poly p ∧ ∀ s, ∃ z, Good (Prime.row s.list.length) z ∧ p s = bits z := by
  obtain ⟨g,pg,ok⟩ := prime_query call h (query_fast translation fast h)
  exact ⟨_,build_poly h pg,fun s => ⟨_,build_good ok s,rfl⟩⟩

end SharpFlow.Advice.Eliminate.Wiring.Padding
