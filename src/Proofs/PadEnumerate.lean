import PadFind

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}


def codes (k : ℕ) := codeList bits (allBits k)

theorem codes_size (k : ℕ) :
    (codes k).mass = 2^k * (2*k+2)+1 := by
  have gen (l : List Bits) (u : ∀ v ∈ l, v.length = k) :
      (codeList bits l).mass = l.length * (2*k+2)+1 := by
    induction l with
    | nil => simp [codeList,seq,W.mass]
    | cons a l ih =>
      have e := u a (List.mem_cons_self ..)
      have p := ih (fun v hv => u v (List.mem_cons_of_mem _ hv))
      change (bits a).mass + (codeList bits l).mass + 1 = _
      rw [bits_size,e,p,List.length_cons]
      ring
  rw [codes,gen _ (fun v hv => (allBits_mem v).mp hv),allBits_length]

def clamp (k : W → W) (s : W) : ℕ :=
  min (k s.fst).num s.snd.list.length.log2

theorem clamp_poly (h : CheckOps m) {k : W → W} (hk : m.poly k) :
    m.poly (fun s => W.nat (clamp k s)) := by
  have a := m.compose (m.left m.identity) hk
  have b := check_log h (m.right m.identity)
  apply native_congr (m.sub a (m.sub a b))
  intro s
  simp only [W.num,clamp,W.nat.injEq]
  omega

theorem codes_poly (h : CheckOps m) {k : W → W} (hk : m.poly k) :
    m.poly (fun s => codes (clamp k s)) := by
  have x := m.right m.identity
  have ys (b : Bool) := m.map x (m.pair (m.const (.bit b)) (m.right m.identity))
  have step := m.cat (ys false) (ys true)
  have sm := CheckWork.Small.par
  have t := CheckWork.Small.const 2
  have cost := sm.add ((sm.mul ((t.mul sm).add t)).add (CheckWork.Small.const 1))
  refine h.loop (F:=fun _ i => codes i) (n:=clamp k) cost m.identity
    (clamp_poly h hk) (m.const (codes 0)) step ?_ ?_
  · intro s i _
    simp only [codes,codeList,list_seq,W.snd,List.map_map,allBits,List.map_append,
      Function.comp_def]
    rfl
  · intro s i le
    have l := s.snd.len_bound.trans s.snd_bound
    have n : clamp k s ≤ s.snd.list.length.log2 := min_le_right _ _
    have d : clamp k s ≤ s.mass+2 :=
      (n.trans ((Nat.log2_le_self _).trans l)).trans (Nat.le_add_right _ _)
    have x : 2^i ≤ s.mass+2 := by
      by_cases e : s.snd.list.length = 0
      · rw [e,Nat.log2_zero] at n
        rw [show i=0 by omega,pow_zero]
        omega
      have w : 2^i ≤ s.snd.list.length :=
        le_of_not_gt (fun lt => Nat.not_lt_of_ge (le.trans n) ((Nat.log2_lt e).mpr lt))
      exact w.trans (l.trans (Nat.le_add_right _ _))
    rw [codes_size]
    exact Nat.add_le_add d (Nat.add_le_add_right
      (Nat.mul_le_mul x (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (le.trans d)) 2)) 1)

def expanded (x : W) (n : ℕ) := W.pair x (bits (List.replicate n false))

theorem enumerate (h : CheckOps m) {k p : W → W} (hk : m.poly k) (hp : m.poly p) :
    ∃ r, m.poly r ∧ ∀ (s : W) (n : ℕ), 2^(k s).num ≤ n →
      ((r (expanded s n)).ok = true ↔
        ∃ u : Bits, u.length = (k s).num ∧ (p (.pair s (bits u))).ok = true) := by
  have test := m.compose (m.pair (m.left (m.left m.identity)) (m.right m.identity)) hp
  have hits := m.map (codes_poly h hk) test
  have answers := m.map hits (m.neg (m.neg (m.right m.identity)))
  refine ⟨_,m.mem (m.const (.bit true)) answers,fun s n size => ?_⟩
  have e : clamp k (expanded s n) = (k s).num := by
    simp only [clamp,expanded,W.fst,W.snd,bits_length,List.length_replicate]
    have pn : 0 < n := (Nat.two_pow_pos _).trans_le size
    exact min_eq_left (le_of_not_gt (fun lt =>
      Nat.not_lt_of_ge size ((Nat.log2_lt pn.ne').mp lt)))
  unfold expanded at e
  simp only [list_seq, W.ok,decide_eq_true_eq,e,codes,codeList,List.map_map,
    Function.comp_def,Bool.not_not,List.mem_map,W.bit.injEq,allBits_mem,expanded,W.fst,
    W.snd,eq_comm (a:=true)]

end SharpFlow.Advice.Eliminate.Wiring.Padding
