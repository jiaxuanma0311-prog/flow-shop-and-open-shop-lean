import GamePolyRequest
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork
namespace TrialScan
variable {L : Class} {m : Native L}

def bad (q i : ℕ) := decide (2 ≤ i) && decide (q % i = 0)

def passes (N q : ℕ) :=
  decide (N ≤ q) && (decide (2 ≤ q) &&
    decide (seq ((((List.range (2*N)).take q).filter (bad q)).map W.nat) = W.nil))

theorem iff_passes (N q : ℕ) (small : q < 2*N) :
    passes N q = (decide (N ≤ q) && Work.Trial.test q) := by
  have empty (l : List ℕ) : seq (l.map W.nat) = .nil ↔ l = [] := by
    cases l <;> simp [seq]
  apply Bool.eq_iff_iff.mpr
  simp only [passes,Work.Trial.test,Bool.and_eq_true,decide_eq_true_eq,empty,
    List.filter_eq_nil_iff,List.all_eq_true,List.mem_range,List.take_range,
    min_eq_left small.le,min_eq_right small.le,bad,Nat.dvd_iff_mod_eq_zero]
  tauto

theorem first (P : ℕ → Bool) (l : List ℕ) :
    GamePoly.read (seq ((l.filter P).map W.nat)) 0 =
      ((l.find? P).map W.nat).getD .nil := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons,List.find?_cons]
    cases e : P x
    · exact ih
    · rfl

theorem candidate_poly {a : W → W} (h : m.poly a) :
    m.poly (fun s => W.nat (Work.Trial.candidate (a s).list.length)) := by
  have c := m.tabs h 2 0
  have q := m.right m.identity
  have two := m.const (.nat 2)
  have zero := m.const (.nat 0)
  have divisors := slice_take (pre c) q
  have witness := m.both (m.le two q) (m.eq (m.mod (pre q) q) zero)
  have none := m.eq (m.keep divisors witness) (m.const .nil)
  have good := m.both (m.le (pre (m.len h)) q) (m.both (m.le two q) none)
  have b := m.add (m.key (m.keep c good) zero (m.const W.nil)) zero
  refine native_congr b ?_
  intro s
  have e1 (x : List ℕ) (j : ℕ) : (x.map W.nat).take j = (x.take j).map W.nat := by
    simp only [List.map_take]
  simp only [list_seq,e1,List.filter_map,Function.comp_def,W.fst,W.snd,Nat.add_zero,W.nat.injEq]
  let N := (a s).list.length
  change ((((List.range (2*N)).filter (passes N)).map W.nat)[0]?.getD W.nil).num + 0 =
    Work.Trial.candidate N
  have e : (List.range (2*N)).filter (passes N) =
      (List.range (2*N)).filter (fun q => decide (N ≤ q) && Work.Trial.test q) :=
    List.filter_congr (fun q hq => iff_passes N q (List.mem_range.mp hq))
  have b := first (fun q => decide (N ≤ q) && Work.Trial.test q) (List.range (2*N))
  rw [GamePoly.read,list_seq] at b
  rw [e,b,Work.Trial.candidate]
  cases (List.range (2*N)).find? (fun q => decide (N ≤ q) && Work.Trial.test q) <;> rfl

theorem field_poly (ops : CheckOps m) {a : W → W} (ha : m.poly a) :
    m.poly (fun s => ids (Work.Trial.candidate ((a s).list.length ^ 8))) := by
  have t := check_range ops ha (n:=fun s => (a s).list.length^8)
    (Scale.fixed_pow (m.len ha) 8) (CheckWork.Small.par.pow 8)
    (fun s => Nat.pow_le_pow_left ((a s).len_bound.trans (Nat.le_add_right _ _)) _)
  have c := candidate_poly t
  simp only [list_seq,List.length_map,List.length_range] at c
  refine check_range ops ha c ((CheckWork.Small.const 2).mul (CheckWork.Small.par.pow 8)) ?_
  intro s
  let N := (a s).list.length^8
  have w : Work.Trial.candidate N ≤ 2*N := by
    unfold Work.Trial.candidate
    cases e : (List.range (2*N)).find? (fun q => decide (N ≤ q) && Work.Trial.test q) with
    | none => exact Nat.zero_le _
    | some q => exact (List.mem_range.mp (List.mem_of_find?_eq_some e)).le
  exact w.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((a s).len_bound.trans (Nat.le_add_right _ _)) _))

end TrialScan

end SharpFlow.Advice.Eliminate.GamePoly
