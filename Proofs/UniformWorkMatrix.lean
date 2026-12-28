import UniformWorkOrder
import RouteScalarOutput
import UniformWorkVisits
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

namespace Machines
noncomputable section

private def cell (r : W) (M n j : Nat) :=
  if r.snd.fst.num = j then work M n (min r.snd.snd.num M) else 1

def write (s : W) : W :=
  let M := s.snd.list.length
  let n := min s.fst.num M
  seq ((List.range M).map fun i =>
    seq ((List.range n).map fun j => W.nat (cell (getRecord s.snd i) M n j)))

theorem write_poly (h : CheckOps m) : m.poly write := by
  have l := m.left m.identity
  have r := m.right m.identity
  have table := m.right (m.left l)
  have count := m.len table
  have n := m.len (slice_take table (m.left (m.left l)))
  have row := get_poly table (m.right l)
  have digit := m.right (m.right row)
  have owner := m.left (m.right row)
  have matchJ := m.eq (m.add owner (m.const (.nat 0))) (m.add r (m.const (.nat 0)))
  have pow := check_power h (m.const (.nat 4)) (slice_take table digit)
  have one := m.const (.nat 1)
  have duration := m.add (m.mul (m.add (m.mul n count) one) pow) one
  have col := m.branch matchJ duration one
  have js := m.tabs (slice_take (m.right l) (m.left l)) 1 0
  have rows := m.map (m.tabs r 1 0) (m.map js col)
  apply native_congr rows
  intro s
  simp only [list_seq,List.length_take,List.map_map,Function.comp_def,one_mul,Nat.add_zero,
    write,cell,work,W.nat.injEq,decide_eq_true_eq,apply_ite W.nat,
    show ∀ n, (W.nat n).num = n from fun _ => rfl,
    show ∀ b, (W.bit b).ok = b from fun _ => rfl,
    show ∀ a b : W, (a.pair b).fst = a from fun _ _ => rfl,
    show ∀ a b : W, (a.pair b).snd = b from fun _ _ => rfl]

theorem write_spec {n P : Nat} (a : Choices n P) (full : a.fullSpectrum) :
    write (.pair (.nat n) (items a)) =
    encDense ((((List.range a.count).map (fun i =>
      (List.range n).map ((a.routes full).matrix i))).map List.toArray).toArray) := by
  have nn := (a.routes full).n_le
  have pp := a.spectrum_le full
  simp only [write,W.fst,W.snd,W.num,item_count,min_eq_left nn,encDense,List.toList_toArray,
    List.map_map,Function.comp_def,encQuoteRow]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [get_spec a i (List.mem_range.mp hi)]
  have b : a.power (a.record i) ≤ a.count :=
    (a.exp_lt _ _ _).le.trans (pp.trans nn)
  congr 1
  apply List.map_congr_left
  intro j _
  change W.nat (if (a.record i).job = j then work a.count n (min (a.power (a.record i)) a.count)
    else 1) = _
  rw [min_eq_left b]
  rfl

theorem matrix_program (h : CheckOps m) :
    ∃ f, m.poly f ∧ ∀ {n P} (a : Choices n P) (full : a.fullSpectrum),
      f (encChoices a) =
        encDense ((((List.range a.count).map (fun i =>
          (List.range n).map ((a.routes full).matrix i))).map List.toArray).toArray) := by
  obtain ⟨g,hg,spec⟩ := visits_program m
  refine ⟨_,m.compose hg (write_poly h),?_⟩
  intro n P a full
  rw [spec]
  exact write_spec a full

end
end Machines
end SharpFlow.Advice.Eliminate.UniformWork
