import UniformWorkSafeCore
import UniformWorkRowsEntry

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open CheckWork (Small)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}

/-- The ten fields used at the root, in the order P, block height,
port count, h, r, n, j, prefix length, prefix bits, initial vertex. -/
def seedParams (P e z : ℕ) : W :=
  let h := PathWork.depth 26 P
  let r := PathWork.rowsize 26 P
  let n := PathWork.blocks 26 P
  let N := 2*(2^26)*P
  let j := PathWork.search 26 (P-e) N
  let q := 2^(h+n*r)
  seq ([P,P.log2,PathWork.turnsCount P,h,r,n,j,z/q/2^h,z/q%2^h,z%q].map W.nat)

namespace SeedProgram

theorem search_le (b a k : Nat) : PathWork.search b a k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [PathWork.search]
    split
    · exact Nat.le_succ _
    · exact ih.trans (Nat.le_succ _)

/-- Keep the latest successful index. Powers in the comparison use
explicit prefixes of the loop clock, even on arbitrary step inputs.
The other exponent P-e is the length of the suffix after dropping e. -/
theorem search_poly (h : CheckOps m) {u e : W → W}
    (hu : m.poly u) (he : m.poly e) (b : Nat) :
    m.poly (fun s => W.nat (PathWork.search b ((u s).list.length-(e s).num)
      (2*(2^b)*(u s).list.length))) := by
  let c := 2*(2^b)
  let N := fun s => c*(u s).list.length
  let F := fun s k => W.nat (PathWork.search b ((u s).list.length-(e s).num) k)
  have clock := m.tabs hu c 0
  have n := m.mul (m.const (.nat c)) (m.len hu)
  have ctx := m.left (m.left m.identity)
  have idx := m.right (m.left m.identity)
  have k := slice_take (m.compose ctx clock) idx
  have four := m.const (.nat 4)
  have fixed := check_power h four (slice_drop hu he)
  have lhs := m.mul four (check_power h (m.const (.nat (2^b+2))) k)
  have rhs := m.mul (m.compose ctx fixed) (check_power h (m.const (.nat (2^b))) k)
  have step := m.branch (m.le lhs rhs) idx (m.right m.identity)
  have lim := (Small.const c).mul Small.par
  refine h.loop (F:=F) (n:=N) ((lim.add lim).add (Small.const 2)) hu n
    (m.const (.nat 0)) step ?_ ?_
  · intro s j hj
    change j < c*(u s).list.length at hj
    simp only [W.fst,W.snd,W.num,W.ok,list_seq,List.length_take,List.length_drop,
      List.length_map,List.length_range,Nat.add_zero,min_eq_left hj.le,F,PathWork.search,
      decide_eq_true_eq,apply_ite W.nat]
  · intro s j hj
    change j ≤ c*(u s).list.length at hj
    have a := (Nat.log2_le_self _).trans (search_le b ((u s).list.length-(e s).num) j)
    have d := Nat.mul_le_mul_left c ((u s).len_bound.trans (Nat.le_add_right _ 2))
    simp only [N,F,W.mass]
    omega

theorem blocks_poly (h : CheckOps m) {u : W → W} (hu : m.poly u) (b : Nat) :
    m.poly (fun s => W.nat (PathWork.blocks b (u s).list.length)) :=
  m.add (m.div (SafeScan.depth_poly hu b) (check_log h hu)) (m.const (.nat 1))

/-- The exponent h + n*r is at most the seed length. Producing the
binary numeral therefore only requires a linear-length unary clock. -/
theorem divisor_poly (h : CheckOps m) {u : W → W} (hu : m.poly u)
    (large : ∀ s, 2 ≤ (u s).list.length) (b : Nat) :
    m.poly (fun s => W.nat (2^(PathWork.depth b (u s).list.length +
      PathWork.blocks b (u s).list.length * PathWork.rowsize b (u s).list.length))) := by
  have len := m.add (SafeScan.depth_poly hu b)
    (m.mul (blocks_poly h hu b) (SafeScan.rowsize_poly h hu b))
  simp only [W.num] at len
  obtain ⟨v,hv,sz⟩ := check_unary h hu len ((Small.const (PathWork.coeff b)).mul Small.par)
    (fun s => by
      apply Nat.le_trans _ ((PathWork.linear b _ (large s)).trans
        (Nat.mul_le_mul_left _ ((u s).len_bound.trans (Nat.le_add_right _ _))))
      unfold PathWork.seedSize
      omega)
  have out := check_pow h hv
  simp only [sz] at out
  exact out

/-- Compute the quotient once and recover the three root indices. -/
theorem split_poly {q a z : W → W} (hq : m.poly q) (ha : m.poly a) (hz : m.poly z) :
    m.poly (fun s => seq ([(z s).num/(q s).num/(a s).num,
      (z s).num/(q s).num%(a s).num,(z s).num%(q s).num].map W.nat)) := by
  have l := m.left m.identity
  have r := m.right m.identity
  have input := m.pair hq (m.pair ha hz)
  have args := m.pair (m.div (m.right r) l)
    (m.pair (m.left r) (m.mod (m.right r) l))
  have out := m.pair (m.div l (m.left r))
    (m.pair (m.mod l (m.left r)) (m.pair (m.right r) (m.const .nil)))
  exact m.compose input (m.compose args out)

theorem run (h : CheckOps m) {u v e z : W → W}
    (hu : m.poly u) (hv : m.poly v) (he : m.poly e) (hz : m.poly z)
    (size : ∀ s, (u s).list.length = (v s).list.length+2) :
    m.poly (fun s => seedParams (u s).list.length (e s).num (z s).num) := by
  have big : ∀ s, 2 ≤ (u s).list.length := fun s => by rw [size]; omega
  have turns : m.poly (fun s => W.nat (PathWork.turnsCount (u s).list.length)) := by
    have r := m.len (RowProgram.turn_indices h hv)
    simp only [list_seq,List.length_map,List.length_range] at r
    simp only [size]
    exact r
  have d := SafeScan.depth_poly hu 26
  have r := SafeScan.rowsize_poly h hu 26
  have n := blocks_poly h hu 26
  have j := search_poly h hu he 26
  have t := split_poly (divisor_poly h hu big 26) (SafeScan.label_poly h hu 26) hz
  exact m.pair (m.len hu) (m.pair (check_log h hu)
    (m.pair turns (m.pair d (m.pair r (m.pair n (m.pair j t))))))

theorem compute (h : CheckOps m) :
    m.poly (fun s => seedParams (Prime.row s.fst.fst.fst.list.length + 2)
      s.fst.snd.num s.snd.num) := by
  have l := m.left m.identity
  obtain ⟨v,hv,eq⟩ := SafeScan.row_count h (m.left (m.left l))
  have u := m.tabs hv 1 2
  have t := run h u hv (m.right l) (m.right m.identity) (by
    intro s
    simp only [list_seq,List.length_map,List.length_range,one_mul])
  simp only [list_seq,List.length_map,List.length_range,one_mul,eq] at t
  exact t

end SeedProgram

theorem seed_program (h : CheckOps m) :
    ∃ g, m.poly g ∧ ∀ x data : W, ∀ e z : ℕ,
      let P := Prime.row x.list.length+2
      g (.pair (.pair (.pair x data) (.nat e)) (.nat z)) = seedParams P e z :=
  ⟨_,SeedProgram.compute h,fun _ _ _ _ => rfl⟩

#print axioms seed_program

end SharpFlow.Advice.Eliminate.UniformWork
