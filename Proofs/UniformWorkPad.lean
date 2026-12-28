import UniformWorkSafeCore

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000
set_option exponentiation.threshold 6000

namespace Pad
variable {D : Class} {m : Native D}

/-- The scan selects every marked position and the first k unmarked
positions. This identity uses distinctness of the scanned positions
only. No promise is needed about the marked list. -/
theorem fill_eq (r : List ℕ) (k : ℕ) (xs : List ℕ) (hd : xs.Nodup) :
    PathWork.fill r k xs =
      xs.filter (fun t => decide (t ∈ r) ||
        decide (t ∈ (xs.filter (fun u => !(decide (u ∈ r)))).take k)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hd
    by_cases hy : y ∈ r
    · simp [PathWork.fill,hy,ih k nd]
    cases k with
    | zero =>
      simpa [PathWork.fill,hy] using ih 0 nd
    | succ k =>
      rw [PathWork.fill,if_neg hy,if_neg (Nat.succ_ne_zero k),Nat.succ_sub_one,ih k nd]
      have no : (!(decide (y ∈ r))) = true := by simp [hy]
      rw [List.filter_cons_of_pos (p:=fun u => !(decide (u ∈ r))) no,
        List.take_succ_cons,List.filter_cons]
      rw [if_pos (by simp)]
      apply congrArg (List.cons y)
      apply List.filter_congr
      intro z hz
      have ne : z ≠ y := fun e => fresh (e ▸ hz)
      simp [ne]

def reserve (r : W) (k : ℕ) (ys : W) : W :=
  seq ((ys.list.filter (fun x => !(decide (x ∈ r.list)))).take k)

def fill (r : W) (k : ℕ) (ys : W) : W :=
  seq (ys.list.filter fun x => decide (x ∈ r.list) ||
    decide (x ∈ (reserve r k ys).list))

def adjust (ys : W) (L : ℕ) (a : W) : W :=
  let r := seq (a.list.take L)
  fill r (L-r.list.length) ys

theorem reserve_poly {r ys : W → W} {k : W → ℕ}
    (hr : m.poly r) (hk : m.poly (fun s => W.nat (k s))) (hy : m.poly ys) :
    m.poly (fun s => reserve (r s) (k s) (ys s)) := by
  have t := slice_take (m.keep hy (m.neg (m.mem (m.right m.identity)
    (m.compose (m.left m.identity) hr)))) hk
  simp only [list_seq] at t
  exact t

theorem fill_poly {r ys : W → W} {k : W → ℕ}
    (hr : m.poly r) (hk : m.poly (fun s => W.nat (k s))) (hy : m.poly ys) :
    m.poly (fun s => fill (r s) (k s) (ys s)) := by
  have marked := m.mem (m.right m.identity) (m.compose (m.left m.identity) hr)
  have extra := m.mem (m.right m.identity)
    (m.compose (m.left m.identity) (reserve_poly hr hk hy))
  exact m.keep hy (m.either marked extra)

theorem adjust_poly {ys a : W → W} {L : W → ℕ} (hy : m.poly ys)
    (hl : m.poly (fun s => W.nat (L s))) (ha : m.poly a) :
    m.poly (fun s => adjust (ys s) (L s) (a s)) := by
  have r := slice_take ha hl
  exact fill_poly r (m.sub hl (m.len r)) hy

theorem adjust_eq (J L : ℕ) (xs : List ℕ) :
    adjust (seq ((List.range J).map W.nat)) L (seq (xs.map W.nat)) =
      seq ((PathWork.adjust J L xs).map W.nat) := by
  have mem (x : ℕ) (ys : List ℕ) : W.nat x ∈ ys.map W.nat ↔ x ∈ ys := by simp
  simp only [adjust,fill,reserve,PathWork.adjust,fill_eq _ _ _ List.nodup_range,list_seq,
    List.filter_map,←List.map_take,List.length_map,Function.comp_def,mem]

theorem labels (h : CheckOps m) {u x : W → W} (hu : m.poly u) (hx : m.poly x)
    (hp : ∀ s, (u s).list.length = Prime.row (x s).list.length + 2) (b : ℕ) :
    m.poly (fun s => seq ((List.range (2^PathWork.depth b (u s).list.length)).map W.nat)) := by
  let c := 3*(2*2^b+1)+20
  refine check_range h hx (SafeScan.label_poly h hu b) (CheckWork.Small.par.pow (4*c)) ?_
  intro s
  have eq : 2^PathWork.depth b (u s).list.length ≤ 2^(c*(u s).list.length) := le_rfl
  exact (from_prime (hp s) eq).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (x s).len_bound _) _)

def table (prod : W → W) (s : W) : W :=
  let P := Prime.row s.fst.list.length + 2
  let J := 2^PathWork.depth 26 P
  let N := 2^PathWork.seedSize 26 P
  seq ((List.range P).map fun e =>
    seq ((List.range N).map fun z =>
      adjust (seq ((List.range J).map W.nat)) (4^(P-e))
        (prod (.pair (.pair s (.nat e)) (.nat z)))))

theorem table_poly (h : CheckOps m) {prod : W → W} (hp : m.poly prod) :
    m.poly (table prod) := by
  have l := m.left m.identity
  have ll := m.left l
  obtain ⟨v,hv,eq⟩ := SafeScan.row_count h l
  let u := fun s => seq ((List.range (1*(v s).list.length+2)).map W.nat)
  have hu : m.poly u := m.tabs hv 1 2
  have size : ∀ s, (u s).list.length = Prime.row s.fst.list.length + 2 := by
    intro s
    simp only [u,list_seq,List.length_map,List.length_range,one_mul,eq]
  have positions := labels h hu l size 26
  have seeds := SafeScan.seed_range h hu l size 26
  have len := SafeScan.window_poly h (m.compose ll hu) (SafeScan.numeral (m.right l))
  have row := m.map (m.compose l seeds) (adjust_poly (m.compose ll positions) len hp)
  have out := m.map (m.tabs hu 1 0) row
  simp only [list_seq,List.map_map,Function.comp_def,W.fst,W.snd,W.num,Nat.one_mul,
    Nat.add_zero,size] at out
  exact out

theorem enumerate_eq (a : PathWork.Input) (b P : ℕ) :
    encPaths (PathWork.flatten (PathWork.enumerate a b P).1) =
      seq ((List.range P).map fun e =>
        seq ((List.range (2^PathWork.seedSize b P)).map fun z =>
          seq ((PathWork.adjust (2^PathWork.depth b P) (4^(P-e))
            (PathWork.produce a b P e z).xs).map W.nat))) := by
  simp only [encPaths,PathWork.flatten,PathWork.enumerate,PathWork.line,PathWork.finished,
    Array.toList_map,List.toList_toArray,List.map_map,Function.comp_def]

theorem table_ok (prod : W → W) (a : PathWork.Input) (x data : W) :
    let P := Prime.row x.list.length + 2
    (∀ e, e < P → ∀ z, z < 2^PathWork.seedSize 26 P →
      prod (.pair (.pair (.pair x data) (.nat e)) (.nat z)) =
        seq ((PathWork.produce a 26 P e z).xs.map W.nat)) →
    table prod (.pair x data) = encPaths (PathWork.flatten (PathWork.enumerate a 26 P).1) := by
  intro P run
  rw [enumerate_eq]
  simp only [table,W.fst,P]
  apply congrArg seq
  apply List.map_congr_left
  intro e he
  apply congrArg seq
  apply List.map_congr_left
  intro z hz
  have hv := run e (List.mem_range.mp he) z (List.mem_range.mp hz)
  simp only [P] at hv
  simp only [hv,adjust_eq]

theorem raw_eq (prod : W → W) (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (i : ℕ) (w : Bits) (x data : W) (eq : i = Prime.row x.list.length)
    (run : ∀ e, e < i+2 → ∀ z, z < 2^PathWork.seedSize 26 (i+2) →
      prod (.pair (.pair (.pair x data) (.nat e)) (.nat z)) =
        seq ((PathWork.produce (Wiring.rawInput H i w) 26 (i+2) e z).xs.map W.nat)) :
    table prod (.pair x data) = encPaths (Wiring.rawListing H i w) := by
  subst i
  exact table_ok prod (Wiring.rawInput H _ w) x data run

end Pad

/-- The only remaining pointwise computation is the traversal before
padding. Its result need not be increasing, distinct or in range. -/
theorem pad_program {D : Class} {m : Native D} (h : CheckOps m)
    {prod : W → W} (hp : m.poly prod) :
    ∃ g, m.poly g ∧ ∀ (a : PathWork.Input) (x data : W),
      let P := Prime.row x.list.length + 2
      (∀ e, e < P → ∀ z, z < 2^PathWork.seedSize 26 P →
        prod (.pair (.pair (.pair x data) (.nat e)) (.nat z)) =
          seq ((PathWork.produce a 26 P e z).xs.map W.nat)) →
      g (.pair x data) = encPaths (PathWork.flatten (PathWork.enumerate a 26 P).1) :=
  ⟨Pad.table prod,Pad.table_poly h hp,Pad.table_ok prod⟩

#print axioms pad_program

end SharpFlow.Advice.Eliminate.UniformWork
