import UniformWorkCheckDim
import PathWorkTime
import RouteCharge

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers PathWork CheckWork

set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
set_option exponentiation.threshold 4000
variable {D : Class} {m : Native D} {u v : W → W}

def dimDepth : Dim := .mul (.lit (3*(2*2^26+1)+20)) .param
def dimRow : Dim := .pred (.power .param (26+793+1000))

theorem rows_poly (h : CheckOps m) (hu : m.poly u) :
    m.poly (fun s => W.nat (rowsize 26 ((u s).list.length+2))) := by
  have t := m.add (check_log h (check_indices h hu dimRow)) (m.const (.nat 1))
  simp only [list_seq,List.length_map,List.length_range,W.num] at t
  exact t

theorem depth_poly (h : CheckOps m) (hu : m.poly u) :
    m.poly (fun s => W.nat (PathWork.depth 26 ((u s).list.length+2))) :=
  check_dim h hu dimDepth

theorem blocks_poly (h : CheckOps m) (hu : m.poly u) :
    m.poly (fun s => W.nat (blocks 26 ((u s).list.length+2))) := by
  have l := check_log h (check_indices h hu .param)
  simp only [list_seq,List.length_map,List.length_range] at l
  exact m.add (m.div (depth_poly h hu) l) (m.const (.nat 1))

theorem blocks_range (h : CheckOps m) (hu : m.poly u) :
    m.poly (fun s => seq ((List.range (blocks 26 ((u s).list.length+2))).map W.nat)) := by
  refine check_range h hu (blocks_poly h hu)
    (((Small.const (3*(2*2^26+1)+20)).mul Small.par).add (Small.const 1)) ?_
  intro s
  exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (u s).len_bound _)))

def expAt (P i : ℕ) := PathWork.depth 26 P + i*rowsize 26 P
def clip (P i : ℕ) := if i < blocks 26 P then i else 0

theorem clip_lt (P i : ℕ) : clip P i < blocks 26 P := by
  unfold clip
  split
  · assumption
  · exact Nat.succ_pos _

theorem exp_le (P i : ℕ) (hp : 2 ≤ P) :
    expAt P (clip P i) ≤ coeff 26 * P := by
  apply le_trans _ (linear 26 P hp)
  have h := Nat.mul_le_mul_right (rowsize 26 P) (clip_lt P i).le
  unfold expAt seedSize
  omega

def chosen (u : W) (i : W) :=
  let P := u.list.length + 2
  graphSize 26 P (clip P i.num)

private theorem select_poly {d g r : W → ℕ} (hd : m.poly (fun s => W.nat (d s)))
    (hg : m.poly (fun s => W.nat (g s))) (hr : m.poly (fun s => W.nat (r s))) (hv : m.poly v) :
    m.poly (fun s => W.nat (d s + (if (v s).num < g s then (v s).num else 0)*r s)) := by
  have j := m.branch (m.lt hv hg) hv (m.const (.nat 0))
  have z := m.add hd (m.mul j hr)
  have num : ∀ i, (W.nat i).num = i := fun _ => rfl
  simp only [num,W.ok,decide_eq_true_eq,apply_ite W.num] at z
  exact z

theorem exp_poly (h : CheckOps m) (hu : m.poly u) (hv : m.poly v) :
    m.poly (fun s => W.nat (expAt ((u s).list.length+2)
      (clip ((u s).list.length+2) (v s).num))) := by
  exact select_poly (depth_poly h hu) (blocks_poly h hu) (rows_poly h hu) hv

private theorem pow_unary (h : CheckOps m) (hu : m.poly u) {b : ℕ → ℕ} (hb : Small b)
    {k : W → ℕ} (hk : m.poly (fun s => W.nat (k s)))
    (le : ∀ s, k s ≤ b (u s).mass) : m.poly (fun s => W.nat (2^k s)) := by
  obtain ⟨f,hf,eq⟩ := check_unary h hu hk hb le
  have z := check_pow h hf
  simp only [eq] at z
  exact z

theorem vertices_poly (h : CheckOps m) (hu : m.poly u) (hv : m.poly v) :
    m.poly (fun s => W.nat (chosen (u s) (v s))) := by
  let P := fun s => (u s).list.length+2
  exact pow_unary h hu ((Small.const (coeff 26)).mul Small.par) (exp_poly h hu hv)
    (fun s => (exp_le (P s) _ (Nat.le_add_left 2 _)).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (u s).len_bound _)))

theorem vertices_bound (u v cap : W)
    (index : u.list.length = Prime.row cap.list.length) :
    chosen u v ≤ (cap.mass+2)^(4*coeff 26) := by
  let P := u.list.length+2
  have le := graph_size_le (b:=26) (clip_lt P v.num)
  apply le.trans
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (linear 26 P (by unfold P; omega))).trans
  rw [Nat.mul_comm (coeff 26) P,pow_mul,pow_mul]
  apply Nat.pow_le_pow_left
  unfold P
  rw [index]
  exact (Prime.radix_bound _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right cap.len_bound _) _)

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
