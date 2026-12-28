import PortPolyCore

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers SharpFlow.Tests.Ports.Numbered

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {D : Class} {m : Native D} {H : Provider}

def ids (n : ℕ) := seq ((List.range n).map W.nat)

/-- The sole external computation returns the forward matchings
in Cohen's leaf. The two dimensions use explicit unary lists. -/
def Routine (m : Native D) (H : Provider) :=
  ∃ g, m.poly g ∧ ∀ n q, 0 < n → 3 ≤ q →
    g (.pair (ids n) (ids q)) = book (H.draw n q).1

def tab (H : Provider) (n d : ℕ) := book (n:=n) (q:=d)
  (fun k => direct (H.draw n (d/2)).1 k.val)

theorem empty (H : Provider) (q : ℕ) :
    seq ((List.range (2*q)).map fun _ => W.nil) = tab H 0 (q+q) := by
  unfold tab book
  congr 1
  apply List.ext_getElem (by simp [two_mul])
  intro i hi hj
  rw [List.getElem_map,List.getElem_ofFn]
  simp [row,seq]

theorem tabulate (gen : Routine m H) {u v : W → W} (hu : m.poly u) (hv : m.poly v)
    {n q : W → ℕ} (un : ∀ s, (u s).list.length = n s)
    (vq : ∀ s, (v s).list.length = q s) (hq : ∀ s, 3 ≤ q s) :
    m.poly (fun s => tab H (n s) (q s + q s)) := by
  obtain ⟨g,pg,ok⟩ := gen
  have forward := m.compose (m.pair (m.tabs hu 1 0) (m.tabs hv 1 0)) pg
  have both := m.compose forward (extend_poly m)
  have vacant := m.map (m.tabs hv 2 0) (m.const W.nil)
  have out := m.branch (m.eq (m.len hu) (m.const (.nat 0))) vacant both
  convert out using 1
  funext s
  simp only [un,vq,W.nat.injEq,W.ok,decide_eq_true_eq,Nat.one_mul,Nat.add_zero,
    list_seq,List.map_map,Function.comp_def]
  by_cases nz : n s = 0
  · rw [if_pos nz,nz,empty]
  rw [if_neg nz]
  change _ = extend (g (.pair (ids (n s)) (ids (q s))))
  rw [ok _ _ (Nat.pos_of_ne_zero nz) (hq s),extend_correct,tab,show (q s+q s)/2=q s by omega]

theorem entry (H : Provider) (n d : ℕ) : tab H n d =
    seq (List.ofFn fun k : Fin d => seq (List.ofFn fun x : Fin n =>
      W.nat (SharpFlow.Tests.Ports.Numbered.read (compile H n d).1 x k).val)) := by
  simp only [tab,book,row,read_eq,rotation,directed]

/-- Each inverse entry uses at most one full list scan. -/
theorem scans (n q : ℕ) :
    q*n*(n+1) + (q+q)*(n+1) ≤ 136*(n+(q+q)+1)^3 := by
  have x := Nat.mul_le_mul (Nat.mul_le_mul (show q ≤ n+(q+q)+1 by omega)
    (show n ≤ n+(q+q)+1 by omega)) (show n+1 ≤ n+(q+q)+1 by omega)
  have y := Nat.mul_le_mul (show q+q ≤ n+(q+q)+1 by omega)
    (show n+1 ≤ n+(q+q)+1 by omega)
  have z := Nat.mul_le_mul_left ((n+(q+q)+1)*(n+(q+q)+1)) (show 1 ≤ n+(q+q)+1 by omega)
  simp only [pow_succ,pow_zero,one_mul,mul_one] at *
  omega

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
