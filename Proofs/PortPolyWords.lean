import PortPolyGrid

namespace SharpFlow.Advice.Eliminate.UniformWork.PortPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers MatrixWork
open CheckWork (Small)
open FlowShop.Game.Projection.Bundle.Apply.Work

set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
variable {D : Class} {m : Native D} {α : Type} {t : ℕ}

/-- Cap every intermediate list, including on inconsistent records. -/
def strings (a : W) (b : ℕ) : ℕ → W
  | 0 => seq [.nil]
  | i+1 => seq ((cross a (strings a b i)).list.take b)

theorem strings_length (a : W) (b i : ℕ) : (strings a b i).list.length ≤ b+1 := by
  cases i with
  | zero => simp [strings]
  | succ i =>
    rw [strings,list_seq,List.length_take]
    omega

theorem strings_width (a : W) (b i : ℕ) :
    ∀ w ∈ (strings a b i).list, w.mass ≤ i*(a.mass+1)+1 := by
  induction i with
  | zero =>
    simp only [strings,list_seq,List.mem_singleton,Nat.zero_mul,Nat.zero_add]
    rintro _ rfl
    exact le_rfl
  | succ i ih =>
    intro w hw
    rw [strings,list_seq] at hw
    have h := List.mem_of_mem_take hw
    rw [cross,list_seq] at h
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨y,yb,rfl⟩ := List.mem_map.mp hy
    have := a.member x hx
    have := ih y yb
    rw [W.mass,Nat.succ_mul]
    omega

private theorem size_of_list (xs : List W) (b : ℕ) (h : ∀ w ∈ xs, w.mass ≤ b) :
    (seq xs).mass ≤ xs.length*(b+1)+1 := by
  induction xs with
  | nil => simp [seq,W.mass]
  | cons x xs ih =>
    have := h x (List.mem_cons_self ..)
    have := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [seq,W.mass,List.length_cons,Nat.succ_mul]
    omega

theorem strings_size (a : W) (b i : ℕ) :
    (strings a b i).mass ≤ (b+1)*(i*(a.mass+1)+1+1)+1 := by
  have h := size_of_list _ _ (strings_width a b i)
  have back : seq (strings a b i).list = strings a b i := by
    cases i <;> rw [strings,list_seq]
  rw [back] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (strings_length a b i)) _)

theorem strings_poly (ops : CheckOps m) {a b k : W → W} (ha : m.poly a)
    (hb : m.poly b) (hk : m.poly k) :
    m.poly (fun s => strings (a s) (b s).list.length (k s).list.length) := by
  have old := m.left (m.left m.identity)
  have prod := cross_poly (m.compose old ha) (m.right m.identity)
  have step := slice_take prod (m.len (m.compose old hb))
  refine ops.loop (n:=fun s => (k s).list.length)
    (F:=fun s i => strings (a s) (b s).list.length i)
    (Small.par.add ((Small.par.mul ((Small.par.mul Small.par).add
      (Small.const 2))).add (Small.const 1)))
    (m.pair ha (m.pair hb hk)) (m.len hk) (m.const (seq [.nil])) step ?_ ?_
  · intro s i _
    rfl
  · intro s i hi
    have ka := (k s).len_bound
    have ba := (b s).len_bound
    change i ≤ (k s).list.length at hi
    simp only [W.mass]
    apply Nat.add_le_add (by omega)
    apply (strings_size _ _ _).trans
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2)

def tuple (f : α → W) (x : Fin t → α) := seq (List.ofFn fun i => f (x i))

theorem tuple_succ (f : α → W) (x : α × (Fin t → α)) :
    tuple f ((Fin.consEquiv (fun _ => α)) x) = W.pair (f x.1) (tuple f x.2) := by
  unfold tuple
  rw [List.ofFn_succ]
  simp [Fin.consEquiv,seq]

theorem string_table (a : Index α) (f : α → W) {b : ℕ} (ha : 0 < a.items.length)
    (fit : a.items.length^t ≤ b) :
    strings (entries a f) b t = entries (words a t) (tuple f) := by
  induction t with
  | zero => simp [strings,words,entries,tuple,seq]
  | succ t ih =>
    rw [strings,ih ((Nat.pow_le_pow_right ha (Nat.le_succ t)).trans fit),cross_entries]
    have len : (a.prod (words a t)).items.length ≤ b := by
      have card (j : ℕ) : (words a j).items.length = a.items.length^j := by
        induction j with
        | zero => rfl
        | succ j h =>
          rw [words]
          simp only [Index.via,List.length_map,Index.prod,List.length_product,h,pow_succ']
      simpa only [Index.prod,List.length_product,card,pow_succ'] using fit
    rw [entries,list_seq,List.take_of_length_le (by rw [List.length_map]; exact len)]
    rw [words,entries]
    simp only [Index.via,List.map_map,Function.comp_def,tuple_succ]
    rfl

end SharpFlow.Advice.Eliminate.UniformWork.PortPoly
