import CurrentCostOpenNative
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}


private theorem cut_suffix (xs : List W) (n : Nat) :
    ((suffixes xs)[n]?).getD .nil = seq (xs.drop n) := by
  induction xs generalizing n with
  | nil => simp [suffixes,seq]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simpa only [suffixes,List.getElem?_cons_succ,List.drop_succ_cons] using ih n

private theorem slice_suffix (xs : List W) (n : Nat) :
    ((suffixes xs).filter fun z => decide (xs.length - n < z.list.length)).map W.fst =
      xs.take n := by
  induction xs generalizing n with
  | nil => simp [suffixes]
  | cons x xs ih =>
    cases n with
    | zero =>
      suffices h : ((suffixes xs).filter fun z => decide (xs.length + 1 < z.list.length)) = [] by
        simp [suffixes,W.list,h]
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      have aux (zs : List W) (h : y ∈ suffixes zs) : y.list.length ≤ zs.length := by
        induction zs with
        | nil => simp [suffixes] at h
        | cons z zs j =>
          rw [suffixes,List.mem_cons] at h
          rcases h with rfl|h
          · simp [W.list]
          exact (j h).trans (Nat.le_succ _)
      have := aux xs hy
      simp only [decide_eq_true_eq]
      omega
    | succ n =>
      have h : xs.length - n < xs.length + 1 := by omega
      simp only [suffixes,List.length_cons,Nat.succ_sub_succ_eq_sub,List.filter_cons,W.list,
        list_seq,h,decide_true,↓reduceIte,List.map_cons,W.fst,List.take_succ_cons,ih]

theorem slice_take {x n : W → W} (hx : m.poly x) (hn : m.poly n) :
    m.poly (fun s => seq ((x s).list.take (n s).num)) := by
  have sel := m.keep (m.tails hx)
    (m.lt (m.sub (m.len (m.compose (m.left m.identity) hx)) (m.compose (m.left m.identity) hn))
      (m.len (m.right m.identity)))
  have out := m.map sel (m.left (m.right m.identity))
  simp only [list_seq] at out
  simp only [← slice_suffix]
  exact out

theorem slice_drop {x n : W → W} (hx : m.poly x) (hn : m.poly n) :
    m.poly (fun s => seq ((x s).list.drop (n s).num)) := by
  have out := m.key (m.tails hx) hn (m.const .nil)
  simp only [list_seq,cut_suffix] at out
  exact out

theorem native_congr {f g : W → W} (h : m.poly f) (same : ∀ s, f s = g s) : m.poly g :=
  funext same ▸ h

end SharpFlow.Advice.Eliminate.UniformWork
