import UniformWorkCheckBase
import RouteMatchingSolver

namespace SharpFlow.RoutePoly
open Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {n P : ℕ} {D : Class} {m : Native D}

/-- Only the prefixes that contribute to the disjunctive graph are encoded. -/
def block (a : Choices n P) (j i k : ℕ) : W :=
  .pair (.nat (a.shift j i k)) (.pair (.nat (a.exp j i k))
    (codeList (fun t => W.nat (a.path j i k t)) (List.range (4^(P-a.exp j i k)))))

def layer (a : Choices n P) (j i : ℕ) : W :=
  .pair (.nat (a.left j i)) (codeList (block a j i) (List.range P))

def job (a : Choices n P) (j : ℕ) : W :=
  codeList (layer a j) (List.range P)

def input (a : Choices n P) : W :=
  .pair (.nat a.B) (.pair (.nat a.J) (codeList (job a) (List.range n)))

def dense (a : Quote.Dense) : W := codeList (codeList W.nat) (a.toList.map Array.toList)

def record (a : Choices n P) (v : Visit) : W :=
  .pair (.nat (a.key v)) (.pair (.nat v.job) (.nat (a.power v)))

def ord (w : W) := codeList W.nat (List.range w.list.length)
def pick (w i : W) := (w.list[i.num]?).getD .nil
def mapW (w : W) (f : W → W) := codeList f w.list
def flatW (w : W) (f : W → W) := seq (w.list.flatMap (fun t => (f t).list))
def keepW (w : W) (f : W → Bool) := seq (w.list.filter f)

theorem ord_poly {u : W → W} (hu : m.poly u) : m.poly (fun s => ord (u s)) := by
  simpa only [Nat.one_mul,Nat.add_zero] using m.tabs hu 1 0

theorem pick_poly {u i : W → W} (hu : m.poly u) (hi : m.poly i) :
    m.poly (fun s => pick (u s) (i s)) := m.key hu hi (m.const .nil)

theorem map_poly {u : W → W} {v : W → W → W} (hu : m.poly u)
    (hv : m.poly (fun w => v w.fst w.snd)) :
    m.poly (fun s => mapW (u s) (v s)) := m.map hu hv

theorem flat_poly {u : W → W} {v : W → W → W} (hu : m.poly u)
    (hv : m.poly (fun w => v w.fst w.snd)) :
    m.poly (fun s => flatW (u s) (v s)) := by
  have h := m.flatten (m.map hu hv)
  simp only [list_seq,List.flatMap_map,Function.comp_def,W.fst,W.snd] at h
  exact h

theorem keep_poly {u : W → W} {v : W → W → Bool} (hu : m.poly u)
    (hv : m.poly (fun w => W.bit (v w.fst w.snd))) :
    m.poly (fun s => keepW (u s) (v s)) := m.keep hu hv

theorem pick_range (f : ℕ → W) {i n : ℕ} (hi : i < n) :
    pick (codeList f (List.range n)) (.nat i) = f i := by
  simp [pick,W.num,List.getElem?_eq_getElem,hi]

theorem ord_range (f : ℕ → W) (n : ℕ) :
    ord (codeList f (List.range n)) = codeList W.nat (List.range n) := by
  simp only [ord,codeList_read,List.length_map,List.length_range]

theorem flat_range {A : Type} {g : A → W} {vals : ℕ → List A} {n : ℕ} {v : W → W}
    (h : ∀ i, i < n → v (.nat i) = codeList g (vals i)) :
    flatW (codeList W.nat (List.range n)) v = codeList g ((List.range n).flatMap vals) := by
  rw [flatW,codeList_read,List.flatMap_map]
  unfold codeList
  rw [List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i hi
  change (v (.nat i)).list = _
  rw [h i (List.mem_range.mp hi),codeList_read]

theorem map_list {A B : Type} {g : B → W} {f : A → W} {v : W → W} {xs : List A}
    {vals : A → B} (h : ∀ i ∈ xs, v (f i) = g (vals i)) :
    mapW (codeList f xs) v = codeList g (xs.map vals) := by
  rw [mapW,codeList_read]
  unfold codeList
  rw [List.map_map,List.map_map]
  exact congrArg seq (List.map_congr_left h)

theorem count_lt (u i : ℕ) :
    ((List.range u).filter (fun j => decide (j < i))).length = min i u := by
  induction u with
  | zero => simp
  | succ u ih =>
    by_cases h : u < i <;>
      simp only [List.range_succ,List.filter_append,List.filter_cons,List.filter_nil,
        decide_eq_true_eq,h,↓reduceIte,List.length_append,List.length_cons,
        List.length_nil,ih] <;> omega
end SharpFlow.RoutePoly
