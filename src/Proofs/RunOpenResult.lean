import RunOpenReadout

namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse
open Padding
variable {m n : Nat}

variable (i j k : Cl n → Var m)

def Used (z : Vertex) := ∃ e, Touch z e ∧ 0 < graph i j k e

/- Outside the support we request no padding. Six is the input used in
    computing the deficit, not a claim about the original load there. -/
open Classical in
noncomputable def padLoad (z : Vertex) :=
  if Used i j k z then (net i j k).loadAt i j k z else 6

theorem on_used {z : Vertex} (h : Used i j k z) :
    padLoad i j k z = (net i j k).loadAt i j k z := by
  rw [padLoad,if_pos h]

theorem pad_bounds (z : Vertex) : 3 ≤ padLoad i j k z ∧ padLoad i j k z ≤ 6 := by
  rw [padLoad]
  split
  · rename_i h
    have a := (net i j k).active_bounds i j k (z:=z) (heavy i j k z h)
    exact ⟨a.1,a.2.1⟩
  · omega

theorem present {z b q a} (inc : Inc z b q a)
    (pos : 0 < cost (graph i j k) (padLoad i j k) a) : Used i j k z := by
  cases a with
  | old c j' e => exact ⟨e,inc.2.2,pos⟩
  | add v j' t =>
    obtain ⟨rfl,_⟩ := inc
    by_cases h : Used i j k z
    · exact h
    · simp [cost,padLoad,h] at pos

theorem incident_list {z : Vertex} (h : Used i j k z) (b : Bool) (q : Fin 3) :
    ∃ xs : List Op, xs.Nodup ∧ xs.length ≤ 4 ∧
      (xs.map (cost (graph i j k) (padLoad i j k))).sum = 6 ∧
      ∀ a, a ∈ xs ↔ Inc z b q a ∧ 0 < cost (graph i j k) (padLoad i j k) a := by
  let g := net i j k
  let es := g.edgesAt i j k z
  let L := padLoad i j k
  have eq : L z = (es.map (graph i j k)).sum := on_used i j k h
  have bd := g.active_bounds i j k (z:=z) (heavy i j k z h)
  have lim : es.length + (6-L z) ≤ 4 := by rw [eq]; exact bd.2.2.2
  refine ⟨localOps z b q es (6-L z),local_nodup _ _ _ (g.edgesAt_nodup i j k z) _,?_,?_,
    local_exact (fun _ => g.edgesAt_spec i j k) (pad_bounds i j k z).1 b q⟩
  · simpa [localOps] using lim
  · rw [local_sum,←eq]
    exact Nat.add_sub_of_le (pad_bounds i j k z).2

theorem no_parallel {a c : Op}
    (ha : 0 < cost (graph i j k) (padLoad i j k) a)
    (hc : 0 < cost (graph i j k) (padLoad i j k) c)
    (eq : ends a = ends c ∨ ends a = (ends c).swap) : a = c :=
  ends_simple (fun z => (pad_bounds i j k z).1) ha hc eq

theorem padded_gap (T : Nat) :
    (∃ S, Padded (graph i j k) (padLoad i j k) T S) ↔ 6 ≤ T ∧ (Sat i j k ∨ 8 ≤ T) := by
  constructor
  · rintro ⟨S,h⟩
    exact (matrix_gap i j k T).mp ⟨_,restrict_schedule h⟩
  · intro ok
    obtain ⟨s,h⟩ := (matrix_gap i j k T).mpr ok
    let g := net i j k
    have free : ∀ z, ∃ f, Free (graph i j k) s z T (6-padLoad i j k z) f := by
      intro z
      by_cases u : Used i j k z
      · rw [on_used i j k u]
        exact free_slots ok.1 s (g.edgesAt i j k z)
          (fun _ t p => (g.edgesAt_spec i j k).mpr ⟨t,p⟩)
      · exact ⟨fun _ => 0,by simp [Free,padLoad,u]⟩
    exact ⟨_,extend_schedule h (f:=fun z => (free z).choose)
      (fun z => (free z).choose_spec)⟩

#print axioms padded_gap
#print axioms incident_list
#print axioms no_parallel


end FlowShop.OpenShop.Global.Assembly.Construction.Sparse
