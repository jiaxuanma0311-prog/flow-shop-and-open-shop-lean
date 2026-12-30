import T1.Execute
namespace FinalT1
open Finset
noncomputable section
namespace Cost
variable {I K : Type} [LinearOrder I] [DecidableEq K]
variable (a : Finset I) (key : I → K)

def first (i : I) : I :=
  let b := a.filter fun j => key j = key i
  if h : b.Nonempty then b.min' h else i

theorem first_spec (i : I) (hi : i ∈ a) :
    first a key i ∈ reps a key ∧ key (first a key i) = key i := by
  let b := a.filter fun j => key j = key i
  have h : b.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have e : first a key i = b.min' h := dif_pos h
  rw [e]
  obtain ⟨mem,eq⟩ := mem_filter.mp (b.min'_mem h)
  exact ⟨mem_filter.mpr ⟨mem,fun t ht z =>
    b.min'_le t (mem_filter.mpr ⟨ht,z.trans eq⟩)⟩,eq⟩

def rank (b : Finset I) (i : I) := (b.filter (fun t => t < i)).card
def address (i : I) := rank (reps a key) (first a key i)

theorem rank_lt {b : Finset I} {i : I} (hi : i ∈ b) : rank b i < b.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => (lt_irrefl i) (mem_filter.mp (h hi)).2⟩

theorem rank_mono {b : Finset I} {i j : I} (hi : i ∈ b) (lt : i < j) :
    rank b i < rank b j := by
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨mem,x⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem,x.trans lt⟩
  · intro h
    exact (lt_irrefl i) (mem_filter.mp (h (mem_filter.mpr ⟨hi,lt⟩))).2

theorem address_lt (i : I) (hi : i ∈ a) : address a key i < (a.image key).card := by
  rw [← compact_card]
  exact rank_lt (first_spec a key _ hi).1

theorem address_eq {i j : I} (hi : i ∈ a) (hj : j ∈ a) :
    address a key i = address a key j ↔ key i = key j := by
  obtain ⟨mi,ei⟩ := first_spec a key _ hi
  obtain ⟨mj,ej⟩ := first_spec a key _ hj
  constructor
  · intro h
    rcases lt_trichotomy (first a key i) (first a key j) with lt|eq|lt
    · exact ((rank_mono mi lt).ne h).elim
    · exact ei.symm.trans ((congrArg key eq).trans ej)
    · exact ((rank_mono mj lt).ne h.symm).elim
  · intro eq
    exact congrArg (rank (reps a key)) ((compact a key).2 mi mj (ei.trans (eq.trans ej.symm)))
end Cost

namespace Shop
variable (s : Shop) (v : Bool) (j : ℕ) (y : s.Op → ℤ)

def address (t : s.Token) :=
  (Cost.address (s.events v j) (s.rowKey v y) t,
   Cost.address univ (s.block (s.e v) j) (ofLex t).1)

theorem address_in (hy : s.bounded y) (t : s.Token) (ht : t ∈ s.events v j) :
    (s.address v j y t).1 < (rows (s.layout v j y)).card ∧
    (s.address v j y t).2 < (cols (s.layout v j y)).card := by
  have r := (s.names v j y hy).1
  rw [rowNames,(Cost.compact _ _).1] at r
  rw [← r]
  exact ⟨Cost.address_lt _ _ _ ht,Cost.address_lt _ (s.block (s.e v) j) _ (mem_univ _)⟩

theorem write_unique (hy : s.bounded y) :
    Set.InjOn (s.address v j y) (s.events v j) := by
  intro t ht u hu eq
  have hr := (Cost.address_eq _ (s.rowKey v y) ht hu).mp (congrArg Prod.fst eq)
  have hc := (Cost.address_eq univ (s.block (s.e v) j)
    (mem_univ (ofLex t).1) (mem_univ (ofLex u).1)).mp (congrArg Prod.snd eq)
  have hit (t : s.Token) (ht : t ∈ s.events v j) :
      s.rowKey v y t ∈ (s.layout v j y).cells (ofLex t).1 :=
    (s.visits v j y hy _ _).2 ⟨(ofLex t).2,ht,rfl⟩
  have same := (s.legal v j y).unique (s.rowKey v y u) (s.colKey v j u)
    (ofLex t).1 (ofLex u).1 ⟨hc,hr ▸ hit t ht⟩ ⟨rfl,hit u hu⟩
  have dep : (ofLex t).2 = (ofLex u).2 := congrArg (fun k : Row => k.2.2.1) hr
  exact congrArg toLex (Prod.ext same dep)

/-- All arithmetic addressing the sparse matrix. The first and last scans have
one sentinel. One row and one column pair test take constant time. A write
uses the recorded representative and its prefix rank. The factors are the
read, arithmetic, test, and write counts of the corresponding passes. -/
def materialCost (after : s.Op → ℤ) :=
  let ts := s.events v j
  let ops : Finset s.Op := univ
  let l := s.N+1
  let bisections := ∑ t ∈ ts, (Cost.quotient s (y (ofLex t).1).toNat
    (2^(ofLex t).2 * 2^s.e v (ofLex t).1)).2
  let tests := (ts ×ˢ ts).card + (ops ×ˢ ops).card
  let rectangle := (s.rowNames v j y ×ˢ s.colNames v j).card
  let labels := ∑ i ∈ ops, (Cost.quotient s (after i).toNat (2^j)).2
  27*(l*s.q) + 16*bisections + 32*tests + 18*(ts.card+ops.card) +
    7*rectangle + 28*ts.toList.length + 28*labels

theorem materialCost_le (hy : s.bounded y) (after : s.Op → ℤ) (ha : s.bounded after) :
    s.materialCost v j y after ≤ s.roundWork v j y := by
  have q (x : s.Op → ℤ) (h : s.bounded x) (i : s.Op) (d : ℕ) (p : 0 < d) :
      (Cost.quotient s (x i).toNat d).2 = s.q+8 :=
    (Cost.quotient_int s _ (h i).1 (h i).2 d p).2
  have h (t : s.Token) := q y hy (ofLex t).1 (2^(ofLex t).2 * 2^s.e v (ofLex t).1) (by positivity)
  have g (i : s.Op) := q after ha i (2^j) (by positivity)
  have le : Fintype.card s.Op ≤ s.N+1 := s.ops_le.trans (Nat.le_succ _)
  simp only [materialCost,roundWork,Cost.pass,h,g,card_product,length_toList,sum_const,
    smul_eq_mul,card_univ,sq]
  gcongr

end Shop
end
end FinalT1
