import PadSATFinal

namespace SharpFlow.Advice.Eliminate.Wiring.Padding.SAT
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers SearchPoly Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000

open UniformWork

/-- The prefix sums of the widths locate the successive pieces of one
    binary word. No separator or per-table header is needed. -/
def unpack (ns : List ℕ) (u : Bits) : List Bits :=
  (List.range ns.length).map fun i =>
    (u.drop (ns.take i).sum).take (ns[i]?.getD 0)

theorem unpack_cons (n : ℕ) (ns : List ℕ) (u : Bits) :
    unpack (n::ns) u = u.take n :: unpack ns (u.drop n) := by
  simp only [unpack,List.length_cons,ReadDAG.range_first,List.map_cons,List.map_map,
    Function.comp_def,List.take_zero,List.sum_nil,List.drop_zero,List.getElem?_cons_zero,
    Option.getD_some,List.take_succ_cons,List.sum_cons,List.getElem?_cons_succ,List.drop_drop]

theorem unpack_mem (ns : List ℕ) (u : Bits) (hu : u.length = ns.sum) :
    unpack ns u ∈ tuples ns := by
  induction ns generalizing u with
  | nil => simp [unpack,tuples]
  | cons n ns ih =>
    rw [List.sum_cons] at hu
    rw [unpack_cons,tuples]
    refine List.mem_flatMap.mpr ⟨u.take n,(allBits_mem _).mpr ?_,?_⟩
    · rw [List.length_take,min_eq_left (by omega)]
    · exact List.mem_map.mpr ⟨_,ih (u.drop n) (by rw [List.length_drop]; omega),rfl⟩

theorem repack {ns : List ℕ} {t : List Bits} (h : t ∈ tuples ns) :
    t.flatten.length = ns.sum ∧ unpack ns t.flatten = t := by
  induction ns generalizing t with
  | nil =>
    simp only [tuples,List.mem_singleton] at h
    subst t
    exact ⟨rfl,rfl⟩
  | cons n ns ih =>
    rw [tuples] at h
    obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
    have len := (allBits_mem _).mp hv
    obtain ⟨a,b⟩ := ih ht
    rw [List.flatten_cons,List.length_append,List.sum_cons,unpack_cons,←len,
      List.take_left,List.drop_left,b,a]
    exact ⟨rfl,rfl⟩

theorem sum_bound (xs : List Clause) (r : ℕ) (h : Q xs ≤ 2^r) :
    (widths (Q xs)).sum ≤ (r+2)^(2+3*2641) := by
  have le := tuple_bound _ r h
  rw [tuples_length] at le
  exact le_of_not_gt (fun bad => Nat.not_lt_of_ge le (Nat.pow_lt_pow_right (by decide : 1 < 2) bad))

theorem unpack_can {D : Class} {M : Machine D} {X : Type} {c : X → W}
    {ns : X → List ℕ} {u : X → Bits}
    (a : Can M c (fun i => codeList W.nat (ns i)))
    (b : Can M c (fun i => bits (u i))) :
    Can M c (fun i => codeList bits (unpack (ns i) (u i))) := by
  let js := fun i => List.range (ns i).length
  have j := Can.item M c js W.nat
  have z := a.lift js W.nat
  have shift := (z.take j).sum
  have width := z.key j (d:=fun _ => 0) (Can.nat M _ 0)
  have piece := ((b.lift js W.nat).drop shift).take width
  exact (a.len.range a.length).map bits (fun i k =>
    ((u i).drop ((ns i).take k).sum).take ((ns i)[k]?.getD 0)) piece

variable {D : Class} {m : Native D} {f : Bits → Bool}

theorem packed_correct (spec : covers f) (xs : List Clause) :
    (∃ u : Bits, u.length = (widths (Q xs)).sum ∧
      trial f xs (unpack (widths (Q xs)) u) = true) ↔ Uniform.SAT xs := by
  rw [←correct_trials spec,List.any_eq_true]
  constructor
  · rintro ⟨u,hu,test⟩
    exact ⟨_,unpack_mem _ u hu,test⟩
  · rintro ⟨t,ht,test⟩
    obtain ⟨a,b⟩ := repack ht
    exact ⟨_,a,by rw [b]; exact test⟩

theorem unpack_native (ops : Strings m) :
    ∃ p, m.poly p ∧ ∀ xs u, p (.pair (formula xs) (bits u)) =
      codeList bits (unpack (widths (Q xs)) u) := by
  let ptr := fun i : List Clause × Bits => W.pair (formula i.1) (bits i.2)
  have id := Can.input ops.machine ptr
  have a := (widths_can ops.machine).reindex Prod.fst (d:=ptr) id.fst
  obtain ⟨p,hp,eq⟩ := unpack_can (u:=Prod.snd) a id.snd
  exact ⟨p,hp,fun xs u => eq (xs,u)⟩

/-- The two fixed programs compute the exact binary word length and test
    one word respectively. Reject malformed lengths before the trial. -/
theorem packed_programs (ops : Strings m)
    (compute : ∃ g, m.poly g ∧ ∀ b, g (bits b) = .bit (f b)) :
    ∃ k p, m.poly k ∧ m.poly p ∧
      (∀ xs, k (formula xs) = .nat (widths (Q xs)).sum) ∧
      (∀ xs u, (p (.pair (formula xs) (bits u))).ok = true ↔
        u.length = (widths (Q xs)).sum ∧ trial f xs (unpack (widths (Q xs)) u) = true) := by
  obtain ⟨k,hk,ek⟩ := (widths_can ops.machine).sum
  obtain ⟨d,hd,ed⟩ := unpack_native ops
  obtain ⟨t,ht,et⟩ := single_tuple ops compute
  have len := m.eq (m.len (m.right m.identity)) (m.compose (m.left m.identity) hk)
  have test := m.compose (m.pair (m.left m.identity) hd) ht
  refine ⟨k,_,hk,m.branch len test (m.const (.bit false)),ek,fun xs u => ?_⟩
  have bl : (bits u).list.length = u.length := by simp [bits]
  have get (b : Bool) : (W.bit b).ok = b := rfl
  simp only [W.fst,W.snd,bl,ek,W.nat.injEq,ed,get,decide_eq_true_eq]
  by_cases e : u.length = (widths (Q xs)).sum
  · simp only [e,if_true,true_and]
    rw [et]
    rfl
  · simp [e,W.ok]

theorem packed (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass))
    (compute : ∃ g, m.poly g ∧ ∀ b, g (bits b) = .bit (f b)) (spec : covers f) :
    ∃ k p, m.poly k ∧ m.poly p ∧
      (∀ xs, k (formula xs) = .nat (widths (Q xs)).sum) ∧
      (∀ xs, (∃ u : Bits, u.length = (widths (Q xs)).sum ∧
        (p (.pair (formula xs) (bits u))).ok = true) ↔ Uniform.SAT xs) := by
  obtain ⟨k,p,hk,hp,ek,ep⟩ := packed_programs (strings_of_check ops measure) compute
  refine ⟨k,p,hk,hp,ek,fun xs => ?_⟩
  rw [←packed_correct spec]
  simp only [ep,←and_assoc,and_self]

#print axioms sum_bound
#print axioms packed

end SharpFlow.Advice.Eliminate.Wiring.Padding.SAT

