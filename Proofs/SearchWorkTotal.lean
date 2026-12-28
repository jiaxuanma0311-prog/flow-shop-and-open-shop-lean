import SearchWorkBounds
import SearchWorkPrice
namespace SharpFlow.Advice.Eliminate.Sampling.Flexible.Work
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal Satisfiable)

variable {m n : ℕ}

def writeLimit (j : ℕ) := 1 + (j+1)*(16+3*block (11*(j+1)))
def visitLimit (c j P : ℕ) :=
  let B := P+(P+2)^c
  j+4 + writeLimit j + 3*(P+1) + 3*P + sampleLimit c B + B + (P+1)

theorem visit_limit {A : Runner} {d P : ℕ} (H : SourceBounds A d) (s : A.Spec)
    (a b c : Cl n → Literal m) (j : ℕ) (hj : m+n ≤ j)
    (major : Flexible.cnfCharge A s a b c ≤ P) :
    (decide A a b c).visits ≤ visitLimit d j P := by
  let q := cnfLength a b c
  let i := A.row q
  let B := P+(P+2)^d
  change (raw a b c).size + q + (A.totalCharge s i + (A.decision q).size) ≤ P at major
  have pq : q ≤ P := by omega
  have row : i ≤ B := by
    apply ((A.fits q q le_rfl).le.trans (slot_limit H q)).trans
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right pq 2) d).trans (Nat.le_add_left _ _)
  have tg : A.totalCharge s i ≤ B := by unfold B; omega
  have tab := sample_limit H s i row tg
  have len : (sample A i).out.length ≤ B :=
    (sample_ok A s i).1.le.trans ((dimensions A s i).1.trans tg)
  let w := writeClauses a b c (List.finRange (n+1))
  have build : w.visits ≤ writeLimit j := by
    apply (write_bound a b c _).2.trans
    rw [List.length_finRange]
    unfold writeLimit block
    have : n ≤ j := by omega
    gcongr
  have rawEq : w.out = raw a b c := write_eq _ _ _ _
  have rwCost : walk w.out ≤ P+1 := by rw [walk_eq,rawEq]; omega
  have finCost : walk (A.decision q) ≤ P+1 := by rw [walk_eq]; omega
  let query := ((encode (w.out.rename (Advised.limit 0)) m).input [] []
    (m+(w.out.rename (Advised.limit 0)).size)).length
  have eq : query = q := by unfold query; rw [rawEq]; rfl
  change m + n + 4 + w.visits + 3*walk w.out + 3*query + (sample A (A.row query)).visits +
    (sample A (A.row query)).out.length + walk (A.decision query) ≤ _
  rw [eq]
  change m+n+4 + w.visits + 3*walk w.out + 3*q + (sample A i).visits +
    (sample A i).out.length + walk (A.decision q) ≤
    j+4 + writeLimit j + 3*(P+1) + 3*P + sampleLimit d B + B + (P+1)
  omega

section
variable {f : ℕ → ℕ}
open Moderate

theorem poly_block (h : Moderate f) : Moderate (fun x => block (f x)) := by
  have a := h.add (const 4)
  exact ((const 20).mul a).add (a.mul a)

theorem poly_radius (h : Moderate f) (c : ℕ) : Moderate (fun x => radius c (f x)) := by
  have q : Moderate (fun x => maxQuery (f x)) :=
    ((((h.add (const 1)).mul (((const 3).mul (((const 2).mul h).add (const 3))).add
      (const 1))).add ((const 2).mul h)).add ((const 2).mul (h.add h))).add (const 3)
  exact (h.add q).add ((q.add (const 2)).pow c)

theorem poly_round (h : Moderate f) : Moderate (fun x => roundLimit (f x)) := by
  have b := poly_block h
  have plus := h.add (const 1)
  have scan : Moderate (fun x => scanLimit (f x)) :=
    (const 1).add (h.mul ((plus.mul b).add b))
  have prep : Moderate (fun x => prepLimit (f x)) :=
    (((plus.mul ((const 8).mul h)).add (const 1)).add ((const 2).mul h)).add h
  have checks := (const 1).add (h.mul ((const eqVisits).add b))
  have stage : Moderate (fun x => phaseLimit (f x)) :=
    ((((((const 4).add ((const 2).mul plus)).add h).add checks).add prep).add scan).add scan
  exact ((stage.add h).add plus).add (const 1)

theorem poly_sample (h : Moderate f) (c : ℕ) : Moderate (fun x => sampleLimit c (f x)) := by
  have r := poly_round (poly_radius h c)
  have plus := h.add (const 1)
  have a : Moderate (fun x => acceptLimit (f x) (radius c (f x))) :=
    (((((((const 3).add h).add h).add h).add plus).add r).add (plus.mul (const 3))).add plus
  exact ((a.add r).add h).add (const 2)

theorem poly_visits (h : Moderate f) (c : ℕ) : Moderate (fun j => visitLimit c j (f j)) := by
  have b := h.add ((h.add (const 2)).pow c)
  have w := var.add (const 1)
  have plus := h.add (const 1)
  have rawLimit : Moderate writeLimit :=
    (const 1).add (w.mul ((const 16).add ((const 3).mul (poly_block ((const 11).mul w)))))
  exact ((((((var.add (const 4)).add rawLimit).add ((const 3).mul plus)).add
    ((const 3).mul h)).add (poly_sample b c)).add b).add plus

theorem poly_time (h : Moderate f) (e : ℕ) : Moderate (fun j => timeLimit e (f j)) := by
  have cell : Moderate (fun j => cellCost (f j)) :=
    (const 256).mul ((((const 2).mul h).add (const 16)).pow 3)
  exact h.mul (cell.add ((h.add (const 1)).mul ((h.add (const 2)).pow e)))

end

/-- Two fully unrolled searches and outer prefix extraction, including
    the generators, the CNF conversion and the final advised decision. -/
theorem polynomial {A : Runner} {d e : ℕ} {r : Rates} (s : A.Spec)
    (H : SourceBounds A d) (rates : r.Poly e) :
    ∃ k : ℕ, ∀ m n : ℕ, ∀ a b c : Cl n → Literal m,
      ((decide A a b c).out = true ↔ Satisfiable a b c) ∧
      invoice r (decide A a b c).visits ≤ (m+n+2)^k := by
  obtain ⟨_,rows⟩ := H.row
  obtain ⟨C,cnf⟩ := Flexible.cnf_poly s H.budget rows
  let P := fun j => C*(j+1)^(2*degree d+2)
  have p : Moderate P := (Moderate.const C).mul
    ((Moderate.var.add (Moderate.const 1)).pow _)
  obtain ⟨k,hk⟩ := poly_time (poly_visits p d) e
  refine ⟨k,fun m n a b c => ⟨decide_iff A s a b c,?_⟩⟩
  have g : Flexible.cnfCharge A s a b c ≤ P (m+n) := (cnf m n a b c).2
  exact (invoice_bound rates (visit_limit H s a b c _ le_rfl g)).trans (hk (m+n))

#print axioms polynomial

end SharpFlow.Advice.Eliminate.Sampling.Flexible.Work

