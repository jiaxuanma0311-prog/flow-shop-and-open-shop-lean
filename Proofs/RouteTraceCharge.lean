import RouteLink
import RouteLetterCost

namespace SharpFlow.Indexed
variable {A K : Type} [Field K] [DecidableEq K] (d : Indexed A K)

/-- Per-letter cost, using the scalar counter returned by the actual
    array traversal, plus the gate scans and walk steps from the model. -/
def atLetter (N J P j i k : ℕ) :=
  let q := d.layout.coords.length
  Elimination.slots N + (d.rows j i).length*q*(4*J+16) +
    (d.signal j i k).charge + (i+k+P+4*q+16)

theorem atLetter_eq (ok : d.layout.Correct) (N J P j i k : ℕ) :
    d.atLetter N J P j i k = Elimination.letter N J P i k d.layout.coords (d.rows j i) := by
  simp only [atLetter,signal,Elimination.Layout.applyRows_spec _ ok,Elimination.letter]

def trace {n P : ℕ} (h : d.Valid n P) (N J : ℕ) :=
  (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range P, ∑ k ∈ Finset.range P,
    d.atLetter N J P j i k) +
    64*((d.prepare h).roster.length + (d.matrix h).2 + (d.matrix h).1.flatten.length)

theorem trace_spec {n P : ℕ} {a : Choices n P} (ok : d.layout.Correct)
    (h : d.Describes a) (N J : ℕ) :
    d.trace h.valid N J =
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range P, ∑ k ∈ Finset.range P,
      Elimination.letter N J P i k d.layout.coords (d.rows j i)) +
      64*(a.roster.length + a.emit.2 + a.emit.1.flatten.length) := by
  simp only [trace,atLetter_eq _ ok,h.agree,h.output]
end SharpFlow.Indexed
