import PadSATFinal
import UniformWorkDispatch

namespace FinalT2.GameInput
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers
open FlowShop.Game.Projection
open SharpFlow.Advice SharpFlow.Advice.Eliminate UniformWork
open SearchPoly
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 7000

def padding (cutoff : ℕ) : List Clause :=
  List.replicate (2^(cutoff+4)) (.two (0,false) (0,true))

def padded (cutoff : ℕ) (xs : List Clause) := xs ++ padding cutoff

def data (cutoff : ℕ) (xs : List Clause) : Closing.Codec.Data :=
  ⟨Wiring.Padding.SAT.F (padded cutoff xs),[],[],Wiring.Padding.SAT.n (padded cutoff xs),[]⟩

def word (cutoff : ℕ) (xs : List Clause) : Bits := CNF.word (padded cutoff xs)

theorem padded_iff (cutoff : ℕ) (xs : List Clause) : SAT (padded cutoff xs) ↔ SAT xs := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, fun c hc => h c (List.mem_append_left _ hc)⟩
  · rintro ⟨x,h⟩
    refine ⟨x,fun c hc => ?_⟩
    rcases List.mem_append.mp hc with s|s
    · exact h c s
    have e := (List.mem_replicate.mp s).2
    subst c
    simp [Uniform.valid,holds]
    tauto

theorem correct (cutoff : ℕ) (xs : List Clause) :
    let d := data cutoff xs
    Sat (predicate d.F d.x d.v d.k) ↔ SAT xs := by
  dsimp only [data]
  rw [predicate_iff]
  simpa only [List.nil_append] using
    (Wiring.Padding.SAT.correct_raw (padded cutoff xs)).trans (padded_iff cutoff xs)

theorem large (cutoff : ℕ) (xs : List Clause) :
    2^(cutoff+4) < (word cutoff xs).length := by
  have le (ys : List Clause) : ys.length ≤ countRows ys := by
    unfold countRows
    induction ys with
    | nil => exact le_rfl
    | cons y ys ih =>
      have ge : 1 ≤ (triples y).length := by cases y <;> simp [triples]
      rw [List.flatMap_cons,List.length_cons,List.length_append]
      omega
  have h := le (padded cutoff xs)
  rw [show (padded cutoff xs).length = xs.length + 2^(cutoff+4) by
    simp [padded,padding]] at h
  have s := Compact.vars (data cutoff xs).F [] [] (data cutoff xs).k
  rw [Fintype.card_fin] at s
  change 2^(cutoff+4) < ((data cutoff xs).F.input [] [] (data cutoff xs).k).length
  apply lt_of_lt_of_le _ s
  change 2^(cutoff+4) < Wiring.Padding.SAT.n (padded cutoff xs) + 1
  unfold Wiring.Padding.SAT.n CNF.vars width
  omega

theorem size (cutoff : ℕ) (xs : List Clause) :
    (word cutoff xs).length ≤ 16014*(2*(xs.length + 2^(cutoff+4))+1)^2 := by
  have v := Wiring.Padding.SAT.Q_bound (padded cutoff xs)
  rw [Wiring.Padding.SAT.Q_eq, show (padded cutoff xs).length = xs.length + 2^(cutoff+4)
    by simp [padded,padding]] at v
  exact (Nat.le_add_right _ _).trans v

theorem prime (cutoff : ℕ) (xs : List Clause) :
    let n := (word cutoff xs).length
    let P := Prime.row n+2
    Nat.Prime P ∧ cutoff ≤ P ∧ P ≤ n ∧ n ≤ 2^P :=
  Prime.scale (large cutoff xs)

variable {D : Class} {m : Native D}

theorem native (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass)) (cutoff : ℕ) :
    ∃ p, m.poly p ∧ ∀ xs, p (formula xs) = bits (word cutoff xs) := by
  let M := (Wiring.Padding.SAT.strings_of_check ops measure).machine
  have h : Can M formula (fun xs => formula (padded cutoff xs)) :=
    (Can.input M formula).append (Can.const _ _ (formula (padding cutoff)))
  exact (CNF.word_native M).reindex (padded cutoff) h

theorem input (ops : CheckOps m) (measure : m.poly (fun x => W.nat x.mass)) (cutoff : ℕ) :
    ∃ p, m.poly p ∧ ∀ xs, p (formula xs) = .pair
      (seq ((List.range (Prime.row (word cutoff xs).length+2)).map W.nat))
      (bits (word cutoff xs)) := by
  obtain ⟨f,hf,eq⟩ := native ops measure cutoff
  obtain ⟨v,hv,len⟩ := row_program ops hf
  refine ⟨_, m.pair (m.tabs hv 1 2) hf, fun xs => ?_⟩
  simp only [len, (Prime.Search.query _).2.1, eq, one_mul, bits, codeList_read, List.length_map]

#print axioms input
#print axioms correct
#print axioms prime
#print axioms native

end FinalT2.GameInput


