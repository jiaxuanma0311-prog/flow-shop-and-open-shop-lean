import UniformWorkSetup
namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D}

open FlowShop.Game.Projection.Bundle.Apply SharpFlow.Tests.Ports.Numbered
open Traversal Sampling.Flexible.Tagged FlowShop.CurrentPaths
open Literature Closing Closing.FromSAT Closing.Codec Wiring
noncomputable section
set_option exponentiation.threshold 6000

variable {p : Parameters} {a z d L : ℕ}
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {U : Work.Provider p} (Q : Work.Build.Tables U)
    (ds : DS14) (ok : p.Fits a) (hz : 1024*a ≤ z)


namespace PartialRun

/-- A bit terminates the computation. A pair stores the entire prepared
input for one remaining computation. The first alternative is independent
of every solver, including on malformed requests. -/
def Reports (L : Nat) (out : W) (ans : Nat → Quote.Solver → Bool) :=
  (∀ d R, out = W.bit (ans d R)) ∨
  ∃ b : Request p a z L, cutoff p a z L < b.raw.length ∧
    out = b.prepared H Q ds ok hz ∧ ∀ d R, ans d R = (b.result H Q ds ok hz d R).1

private theorem one_step (B : Nat) (go : W → W) (x t : Bits) :
    gateProgram B go (.pair (.nat x.length) (bits (x++t))) =
    match (Sampling.Flexible.Tagged.stage B x.length x t).1 with
    | .inl y => W.bit y
    | .inr b => go (.pair (bits x) (encData b.view)) := by
  simp only [gateProgram,splitInput,W.fst,W.snd,W.num,bits_take,bits_back,bits_length,
    List.take_left,Sampling.Flexible.Tagged.stage,↓reduceIte,Reader.gate]
  cases h : Reader.result (Reader.scan (x ++ t)).state with
  | none => rfl
  | some b =>
    change route B go (.pair (.pair (bits x) (.nat (x++t).length)) (encData b.view)) = _
    simp only [route,W.snd,W.fst,bits_length,W.num,encData,reduceCtorEq,↓reduceIte]
    have eq : (x++t).length - b.view.w.length = Reader.cut (x++t) b := by
      simp only [Reader.cut,Reader.Parsed.view,Array.length_toList]
    rw [eq]
    by_cases c : Reader.cut (x++t) b = x.length
    · rw [if_pos c,if_pos c]
      by_cases sh : x.length ≤ B
      · rw [if_pos sh,if_pos sh]
        have l := (Reader.cut_correct h).2.1
        rw [c,List.take_left] at l
        exact (congrArg (fun r => finiteLookup B (bits r)) l).trans
          (finite_value B b (by rwa [←l]))
      · rw [if_neg sh,if_neg sh]
    · rw [if_neg c,if_neg c]

private theorem branch_eq (d : ℕ) (R : Quote.Solver)
    (b : Reader.Parsed) (i : ℕ)
    (h : cutoff p a z L < b.requestBits.length ∧ i = Prime.Search.rowIndex b.requestBits.length ∧
      b.view.w.length = CheckWork.numX i) :
    Wiring.branch H Q ds ok hz d L R i b =
      Request.result H Q ds ok hz
        (L:=L) ⟨b.view,i,above h.1 (h.2.1.trans (Prime.Search.query _).2.1),h.2.2⟩ d R := by
  unfold Wiring.branch
  dsimp only
  unfold Reader.Parsed.requestBits at h
  exact dif_pos h

private theorem by_stage (u : (Bool ⊕ Reader.Parsed) × ℕ)
    (fn : Nat → Quote.Solver → Reader.Parsed → Bool × ℕ)
    (output : Reader.Parsed → W)
    (matchLarge : ∀ b, u.1 = .inr b →
      ∃ a' : Request p a z L, cutoff p a z L < a'.raw.length ∧
        output b = a'.prepared H Q ds ok hz ∧
        ∀ d R, fn d R b = a'.result H Q ds ok hz d R) :
    Reports H Q ds ok hz L (match u.1 with
      | .inl y => W.bit y
      | .inr b => output b) (fun d R => (Wiring.select (fn d R) u).1) := by
  unfold Wiring.select
  cases he : u.1 with
  | inl y => exact Or.inl fun _ _ => rfl
  | inr b =>
    obtain ⟨v,hv,out,eq⟩ := matchLarge b he
    refine Or.inr ⟨v,hv,out,fun d R => ?_⟩
    dsimp only
    exact congrArg Prod.fst (eq d R)

private theorem row_value {go : W → W}
    (run : ∀ b : Request p a z L, go b.input = b.prepared H Q ds ok hz)
    (x t : Bits) (len : t.length = CheckWork.numX (Prime.Search.rowIndex x.length)) :
    Reports H Q ds ok hz L
      (gateProgram (cutoff p a z L) go (.pair (.nat x.length) (bits (x++t))))
      (fun d R => (decideRow H Q ds ok hz d L R x.length x t).1) := by
  rw [one_step]
  refine by_stage H Q ds ok hz
    (Sampling.Flexible.Tagged.stage (cutoff p a z L) x.length x t)
    (fun d R => Wiring.branch H Q ds ok hz d L R (Prime.Search.rowIndex x.length))
    (fun b => go (.pair (bits x) (encData b.view))) ?_
  · intro b eq
    obtain ⟨gt,_,parsed,adv⟩ := stage_transfer eq
    have e : b.requestBits = x := parsed
    have h : cutoff p a z L < b.requestBits.length ∧
        Prime.Search.rowIndex x.length = Prime.Search.rowIndex b.requestBits.length ∧
        b.view.w.length = CheckWork.numX (Prime.Search.rowIndex x.length) :=
      ⟨by rwa [e],by rw [e],by rwa [adv]⟩
    let u : Request p a z L := ⟨b.view,_,above h.1 (h.2.1.trans (Prime.Search.query _).2.1),h.2.2⟩
    refine ⟨u,h.1,?_,fun d R => ?_⟩
    · have a := run u
      change go (.pair (bits b.requestBits) (encData b.view)) = _ at a
      rw [e] at a
      exact a
    · exact branch_eq H Q ds ok hz d R b _ h


/-- No hypothesis on a graph, decoder or scheduling program is needed.
All dimensions and candidate-table rows in the suspended record are
computed by this one program before returning it. -/
theorem prepare_or_answer (h : CheckOps m) (L : ℕ) :
    ∃ g, m.poly g ∧ ∀ x, Reports H Q ds ok hz L (g (bits x))
      (fun d R => (paidAction H Q ds ok hz d L R x).1) := by
  obtain ⟨make,mk,eq⟩ := Request.prepare_program (L:=L) H Q ds ok hz h
  have gate := gate_poly h (cutoff p a z L) mk
  obtain ⟨prog,hp,act⟩ := header_program (body_poly h gate)
  refine ⟨prog,hp,?_⟩
  intro x
  simp only [paid_eq,Wiring.action]
  cases x with
  | nil => exact Or.inl fun _ _ => act []
  | cons b ys =>
    simp only [act,dispatch]
    cases hc : Codec.count ys with
    | none => exact Or.inl fun _ _ => rfl
    | some pair =>
      obtain ⟨n,y⟩ := pair
      have available := unary_available hc
      rw [bits_length] at available
      cases b with
      | true =>
        simp only [body,W.fst,W.snd,W.ok,available,↓reduceIte,verifyPayload,bits_length,
          List.map_take,List.map_drop,bits_back,format]
        split <;> exact Or.inl fun _ _ => rfl
      | false =>
        simp only [body,W.fst,W.snd,W.ok,available,Bool.false_eq_true,↓reduceIte,decidePayload,
          bits_length,format]
        split
        · rename_i l
          have short : (y.take n).length = n := by rw [List.length_take,l];omega
          have t : (y.drop n).length = CheckWork.numX (Prime.Search.rowIndex (y.take n).length) :=
            by rw [List.length_drop,l,short]; omega
          have out := row_value H Q ds ok hz eq (y.take n) (y.drop n) t
          rwa [short,List.take_append_drop] at out
        · exact Or.inl fun _ _ => rfl

#print axioms prepare_or_answer
end PartialRun
end
end SharpFlow.Advice.Eliminate.UniformWork
