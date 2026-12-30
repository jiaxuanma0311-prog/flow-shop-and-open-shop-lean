import PadSATNative

namespace SharpFlow.Advice.Eliminate.Wiring.Padding.SAT
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers SearchPoly Sampling.Flexible.Tagged
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000


/-- The running prefix is extended in increasing variable order. k is
    the number of unfixed bits *after* testing a zero. -/
def prefixAt (q : Bits → ℕ → Bool) (N : ℕ) : ℕ → Bits
  | 0 => []
  | j+1 =>
    let v := prefixAt q N j
    v ++ [!q (v ++ [false]) (N-(j+1))]

theorem length_at (q : Bits → ℕ → Bool) (N j : ℕ) : (prefixAt q N j).length = j := by
  induction j with
  | zero => rfl
  | succ j h => simp [prefixAt,h]

theorem final_at (q : Bits → ℕ → Bool) (N : ℕ) :
    prefixAt q N N = recover q [] N := by
  have go (j : ℕ) (le : j ≤ N) :
      recover q (prefixAt q N j) (N-j) = recover q [] N := by
    induction j with
    | zero => rfl
    | succ j h =>
      have a := h (by omega)
      rw [show N-j=N-(j+1)+1 by omega,recover] at a
      rw [prefixAt]
      cases e : q (prefixAt q N j ++ [false]) (N-(j+1)) <;> simpa only [e,
        Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using a
  simpa only [Nat.sub_self,recover] using go N le_rfl

def trial (f : Bits → Bool) (xs : List Clause) (t : List Bits) :=
  (F xs).sat [] (recover (ask f (F xs) [] t) [] (n xs))

theorem decide_eq (f : Bits → Bool) (xs : List Clause) :
    decideSAT f (F xs) [] (n xs) = (tuples (widths (Q xs))).any (trial f xs) := by
  simp only [decideSAT,search,Q,List.any_map,List.length_nil,trial,Function.comp_def]
  rfl

theorem correct_trials {f : Bits → Bool} (spec : covers f) (xs : List Clause) :
    (tuples (widths (Q xs))).any (trial f xs) = true ↔ Uniform.SAT xs := by
  rw [← decide_eq,correct spec]

private theorem bits_cost (v : Bits) : (bits v).mass = v.length + v.length + 1 := by
  induction v with
  | nil => rfl
  | cons _ _ h =>
    simp only [bits,codeList,List.map_cons,seq,W.mass,List.length_cons] at *
    omega

variable {D : Class} {m : Native D} {M : Machine D}
    {X : Type} {c : X → W} {l : X → List Clause} {t : X → List Bits}
    {f : Bits → Bool} {p : W → W}

private theorem snoc {s : X → Bits} {d : X → Bool}
    (hs : Can M c (fun i => bits (s i))) (hd : Can M c (fun i => W.bit (d i))) :
    Can M c (fun i => bits (s i ++ [d i])) := by
  have single : Can M c (fun i => codeList W.bit [d i]) :=
    hd.pair (Can.const M c .nil)
  exact hs.append single

theorem run_can (fast : M.poly p) (spec : ∀ r, (p (bits r)).ok = f r)
    (hl : Can M c (fun i => formula (l i)))
    (ht : Can M c (fun i => codeList bits (t i))) :
    Can M c (fun i => bits (recover (ask f (F (l i)) [] (t i)) [] (n (l i)))) := by
  let q := fun i => ask f (F (l i)) [] (t i)
  let N := fun i => n (l i)
  let state := fun i j => bits (prefixAt (q i) (N i) j)
  have a := (n_can M).reindex l hl
  have b := (n_budget M).reindex l hl
  simp only [←final_at]
  apply Can.loop state a b ((b.add b).add (Bound.const M c 1))
  · intro i j le
    simp only [state,bits_cost,length_at]
    omega
  · exact Can.const M c (bits [])
  · let ctx := Step.ctx (n:=N) c state
    have now : Can M ctx (fun i => bits (prefixAt (q i.x) (N i.x) i.k)) :=
      Can.prev M c N state
    have v := now.append (ys:=fun _ => [false]) (Can.const M ctx (bits [false]))
    have k := (a.weaken N state).sub ((Can.index M c N state).add (Can.nat M ctx 1))
    have bk : Bound M ctx (fun i => N i.x - (i.k+1)) :=
      (b.weaken N state).mono (fun _ => Nat.sub_le _ _)
    have raw := tagged_can (hl.weaken N state) (ht.weaken N state) v k bk
    have decision : Can M ctx (fun i => W.bit (q i.x
        (prefixAt (q i.x) (N i.x) i.k ++ [false]) (N i.x-(i.k+1)))) := by
      apply (raw.comp fast).ok.congr
      intro i
      rw [spec]
      rfl
    have stepCan := snoc now decision.neg
    apply stepCan.congr
    intro i
    simp only [state,prefixAt,bits]

theorem trial_can (fast : M.poly p) (spec : ∀ r, (p (bits r)).ok = f r)
    (hl : Can M c (fun i => formula (l i)))
    (ht : Can M c (fun i => codeList bits (t i))) :
    Can M c (fun i => W.bit (trial f (l i) (t i))) :=
  sat_can (A:=fun i => F (l i)) (x:=fun _ => []) ((F_can M).reindex l hl)
    (Can.const M c (bits [])) (run_can fast spec hl ht)

/-- One standard polynomial program tests every assignment-search tuple.
    Its correctness as an evaluation is unconditional, even for bad advice.
    Only the outer enumeration in correct_trials is quasipolynomial. -/
theorem native_trial (ops : Strings m) (fast : m.standard.poly p)
    (spec : ∀ r, (p (bits r)).ok = f r) :
    ∃ g, m.standard.poly g ∧ ∀ xs t,
      g (.pair (formula xs) (codeList bits t)) = .bit (trial f xs t) := by
  let ptr := fun i : List Clause × List Bits => W.pair (formula i.1) (codeList bits i.2)
  have id := Can.input ops.machine ptr
  obtain ⟨g,hg,eq⟩ := trial_can (M:=ops.machine) (c:=ptr) (p:=p)
    (l:=Prod.fst) (t:=Prod.snd) fast spec id.fst id.snd
  exact ⟨g,hg,fun xs t => eq (xs,t)⟩

#print axioms correct_trials
#print axioms native_trial

end SharpFlow.Advice.Eliminate.Wiring.Padding.SAT

