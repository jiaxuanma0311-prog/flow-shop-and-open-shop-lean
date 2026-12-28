import GapGameScales

namespace FlowShop.Game.Projection

open Classical
noncomputable section

/-- Finite games may change all five types at each composition step. -/
structure Bundle where
  E : Type
  X : Type
  Y : Type
  L : Type
  S : Type
  [fe : Fintype E]
  [fx : Fintype X]
  [fy : Fintype Y]
  [fs : Fintype S]
  [ne : Nonempty E]
  [ns : Nonempty S]
  game : Projection E X Y L S

attribute [instance] Bundle.fe Bundle.fx Bundle.fy Bundle.fs Bundle.ne Bundle.ns

namespace Bundle

variable {V : Type} [Fintype V] [Nonempty V]

def base (φ : (V → Bool) → Bool) : Bundle where
  E := V
  X := Unit
  Y := V
  L := V → Bool
  S := Bool
  game := initial φ

/-- The local data to be supplied at a single scale. All soundness
    conclusions are absent. The field size and symbol capacity are explicit. -/
structure Input (M : Bundle) (u b h : ℕ) where
  R : Type
  J : Type
  A : Type
  Z : Type
  [fr : Fintype R]
  [fj : Fintype J]
  [fa : Fintype A]
  [fz : Fintype Z]
  [nr : Nonempty R]
  [nj : Nonempty J]
  [na : Nonempty A]
  D : M.game.Decoder R J A Z
  good : D.PerfectDecode
  dec : D.Robust (u^8)
  step : ∀ y, D.compose.Incoming y → Port u → D.compose.Incoming y
  perm : ∀ y r, Function.Injective (fun i => step y i r)
  gap : ∀ y (f : D.compose.Incoming y → ℝ), avg f = 0 →
      avg (fun i => avg (fun r => f (step y i r)) ^ 2) ≤
        1 / ((u:ℝ)^8)^2 * avg (fun i => f i ^2)
  d : ℕ
  ds : d + 4 ≤ u ^ 4
  size : Fintype.card A ≤ (u^8)^(d+1)
  queries : Fintype.card J ≤ (u^8)^b
  seeds : Fintype.card R ≤ u^h
  q : ℕ
  [prime : Fact q.Prime]
  pr : u^8 ≤ q
  limit : q < 2*u^8
  digits : A ↪ (Fin (d+1) → ZMod q)

attribute [instance] Input.fr Input.fj Input.fa Input.fz Input.nr Input.nj Input.na Input.prime

variable {M : Bundle} {top u b h : ℕ}

def Input.coding (r : M.Input u b h) (hu : 16 ≤ u) :
    Interpolation.Codebook r.A (ZMod r.q) r.d :=
  Interpolation.build r.digits ((show r.d < u ^ 4 by have := r.ds; omega).trans_le
    ((Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 4 ≤ 8)).trans r.pr))

def Input.next (r : M.Input u b h) (hu : 16 ≤ u) : Bundle :=
  letI : Nonempty (Port u) := ⟨⟨0,by positivity⟩⟩
  { E := Port u × ZMod r.q × r.J × M.E × r.R
    X := r.R × M.Y
    Y := (r.J × M.E × r.R) × ZMod r.q
    L := (M.E → r.J → r.A) × M.S
    S := ZMod r.q
    game := r.D.compose.reduced r.step (r.coding hu).code }

/-- The predicate Ready can record the circuit description invariant needed
    for the external local decoder. Neither the repeated game nor any
    hard instance is supplied to this iteration. -/
def LocalConstruction (Ready : Bundle → ℕ → Prop) (b h : ℕ) :=
  ∀ (M : Bundle) (u : ℕ) (hu : 16 ≤ u),
    Ready M (u^8) → M.game.LocalSizes (u^8) b →
    ∃ r : M.Input u b h, Ready (r.next hu) u

omit [Nonempty V] in
theorem descend {Ready : Bundle → ℕ → Prop} (make : LocalConstruction Ready b h)
    {φ : (V → Bool) → Bool} (exp : 25 + 8*b ≤ 6*h) (hu : 16 ≤ u)
    (n : ℕ)
    (init : Ready M (u^(8^n))) (old : Bounded φ M.game top (u^(8^n)) b h) :
    ∃ out : Bundle, Ready out u ∧ Bounded φ out.game top u b h := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at init old
    exact ⟨M,init,old⟩
  | succ n ih =>
    have hu' : 16 ≤ u^8 := hu.trans (Nat.le_self_pow (by decide) _)
    rw [pow_succ',pow_mul] at init old
    obtain ⟨mid,ready,done⟩ := ih hu' init old
    obtain ⟨r,next⟩ := make mid u hu ready done.sizes
    have g := done.reduce r.D r.good r.dec r.step r.perm r.gap hu r.ds
      (r.coding hu) r.queries r.seeds exp r.pr r.limit
    exact ⟨r.next hu,next,g⟩

variable {N P z : ℕ} [Fact P.Prime]

/-- A local verifier with explicit sizes. Its index set contains the local
    transcript, not the copies used in the parallel game. -/
structure Verifier (M : Bundle) (P u b : ℕ) [Fact P.Prime] where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  wires : M.game.LocalWires (ZMod P) I J
  tape : Fintype.card I ≤ (u^(32*b))^2
  index : Fintype.card J ≤ u^(32*b)

attribute [instance] Verifier.fi Verifier.fj

/-- SAT to uniform linear tests, parameterized by the external local
    construction, verifier presentation and repetition theorem. -/
theorem sat_to_tests (φ : (V → Bool) → Bool)
    (hb : 10 ≤ b) (exp : 25 + 8*b ≤ 6*h)
    (hz : 1024*b ≤ z) (large : 8^z ≤ P) (hp : P ≤ N) (hv : Fintype.card V ≤ N)
    {Ready : Bundle → ℕ → Prop}
    (initial_ready : ∀ t, N ≤ t → Ready (base φ) t)
    (make : LocalConstruction Ready b h)
    (finish : ∀ (M : Bundle) (u : ℕ), Ready M u → M.game.LocalSizes u b →
       Nonempty (M.Verifier P u b))
    (ds : ∀ M : Bundle, M.game.RepetitionAt z) :
    ∃ (w : ℕ) (M : Bundle) (B : M.Verifier P (2*w) b),
      ((2*w)^(32*b))^16 ≤ P ∧ Fintype.card (Fin (4*z) → M.E) ≤ N^((1+8*h)*(4*z)) ∧
      (((∃ x, ∀ l, ¬ M.game.valid x l) ∧ ¬ Sat φ) ∨
      ∃ p : M.game.Ports ((2*w)^(32*b)),
        (Sat φ → LocalWires.Coherent (M.game.parallel (4*z)) (ZMod P)
          none (B.wires.circuit ((2*w)^(32*b))) (B.wires.index p)) ∧
        (¬ Sat φ → LocalWires.PassBound P (M.game.parallel (4*z))
          none (B.wires.circuit ((2*w)^(32*b))) (B.wires.index p))) := by
  obtain ⟨w,hw,_,hu,size⟩ := choose_scale hb hz large
  have hN : 2*w ≤ N := calc
    2*w ≤ (2*w)^(32*b) := Nat.le_self_pow (by omega) _
    _ ≤ ((2*w)^(32*b))^16 := Nat.le_self_pow (by decide) _
    _ ≤ N := size.trans hp
  obtain ⟨k,hk,topSize⟩ := largest_scale (by omega : 2 ≤ 2*w) hN
  obtain ⟨M,rdy,c⟩ := descend make exp hu k (initial_ready _ hk)
    (Bounded.start φ (by omega) hb (hv.trans hk))
  obtain ⟨B⟩ := finish M _ rdy c.sizes
  exact ⟨w,M,B,size,c.repeated_edges z topSize hv,c.to_tests B.wires hw (ds M)⟩

#print axioms descend
#print axioms sat_to_tests
end Bundle

end
end FlowShop.Game.Projection
