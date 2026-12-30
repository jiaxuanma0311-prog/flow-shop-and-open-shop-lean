import GapGameWorkBuildFinal
import JointPrimeUse

namespace FinalT2.GamePaper
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open SharpFlow.Tests.Ports.Numbered
open SharpFlow.Advice.Eliminate.Prime.Search
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 5700
set_option synthInstance.maxSize 6500

section
variable {T q d : ℕ}

def digit (q : ℕ) : ℕ → ℕ → ℕ
  | n, 0 => n % q
  | n, i+1 => digit q (n / q) i

theorem digit_unique (hq : 0 < q) {n m : ℕ} (hn : n < q^d) (hm : m < q^d)
    (eq : ∀ i < d, digit q n i = digit q m i) : n = m := by
  induction d generalizing n m with
  | zero => simp only [pow_zero] at hn hm; omega
  | succ d ih =>
    rw [pow_succ] at hn hm
    have div := ih ((Nat.div_lt_iff_lt_mul hq).mpr hn)
      ((Nat.div_lt_iff_lt_mul hq).mpr hm) (fun i hi => eq (i+1) (Nat.succ_lt_succ hi))
    have low : n%q = m%q := eq 0 (by omega)
    exact (Nat.mod_add_div n q).symm.trans
      ((congrArg₂ Nat.add low (congrArg (q * ·) div)).trans (Nat.mod_add_div m q))

theorem digit_lt (hq : 0 < q) (n i : ℕ) : digit q n i < q := by
  induction i generalizing n with
  | zero => exact Nat.mod_lt _ hq
  | succ i ih => exact ih _

variable {A : Type} [Fintype A] [Fact q.Prime]

def coefficients (num : A ≃ Fin (Fintype.card A)) (q d : ℕ) (s : A) (i : Fin (d+1)) :
    ZMod q := (digit q (num s).val i.val : ℕ)

noncomputable def code (num : A ≃ Fin (Fintype.card A)) (q d : ℕ) [Fact q.Prime] (s : A) :=
  Interpolation.poly (coefficients num q d s)

theorem injective (num : A ≃ Fin (Fintype.card A))
    (size : Fintype.card A ≤ q^(d+1)) : Function.Injective (code num q d) := by
  intro s t eq
  have pos := (Fact.out : q.Prime).pos
  refine num.injective (Fin.ext (digit_unique pos ((num s).isLt.trans_le size)
    ((num t).isLt.trans_le size) ?_))
  intro i hi
  let j : Fin (d+1) := ⟨i,hi⟩
  have e : coefficients num q d s j = coefficients num q d t j := by
    rw [←Interpolation.coeff_at (coefficients num q d s) j,
      ←Interpolation.coeff_at (coefficients num q d t) j]
    exact congrArg (fun p : Polynomial (ZMod q) => p.coeff i) eq
  have v := congrArg ZMod.val e
  rw [coefficients,coefficients,ZMod.val_natCast_of_lt (digit_lt pos _ _),
    ZMod.val_natCast_of_lt (digit_lt pos _ _)] at v
  exact v

theorem interpolate (num : A ≃ Fin (Fintype.card A))
    (size : Fintype.card A ≤ q^(d+1)) (dim : d < q) :
    Function.Injective (fun s : A => fun i : Fin (d+1) =>
      (code num q d s).eval (i.val : ZMod q)) := by
  have pts : Function.Injective (fun i : Fin (d+1) => (i.val : ZMod q)) := by
    intro i j h
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt dim),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt dim)] at e
    exact Fin.ext e
  have inj := Finite.injective_iff_surjective.mpr (Interpolation.onto _ pts)
  intro s t h
  exact injective num size (congrArg Interpolation.poly (inj h))

end

section
open FlowShop.Walk
variable {U : Type} [Fintype U] {n T : ℕ}

theorem graph (H : SharpFlow.Tests.Ports.Numbered.Provider) (e : U ≃ Fin n)
    (ht : 16 ≤ T) :
    let step := walk H e (8*T)
    (∀ k, Function.Injective (fun i => step i k)) ∧
    (∀ f : U → ℝ, FlowShop.Game.avg f = 0 →
      FlowShop.Game.avg (fun i => FlowShop.Game.avg (fun k => f (step i k))^2) ≤
        1 / (T:ℝ) * FlowShop.Game.avg (fun i => f i^2)) ∧
    (compile H n (8*T)).2 ≤ (H.constant+136)*(n+8*T+1)^(H.exponent+8) := by
  intro step
  have even : Even (8*T) := Even.mul_right (⟨4,rfl⟩ : Even (8:ℕ)) _
  have big : 6 ≤ 8*T := by omega
  refine ⟨fun k => (bij H e k).injective,?_,fee H even big n⟩
  intro f zero
  have v := transport H e even big f zero
  change FlowShop.Walk.avg (fun i => (transition step f i)^2) ≤
    1 / (T:ℝ) * FlowShop.Walk.avg (fun i => f i ^ 2)
  rw [←square,←square]
  rw [Fintype.card_fin] at v
  apply (sq_le_sq₀ (by unfold l2;positivity)
    (by unfold l2;positivity)).mpr v |>.trans
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  exact le_of_eq (by field_simp;ring)

end
section
variable {u d q : ℕ}

theorem normalized (hu : 16 ≤ u) (dim : d ≤ u^8) (big : (u^8)^2 ≤ q) :
    3 / (u:ℝ)^8 + 1 / (u:ℝ)^8 + (d:ℝ)/(q:ℝ) ≤ (1 / (u:ℝ)^2)^2 := by
  have p : 0 < (u:ℝ) := by positivity
  have p8 : 0 < (u:ℝ)^8 := by positivity
  have size : ((u:ℝ)^8)^2 ≤ (q:ℝ) := by exact_mod_cast big
  have upper : (d:ℝ)/(q:ℝ) ≤ 1 / (u:ℝ)^8 := by
    have qpos := (pow_pos p8 2).trans_le size
    refine (div_le_div_of_nonneg_right (show (d:ℝ) ≤ (u:ℝ)^8 by exact_mod_cast dim) qpos.le).trans ?_
    rw [div_le_div_iff₀ qpos p8,one_mul,←sq]
    exact size
  refine le_trans (add_le_add le_rfl upper) ?_
  rw [←add_div,←add_div,div_pow,one_pow,←pow_mul,show 2 * 2 = 4 by rfl]
  have h : 3+1+(1:ℝ) ≤ (u:ℝ)^4 := by
    norm_num
    exact_mod_cast ((show 5 ≤ u by omega).trans (Nat.le_self_pow (by decide) _))
  refine le_trans (div_le_div_of_nonneg_right h p8.le) (le_of_eq ?_)
  field_simp
  ring

variable {V A R J Z : Type} [Fintype A] [Nonempty A] [Fintype R] [Nonempty R]
  [Fintype J] [Nonempty J] [Fintype Z] {M : Bundle} {φ : (V → Bool) → Bool}
  (D : M.game.Decoder R J A Z) (num : A ≃ Fin (Fintype.card A))
  [Fact q.Prime] (H : SharpFlow.Tests.Ports.Numbered.Provider)

noncomputable abbrev step (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (E : Index (J × M.E × R)) (u : ℕ) (y : Z) :=
  walk H (E.fibre D.compose.right y).rank (8*(u^8))

theorem reduction (E : Index (J × M.E × R)) (hu : 16 ≤ u)
    (lower : (u^8)^2 ≤ q) (upper : q < 2*(u^8)^2)
    (dim : d ≤ u^8) (sz : Fintype.card A ≤ q^(d+1))
    (old : M.game.Separation φ (u^8)) (good : D.PerfectDecode) (dec : D.Robust (u^8)) :
    letI : Nonempty (Fin (8*(u^8))) := ⟨⟨0,by positivity⟩⟩
    let G := D.compose.reduced (step D H E u) (code num q d)
    G.Separation φ u ∧
    (∀ y, Fintype.card (G.Incoming y) = 8*(u^8)) ∧
    (∀ x, Fintype.card {e // G.left e = x} ≤
      8*(u^8) * (q * (Fintype.card J * Fintype.card (M.game.Incoming x.2)))) ∧
    (8*(u^8) ≤ u^24 ∧ q ≤ u^24 ∧ 8*(u^8)*q ≤ u^25) := by
  letI : Nonempty (Fin (8*(u^8))) := ⟨⟨0,by positivity⟩⟩
  have ht : 16 ≤ u^8 := hu.trans (Nat.le_self_pow (by decide) _)
  let move := step D H E u
  have cert (y : Z) := graph H (E.fibre D.compose.right y).rank ht
  have perm (y : Z) (k) : Function.Injective (fun z => move y z k) := (cert y).1 k
  have spec (y : Z) := second_moment (move y) (perm y)
    (1 / (↑(u^8):ℝ)) (by positivity) (cert y).2.1
  refine ⟨⟨fun yes => D.compose.reduced_perfect _ _ (D.complete good (old.1 yes)),?_⟩,
    fun y => ?_,fun x => ?_,?_⟩
  · intro no a b
    have decode := D.sound (by positivity : 0 < u^8) (old.2 no) dec
    have h := D.compose.reduced_sound move (code num q d) decode (by positivity)
      spec (injective num sz) (fun w => Interpolation.small (coefficients num q d w)) a b
    rw [Nat.cast_pow,cardR,ZMod.card] at h
    exact le_of_sq_le_sq (h.trans (normalized hu dim lower)) (by positivity)
  · exact card_irrel.trans ((M.game.new_right_degree D move (code num q d) y).trans
      (Fintype.card_fin _))
  · have h := M.game.new_left_degree D move (code num q d) perm x
    rw [Fintype.card_fin,ZMod.card] at h
    exact h
  · have f : 8*(u^8)*q ≤ u^25 := by
      refine (Nat.mul_le_mul_left _ upper.le).trans ?_
      rw [show 8 * u^8 * (2 * (u^8)^2) = 16 * u^24 by ring,pow_succ' u 24]
      exact Nat.mul_le_mul_right _ hu
    have h : u^24 = u^8 * (u^8)^2 := by ring
    rw [h]
    refine ⟨?_,?_,f⟩
    · rw [mul_comm 8]
      exact Nat.mul_le_mul_left _ ((show 8 ≤ u^8 by omega).trans (Nat.le_self_pow (by decide) _))
    exact upper.le.trans (Nat.mul_le_mul_right _ (by omega))

end

section
open Build
variable {u a : ℕ} {p : Parameters} {M : Bundle} {V : Type} {φ : (V → Bool) → Bool}

/-- Instantiate the one-round calculation with the ordered local
    decoder, the actual forward matching tables, and the least prime
    found by trial division at the square of the old scale. -/
theorem one_round (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (ext : Work.Provider p) (s : Source M (u^8) a)
    (ok : p.Fits a) (large : minimum p a ≤ u)
    (old : M.game.Separation φ (u^8))
    (degreeBounds : ∀ y, Fintype.card (M.game.Incoming y) ≤ (u^8)^24) :
    ∃ (G : Bundle) (q : ℕ), q.Prime ∧ (u^8)^2 ≤ q ∧ q < 2*(u^8)^2 ∧
      q = (SharpFlow.Advice.Eliminate.Prime.Search.select ((u^8)^2)).1 ∧
      (SharpFlow.Advice.Eliminate.Prime.Search.select ((u^8)^2)).2 ≤ 40*((u^8)^2+1)^2 ∧
      G.game.Separation φ u ∧ (∀ y, Fintype.card (G.game.Incoming y) = 8*(u^8)) ∧
      Fintype.card G.S = q ∧ Fintype.card G.S ≤ u^24 ∧
      (∀ x, Fintype.card (Tight.Old G x) ≤ u^(30*a)) := by
  letI := s.eqX
  letI := s.eqI
  letI := s.eqE
  let hu := (available large).1
  let ht := (available large).2.1
  let D := atScale ext ok large s.state.P
  let b : Data s.state := Mask.data s.masks s.letters s.eqS
  let L := b.pack D ht ok.1
  let d := exponent a p.A
  have high : d+4 ≤ u := by
    have h : 8*exponent a p.A+4 ≤ u := (le_max_right _ _).trans
      ((le_max_right _ _).trans large)
    unfold d
    omega
  let q := (SharpFlow.Advice.Eliminate.Prime.Search.select ((u^8)^2)).1
  obtain ⟨pr,lo,hi,price⟩ := SharpFlow.Advice.Eliminate.Prime.Search.field ((u^8)^2)
    (by have := Nat.le_self_pow (by decide : 2 ≠ 0) (u^8); omega)
  letI : Fact q.Prime := ⟨pr⟩
  letI : Nonempty s.state.P.I := ⟨s.state.P.net.o⟩
  letI : Nonempty (Fin (8*(u^8))) := ⟨⟨0,by positivity⟩⟩
  let E := D.query.prod (s.state.order.E.prod (s.state.I.prod D.seed))
  have sz : Fintype.card D.D.S ≤ q^(d+1) := by
    refine (Bundle.Apply.width (p:=p) ht D.D.alphabet).trans ?_
    exact Nat.pow_le_pow_left ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans lo) _
  have dim : d ≤ u^8 :=
    (show d ≤ u by omega).trans (Nat.le_self_pow (by decide) _)
  have full := s.state.P.toCompact.glue L.decoder (fun z => z.val.1) (fun _ _ _ => rfl) L.perfect
  have sound := s.state.P.toCompact.transfer L.decoder L.sound
  obtain ⟨gap,right,left,_,small,factor⟩ :=
    reduction L.decoder D.number H E hu lo hi dim sz old full sound
  let G : Bundle :=
    { E := Fin (8*(u^8)) × ZMod q × D.D.J × M.E × (s.state.P.I × D.D.R)
      X := (s.state.P.I × D.D.R) × M.Y
      Y := (D.D.J × M.E × (s.state.P.I × D.D.R)) × ZMod q
      S := ZMod q
      L := (M.E → D.D.J → D.D.S) × M.S
      game := L.decoder.compose.reduced (step L.decoder H E u) (code D.number q d) }
  refine ⟨G,q,pr,lo,hi,rfl,price,gap,fun y => card_irrel.trans (right y),
    ZMod.card q,(ZMod.card q).le.trans small,?_⟩
  intro x
  refine card_irrel.le.trans ((left x).trans ?_)
  rw [←Nat.mul_assoc]
  have query := shrink ok.1 ht D.D.queries
  have restriction := Nat.pow_le_pow_right (by omega : 0 < u^8)
    (Nat.sub_le a 3)
  have big := Nat.mul_le_mul factor (Nat.mul_le_mul (query.trans restriction)
    (degreeBounds x.2))
  rw [←pow_mul u 8 a,←pow_mul u 8 24,←pow_add,←pow_add] at big
  exact big.trans (Nat.pow_le_pow_right (by omega) (by have := ok.1;omega))

end

#print axioms one_round
#print axioms interpolate
#print axioms graph
#print axioms reduction
end FinalT2.GamePaper



