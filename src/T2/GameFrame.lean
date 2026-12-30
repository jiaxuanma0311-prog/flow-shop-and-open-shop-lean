import T2.GameCarry
import T2.GameSquared
import T2.GameLocal
namespace FinalT2.GamePaper.Squared
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work Build
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 10500
set_option exponentiation.threshold 5000

variable {V : Type} [Fintype V] {φ : (V → Bool) → Bool}
    {a h top u U T : ℕ} {p : Parameters}

structure Frame (φ : (V → Bool) → Bool) (top a h t : ℕ) where
  M : Bundle
  src : Source M t a
  gap : Strong φ M t
  sizes : M.game.LocalSizes t a
  edges : Fintype.card M.E * t^h ≤ Fintype.card V * top^h

theorem growth {E P R J : Type} [Fintype E] [Fintype P] [Fintype R] [Fintype J]
    {q : ℕ} [Fact q.Prime] (hu : 16 ≤ U)
    (old : Fintype.card E * (U^8)^h ≤ Fintype.card V * top^h)
    (queries : Fintype.card J ≤ (U^8)^a)
    (factor : Fintype.card P * Fintype.card (ZMod q) ≤ U^25)
    (seeds : Fintype.card R ≤ U^h) (exp : 25+8*a ≤ 6*h) :
    Fintype.card (P × ZMod q × J × E × R) * U^h ≤ Fintype.card V * top^h := by
  refine le_trans ?_ old
  rw [edge_count,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_assoc (Fintype.card R * Fintype.card J),mul_comm (Fintype.card (ZMod q))]
  refine le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul seeds queries) factor)) ?_
  rw [←pow_mul,←pow_add,←pow_add,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

variable (H : SharpFlow.Tests.Ports.Numbered.Provider)
    {ext : Work.Provider p} (Q : Tables ext) (ok : p.Fits a)

noncomputable def descend (large : minimum p a ≤ u)
    (F : Frame φ top a (overhead a p.A) ((u^2)^8)) :
    Frame φ top a (overhead a p.A) (u^2) := by
  let s := F.src
  letI := s.eqX
  letI := s.eqE
  letI := s.eqY
  letI := s.eqI
  letI := s.eqS
  letI := s.eqJ
  have hu := (available large).1
  have ht := (available large).2.1
  have big := large.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hu' := (available big).1
  have ht' := (available big).2.1
  let D := atScale ext ok big s.state.P
  let U := Q.scale ok big s.state.P
  let b := s.prepare U
  let L := b.pack D ht' ok.1
  let d := exponent a p.A
  have high : d+4 ≤ u := by
    have h : 8*exponent a p.A+4 ≤ u := (le_max_right _ _).trans
      ((le_max_right _ _).trans large)
    unfold d
    omega
  let q := (SharpFlow.Advice.Eliminate.Prime.Search.select ((u^8)^2)).1
  obtain ⟨pr,lo,hi,_⟩ := SharpFlow.Advice.Eliminate.Prime.Search.field ((u^8)^2)
    (by have := Nat.le_self_pow (by decide : 2 ≠ 0) (u^8); omega)
  have lower : (u^2)^8 ≤ q := (pow_right_comm u 2 8).le.trans lo
  have upper : q ≤ (u^2)^9 := by
    rw [pow_succ (u^2) 8,pow_right_comm u 2 8,mul_comm]
    exact hi.le.trans (Nat.mul_le_mul_right _ (by omega))
  letI : Fact q.Prime := ⟨pr⟩
  letI : Nonempty s.state.P.I := ⟨s.state.P.net.o⟩
  letI : Nonempty (Fin (8*(u^8))) := ⟨⟨0,by positivity⟩⟩
  letI := D.eqJ
  letI := D.eqR
  let seeds := s.state.I.prod D.seed
  let E := D.query.prod (s.state.order.E.prod seeds)
  let move := step L.decoder H E u
  have perm (y) (k) : Function.Injective (fun e => move y e k) :=
    step_injective H L.decoder E ht y k
  have sz : Fintype.card D.D.S ≤ q^(d+1) := by
    refine (Bundle.Apply.width (p:=p) ht' D.D.alphabet).trans ?_
    exact Nat.pow_le_pow_left lower _
  have dim : d+2 ≤ u^8 := (show d+2 ≤ u by omega).trans (Nat.le_self_pow (by decide) _)
  have du : d+2 ≤ (u^2)^8 := dim.trans
    (Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) _)
  have small : d < q := by omega
  have full := s.state.P.toCompact.glue L.decoder (fun z => z.val.1) (fun _ _ _ => rfl) L.perfect
  have sound := s.state.P.toCompact.transfer L.decoder L.sound
  let B := joined b D U ht' ok.1 small
  have bits : degree (length ((u^2)^8) a) p.A + 4 ≤ (u^2)^8 :=
    (step_size big).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have sizes := sizeJoined (s:=s.state) D ht' ok.1 bits du
    (upper.trans (by rw [←pow_mul (u^2) 8 3];exact Nat.pow_le_pow_right (by omega) (by decide)))
  have count : Fintype.card (Fin (8*(u^8))) ≤ (u^2)^9 := by
    rw [Fintype.card_fin]
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 9))
    rw [pow_right_comm u 2 8,sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have queries := shrink ok.1 ht' D.D.queries
  have nq := queries.trans (Nat.pow_le_pow_right (by omega : 0 < (u^2)^8) (Nat.sub_le a 3))
  have factor : Fintype.card (Fin (8*(u^8))) * Fintype.card (ZMod q) ≤ (u^2)^25 := by
    rw [ZMod.card]
    refine (Nat.mul_le_mul count upper).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  let nextSource := carryRows L.decoder D.number move hu' ok.1 B
    (maskJoined b D U ht' ok.1 small) s.state.order seeds (Index.fin _) D.query
    (padsIndex s.state D q d) s.state.J sizes
    (s.state.P.pins.trans (Nat.pow_le_pow_right (by omega) (by decide : 9 ≤ 18)))
    perm count upper queries hu' ok.1 F.sizes
  refine ⟨lowered L.decoder D.number move q d,nextSource,
    Squared.next L.decoder D.number H E hu lower (by omega) sz F.gap full sound,?_,?_⟩
  · exact F.M.game.next_sizes L.decoder move (code D.number q d) F.sizes perm
      (by omega) (by have := ok.1;omega) nq
      (count.trans (Nat.pow_le_pow_right (by omega) (by decide))) factor
  exact growth hu' F.edges nq factor (Bundle.Apply.seeds (p:=p) s.state.P D.D.random)
    (enough ok.1)

#print axioms descend
end FinalT2.GamePaper.Squared
