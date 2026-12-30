import T2.GameJoined
namespace FinalT2.GamePaper
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work Build
open scoped Classical
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 8500
set_option maxRecDepth 5100

variable {M : Bundle} {P R J A Z I C : Type} {u q d a : ℕ} [Fact q.Prime]
  [Fintype R] [Fintype J] [Fintype P] [Fintype A]
  [Nonempty A] [Nonempty R] [Nonempty J] [Nonempty P]
  (D : M.game.Decoder R J A Z) (num : A ≃ Fin (Fintype.card A))
  (move : ∀ y, D.compose.Incoming y → P → D.compose.Incoming y)
  (perm : ∀ y k, Function.Injective (fun z => move y z k))
  (hp : Fintype.card P ≤ u^9) (hq : q ≤ u^9)
  (hj : Fintype.card J ≤ (u^8)^(a-3))
  (hu : 16 ≤ u) (ha : 225 ≤ a) (old : M.game.LocalSizes (u^8) a)
  [Fintype I] [Fintype C]

include perm hp hq hj hu ha old in
omit [Fintype I] [Fintype C] [Nonempty A] in
theorem degree_new (d : ℕ) (x : R × M.Y) :
    Fintype.card (Tight.Old (lowered D num move q d) x) ≤ u^(9*a) := by
  classical
  apply card_irrel.le.trans
  refine (M.game.new_left_degree D move (code num q d) perm x).trans ?_
  rw [ZMod.card]
  refine (Nat.mul_le_mul hp (Nat.mul_le_mul hq (Nat.mul_le_mul hj (old.2 x.2)))).trans ?_
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

 #check degree_new
include perm in
omit [Fintype I] [Fintype C] [Nonempty A] in
theorem covered_new (q d : ℕ) [Fact q.Prime] : Covered (lowered D num move q d) := by
  classical
  rintro ⟨r,y⟩
  obtain ⟨e,he⟩ := M.game.onto y
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective
    (M.game.fromPort_inj D move perm p) (j,e,r)
  refine ⟨⟨(p,(0 : ZMod q),w),?_⟩⟩
  change D.compose.left (D.compose.fromPort move w p) = (r,y)
  change D.compose.fromPort move w p = _ at hw
  rw [hw]
  exact Prod.ext rfl he

variable [DecidableEq M.E] [DecidableEq M.Y] [DecidableEq P] [DecidableEq J]
    [DecidableEq R] [DecidableEq I] [DecidableEq C]

noncomputable def carryRows (B : Row D num q d I C)
    (coeff : ∀ e r, Mask (B.net e r))
    (order : Order M) (seeds : Index R) (ports : Index P) (queries : Index J)
    (cells : Index I) (pins : Index C)
    (hi : Fintype.card I ≤ (u^8)^(a+1)) (hc : Fintype.card C ≤ (u^8)^18)
    (perm : ∀ y k, Function.Injective (fun z => move y z k))
    (hp : Fintype.card P ≤ u^9) (hq : q ≤ u^9)
    (hj : Fintype.card J ≤ (u^8)^(a-3))
    (hu : 16 ≤ u) (ha : 225 ≤ a) (old : M.game.LocalSizes (u^8) a) :
    Source (lowered D num move q d) u a := by
  let addr := order.address old
  let Us := queries.prod (order.E.prod seeds)
  let F := Index.field q
  let tape := (pins.sum ((Index.fin ((u^8)^24)).prod cells)).opt
  let built : Tight (lowered D num move q d) u a :=
    { I := Row.Tape u I C, J := ZMod q
      net := B.presentation move addr
      tape := tape_bound hu ha hi hc
      index := (ZMod.card q).le.trans (hq.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      degree := degree_new (q:=q) (u:=u) D num move perm hp hq hj hu ha old d
      symbols := (ZMod.card q).le.trans hq
      pins := (ZMod.card q).le.trans hq }
  let table : State (lowered D num move q d) u a :=
    ⟨built,⟨ports.prod (F.prod Us),seeds.prod order.Y,Us.prod F⟩,
      tape,F,covered_new D num move perm q d⟩
  refine ⟨table,F,fun x => B.mask addr x (fun e => coeff e x.1),?_,?_,?_,?_,?_,?_⟩
  · exact inferInstanceAs (DecidableEq (P × ZMod q × J × M.E × R))
  · exact inferInstanceAs (DecidableEq (R × M.Y))
  · exact inferInstanceAs (DecidableEq ((J × M.E × R) × ZMod q))
  · exact inferInstanceAs (DecidableEq (ZMod q))
  · exact inferInstanceAs (DecidableEq (Row.Tape u I C))
  · exact inferInstanceAs (DecidableEq (ZMod q))

#print axioms carryRows
end FinalT2.GamePaper
