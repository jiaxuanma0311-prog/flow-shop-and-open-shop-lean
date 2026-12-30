import T2.GameInterpolation

namespace FinalT2.GamePaper.Local
open FlowShop.Game FlowShop.Game.Projection Bundle.Apply.Work
open InterpolationCheck
set_option maxHeartbeats 530000
set_option synthInstance.maxSize 6000

variable {E X Y L S R J A Z P : Type} {q d : ℕ} [Fact q.Prime]
  {G : Projection E X Y L S} (D : G.Decoder R J A Z)
  (move : ∀ y, D.compose.Incoming y → P → D.compose.Incoming y)
  [Nonempty P] [Fintype E] [Fintype R] [Fintype J] [Fintype A]
  (num : A ≃ Fin (Fintype.card A))

abbrev Address (G : Projection E X Y L S) (P J : Type) (q : ℕ) (y : Y) :=
  P × ZMod q × J × G.Incoming y

noncomputable abbrev projected (q d : ℕ) [Fact q.Prime] :=
  D.compose.reduced move (code num q d)

def slot (q d : ℕ) [Fact q.Prime] (x : R × Y)
    (u : {e // (projected D move num q d).left e = x}) : Address G P J q x.2 :=
  let t := D.compose.fromPort move u.val.2.2 u.val.1
  (u.val.1,u.val.2.1,t.1,⟨t.2.1,congrArg Prod.snd u.property⟩)

theorem slot_bijective (q d : ℕ) [Fact q.Prime]
    (port : ∀ y r, Function.Injective (fun e => move y e r)) (x : R × Y) :
    Function.Bijective (slot D move num q d x) := by
  constructor
  · rintro ⟨⟨p,k,t⟩,h⟩ ⟨⟨p',k',t'⟩,h'⟩ eq
    obtain ⟨rfl,hk⟩ := Prod.mk.inj eq
    obtain ⟨rfl,hj⟩ := Prod.mk.inj hk
    obtain ⟨hj,he⟩ := Prod.mk.inj hj
    have ht : D.compose.fromPort move t p = D.compose.fromPort move t' p :=
      Prod.ext hj (Prod.ext (congrArg Subtype.val he) (congrArg Prod.fst (h.trans h'.symm)))
    have := G.fromPort_inj D move port p ht
    subst t'
    rfl
  · rintro ⟨p,k,j,⟨e,he⟩⟩
    obtain ⟨t,ht⟩ := Finite.surjective_of_injective (G.fromPort_inj D move port p) (j,e,x.1)
    change D.compose.fromPort move t p = (j,e,x.1) at ht
    have hl : (projected D move num q d).left (p,k,t) = x := by
      change D.compose.left (D.compose.fromPort move t p) = x
      rw [ht]
      exact Prod.ext rfl he
    have hj := congrArg Prod.fst ht
    have he' := congrArg (fun u => u.2.1) ht
    exact ⟨⟨(p,k,t),hl⟩,Prod.ext rfl (Prod.ext rfl
      (Prod.ext hj (Subtype.ext he')))⟩

variable [DecidableEq Y] [DecidableEq S] [Fintype P] [Nonempty A] (anchor : P)
    (I : Index E) (x : R × Y)

def row (d : ℕ) (w : Address G P J q x.2 → ZMod q) (e : G.Incoming x.2) (j : J) : Option A :=
  (decode d (Fintype.card A) (fun k => w (anchor,k,j,e))).map num.symm

def restore (d : ℕ) (w : Address G P J q x.2 → ZMod q) (e : G.Incoming x.2) (j : J) : A :=
  (row num anchor x d w e j).getD (num.symm ⟨0,Fintype.card_pos⟩)

def check (d : ℕ) (w : Address G P J q x.2 → ZMod q) : Bool :=
  let r := restore num anchor x d w
  let a := Build.first (I.fibre G.right x.2)
  let t := D.sym a.val x.1 (r a)
  decide (t.isSome = true ∧
    (∀ e : G.Incoming x.2, D.sym e.val x.1 (r e) = t) ∧
    (∀ e j, (row num anchor x d w e j).isSome = true) ∧
    (∀ (p : P) k j e, atPoint (word q d (num (r e j)).val) k = w (p,k,j,e)))


omit [Nonempty P] [Fintype R] in
theorem check_iff (dim : d < q) (fit : Fintype.card A ≤ q^(d+1))
    (w : Address G P J q x.2 → ZMod q) :
    check D num anchor I x d w = true ↔
    ∃ a, D.compose.valid x a ∧
      ∀ (p : P) k j (e : G.Incoming x.2),
        (code num q d (a.1 e.val j)).eval k = w (p,k,j,e) := by
  let r := restore num anchor x d w
  let b := Build.first (I.fibre G.right x.2)
  let t := D.sym b.val x.1 (r b)
  unfold check
  dsimp only
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨ht,align,_,agree⟩
    obtain ⟨s,hs⟩ : ∃ s, t = some s := Option.isSome_iff_exists.mp ht
    let a (e : E) j := if h : G.right e = x.2 then r ⟨e,h⟩ j else num.symm ⟨0,Fintype.card_pos⟩
    have ea (e : G.Incoming x.2) : a e.val = r e := by
      funext j
      dsimp only [a]
      rw [dif_pos e.property]
    refine ⟨(a,s),?_,?_⟩
    · intro e he
      change D.sym e x.1 (a e) = some s
      rw [ea ⟨e,he⟩]
      exact (align ⟨e,he⟩).trans hs
    · intro p k j e
      change (code num q d (a e.val j)).eval k = _
      rw [ea e]
      exact (atPoint_eq (word q d (num (r e j)).val) k).symm.trans (agree p k j e)
  · rintro ⟨a,valid,agree⟩
    have read (e : G.Incoming x.2) (j : J) :
        row num anchor x d w e j = some (a.1 e.val j) := by
      unfold row
      rw [(recode_iff num dim fit _ (a.1 e.val j)).mpr (fun k => agree anchor k j e)]
      simp
    have er (e : G.Incoming x.2) : restore num anchor x d w e = a.1 e.val := by
      funext j
      rw [restore,read]
      rfl
    have ht : t = some a.2 := by
      change D.sym b.val x.1 (restore num anchor x d w b) = _
      rw [er]
      exact valid b.val b.property
    refine ⟨Option.isSome_iff_exists.mpr ⟨_,ht⟩,?_,fun e j => by rw [read];rfl,?_⟩
    · intro e
      rw [er]
      exact (valid e.val e.property).trans ht.symm
    · intro p k j e
      rw [er,atPoint_eq]
      exact agree p k j e


theorem exact_iff (port : ∀ y r, Function.Injective (fun e => move y e r))
    (dim : d < q) (fit : Fintype.card A ≤ q^(d+1)) (w : Address G P J q x.2 → ZMod q) :
    check D num anchor I x d w = true ↔
      ∃ a, (projected D move num q d).valid x a ∧
        ∀ u : {e // (projected D move num q d).left e = x},
          (projected D move num q d).proj u.val a = w (slot D move num q d x u) := by
  rw [check_iff D num anchor I x dim fit w]
  have eq (a : (E → J → A) × S) (u : {e // (projected D move num q d).left e = x}) :
      (projected D move num q d).proj u.val a =
        (code num q d (a.1 (slot D move num q d x u).2.2.2.val
          (slot D move num q d x u).2.2.1)).eval (slot D move num q d x u).2.1 := rfl
  constructor
  · rintro ⟨a,h,f⟩
    refine ⟨a,h,fun u => (eq a u).trans ?_⟩
    exact f (slot D move num q d x u).1 (slot D move num q d x u).2.1
      (slot D move num q d x u).2.2.1 (slot D move num q d x u).2.2.2
  · rintro ⟨a,h,f⟩
    refine ⟨a,h,fun p k j e => ?_⟩
    obtain ⟨u,hu⟩ := (slot_bijective D move num q d port x).2 (p,k,j,e)
    have ok := (eq a u).symm.trans (f u)
    rw [hu] at ok
    exact ok

#print axioms slot_bijective
#print axioms check_iff
#print axioms exact_iff

end FinalT2.GamePaper.Local

namespace FinalT2.GamePaper
open FlowShop.Game FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work Build
open Local
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 7500
variable {u a : ℕ} {p : Parameters} {M : Bundle} {V : Type} {φ : (V → Bool) → Bool}

theorem step_injective {A R J Z : Type} [Fintype Z] [Fintype J] [Fintype R]
    (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (D : M.game.Decoder R J A Z)
    (E : Index (J × M.E × R))
    (ht : 16 ≤ u^8) (y : Z) (k : Fin (8*(u^8))) :
    Function.Injective (fun e => step D H E u y e k) :=
  (graph H (E.fibre D.compose.right y).rank ht).1 k

theorem verified_round (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (ext : Work.Provider p) (s : Source M (u^8) a)
    (ok : p.Fits a) (large : minimum p a ≤ u)
    (old : M.game.Separation φ (u^8)) :
    letI := s.eqX
    letI := s.eqI
    letI := s.eqE
    letI := s.eqS
    letI := s.eqY
    let hu := (available large).1
    let ht := (available large).2.1
    let D := atScale ext ok large s.state.P
    let b : Data s.state := Mask.data s.masks s.letters s.eqS
    let L := b.pack D ht ok.1
    let d := exponent a p.A
    let q := (SharpFlow.Advice.Eliminate.Prime.Search.select ((u^8)^2)).1
    letI : Fact q.Prime := ⟨(SharpFlow.Advice.Eliminate.Prime.Search.field ((u^8)^2)
      (by have := Nat.le_self_pow (by decide : 2 ≠ 0) (u^8);omega)).1⟩
    letI : Nonempty s.state.P.I := ⟨s.state.P.net.o⟩
    let anchor : Fin (8*(u^8)) := ⟨0,by positivity⟩
    letI : Nonempty (Fin (8*(u^8))) := ⟨anchor⟩
    let E := D.query.prod (s.state.order.E.prod (s.state.I.prod D.seed))
    let move := step L.decoder H E u
    let G := Local.projected L.decoder move D.number q d
    G.Separation φ u ∧
      (∀ x, Function.Bijective (slot L.decoder move D.number q d x)) ∧
      (∀ x w, Local.check L.decoder D.number anchor s.state.order.E x d w = true ↔
        ∃ l, G.valid x l ∧
        ∀ v : {e // G.left e = x}, G.proj v.val l = w (slot L.decoder move D.number q d x v)) := by
  intro hu ht D b L d q anchor E move G
  letI := s.eqX
  letI := s.eqI
  letI := s.eqE
  letI := s.eqS
  letI := s.eqY
  letI : Fact q.Prime := ⟨(SharpFlow.Advice.Eliminate.Prime.Search.field ((u^8)^2)
    (by have := Nat.le_self_pow (by decide : 2 ≠ 0) (u^8);omega)).1⟩
  letI : Nonempty s.state.P.I := ⟨s.state.P.net.o⟩
  letI : Nonempty (Fin (8*(u^8))) := ⟨anchor⟩
  have high : d+4 ≤ u := by
    have h : 8*exponent a p.A+4 ≤ u := (le_max_right _ _).trans
      ((le_max_right _ _).trans large)
    unfold d
    omega
  obtain ⟨_,lo,hi,_⟩ := SharpFlow.Advice.Eliminate.Prime.Search.field ((u^8)^2)
    (by have := Nat.le_self_pow (by decide : 2 ≠ 0) (u^8); omega)
  have sz : Fintype.card D.D.S ≤ q^(d+1) := by
    refine (Bundle.Apply.width (p:=p) ht D.D.alphabet).trans ?_
    exact Nat.pow_le_pow_left ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans lo) _
  have dim : d < u^8 :=
    (show d < u by omega).trans_le (Nat.le_self_pow (by decide) _)
  have bound : d < q := dim.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans lo)
  have full := s.state.P.toCompact.glue L.decoder (fun z => z.val.1) (fun _ _ _ => rfl) L.perfect
  have sound := s.state.P.toCompact.transfer L.decoder L.sound
  have gap := (reduction L.decoder D.number H E hu lo hi dim.le sz old full sound).1
  have perm (y) (k) : Function.Injective (fun e => move y e k) :=
    step_injective H L.decoder E ht y k
  exact ⟨gap,slot_bijective L.decoder move D.number q d perm,
    fun x => exact_iff L.decoder move D.number anchor s.state.order.E x perm bound sz⟩

#print axioms verified_round
end FinalT2.GamePaper
