import JobShop.BoolEdge
import JobShop.BoolRotation
import JobShop.AsymptTags
import JobShop.No
import JobShop.Yes

namespace JS.Grid
noncomputable section
open Finset Route BoolSys Assign
open scoped Classical
variable {V E : Type} {φ : E → Clause V} {p B m g d q R D L : ℕ}
variable [NeZero g]

def number (g : ℕ) [NeZero g] : Meeting g ≃ Fin (g^2) :=
  Fintype.equivFinOfCardEq (by simp [Meeting,ZMod.card,sq])
def events (x : Job m g) :=
  (univ.filter fun s => job x.1 s = x.2).image (number g)
theorem size (x : Job m g) : (events x).card = g := by
  rw [events,card_image_of_injective _ (number g).injective,meetings_count]
def num (x : Job m g) := (events x).orderEmbOfFin (size x)
def meet (x : Job m g) (a : Fin g) := (number g).symm (num x a)

theorem attend (x : Job m g) (a : Fin g) : job x.1 (meet x a) = x.2 := by
  have hz : num x a ∈ events x := orderEmbOfFin_mem _ _ _
  obtain ⟨s,hs,e⟩ := mem_image.mp hz
  rw [meet,← e,Equiv.symm_apply_apply]
  exact (mem_filter.mp hs).2

theorem groups {x y : Job m g} (hn : x ≠ y) {a b}
    (e : meet x a = meet y b) : x.1 ≠ y.1 := by
  intro h
  exact hn (Prod.ext h ((attend x a).symm.trans (by rw [e,h,attend])))

theorem unique (hg : ∃ t, g = 1 + t * m.factorial) {x y : Job m g} (hn : x ≠ y)
    {a b c l} (e : meet x a = meet y b) (f : meet x c = meet y l) : a = c := by
  have h := meet_unique hg _ _ (groups hn e) x.2 y.2
  have z : meet x a = meet x c :=
    h.unique ⟨attend _ _,by rw [e,attend]⟩ ⟨attend _ _,by rw [f,attend]⟩
  exact (num x).injective ((number g).symm.injective z)

variable (ρ : Job m g → Fin D → Fin L)
def epoch (x : Job m g) (r : Rec D (m*g) g) :=
  ((ρ x r.1).val*(m*g)+r.2.1.val)*g^2+(num x r.2.2).val

theorem epoch_bound (x : Job m g) (r : Rec D (m*g) g) :
    epoch ρ x r < L*(m*g)*g^2 := by
  have h := Nat.mul_le_mul_right (m*g) (ρ x r.1).isLt
  rw [Nat.succ_mul] at h
  have u := (Nat.add_lt_add_left r.2.1.isLt _).trans_le h
  have v := Nat.mul_le_mul_right (g^2) u
  rw [Nat.succ_mul] at v
  exact (Nat.add_lt_add_left (num x r.2.2).isLt _).trans_le v

theorem epoch_mono (h : ∀ x, StrictMono (ρ x)) (x : Job m g)
    (r s : Rec D (m*g) g) (lt : idx r < idx s) : epoch ρ x r < epoch ρ x s := by
  rw [epoch,epoch,pack_lt (num x r.2.2).isLt (num x s.2.2).isLt]
  rcases (pack_lt r.2.2.isLt s.2.2.isLt).mp lt with a|⟨a,b⟩
  · left
    rw [pack_lt r.2.1.isLt s.2.1.isLt]
    rcases (pack_lt r.2.1.isLt s.2.1.isLt).mp a with e|⟨e,f⟩
    · exact .inl (h x e)
    · exact .inr ⟨by rw [Fin.ext e],f⟩
  · have e := (pack r.2.1.isLt s.2.1.isLt).mp a.le
    have f := (pack s.2.1.isLt r.2.1.isLt).mp a.ge
    right
    exact ⟨by rw [show r.1 = s.1 from Fin.ext (by omega),show r.2.1 = s.2.1 from Fin.ext (by omega)],
      (num x).strictMono b⟩

theorem epoch_eq {x y : Job m g} {r s : Rec D (m*g) g} (h : epoch ρ x r = epoch ρ y s) :
    ρ x r.1 = ρ y s.1 ∧ r.2.1 = s.2.1 ∧ meet x r.2.2 = meet y s.2.2 := by
  have e := (pack (num x r.2.2).isLt (num y s.2.2).isLt).mp h.le
  have f := (pack (num y s.2.2).isLt (num x r.2.2).isLt).mp h.ge
  have n : num x r.2.2 = num y s.2.2 := Fin.ext (by omega)
  have z : (ρ x r.1).val*(m*g)+r.2.1.val = (ρ y s.1).val*(m*g)+s.2.1.val := by omega
  have a := (pack r.2.1.isLt s.2.1.isLt).mp z.le
  have b := (pack s.2.1.isLt r.2.1.isLt).mp z.ge
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),congrArg (number g).symm n⟩

variable (f : Allocation m g d φ) (posn : Position (Copy m) V E p)
abbrev Tags := Asympt.Tag m g (Query f)
def label (x : Job m g) (r : Rec (B^p) (m*g) g) : Tags f :=
  (r.2.1,⟨meet x r.2.2,answer f posn (meet x r.2.2) x.1 r.1⟩)
variable (rot : Bool) (code : Tags f → Code.OrderOf q)
def shop := variant rot (label (B:=B) f posn) code

theorem label_eq {x y : Job m g} {r s : Rec (B^p) (m*g) g}
    (h : label f posn x r = label f posn y s) :
    r.2.1 = s.2.1 ∧ meet x r.2.2 = meet y s.2.2 ∧
    answer f posn (meet x r.2.2) x.1 r.1 = answer f posn (meet x r.2.2) y.1 s.1 := by
  have a := congrArg Prod.fst h
  have z := congrArg Prod.snd h
  have e : meet x r.2.2 = meet y s.2.2 := congrArg Sigma.fst z
  refine ⟨a,e,?_⟩
  dsimp only [label] at z
  rw [←e] at z
  exact eq_of_heq (Sigma.mk.inj z).2

theorem law (hg : ∃ t, g = 1 + t * m.factorial) (hB : 0 < B^p) :
    TagLaw (shop (B:=B) f posn rot code) (edge f posn hB) := by
  constructor
  · exact fun _ _ _ _ h => (label_eq f posn h).1
  · intro i j r s ne h z a b
    have v := (label_eq f posn h).2
    exact mem_edge f posn hB z i j _ (attend i r.2.2) (by rw [v.1,attend]) ne a b v.2
  · intro i j r s r' s' ne h h'
    exact unique hg ne (label_eq f posn h).2.1 (label_eq f posn h').2.1

theorem scheduled (ρ : Job m g → Fin (B^p) → Fin L)
    (mono : ∀ j, StrictMono (ρ j))
    (sync : ∀ s i j a b, ρ (participant s i) a = ρ (participant s j) b →
      answer f posn s i a = answer f posn s j b) :
    Schedule (shop (B:=B) f posn rot code) (R:=R)
      (yesStart (shop f posn rot code) (epoch ρ)) (L*(m*g)*g^2*span m R q) := by
  apply yes _ _ (epoch_bound ρ) (epoch_mono ρ mono)
  · intro x y r s e
    obtain ⟨a,b,h⟩ := epoch_eq ρ e
    have z := sync (meet x r.2.2) x.1 y.1 r.1 s.1 (by
      rw [show participant (meet x r.2.2) x.1 = x from Prod.ext rfl (attend _ _),
        show participant (meet x r.2.2) y.1 = y from Prod.ext rfl (by rw [h]; exact attend _ _)]
      exact a)
    change label f posn x r = label f posn y s
    rw [label,label,←h,b,z]
  · intro x y r s hn e
    obtain ⟨_,b,h⟩ := epoch_eq ρ e
    change primary rot x r.2.1 ≠ primary rot y s.2.1
    rw [b]
    exact primary_ne rot (groups hn h) _
end
end JS.Grid
