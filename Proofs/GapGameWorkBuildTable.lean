import GapGameWorkBuildCast
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open NAND
variable {M : Bundle} {T a : ℕ} {P : Tight M T a} {x : M.X} {K : Type}

/-- All data the compiler actually reads, in the caller's chosen
    order. The validity proof on the last field is erased. -/
structure Table (P : Tight M T a) (x : M.X) (K : Type) where
  symbols : Index (M.S × Bool)
  columns : Index K
  bits : M.S × Bool ↪ (K → Bool)
  old : Index P.J
  points : Index (P.Position x)
  slots : Index (P.toCompact.Slots x)
  flag : P.toCompact.Slots x → Bool
  correct : ∀ t, flag t = true ↔ P.toCompact.entry x t

namespace Table
open SharpFlow.Advice.Eliminate.Net
variable (d : Table P x K)

abbrev Signal (P : Tight M T a) (x : M.X) (K : Type) := NAND (P.Terminal x K)

def equals (p : P.Position x) (s : M.S × Bool) : Signal P x K :=
  meet (.inl true) (fun j => NAND.compare (.ret (.inr (p,j))) (.ret (.inl (d.bits s j)))) d.columns.items

def lookup (p : P.Position x) (f : M.S × Bool → Bool) : Signal P x K :=
  any (.inl false) (fun s => (d.equals p s).conj (.ret (.inl (f s)))) d.symbols.items

theorem match_ok (p : P.Position x) (s : M.S × Bool) (w : P.Word x) :
    (d.equals p s).run (P.load x d.bits w) = true ↔ w p = s := by
  unfold equals
  rw [meet_all _ _ _ _ rfl]
  simp only [NAND.compare_yes,run,Tight.load]
  exact ⟨fun e => d.bits.injective (funext e),fun h j => by rw [h]⟩

theorem lookup_ok (p : P.Position x) (f : M.S × Bool → Bool) (w : P.Word x) :
    (d.lookup p f).run (P.load x d.bits w) = f (w p) := by
  apply Bool.eq_iff_iff.mpr
  unfold lookup
  rw [any_yes _ _ _ _ rfl]
  simp only [conj_eval,Bool.and_eq_true,match_ok,run,Tight.load]
  exact ⟨fun ⟨s,_,e,h⟩ => e.symm ▸ h,fun h => ⟨w p,d.symbols.covers _,rfl,h⟩⟩

def witness (anchor : Tight.Old M x) (i : P.I) := d.lookup (anchor,i) Prod.snd

def output (e : Tight.Old M x) (j : P.J) :=
  d.lookup (e,P.net.o) (fun s => P.net.bits s.1 j)

def copy (p : P.Position x) :=
  meet (.inl true) (fun j =>
    NAND.compare (d.lookup p (fun s => P.net.bits s.1 j)) (d.output p.1 j)) d.old.items

def clause (anchor : Tight.Old M x) : P.toCompact.Slots x → Signal P x K
  | .inl (i,j,k) => NAND.compare (d.witness anchor k) ((d.witness anchor i).conj (d.witness anchor j))
  | .inr (.inl (i,j)) => NAND.compare (d.witness anchor j) (d.witness anchor i).neg
  | .inr (.inr (.inl (i,j))) => NAND.compare (d.witness anchor j) (d.witness anchor i)
  | .inr (.inr (.inr (.inl i))) => NAND.compare (d.witness anchor i) (.ret (.inl true))
  | .inr (.inr (.inr (.inr (.inl i)))) => NAND.compare (d.witness anchor i) (.ret (.inl false))
  | .inr (.inr (.inr (.inr (.inr (e,j,i))))) => NAND.compare (d.witness anchor i) (d.output e j)

def active (anchor : Tight.Old M x) (t : P.toCompact.Slots x) : Signal P x K :=
  if d.flag t then d.clause anchor t else .ret (.inl true)

def emit (anchor : Tight.Old M x) :=
  (meet (.inl true) d.copy d.points.items).conj
    (meet (.inl true) (d.active anchor) d.slots.items)

variable (w : P.Word x)

theorem output_ok (e : Tight.Old M x) (j : P.J) :
    (d.output e j).run (P.load x d.bits w) = P.net.bits (P.underlying x w e) j := by
  rw [output,lookup_ok,Tight.underlying,dif_pos e.property]

theorem copy_ok (p : P.Position x) :
    (d.copy p).run (P.load x d.bits w) = true ↔ (w p).1 = P.underlying x w p.1 := by
  rw [copy,meet_all _ _ _ _ rfl]
  simp only [NAND.compare_yes,d.lookup_ok,d.output_ok]
  exact ⟨fun e => P.net.bits.injective (funext e),fun h j => by rw [h]⟩

theorem clause_ok (anchor : Tight.Old M x) (t : P.toCompact.Slots x) :
    (d.clause anchor t).run (P.load x d.bits w) = true ↔
      P.toCompact.holds x (P.underlying x w) (fun i => (w (anchor,i)).2) t := by
  rcases t with (⟨i,j,k⟩|⟨i,j⟩|⟨i,j⟩|i|i|⟨e,j,i⟩) <;>
    simp only [clause,NAND.compare_yes,witness,d.lookup_ok,d.output_ok,Compact.holds,
      conj_eval,neg_eval,run,Tight.load]

theorem active_ok (anchor : Tight.Old M x) (t : P.toCompact.Slots x) :
    (d.active anchor t).run (P.load x d.bits w) = true ↔
      (P.toCompact.entry x t →
       P.toCompact.holds x (P.underlying x w) (fun i => (w (anchor,i)).2) t) := by
  by_cases h : P.toCompact.entry x t
  · rw [active,if_pos ((d.correct t).2 h),clause_ok]
    simp only [h,true_implies]
  rw [active,if_neg (mt (d.correct t).1 h)]
  simp [h,run,Tight.load]

def test (P : Tight M T a) (x : M.X) (anchor : Tight.Old M x) (w : P.Word x) :=
  (∀ z, (w z).1 = P.underlying x w z.1) ∧
    ∀ t, P.toCompact.entry x t →
     P.toCompact.holds x (P.underlying x w) (fun i => (w (anchor,i)).2) t

theorem emit_ok (anchor : Tight.Old M x) :
    (d.emit anchor).run (P.load x d.bits w) = true ↔ test P x anchor w := by
  rw [emit,conj_eval,Bool.and_eq_true,meet_all _ _ _ _ rfl,meet_all _ _ _ _ rfl]
  simp only [copy_ok,active_ok,test]

end Table
end FlowShop.Game.Projection.Bundle.Apply.Work.Build

