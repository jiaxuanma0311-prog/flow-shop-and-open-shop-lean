import PadClock

namespace SharpFlow.Advice.Eliminate.Wiring.Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers UniformWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option exponentiation.threshold 6000

variable {D : Class} {m : Native D}


abbrev Time (α : Type) := (ℕ → ℕ) → (α → Prop) → Prop
def QP {α : Type} (T : Time α) (L : α → Prop) :=
  ∃ t, QBound t ∧ T t L

def guessTime (k : ℕ) (t : ℕ → ℕ) (n : ℕ) := room k n + t (room k n)

/-- Ordinary multi-tape machine rules. The existential step writes
    one bounded word and runs the fixed decider on a pair. -/
structure Rules (m : Native D) where
  dt : Time W
  nt : Time W
  dtPad : Time (W × ℕ)
  ntPad : Time (W × ℕ)
  native : ∀ {g}, m.poly g →
    ∃ t, Moderate t ∧ Monotone t ∧ dt t (fun s => (g s).ok = true)
  neg : ∀ {t L}, dt t L → dt t (fun s => ¬L s)
  dslow : ∀ {t u L}, dt t L → (∀ n, t n ≤ u n) → dt u L
  nslow : ∀ {t u L}, nt t L → (∀ n, t n ≤ u n) → nt u L
  project : ∀ {t L}, dt t L → Monotone t → ∀ k (part : W → W),
    m.poly part → (∀ x, (part x).mass ≤ x.mass) →
    ∃ c, nt (fun n => (guessTime k t n + 2)^c) (guess k part L)
  unpad : ∀ {f b t L}, (∀ n, n ≤ f n) → Writer f b →
    dtPad t (pad f L) → ∃ c, dt (fun n => (b n + t (f n) + 2)^c) L

/-- Meyer, Theorem 7.3(b), forward direction, specialized to the
    fixed monotone time-constructible polynomial g(s)=s². -/
def Translation (M : Rules m) : Prop :=
  ∀ f : ℕ → ℕ, (∀ n, n ≤ f n) →
    (∀ n : ℕ, n ≤ n^2) → Monotone (fun n : ℕ => n^2) →
    Writer f (fun n => (f n)^2) →
    ∀ L, M.nt (fun n => (f n)^2) L → M.ntPad (fun n => n^2) (pad f L)

def FastNP (M : Rules m) : Prop :=
  (∀ t L, Moderate t → M.nt t L → QP M.dt L) ∧
  (∀ t L, Moderate t → M.ntPad t L → QP M.dtPad L)

theorem square_id (n : ℕ) : n ≤ n^2 := by
  nlinarith

theorem padding {M : Rules m} (translation : Translation M) (fast : FastNP M)
    {L : W → Prop} (h : QP M.nt L) : QP M.dt L := by
  obtain ⟨t,qt,alg⟩ := h
  obtain ⟨a,ha,bound⟩ := qt.envelope
  have big (n : ℕ) : n ≤ clock a n := (Nat.le_add_right _ _).trans (clock_large ha n)
  have slower := M.nslow alg (fun n => (bound n).trans (square_id (clock a n)))
  have padAlg := translation (clock a) big square_id (fun _ _ e => Nat.pow_le_pow_left e 2)
    (clock_write ha) L slower
  obtain ⟨s,qs,dec⟩ := fast.2 _ _ (Moderate.var.pow 2) padAlg
  obtain ⟨c,machine⟩ := M.unpad big (clock_write ha) dec
  have f := QBound.clock_bound a
  exact ⟨_,(((f.pow 2).add (qs.comp f)).add (QBound.const 2)).pow c,machine⟩

theorem sigma_fast {M : Rules m} (translation : Translation M) (fast : FastNP M)
    {L : W → Prop} (h : SigmaTwo m L) : QP M.dt L := by
  obtain ⟨k,g,pg,spec⟩ := h
  let order := fun s : W => W.pair s.fst.fst (.pair s.fst.snd s.snd)
  have p : m.poly order := m.pair (m.left (m.left m.identity))
    (m.pair (m.right (m.left m.identity)) (m.right m.identity))
  obtain ⟨t,small,up,check⟩ := M.native (m.compose p pg)
  obtain ⟨d,inner⟩ := M.project (M.neg check) up k W.fst (m.left m.identity) W.fst_bound
  have time : Moderate (guessTime k t) := by
    obtain ⟨b,hb⟩ := small
    apply (room_poly k).add
    obtain ⟨a,ha⟩ := (((room_poly k).add (Moderate.const 2)).pow b)
    exact ⟨a,fun n => (hb (room k n)).trans (ha n)⟩
  obtain ⟨f,qf,dec⟩ := fast.1 _ _ ((time.add (Moderate.const 2)).pow d) inner
  obtain ⟨a,_,big⟩ := qf.envelope
  obtain ⟨c,outer⟩ := M.project (M.dslow (M.neg dec) big) (clock_mono a) k id
    m.identity (fun _ => le_rfl)
  have eq : L = guess k id (fun s => ¬guess k W.fst
      (fun z => ¬ (g (order z)).ok = true) s) := by
    funext x
    apply propext
    rw [spec]
    simp only [guess,id_eq,order,W.fst,W.snd,not_exists,not_and,not_not]
  rw [eq]
  have r := poly_q (room_poly k)
  exact padding translation fast
    ⟨_,(((r.add ((QBound.clock_bound a).comp r)).add (QBound.const 2)).pow c),outer⟩

theorem query_fast {M : Rules m} (translation : Translation M) (fast : FastNP M)
    (h : CheckOps m) : QP M.dt query :=
  sigma_fast translation fast (query_sigma h)

end SharpFlow.Advice.Eliminate.Wiring.Padding
