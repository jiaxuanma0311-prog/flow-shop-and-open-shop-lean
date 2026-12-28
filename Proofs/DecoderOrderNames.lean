import GamePolyDecode
import GamePolyAlphabet

namespace SharpFlow.Advice.Eliminate.GamePoly.Decode
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
open UniformWork Work.Build Slots
set_option maxHeartbeats 900000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 6200

variable {L : Class} {m : Native L}

namespace Order

/-- A tag test on raw input, including malformed words. -/
def paired (v : W) := decide (W.pair v.fst v.snd = v)

theorem paired_poly {f : W → W} (h : m.poly f) :
    m.poly (fun s => W.bit (paired (f s))) :=
  m.eq (m.pair (m.left h) (m.right h)) h

/-- Canonical terminal payloads have a constant bit or two numeric
    fields. A malformed payload denotes the constant false. -/
def payload (names v : W) :=
  if paired v then
    if v.snd = W.nat v.snd.num then
      W.pair (.nat (names.list.idxOf v.fst)) v.snd
    else W.bit false
  else W.bit v.ok

def token (names u : W) :=
  if paired u then W.pair .nil (payload names u.snd) else u

def code (names raw : W) := seq (raw.list.map (token names))

theorem payload_poly {f g : W → W} (hf : m.poly f) (hg : m.poly g) :
    m.poly (fun s => payload (f s) (g s)) := by
  have j := m.right hg
  have field := m.eq j (m.add j (m.const (.nat 0)))
  have leaf := m.pair (m.pos (m.left hg) hf) j
  have full := m.branch (paired_poly hg) (m.branch field leaf (m.const (.bit false)))
    (m.neg (m.neg hg))
  simpa only [payload,W.ok,W.num,Nat.add_zero,decide_eq_true_eq,Bool.not_not] using full

theorem token_poly {f g : W → W} (hf : m.poly f) (hg : m.poly g) :
    m.poly (fun s => token (f s) (g s)) :=
  m.branch (paired_poly hg) (m.pair (m.const .nil) (payload_poly hf (m.right hg))) hg

theorem code_poly {f g : W → W} (hf : m.poly f) (hg : m.poly g) :
    m.poly (fun s => code (f s) (g s)) := by
  have h := m.map hg (token_poly (m.compose (m.left m.identity) hf) (m.right m.identity))
  simp only [W.fst,W.snd] at h
  exact h

/-- No names or unused fields from the source instance survive
    normalization, even in ignored parts of the input. -/
def Plain (w : W) : Prop :=
  w = seq w.list ∧ ∀ u ∈ w.list,
    (∃ b, u = W.pair .nil (.bit b)) ∨
    (∃ i j, u = W.pair .nil (.pair (.nat i) (.nat j))) ∨ paired u = false

theorem plain (names raw : W) : Plain (code names raw) := by
  simp only [Plain,code,list_seq,true_and]
  intro t mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  rw [token]
  split
  · rw [payload]
    split
    · split
      · rename_i h
        exact Or.inr (Or.inl ⟨_,_,congrArg (fun v => W.pair .nil (.pair _ v)) h⟩)
      · exact Or.inl ⟨_,rfl⟩
    · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (Or.inr (Bool.eq_false_iff.mpr (by assumption)))

end Order

end SharpFlow.Advice.Eliminate.GamePoly.Decode
