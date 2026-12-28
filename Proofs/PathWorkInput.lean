import PathWorkEncoding
import RouteMatchingTransport
namespace PathWork
open FlowShop.CurrentPaths Joint Joint.Family Joint.Forest Joint.Preorder Joint.Preorder.Meter
open Seed Seed.Existence SharpFlow.Advice.Eliminate.Traversal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open SharpFlow.Tests


def build {X : Type} {n : ℕ} (f : Fin n → X) := (List.ofFn f).toArray
theorem build_at {X : Type} {n : ℕ} (f : Fin n → X) (i : ℕ) :
    (build f)[i]? = if h : i < n then some (f ⟨i,h⟩) else none := by
  rw [build,List.getElem?_toArray,List.getElem?_ofFn]
theorem build_get {X : Type} {n : ℕ} (f : Fin n → X) (i : Fin n) :
    (build f)[i.val]? = some (f i) := by simp [build,List.getElem?_ofFn]

abbrev Port := Fin (2^13)
abbrev Letter (b P : ℕ) := Toss b × PortString P
abbrev Deck (b P : ℕ) := Bits (rowsize b P) → ℕ → Letter b P
abbrev Ordered (b P : ℕ) := Fin (2^rowsize b P) → Fin (2^(P.log2+1)-1) → Letter b P
abbrev Vertex (b P i : ℕ) := Level (depth b P) (rowsize b P) i
abbrev rank (b P i : ℕ) := code (depth b P) (rowsize b P) i
abbrev Step (b P i : ℕ) := Vertex b P i → Port → Vertex b P i

variable {b P i : ℕ}
def emitSymbol (s : Letter b P) : Symbol :=
  (Sum.elim (fun _ => (true,false)) (Sum.elim (fun _ => (false,true)) (fun _ => (true,true))) s.1,
    build (fun j => (s.2 j).val))
def emitRows (t : Ordered b P) := build (fun w => build (fun j => emitSymbol (t w j)))

def portsArray (n : ℕ) (s : Fin n → Port → Fin n) :=
  build (fun k => build (fun x => (s x k).val))

def graphSize (b P i : ℕ) := 2^(depth b P + i*rowsize b P)
def setup (b P : ℕ) (t : Ordered b P)
    (s : ∀ i : Fin (blocks b P), Fin (graphSize b P i.val) → Port → Fin (graphSize b P i.val)) :
    Input := ⟨emitRows t,build (fun i => portsArray _ (s i))⟩

theorem walk_eq {X : Type} (f : X → ℕ) (p : X → Port → X) (g : ℕ → ℕ → ℕ)
    (agree : ∀ x z, g (f x) z.val = f (p x z)) (v : Array ℕ)
    (n k : ℕ) (z : Fin n → Port)
    (letters : ∀ j, (v[k+j.val]?.getD 0) = (z j).val) (x : X) :
    walk g v n k (f x) = f (follow p n x z) := by
  induction n generalizing k x with
  | zero => rfl
  | succ n ih =>
    have h := letters 0
    simp only [Fin.val_zero,Nat.add_zero] at h
    rw [walk,h,agree,follow]
    apply ih
    intro j
    simpa [Nat.add_assoc,Nat.add_comm 1] using letters j.succ

noncomputable section
def tableOf (t : Ordered b P) : Deck b P := fun w j =>
  if h : j < width P.log2 then t (endCode _ w) ⟨j,h⟩ else (.inr (.inr ()),fun _ => 0)

def Valid (t : Deck b P) := good t (width P.log2) (P^500) (1/(P:ℝ)^110)

structure Data (a : Input) (b P : ℕ) where
  t : Deck b P
  ok : Valid t
  branch : ∀ w j, (a.get (endCode _ w).val j).1 = pick _ (t w j).1
  route : ∀ w j (k : Fin (turns P)),
    ((a.get (endCode _ w).val j).2[k.val]?.getD 0) = ((t w j).2 k).val
  step : ∀ i, i < blocks b P → Step b P i
  moves : ∀ i hi x z, a.move i (rank b P i x).val z.val = (rank b P i (step i hi x z)).val
  bij : ∀ i hi z, Function.Bijective (fun x => step i hi x z)
  spectral : ∀ i hi, Spectral (step i hi)

variable {a : Input}
def Data.port (v : Data a b P) (hi : i < blocks b P) :=
  follow (v.step i hi) (turns P)

theorem Data.perm (v : Data a b P) (hi : i < blocks b P) (z : PortString P) :
    Function.Bijective (fun x => v.port hi x z) :=
  permutes _ (v.bij i hi) _ z
theorem Data.mix (v : Data a b P) (hi : i < blocks b P) (hp : 2 ≤ P) :
    mixes (v.port hi) (1/(P:ℝ)^300) := fun f =>
  (mix_from_spectral _ (mix13 _ (Fintype.card_fin _) (v.spectral i hi)) (v.bij i hi) _ f).trans
    (walk_error hp)

theorem Data.walk (v : Data a b P) (hi : i < blocks b P) (w : Bits (rowsize b P))
    (j : ℕ) (u : Vertex b P i) :
    PathWork.walk (a.move i) (a.get (endCode _ w).val j).2 (turnsCount P) 0 (rank b P i u).val =
      (rank b P i (v.port hi u (v.t w j).2)).val :=
  walk_eq _ _ _ (v.moves i hi) _ _ 0 _ (fun k => by rw [zero_add];exact v.route w j k) _

def cached (H : Ports.Numbered.Provider) (b P : ℕ) (t : Ordered b P) : Input :=
  setup b P t (fun i => Ports.Numbered.read (d:=2^13) (Ports.Numbered.compile H (graphSize b P i.val) (2^13)).1)

def instantiate (H : Ports.Numbered.Provider) (t : Ordered b P) (ok : Valid (tableOf t)) :
    Data (cached H b P t) b P where
  t := tableOf t
  ok := ok
  branch := by
    intro w j
    simp only [cached,setup,Input.get,emitRows,build_get,Option.getD_some,tableOf]
    by_cases h : j < width P.log2
    · rw [show j = (⟨j,h⟩ : Fin (width P.log2)).val from rfl]
      simp only [build_at,dif_pos h,dif_pos (show j < 2^(P.log2+1)-1 from h)]; rfl
    · simp [build_at,show ¬j < 2^(P.log2+1)-1 from h,h,pick]
  route := by
    intro w j k
    simp only [cached,setup,Input.get,emitRows,build_get,Option.getD_some,tableOf]
    by_cases h : j < width P.log2
    · rw [show j = (⟨j,h⟩ : Fin (width P.log2)).val from rfl]
      simp only [build_at,dif_pos h,dif_pos (show j < 2^(P.log2+1)-1 from h),Option.getD_some,emitSymbol,dif_pos k.isLt]
    · simp [build_at,show ¬j < 2^(P.log2+1)-1 from h,h]
  step := fun i _ => Ports.Numbered.walk H (rank b P i) (2^13)
  moves := by
    intro i hi x z
    change _ = (rank b P i ((rank b P i).symm _)).val
    rw [Equiv.apply_symm_apply]
    simp only [cached,setup,Input.move]
    rw [build_get _ (⟨i,hi⟩ : Fin (blocks b P))]
    simp only [Option.getD_some,portsArray,build_get]
    rfl
  bij := fun _ _ _ => Ports.Numbered.bij _ _ _
  spectral := fun _ _ => Ports.Numbered.fixed _ _

end
end PathWork
