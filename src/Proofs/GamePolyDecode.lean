import GamePolyTyped
import GamePolyRequest
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

set_option exponentiation.threshold 4200
open UniformWork Work.Build Slots
namespace Decode

variable {n T A C k : ℕ}
    {X S : Type} [Fintype X] [Nonempty X] [Fintype S] [Nonempty S]
    {f : (X → S) → Prop} {ord : S ≃ Fin (Fintype.card S)}

def ask (n T width : ℕ) (symbols locations gates : W) : W :=
  .pair (ids n) (.pair (ids T) (.pair (.nat width) (.pair symbols (.pair locations gates))))

def localName (location : X → W) :
    Bool ⊕ X × Fin (Bundle.Apply.degree (Fintype.card S) 1+1) → W
  | .inl b => .bit b
  | .inr (i,j) => .pair (location i) (.nat j.val)

def Coded (location : X → W) (code : W) (b : Work.Description n f ord) :=
  Function.Injective location ∧ ∀ d, Function.LeftInverse d (localName (S:=S) location) →
    code.list.foldr (Polish.run d) [] = [b.net]

variable {D : Work.Decoder n T A C k S}

def header (D : Work.Decoder n T A C k S) : W :=
  .pair (ids D.seed.items.length) (.pair (ids D.query.items.length)
    (.pair (ids (Fintype.card D.D.S)) (ids D.l)))

def rawRow (Z : D.D.Z ↪ W) (p : Physical D) (dom : Fintype.card X ≤ n)
    (b : Work.Description n f ord) (i : X) (r : D.D.R) : W :=
  let row := (D.run X f dom b).1
  let g := row.2 i r
  let axis := Work.Index.fin (Bundle.Apply.degree n A+1)
  .pair (tab D.query (fun j => Z (row.1.ask i r j)))
    (.pair (.nat g.yes.val)
      (.pair (tab D.query fun j => tab axis fun j' => .nat (g.read j j').val)
        (.pair (tab (Work.Index.fin _) fun j => .nat (g.write j).val)
          (gateTable (Work.Index.fin D.l) (p.gates X f dom b i r)))))

def answer (Z : D.D.Z ↪ W) (p : Physical D) (dom : Fintype.card X ≤ n)
    (b : Work.Description n f ord) (axis : Work.Index X) :=
  W.pair (header D) (tab axis fun i => tab D.seed (rawRow Z p dom b i))

/-- Uniformity required of the external *single* decoder. No PCP
    iteration, tape recoding, degree reduction or graph operation occurs
    in this predicate. The label representation must agree across calls. -/
def Returns (g : W → W) (p : Physical D) (Z : D.D.Z ↪ W) : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (f : (X → S) → Prop)
    (ord : S ≃ Fin (Fintype.card S)) (dom : Fintype.card X ≤ n)
    (b : Work.Description n f ord) (loc : X → W)
    (code : W), Coded loc code b →
    g (ask n T b.width (ids (Fintype.card S)) (tab b.axis loc) code) =
      answer Z p dom b b.axis

variable {p : Parameters} {E : Work.Provider p} {L : Class} {m : Native L}

structure Routine (m : Native L) (Q : Tables E) where
  raw : W → W
  poly : m.poly raw
  uniform : ∀ (n T : ℕ) (start : p.first ≤ n) (low : (n:ℝ)^(-p.α) ≤ 1/(T:ℝ))
    (half : 1/(T:ℝ) ≤ 1/2) (ht : 16 ≤ T) (hn : 2 ≤ n) (bits : Bundle.Apply.degree n p.A+4 ≤ T)
    (S : Type) [Fintype S] [Nonempty S] (small : (Fintype.card S:ℝ) ≤ (n:ℝ)^p.γ)
    (short : Fintype.card S ≤ T^10) (enough : T^4096 ≤ n),
    ∃ Z, Returns raw (Q.emit n T start low half ht hn bits S small short enough) Z

variable {M : Bundle} {u a : ℕ} (s : Source M (u^8) a)
    {Q : Tables E} (r : Routine m Q) (ok : p.Fits a) (large : minimum p a ≤ u)

theorem at_level : ∃ Z, Returns r.raw (Q.scale ok large s.state.P) Z := by
  let h := available large
  let d := domain ok h.2.1 h.2.2 s.state.P
  exact r.uniform (Bundle.Apply.length (u^8) a) (u^8) d.1 d.2.1 d.2.2.1 h.2.1
    (le_trans (by have := h.2.1;omega : 2 ≤ u^8) (Nat.le_self_pow (by have := ok.1;omega) _))
    ((step_size large).trans (Nat.pow_le_pow_right (by have := h.1;omega) (by decide)))
    (M.S × Bool) d.2.2.2.1 (s.state.P.alphabet (by have := h.2.1;omega))
    (Nat.pow_le_pow_right (by have := h.2.1;omega) (by have := ok.1;omega))

def question (a : ℕ) (w : W) : W :=
  let t := w.fst.fst.list.length ^ 8
  let l := W.pair w.fst.snd w.snd
  ask (Bundle.Apply.length t a) t (t^a) (ids (Book.pairs l).list.length) (points l) (Emit.gates l)

def requests (g : W → W) (a : ℕ) (w : W) : W :=
  seq (w.snd.fst.snd.fst.list.map (fun y => g (question a (.pair w y))))

theorem question_poly (ops : CheckOps m) (a : ℕ) : m.poly (question a) := by
  have root := m.left (m.left m.identity)
  have t := Scale.fixed_pow (m.len root) 8
  have pow := Scale.fixed_pow t (30*a)
  have sz := check_range ops root (n:=fun w => Bundle.Apply.length (w.fst.fst.list.length^8) a) pow
    ((CheckWork.Small.par.pow 8).pow (30*a))
    (fun s => Nat.pow_le_pow_left (Nat.pow_le_pow_left (s.fst.fst.len_bound.trans
      (Nat.le_add_right _ _)) _) _)
  have nt := check_range ops root (n:=fun w => w.fst.fst.list.length^8) t
    (CheckWork.Small.par.pow 8)
    (fun s => Nat.pow_le_pow_left (s.fst.fst.len_bound.trans (Nat.le_add_right _ _)) _)
  have y := m.pair (m.right (m.left m.identity)) (m.right m.identity)
  have out := m.pair sz (m.pair nt (m.pair (Scale.fixed_pow t a)
    (m.pair (ids_poly (m.compose y (Book.pairs_poly m)))
      (m.pair (m.compose y (points_poly m)) (m.compose y (Emit.gates_poly ops))))))
  exact out

theorem requests_poly (ops : CheckOps m) (a : ℕ) : m.poly (requests r.raw a) :=
  m.map (m.left (m.right (m.left (m.right m.identity))))
    (m.compose (question_poly ops a) r.poly)

theorem code_ok (x : M.X) (ht : 16 ≤ u^8) (ha : 225 ≤ a) :
    letI := s.eqX
    Coded (location s x) (Emit.gates (localState s x)) ((Book.input s).description ht ha x) := by
  letI := s.eqX
  refine ⟨?_,fun d e => Emit.description_ok s x (by
    rintro (b|⟨i,j⟩)
    · exact e (.inl b)
    · exact e (.inr (i,j))) ht ha⟩
  letI := s.eqE
  letI := s.eqI
  rintro ⟨i,j⟩ ⟨i',j'⟩
  simp [location,Slots.wire,edgeId,addr_eq,Subtype.ext_iff]

theorem question_ok (x : M.X) (ht : 16 ≤ u^8) (ha : 225 ≤ a) :
    letI := s.eqX
    question a (.pair (.pair (ids u) (state s)) (addr s.state.order.X x)) =
      ask (Bundle.Apply.length (u^8) a) (u^8) ((Book.input s).description ht ha x).width
        (ids (Fintype.card (Alphabet M))) (tab (Data.positions s.state x) (location s x))
        (Emit.gates (localState s x)) := by
  letI := s.eqX
  change ask (Bundle.Apply.length ((ids u).list.length^8) a) ((ids u).list.length^8)
    (((ids u).list.length^8)^a) (ids (Book.pairs (localState s x)).list.length)
    (points (localState s x)) (Emit.gates (localState s x)) = _
  rw [ids_length,Book.pairs_ok,tab_list,List.length_map,Work.Index.size,points_ok]
  rfl

def supply {C k A : ℕ} {D : Work.Decoder (Bundle.Apply.length (u^8) a) (u^8) A C k (Alphabet M)}
    (v : Physical D) (Z : D.D.Z ↪ W) (ht : 16 ≤ u^8) (ha : 225 ≤ a)
    (x : M.X) :=
  letI := s.eqX
  letI : Nonempty (s.state.P.Position x) := ⟨Emit.anchor s x,s.state.P.net.o⟩
  let b := (Book.input s).description ht ha x
  let h := (Work.description.mp (show Nonempty (Work.Description (Bundle.Apply.length (u^8) a)
    (Build.Data.input s.state x) (Book.input s).ordinal) from ⟨b⟩)).arity
  answer Z v h b (Build.Data.positions s.state x)

theorem requests_ok :
    ∃ Z, requests r.raw a (.pair (ids u) (state s)) =
      tab s.state.order.X (supply s (Q.scale ok large s.state.P) Z (available large).2.1 ok.1) := by
  letI := s.eqX
  obtain ⟨Z,call⟩ := at_level s r ok large
  refine ⟨Z,?_⟩
  change seq ((ids s.state.order.X.items.length).list.map
    (fun y => r.raw (question a (.pair (.pair (ids u) (state s)) y)))) = _
  rw [ids_addr,tab_list,List.map_map]
  apply congrArg seq
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_def,question_ok s x (available large).2.1 ok.1]
  letI : Nonempty (s.state.P.Position x) := ⟨Emit.anchor s x,s.state.P.net.o⟩
  let b := (Book.input s).description (available large).2.1 ok.1 x
  let h := (Work.description.mp (show Nonempty (Work.Description (Bundle.Apply.length (u^8) a)
    (Build.Data.input s.state x) (Book.input s).ordinal) from ⟨b⟩)).arity
  exact call _ _ _ h b (location s x) _ (code_ok s x _ _)

end Decode

end SharpFlow.Advice.Eliminate.GamePoly
