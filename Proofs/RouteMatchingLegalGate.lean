import MatrixWorkGap
import RouteMatchingBudget
namespace SharpFlow.Tests.Ports.Numbered.LocalLegal
open FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
open SharpFlow.Advice SharpFlow.Advice.Eliminate
open MatrixWork
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 260000

/-- All six relations on one ordered triple. Single- and two-input
    constraints occur repeatedly, with unused coordinates ignored. -/
structure Record (I : Type) where
  a : I
  b : I
  c : I
  bit : Bool
  band : Bool
  bnot : Bool
  copy : Bool
  one : Bool
  zero : Bool

variable {I K : Type}

def capture (g : Gates I) (p : I × I × I) : Record I :=
  let (i,j,k) := p
  ⟨i,j,k,g.bit i,g.band i j k,g.bnot i j,g.copy i j,g.one i,g.zero i⟩

def triples (w : Index I) := w.prod (w.prod w)

variable [Field K] [DecidableEq K]
def check (v : I → K) (r : Record I) : Bool :=
  let a := v r.a
  let b := v r.b
  let c := v r.c
  decide (r.bit = true → a*a = a) &&
  decide (r.band = true → c = a*b) &&
  decide (r.bnot = true → b = 1-a) &&
  decide (r.copy = true → b = a) &&
  decide (r.one = true → a = 1) &&
  decide (r.zero = true → a = 0)

theorem accepts {g : Gates I} {C : Circuit I} (ok : g.Correct C)
    (w : Index I) (o : I) (v : I → K) :
    (decide (v o = 1) && ((triples w).items.map (capture g)).all (check v)) = true ↔
      Game.Valid C o v := by
  rw [Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,List.forall_mem_map]
  have h : (∀ a ∈ (triples w).items, check v (capture g a) = true) ↔
      Checks C v (fun i j => v i * v j) := by
    simp only [Prod.forall,(triples w).covers,forall_const,check,capture,
      Bool.and_eq_true,decide_eq_true_iff,ok.bit,ok.band,ok.bnot,ok.copy,ok.one,ok.zero,and_assoc]
    constructor
    · intro q
      exact ⟨fun i => (q i o o).1,fun i j k => (q i j k).2.1,
        fun i j => (q i j o).2.2.1,fun i j => (q i j o).2.2.2.1,
        fun i => (q i o o).2.2.2.2.1,fun i => (q i o o).2.2.2.2.2⟩
    · intro q i j k
      exact ⟨q.bit i,q.band i j k,q.bnot i j,q.copy i j,q.one i,q.zero i⟩
  exact and_congr_right fun _ => h

/-- One transcript list for all the left vertices. The gate table
    of each vertex is read once, before any local transcript is tried. -/
def scan {X : Type} (xs : Index X) (w : Index I) (o : I) (g : X → Gates I)
    (words : Index (I → K)) : Bool :=
  let ts := (triples w).items
  xs.items.all fun x =>
    let data := ts.map (capture (g x))
    words.items.any fun v => decide (v o = 1) && data.all (check v)

theorem scan_ok {E X Y L S J : Type} {G : Projection E X Y L S}
    (B : G.LocalWires K I J) (xs : Index X) (w : Index I)
    (g : X → Gates I) (ok : ∀ x, (g x).Correct (B.C x)) (ws : Index (I → K)) :
    scan xs w B.o g ws = true ↔ ∀ x, ∃ l, G.valid x l := by
  simp only [scan,List.all_eq_true,List.any_eq_true,xs.covers,forall_const,ws.covers,true_and]
  constructor
  · intro pass x
    obtain ⟨v,h⟩ := pass x
    exact ⟨B.decode x v,B.legal x v ((accepts (ok x) w B.o v).mp h)⟩
  · intro h x
    obtain ⟨l,good⟩ := h x
    exact ⟨B.encode x l,(accepts (ok x) w B.o _).mpr (B.lawful x l good)⟩

end SharpFlow.Tests.Ports.Numbered.LocalLegal

