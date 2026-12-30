import LiftPolyGate
namespace SharpFlow.Advice.Eliminate.LiftPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work LocalWires
open GamePoly GamePoly.Slots SharpFlow.RoutePoly
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6400
variable {D : Class} {m : Native D} {n d : ℕ}
variable {A B I J : Type}


open MatrixWork (localTape liftGates)

section
variable [DecidableEq I] (i : Work.Index I) (z : Tape n d I)

theorem active_ok : active (addressT i z) = true ↔ ∃ a x, z = localTape a x := by
  rcases z with (_|⟨a,_|⟨p,q⟩,x⟩) <;> simp [active,addressT,port,W.fst,W.snd,localTape]

theorem belongs_ok (a : Fin n) (x : I) :
    belongs (addressT (d:=d) i (localTape a x)) (addressT i z) = true ↔
      ∃ y, z = localTape a y := by
  rcases z with (_|⟨b,_|⟨p,q⟩,y⟩) <;>
    simp [belongs,active,addressT,port,W.fst,W.snd,localTape,Fin.ext_iff.symm,eq_comm]

end

variable {M : Bundle} {T b : ℕ} (s : Build.Source M T b) (v : Fin n → M.X)
    (z x y : Tape n d s.state.P.I)

def fn (v : Fin n → M.X) (d : ℕ) :=
  letI := s.eqI
  MatrixWork.liftGates (fun x => Wiring.gates (s.masks x)) s.state.P.net.o d v s.state.I

theorem gateAt_ok (a : Fin n) (j : s.state.P.I) :
    letI := s.eqX
    letI := s.eqI
    gateAt (state s) (vec s.state.order.X v) (addressT (d:=d) s.state.I (localTape a j)) =
      gateTable s.state.I (s.masks (v a)) := by
  letI := s.eqX
  letI := s.eqI
  rw [gateAt,localTape,addressT,W.fst,vec_at]
  exact read_gates s _

theorem bits_ok :
    letI := s.eqX
    letI := s.eqI
    unary 0 (state s) (vec s.state.order.X v) (addressT s.state.I z) =
      W.bit ((fn s v d).bit z) := by
  letI := s.eqX
  letI := s.eqI
  apply congrArg W.bit
  apply Bool.eq_iff_iff.mpr
  simp [fn,MatrixWork.liftGates,Wiring.gates,active_ok,s.state.I.covers]


theorem local_val (a : Fin n) (j : s.state.P.I) :
    letI := s.eqI
    (addressT (d:=d) s.state.I (localTape a j)).snd.snd = addr s.state.I j := by
  letI := s.eqI
  rfl

theorem out_val :
    letI := s.eqI
    (state s).snd.fst = addr s.state.I s.state.P.net.o := by
  letI := s.eqI
  rfl

private theorem pairL (x y : W) : (W.pair x y).fst = x := rfl
private theorem pairR (x y : W) : (W.pair x y).snd = y := rfl
private theorem bitB (b : Bool) : (W.bit b).ok = b := rfl

theorem one_ok :
    letI := s.eqX
    letI := s.eqI
    unary 1 (state s) (vec s.state.order.X v) (addressT s.state.I z) =
      W.bit ((fn s v d).one z) := by
  letI := s.eqX
  letI := s.eqI
  apply congrArg W.bit
  apply Bool.eq_iff_iff.mpr
  simp only [fn,MatrixWork.liftGates,List.any_eq_true,List.mem_finRange,s.state.I.covers,
    true_and,Bool.and_eq_true,decide_eq_true_eq,active_ok]
  constructor
  · rintro ⟨⟨a,i,rfl⟩,h⟩
    refine ⟨a,i,rfl,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h
  · rintro ⟨a,i,rfl,h⟩
    refine ⟨⟨a,i,rfl⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h

theorem zero_ok :
    letI := s.eqX
    letI := s.eqI
    unary 2 (state s) (vec s.state.order.X v) (addressT s.state.I z) =
      W.bit ((fn s v d).zero z) := by
  letI := s.eqX
  letI := s.eqI
  apply congrArg W.bit
  apply Bool.eq_iff_iff.mpr
  simp only [fn,MatrixWork.liftGates,List.any_eq_true,List.mem_finRange,s.state.I.covers,
    true_and,Bool.and_eq_true,decide_eq_true_eq,active_ok]
  constructor
  · rintro ⟨⟨a,i,rfl⟩,h⟩
    refine ⟨a,i,rfl,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h
  · rintro ⟨a,i,rfl,h⟩
    refine ⟨⟨a,i,rfl⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h

theorem bnot_ok :
    letI := s.eqX
    letI := s.eqI
    binary true (state s) (vec s.state.order.X v) (addressT s.state.I z) (addressT s.state.I x) =
      W.bit ((fn s v d).bnot z x) := by
  letI := s.eqX
  letI := s.eqI
  apply congrArg W.bit
  apply Bool.eq_iff_iff.mpr
  simp only [fn,MatrixWork.liftGates,List.any_eq_true,List.mem_finRange,s.state.I.covers,
    true_and,Bool.and_eq_true,decide_eq_true_eq,active_ok]
  constructor
  · rintro ⟨⟨⟨a,i,rfl⟩,hj⟩,h⟩
    obtain ⟨j,rfl⟩ := (belongs_ok _ _ _ _).mp hj
    refine ⟨a,i,j,⟨rfl,rfl⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h
  · rintro ⟨a,i,j,⟨rfl,rfl⟩,h⟩
    refine ⟨⟨⟨a,i,rfl⟩, (belongs_ok _ _ _ _).mpr ⟨j,rfl⟩⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h

theorem copy_ok :
    letI := s.eqX
    letI := s.eqI
    binary false (state s) (vec s.state.order.X v) (addressT s.state.I z) (addressT s.state.I x) =
      W.bit ((fn s v d).copy z x) := by
  letI := s.eqX
  letI := s.eqI
  apply congrArg W.bit
  apply Bool.eq_iff_iff.mpr
  simp only [fn,MatrixWork.liftGates,List.any_eq_true,List.mem_finRange,s.state.I.covers,
    true_and,Bool.and_eq_true,decide_eq_true_eq,active_ok]
  constructor
  · rintro ⟨⟨⟨a,i,rfl⟩,hj⟩,h⟩
    obtain ⟨j,rfl⟩ := (belongs_ok _ _ _ _).mp hj
    refine ⟨a,i,j,⟨rfl,rfl⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h
  · rintro ⟨a,i,j,⟨rfl,rfl⟩,h⟩
    refine ⟨⟨⟨a,i,rfl⟩, (belongs_ok _ _ _ _).mpr ⟨j,rfl⟩⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h

theorem band_ok :
    letI := s.eqX
    letI := s.eqI
    ternary (state s) (vec s.state.order.X v) (addressT s.state.I z) (addressT s.state.I x) (addressT s.state.I y) =
      W.bit ((fn s v d).band z x y) := by
  letI := s.eqX
  letI := s.eqI
  apply congrArg W.bit
  apply Bool.eq_iff_iff.mpr
  simp only [fn,MatrixWork.liftGates,List.any_eq_true,List.mem_finRange,s.state.I.covers,
    true_and,Bool.and_eq_true,decide_eq_true_eq,active_ok]
  constructor
  · rintro ⟨⟨⟨⟨a,i,rfl⟩,hj⟩,hk⟩,h⟩
    obtain ⟨j,rfl⟩ := (belongs_ok _ _ _ _).mp hj
    obtain ⟨k,rfl⟩ := (belongs_ok _ _ _ _).mp hk
    refine ⟨a,i,j,k,⟨⟨rfl,rfl⟩,rfl⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h
  · rintro ⟨a,i,j,k,⟨⟨rfl,rfl⟩,rfl⟩,h⟩
    refine ⟨⟨⟨⟨a,i,rfl⟩, (belongs_ok _ _ _ _).mpr ⟨j,rfl⟩⟩, (belongs_ok _ _ _ _).mpr ⟨k,rfl⟩⟩,?_⟩
    simp only [gateAt_ok,gateTable,pairL,pairR,local_val,get_tab,out_val,addr_eq,bitB,
      Wiring.gates,if_true,if_false,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,Bool.false_eq_true] at h ⊢
    exact h

end SharpFlow.Advice.Eliminate.LiftPoly
