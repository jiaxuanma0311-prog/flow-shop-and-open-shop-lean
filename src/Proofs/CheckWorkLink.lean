import CheckWorkDP
import CheckWorkProgram

namespace SharpFlow.Advice.Eliminate.CheckWork
set_option exponentiation.threshold 3000
set_option maxRecDepth 2500
set_option maxHeartbeats 180000

theorem dimR (i : ℕ) : dR.val i = R i := rfl
theorem dimA (i : ℕ) : dA.val i = A i := by
  change 2^26 * (2^(((i+2)^60 - 1).log2 + 1))^13 = _
  rw [A,←pow_mul,←pow_mul,Nat.mul_comm _ 13]
theorem dimW (i : ℕ) : dW.val i = W i := rfl
theorem dimQ (i : ℕ) : dQ.val i = Q i := rfl
theorem dimT (i : ℕ) : dT.val i = numT i := by
  change W i * Q i * dA.val i = _
  rw [dimA,numT]
theorem dimX (i : ℕ) : dX.val i = numX i := by
  change R i * W i * dA.val i = _
  rw [dimA,numX]
theorem dimY (i : ℕ) : dY.val i = numY i := by
  change (dT.val i + 1) * Q i + Q i = _
  rw [dimT,numY]

namespace Build
open Code

theorem guard (i : ℕ) (x w : Bits) (t : Bool) (d n : Dim) :
    (ok t d n).eval i x w [] = missing (d.val i) (n.val i) (if t then w else x) := rfl

theorem arc_eq (i : ℕ) (x w : Bits) (a j q k : ℕ) (s : List ℕ) :
    arc.eval i x w (a::j::q::k::s) = input w (addr (Q i) (trans i k q a) j) := by
  change input w (addr (Q i) (addr (dA.val i) (addr (Q i) k q) a) j) = _
  rw [dimA,trans]

theorem letter_eq (i : ℕ) (x w : Bits) (a j q k r : ℕ) :
    useLetter.eval i x w [a,j,q,k,r] = rowMask i x r k a := by
  change input x (addr (dA.val i) (addr (W i) r k) a) = _
  rw [dimA,rowMask]

theorem count_eq (i : ℕ) (x w : Bits) (s : List ℕ) (mask : Code) (f : ℕ → ℕ → ℕ)
    (he : ∀ a j q k, mask.eval i x w (a::j::q::k::s) = f k a) :
    (count mask).eval i x w s = score i w f := by
  rw [count,eval,score]
  have a : (fun q => init.eval i x w (q::s)) = initial i w := by
    funext q
    change input w ((dT.val i+1)*Q i + q) = _
    rw [dimT,initial]
  have z : (fun j => output.eval i x w (j::s)) = start i w := by
    funext j
    change input w (addr (Q i) (dT.val i) j) = _
    rw [dimT,start]
  rw [a,z,dimW,dimQ]
  congr 1
  funext k q j
  rw [eval,dimA,coeff]
  apply congrArg (total (A i))
  funext p
  rw [eval,Op.run,arc_eq,he]

theorem ev_op (i : ℕ) (x w : Bits) (o : Op) (a b : Code) :
    (op o a b).eval i x w [] = o.run (a.eval i x w []) (b.eval i x w []) := rfl

theorem ev_zero (i : ℕ) (x w : Bits) (a b c : Code) :
    (zero a b c).eval i x w [] =
      if a.eval i x w [] = 0 then b.eval i x w [] else c.eval i x w [] := rfl

theorem scalar (c s b r h : ℕ) :
    Op.lt.run (Op.mul.run (Op.add.run (Op.mul.run c s) b) r)
      (Op.mul.run h (Op.mul.run b s)) = 1 ↔
    decide ((c*s+b)*r < h*(b*s)) = true := by
  simp [Op.run]

theorem compare_eq (i : ℕ) (x w : Bits) :
    compare.eval i x w [] = 1 ↔ test i x w = true := by
  have hf : fresh.eval i x w [] = freshCount i w :=
    count_eq i x w [] _ _ (fun _ _ _ _ => rfl)
  have hh : hits.eval i x w [] = hitCount i x w := by
    rw [hits,eval,hitCount,dimR]
    apply congrArg (total (R i))
    funext r
    exact count_eq i x w [r] _ _ (fun a j q k => letter_eq i x w a j q k r)
  have hb : base.eval i x w [] = (A i)^(W i) := by rw [base,eval,dimA,dimW]
  have hs : scale.eval i x w [] = (i+2)^110 := rfl
  have hr : (num dR).eval i x w [] = R i := rfl
  simp only [compare,ev_op,hf,hs,hb,hh,hr,test]
  exact scalar (freshCount i w) ((i+2)^110) ((A i)^(W i)) (R i) (hitCount i x w)

theorem cond (a b c : ℕ) (t : Bool) (h : c = 1 ↔ t = true) :
    ((if a = 0 then if b = 0 then c else 0 else 1) = 1 ↔
      (if a = 0 then if b = 0 then t else false else true) = true) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0 <;> simp [ha,hb,h]
  · simp [ha]

end Build

theorem run_eq (i : ℕ) (x w : Bits) : run i x w = check i x w := by
  apply Bool.eq_iff_iff.mpr
  rw [run,decide_eq_true_eq,verifier,Build.ev_zero,Build.guard,Dim.val,dimR,dimW,dimA,
    Build.ev_zero,Build.guard,Dim.val,dimT,Dim.val,dimQ,check]
  exact Build.cond (missing (R i * W i) (A i) x) (missing (numT i+1) (Q i) w)
    _ _ (Build.compare_eq i x w)

end SharpFlow.Advice.Eliminate.CheckWork
