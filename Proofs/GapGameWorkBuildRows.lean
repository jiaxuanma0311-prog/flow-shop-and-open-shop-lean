import GapGameWorkBuildMask
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build.Mask
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4800

open Raw
variable {l c d : ℕ} {J S K U : Type}
    {input : U ↪ (Fin (d+1) → Bool)}
    {code : S ↪ (Fin (c+1) → Bool)} {bits : S ↪ (K → Bool)} {g : (J → U) → Option S}

def converted [Fintype S] [Fintype K] [DecidableEq S] [DecidableEq K]
    (Y : Index S) (V : Index K) (bits : S ↪ (K → Bool)) (B : Gate l input code g)
    (m : Mask B.net) : Mask (Build.convert Y V bits B).net :=
  let tape : Index (Recode.Tape l c S K) :=
    (Index.fin l).sum ((V.opt).sum ((Index.fin (c+1)).sum (Y.prod (Index.fin (c+2)))))
  rename (number tape) (recode bits B m)

def protectedNet [Fintype J] [DecidableEq J] (Q : Index J) (V : Index U) [Nonempty U]
    (B : Gate l input bits g) (covered : ∃ w, Codes input w) (m : Mask B.net) :
    Mask (Build.protect Q V B covered).net :=
  let tape : Index (Wires l J d) :=
    (Index.fin l).sum (Q.prod ((Index.fin (d+1)).sum (Index.fin (d+2))))
  rename (number tape) (guard B (limit V input) m)

variable {M : Bundle} {u a h : ℕ} {r : M.Input u a h} {I C : Type}
  [Fintype I] [DecidableEq I] [DecidableEq r.J]
def machine (B : Check r I C) (hu : 16 ≤ u) (e : M.E) (seed : r.R)
    (m : Mask (B.net e seed))
    (W : Fin (r.d+1) → ZMod r.q → ZMod r.q) (hw : W = r.weight hu) :
    Mask (B.machine hu e seed) := by
  letI := m.band
  letI := m.bnot
  letI := m.copy
  letI := m.one
  letI := m.zero
  letI : Fintype (ZMod r.q) := inferInstance
  letI : DecidableEq (Check.Cell r I) := inferInstance
  constructor <;> intros <;> simp only [Check.machine,←hw] <;> infer_instance

variable {hu : 16 ≤ u}
def bank [DecidableEq M.Y] [Fintype C] [DecidableEq C]
    (B : Rows r hu I C J) (p : Addresses M ((u^8)^24)) (x : r.R × M.Y)
    (m : ∀ e, Mask (B.net e x.1)) : Mask (B.bank p x).circuit := by
  letI := fun e => (m e).band
  letI := fun e => (m e).bnot
  letI := fun e => (m e).copy
  letI := fun e => (m e).one
  letI := fun e => (m e).zero
  constructor <;> intros <;> simp only [Net.Bank.circuit,Rows.bank] <;> infer_instance

/-- Construct the next truth table from row chips, the address
    dictionary and the current interpolation coefficient table. -/
def presentation [DecidableEq M.Y] [Fintype C] [DecidableEq C]
    (B : Check r I C) (hu : 16 ≤ u) (p : Addresses M ((u^8)^24))
    (m : ∀ e seed, Mask (B.net e seed))
    (W : Fin (r.d+1) → ZMod r.q → ZMod r.q) (hw : W = r.weight hu)
    (x : r.R × M.Y) : Mask (((B.row hu).presentation p).net x) :=
  bank (B.row hu) p x (fun e => machine B hu e x.1 (m e x.1) W hw)

#print axioms presentation
end FlowShop.Game.Projection.Bundle.Apply.Work.Build.Mask
