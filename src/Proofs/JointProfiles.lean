import JointStable
import JointLaplace
import JointBinaryGap
import JointWeightsChildren
import JointOsc

namespace FlowShop.CurrentPaths.Joint.Survival
open Trace Forest Endpoints Orders Finset Records
noncomputable section
variable {D T : ℕ} (a : Sample (Fin (2^D)) T)

def walk (d j : ℕ) (w : Word) (m : ℕ) :=
  Tree.run a.step (grow a.cfg a.block d j w m)

def Inside (d j : ℕ) (w : Word) (m : ℕ) (e : Law (Clock T)) (W : Weight T) :=
  FitsAt a d w (value e (walk a d j w m) W (Forest.cap a.cfg j))

def Z (d : ℕ) (w : Word) (i : Clock T) :=
  part a d w (fun z => ind id i z.b)

def X (d : ℕ) (w : Word) (t : ℕ) :=
  if t = 0 then 0 else a.S * part a d w (occ (t-1))

def missing (d : ℕ) (w : Word) :=
  1 - part a d w (fun _ => 1)

end
end FlowShop.CurrentPaths.Joint.Survival
