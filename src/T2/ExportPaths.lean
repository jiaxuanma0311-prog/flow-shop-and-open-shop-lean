import T2.PathSize
import MatrixWorkMain
import RouteMatchingTransport

namespace FinalT2.Export
open SharpFlow SharpFlow.Tests SharpFlow.Tests.Ports.Numbered
open FinalT2.Path
open SharpFlow.Tests.Ports
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 1200

def port (H : Provider) : PortMap := fun b x i =>
  (Numbered.read (Numbered.compile H (2^b) (2^13)).1
    ⟨x % 2^b,Nat.mod_lt _ (by positivity)⟩
    (⟨i % 2^13,Nat.mod_lt _ (by positivity)⟩ : Fin (2^13))).val

def transition (H : Provider) (b : ℕ) (x : Fin (2^b)) (i : Fin (2^13)) : Fin (2^b) :=
  Numbered.read (Numbered.compile H (2^b) (2^13)).1 x i

theorem port_spec (H : Provider) (b : ℕ) (x : Fin (2^b)) (i : Fin (2^13)) :
    port H b x.val i.val = (transition H b x i).val := by
  simp only [port,transition,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt i.isLt]

theorem port_spectral (H : Provider) (b : ℕ) : Spectral (transition H b) :=
  Numbered.fixed H (Equiv.refl (Fin (2^b)))

theorem port_perm (H : Provider) (b : ℕ) (i : Fin (2^13)) :
    Function.Bijective (fun x => transition H b x i) :=
  Numbered.bij H (Equiv.refl (Fin (2^b))) i

def level (P e : ℕ) : Fin (P+1) := ⟨P-e,by omega⟩
def family (H : Provider) (P : ℕ) (hp : 2 ≤ P) :
    Family P (Fin (2^seedBits P)) where
  size := 2^depth P
  pos := by positivity
  path e := path P hp (port H) (level P e)
  bounded e _ w := (output_path P hp (port H) (level P e) w).2
  inc e _ w := (output_path P hp (port H) (level P e) w).1

def toArray {P N : ℕ} (u : Family P (Fin N)) : MatrixWork.PathTable :=
  (List.ofFn fun e : Fin P =>
    (List.ofFn fun z : Fin N => (List.ofFn (u.path e.val z)).toArray).toArray).toArray

theorem exactArray {P N : ℕ} (u : Family P (Fin N)) : MatrixWork.Realizes (toArray u) u := by
  intro e he z j
  simp only [MatrixWork.fetch,toArray, List.getElem?_toArray,List.getElem?_ofFn,he,
    z.isLt,j.isLt,↓reduceDIte,Option.bind]

def table (H : Provider) (P : ℕ) (hp : 2 ≤ P) : MatrixWork.PathTable :=
  toArray (family H P hp)

theorem realizes (H : Provider) (P : ℕ) (hp : 2 ≤ P) :
    MatrixWork.Realizes (table H P hp) (family H P hp) :=
  exactArray _

def seedConstant := 1+2*treeFactor+(treeFactor+1)*(25+13*60*200000*cols)

theorem seeds (P : ℕ) (large : Large P) : 2^seedBits P ≤ 2^(seedConstant*P) :=
  Nat.pow_le_pow_right (by decide) (seed_length P large)

#print axioms port_spec
#print axioms port_spectral
#print axioms port_perm
#print axioms realizes
#print axioms seeds
end FinalT2.Export
