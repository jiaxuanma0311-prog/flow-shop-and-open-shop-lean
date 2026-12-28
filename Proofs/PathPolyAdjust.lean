import PathPolyBase
import UniformWorkTraversal

namespace SharpFlow.Advice.Eliminate.UniformWork.PathPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 3500
variable {D : Class} {m : Native D}

open PathWork

/-- Reading an ill-typed word is total. Missing numerical or Boolean
fields are defaulted by the register projections. No decoding step
tests whether the advice satisfies any statistical condition. -/
def readSymbol (x : W) : Symbol :=
  ((x.fst.fst.ok,x.fst.snd.ok),(x.snd.list.map W.num).toArray)

def readRow (x : W) := (x.list.map readSymbol).toArray
def readRows (x : W) := (x.list.map readRow).toArray

private theorem mapSelf {α : Type} (x : Array α) :
    (x.toList.map (fun y => y)).toArray = x := by
  change (x.toList.map id).toArray = x
  rw [List.map_id,Array.toArray_toList]

theorem read_symbol (x : Symbol) : readSymbol (encSymbol x) = x := by
  simp only [readSymbol,encSymbol,encMode,W.fst,W.snd,W.ok,list_seq,List.map_map,
    Function.comp_def,W.num,List.map_id_fun,List.map_id,Array.toArray_toList]
  rw [mapSelf]

theorem read_row (x : Array Symbol) : readRow (encRow x) = x := by
  simp only [readRow,encRow,list_seq,List.map_map,Function.comp_def,read_symbol,
    List.map_id_fun,List.map_id,Array.toArray_toList]
  rw [mapSelf]

theorem read_rows (x : Array (Array Symbol)) : readRows (encRows x) = x := by
  simp only [readRows,encRows,list_seq,List.map_map,Function.comp_def,read_row,
    List.map_id_fun,List.map_id,Array.toArray_toList]
  rw [mapSelf]

theorem normalize (m : Native D) : m.poly (fun s => rows (readRows s)) := by
  have r := m.right m.identity
  have mode := m.pair (m.neg (m.neg (m.left (m.left r)))) (m.neg (m.neg (m.right (m.left r))))
  have ports := m.map (m.right r) (m.add r (m.const (.nat 0)))
  have f := m.map m.identity (m.map r (m.pair mode ports))
  simp only [W.fst,W.snd,W.ok,W.num,Bool.not_not,Nat.add_zero] at f
  simpa only [readRows,readRow,readSymbol,rows,row,symbol,vector,nums,List.toList_toArray,
    List.map_map,Function.comp_def] using f

end SharpFlow.Advice.Eliminate.UniformWork.PathPoly
