import SearchPolyCNFSource
namespace SharpFlow.Advice.Eliminate.SearchPoly.CNF

open FlowShop.OpenShop.Global.Assembly.Construction (Cl)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (Literal)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Registers Sampling.Flexible
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open FlowShop.OpenShop.Global.Assembly.Construction (allFin)
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse (rankRun rank_hit rank_spec)
open FlowShop.OpenShop.Global.Assembly.Construction.Work (walk walk_values)

/-- The measured search stops at the first occurrence. Occurrences may
repeat and their numeric names need not be small. -/
theorem rank_fee (x : ℕ) (ys : List ℕ) (mem : x ∈ ys) :
    (rankRun x ys).2 = FlowShop.OpenShop.Global.Assembly.Construction.Sparse.rank x ys + 1 := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : x = y
    · simp only [rankRun,FlowShop.OpenShop.Global.Assembly.Construction.Sparse.rank,h,if_true]
    · rw [rankRun, if_neg h,FlowShop.OpenShop.Global.Assembly.Construction.Sparse.rank,if_neg h]
      exact congrArg (· + 1) (ih ((List.mem_cons.mp mem).resolve_left h))

theorem col_fee {n : ℕ} (ns : List ℕ) (u : Column n) (l : ns.length = width n)
    (mem : ∀ j, (u j).1 ∈ ns) :
    (columnRun ns u).2 = (List.ofFn fun i => (column ns u i).1.val).sum + (n+1)*4 := by
  have calc_row (j : Cl n) :
      (numberRun n ns (u j)).2 = (column ns u j).1.val + 2 := by
    have k := (rank_hit (mem j)).1
    rw [l] at k
    simp only [column,row_spec,numberRun,rank_fee _ _ (mem j),(rank_spec _ _).1,
      Nat.mod_eq_of_lt k]
  have scan (js : List (Cl n)) :
      (walk (fun i => numberRun n ns (u i)) js).2 =
      (js.map (fun i => (column ns u i).1.val)).sum + js.length*3 := by
    induction js with
    | nil => simp [walk]
    | cons j js ih =>
      rw [walk,List.map_cons,List.sum_cons,List.length_cons]
      dsimp only
      rw [calc_row,ih]
      omega
  rw [columnRun]
  dsimp only
  rw [scan,walk_values,List.length_map,allFin,map_array,List.length_ofFn]
  omega

def readFees (p : P) := ((p.map P.arg.r.l).sum).add (p.len.mul (.lit 4))

theorem readFees_at {n i : ℕ} {w : W} {p : P}
    {ns : List ℕ} {u : Column n} (l : ns.length = width n) (mem : ∀ j, (u j).1 ∈ ns)
    (h : p.go i w = cm (column ns u)) :
    (readFees p).go i w = .nat (columnRun ns u).2 := by
  rw [col_fee ns u l mem]
  simp only [readFees,P.go,h,cm,codeArray,list_seq,List.length_ofFn,map_array,codePair,
    W.snd,W.fst,W.num,idx]

def feeP := ((readFees P.arg.l).add (readFees P.arg.r.l)).add (readFees P.arg.r.r)

def fees (xs : List Clause) :=
  let u := Uniform.input xs
  let ns := namesFor xs
  (columnRun ns u.1).2 + (columnRun ns u.2.1).2 + (columnRun ns u.2.2).2

theorem fee_at (xs : List Clause) :
    feeP.go 0 (packP.eval (formula xs)) = W.nat (fees xs) := by
  let u := Uniform.input xs
  let ns := namesFor xs
  let w := packP.eval (formula xs)
  have l : ns.length = width (countRows xs) := pool_size _ _ _
  have inNames (v : Column (countRows xs)) (i : Cl (countRows xs)) :
      (v i).1 ∈ names v := List.mem_ofFn.mpr ⟨i,rfl⟩
  have x : P.arg.l.go 0 w = cm (column ns u.1) := by unfold w; rw [pack_at]; rfl
  have y : P.arg.r.l.go 0 w = cm (column ns u.2.1) := by unfold w; rw [pack_at]; rfl
  have z : P.arg.r.r.go 0 w = cm (column ns u.2.2) := by unfold w; rw [pack_at]; rfl
  have hx := readFees_at l (fun j => by simp [ns,namesFor,pool,u,inNames]) x
  have hy := readFees_at l (fun j => by simp [ns,namesFor,pool,u,inNames]) y
  have hz := readFees_at l (fun j => by simp [ns,namesFor,pool,u,inNames]) z
  change feeP.go 0 w = _
  rw [feeP,P.go,P.go,hx,hy,hz]
  rfl

theorem prep_eq (xs : List Clause) :
    Wiring.preparation xs = 5*xs.length+2+vars xs+fees xs := by
  have l : (namesFor xs).length = vars xs := pool_size _ _ _
  rw [← l]
  dsimp only [Wiring.preparation,fees,namesFor]
  omega

end SharpFlow.Advice.Eliminate.SearchPoly.CNF
