import T4.SatProof

/-! Word costs for explicit clause and occurrence scans. The source formula is
a random-access array indexed by clause and one of three columns. A branch,
constant-size record, equality of indices, list cell, addition and array read
are constant-cost operations. For the transformed formula every lookup follows
a bounded number of branches and performs at most one input read. -/

namespace FinalT4
variable {C V A : Type}

def fetch (f : Formula C V) (o : (C × Bool) × Fin 3) :
    ((V ⊕ Option C) × Bool) × Nat :=
  let c := o.1.1
  let j := o.2
  if o.1.2 then
    if j = 0 then ((.inr (some c),false),6)
    else if j = 1 then (injectLit C (f c 2),10)
    else ((.inr none,true),7)
  else
    if j = 0 then (injectLit C (f c 0),9)
    else if j = 1 then (injectLit C (f c 1),10)
    else ((.inr (some c),true),7)

theorem fetch_spec (f : Formula C V) (o : (C × Bool) × Fin 3) :
    (fetch f o).1 = transform f o.1 o.2 ∧ (fetch f o).2 ≤ 10 := by
  rcases o with ⟨⟨c,b⟩,j⟩
  unfold fetch transform
  dsimp
  split <;> split <;> try split
  all_goals exact ⟨rfl,by simp⟩

/-- Count and collect all occurrences. One query per iteration, charged at
the full cost for the transformed input. -/
def collectOcc [DecidableEq V] (g : Formula C V) (v : V) :
    List (C × Fin 3) → (List (C × Fin 3) × Nat) × Nat
  | [] => (([],0),1)
  | o :: os =>
    let a := collectOcc g v os
    if (g o.1 o.2).1 = v then ((o :: a.1.1,a.1.2+1),a.2+18)
    else (a.1,a.2+15)

theorem collectOcc_spec [DecidableEq V] (g : Formula C V) (v : V) (l : List (C × Fin 3)) :
    (collectOcc g v l).1 =
      (let os := l.filter fun o => decide ((g o.1 o.2).1 = v)
       (os,os.length)) ∧ (collectOcc g v l).2 ≤ 18*l.length+1 := by
  induction l with
  | nil => simp [collectOcc]
  | cons o l ih =>
    rcases ih with ⟨h1,h2⟩
    by_cases h : (g o.1 o.2).1 = v
    · simp [collectOcc,h,h1]; omega
    · simp [collectOcc,h,h1]; omega

def findOcc [DecidableEq A] (o : A) : List A → Nat × Nat
  | [] => (0,1)
  | a :: l => if a = o then (0,4) else
      let r := findOcc o l
      (r.1+1,r.2+5)

theorem findOcc_spec [DecidableEq A] (o : A) (l : List A) :
    (findOcc o l).1 = l.idxOf o ∧ (findOcc o l).2 ≤ 5*l.length+1 := by
  induction l with
  | nil => simp [findOcc]
  | cons a l ih =>
    by_cases h : a = o
    · simp [findOcc,h]; omega
    · simp [findOcc,h,List.idxOf_cons,ih.1]; omega

variable [Catalog C] [DecidableEq V] (g : Formula C V)

/-- Generate the position list (including all six columns for each original
clause), then scan it. Costs include emitting the position records. -/
def runOcc (v : V) : (List (C × Fin 3) × Nat) × Nat :=
  let l := positions (C:=C)
  let r := collectOcc g v l
  (r.1,r.2 + 8*l.length+6)

theorem runOcc_eq (v : V) : (runOcc g v).1 = (occList g v,k g v) :=
  (collectOcc_spec g v positions).1

theorem runOcc_cost [Fintype C] (v : V) : (runOcc g v).2 ≤ 78*Fintype.card C+7 := by
  have h := (collectOcc_spec g v positions).2
  unfold runOcc
  dsimp only
  rw [positions_length] at h ⊢
  omega

def runK (v : V) : Nat × Nat :=
  let r := runOcc g v
  (r.1.2,r.2+1)

theorem runK_eq (v : V) : (runK g v).1 = k g v := congrArg Prod.snd (runOcc_eq g v)

theorem runK_cost [Fintype C] (v : V) : (runK g v).2 ≤ 100*(Fintype.card C+1) := by
  have h := runOcc_cost g v
  simp only [runK]
  omega

variable [DecidableEq C]

def runRank (o : C × Fin 3) : Nat × Nat :=
  let r := runOcc g (g o.1 o.2).1
  let i := findOcc o r.1.1
  (i.1,r.2+i.2+12)

theorem runRank_eq (o : C × Fin 3) : (runRank g o).1 = rank g o := by
  simp only [runRank,runOcc_eq]
  exact (findOcc_spec o _).1

theorem runRank_cost [Fintype C] (o : C × Fin 3) :
    (runRank g o).2 ≤ 100*(Fintype.card C+1) := by
  let v := (g o.1 o.2).1
  have h := runOcc_cost g v
  have q := (findOcc_spec o (occList g v)).2
  have t : (occList g v).length ≤ 3*Fintype.card C := k_le g v
  simp only [runRank,runOcc_eq]
  unfold v at *
  omega

end FinalT4
