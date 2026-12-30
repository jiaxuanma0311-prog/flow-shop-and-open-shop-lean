import JointScan
namespace FlowShop.CurrentPaths.Joint.Preorder
open Finset Seed Kernel ScanLaw
noncomputable section
variable {T : ℕ} {A C U : Type}

/-- A tape position uses fresh branch bits and port endpoint U. -/
structure Gate (A C U : Type) (T : ℕ) where
  next : C → A → C
  tick : C → A → U → Clock T → Clock T
  mono : ∀ c a u, Monotone (tick c a u)
  adv : ∀ c a u t, t ≤ tick c a u t

abbrev Tape (A C U : Type) (T : ℕ) := List (Gate A C U T)
def idle : Gate A C U T :=
  ⟨fun x _ => x, fun _ _ _ t => t, fun _ _ _ => monotone_id,fun _ _ _ _ => le_rfl⟩
def gateAt : Tape A C U T → ℕ → Gate A C U T
  | [], _ => idle
  | x::xs, n => if n=xs.length then x else gateAt xs n
def asBlock (xs : Tape A C U T) (d : Clock T) : Block A C U (T+2) :=
  ⟨fun n => (gateAt xs n).next, fun n => (gateAt xs n).tick,
   fun n => (gateAt xs n).mono,d⟩
variable [Fintype A] [Fintype U]
def test (f : Clock T → ℝ) : Tape A C U T → C → Clock T → ℝ
  | [], _, t => f t
  | x::xs, c, t => mean fun a => mean fun u =>
      test f xs (x.next c a) (x.tick c a u t)
theorem prefix_value (xs ys : Tape A C U T) (d : Clock T) (n : ℕ)
    (h : ∀ i < n, gateAt xs i = gateAt ys i) (c : C) (t : Clock T) :
    value (asBlock xs d) id n c t = value (asBlock ys d) id n c t := by
  induction n generalizing c t with
  | zero => rfl
  | succ n ih =>
    rw [value_step,value_step]
    have e := h n (Nat.lt_succ_self n)
    apply congrArg mean
    funext a
    apply congrArg mean
    funext u
    simp only [asBlock,e]
    exact ih (fun i h' => h i (Nat.lt_succ_of_lt h')) _ _
theorem compiled (xs : Tape A C U T) (d : Clock T) (c : C) (t : Clock T) :
    value (asBlock xs d) id xs.length c t = test (bit d.val) xs c t := by
  induction xs generalizing c t with
  | nil =>
    change (if decide (t < d) then (1:ℝ) else 0) = bit d.val t
    simp only [decide_eq_true_eq,bit,Fin.lt_def]
  | cons x xs ih =>
    rw [List.length_cons,value_step,test]
    have e : gateAt (x::xs) xs.length = x := by simp [gateAt]
    have h (i) (lt : i < xs.length) : gateAt (x::xs) i = gateAt xs i := by
      rw [gateAt,if_neg lt.ne]
    apply congrArg mean
    funext a
    apply congrArg mean
    funext u
    rw [prefix_value _ _ _ _ h]
    rw [ih]
    simp only [asBlock,e,id_eq]

def Computes (xs : Tape A C U T) (k : K T) : Prop :=
  ∀ f c t, test f xs c t = (k t).E f
theorem chain {xs ys : Tape A C U T} {k : K T} (h : Computes ys k)
    (f : Clock T → ℝ) (c : C) (t : Clock T) :
    test f (xs ++ ys) c t = test (fun u => (k u).E f) xs c t := by
  induction xs generalizing c t with
  | nil => exact h f c t
  | cons x xs ih => simp only [List.cons_append,test,ih]

abbrev Mode := Bool × Bool
def lift (on : Mode → Bool) (x : Gate A C U T) : Gate A (Mode × C) U T where
  next c a := (c.1,x.next c.2 a)
  tick c a u t := if on c.1 then x.tick c.2 a u t else t
  mono c a u := by cases e : on c.1 <;> simp only [e,↓reduceIte,Bool.false_eq_true]
                   · exact monotone_id
                   · exact x.mono _ _ _
  adv c a u t := by split; exact x.adv _ _ _ _; exact le_rfl

variable [Nonempty A] [Nonempty U]
theorem gate_test (xs : Tape A C U T) (on : Mode → Bool) (f : Clock T → ℝ)
    (m : Mode) (c : C) (t : Clock T) :
    test f (xs.map (lift on)) (m,c) t =
      if on m then test f xs c t else f t := by
  induction xs generalizing c t with
  | nil => simp [test]
  | cons x xs ih =>
    cases e : on m <;> simp [test,lift,ih,e,mean_const]

theorem cascade (xs ys : Tape A C U T) (q : K T) (h : Computes ys q)
    (f : Clock T → ℝ) (m : Mode) (c : C) (t : Clock T) :
    test f (xs.map (lift Prod.fst) ++ ys.map (lift Prod.snd)) (m,c) t =
    test (fun s => if m.2 then (q s).E f else f s) (xs.map (lift Prod.fst)) (m,c) t := by
  induction xs generalizing c t with
  | nil =>
    rw [List.map_nil,List.nil_append,gate_test,h,test]
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,test,lift,ih]

def selectGate (pick : A → Mode) : Gate A (Mode × C) U T :=
  ⟨fun c a => (pick a,c.2),fun _ _ _ t => t,fun _ _ _ => monotone_id,fun _ _ _ _ => le_rfl⟩
def cat (pick : A → Mode) (xs ys : Tape A C U T) : Tape A (Mode × C) U T :=
  selectGate pick :: (xs.map (lift Prod.fst) ++ ys.map (lift Prod.snd))

def Coins (cfg : Config) (pick : A → Mode) :=
  ∀ f : Mode → ℝ, mean (fun a => f (pick a)) =
    1/2*f (true,false) + (1/2-cfg.β)*f (false,true) + cfg.β*f (true,true)
theorem cat_test {cfg : Config} {pick : A → Mode} {xs ys : Tape A C U T}
    {p q : K T} (coins : Coins cfg pick) (a : Computes xs p) (b : Computes ys q) :
    Computes (cat pick xs ys) (Kernel.split cfg p q) := by
  intro f c t
  let score := fun m : Mode =>
    test f (xs.map (lift Prod.fst) ++ ys.map (lift Prod.snd)) (m,c.2) t
  rw [cat,test,Kernel.split,Law.forkE,Law.bindE]
  simp only [selectGate,mean_const]
  refine (coins score).trans ?_
  simp only [score,cascade _ _ q b,gate_test,Bool.false_eq_true,↓reduceIte]
  rw [a,a]
end
end FlowShop.CurrentPaths.Joint.Preorder

