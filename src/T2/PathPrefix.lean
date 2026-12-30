import T2.PathTrace
import JointSim

namespace FinalT2.Path

/-- Exact changes are integers in the corresponding cells. -/
inductive ExactRuns (P n : ℕ) (v : Node) :
    ℕ → Node → List Change → List Call → Prop
  | done {a x port} : Endpoint (g P) v x → a < n →
      ExactRuns P n v a x [] [⟨x,n-a,port⟩]
  | change {a x j y port ys xs} : Endpoint (g P) v x → a < j → x.edge ≤ y.base →
      ExactRuns P n v j y ys xs →
      ExactRuns P n v a x (⟨y,cell P n j,port⟩::ys) (⟨x,j-a,port⟩::xs)

inductive PrefixOf : List Call → List Call → Prop
  | nil {ys} : PrefixOf [] ys
  | step {x n m p xs ys} : n ≤ m → PrefixOf xs ys →
      PrefixOf (⟨x,n,p⟩::xs) (⟨x,m,p⟩::ys)

def shorten : List Call → ℕ → List Call
  | [], _ => []
  | x::xs,r =>
    if r = 0 then [] else
    ⟨x.node,min r x.count,x.port⟩::shorten xs (r-x.count)

theorem shorten_sum (xs : List Call) (r : ℕ) :
    ((shorten xs r).map Call.count).sum = min r (xs.map Call.count).sum := by
  induction xs generalizing r with
  | nil => simp [shorten]
  | cons x l ih =>
    rw [shorten]
    split
    · simp [*]
    · simp only [List.map_cons,List.sum_cons,ih]; omega

theorem PrefixOf.shorten (xs ys : List Call) (h : PrefixOf xs ys) (r : ℕ) :
    PrefixOf (Path.shorten xs r) ys := by
  induction h generalizing r with
  | nil => exact .nil
  | step a _ ih =>
    rw [Path.shorten]
    split
    · exact .nil
    · exact .step ((min_le_right _ _).trans a) (ih _)

variable {P n a b : ℕ} {v x y : Node} {ys : List Change}

theorem cover_exact (hp : 2 ≤ P) (h : Trail P n v a x ys b y) (bn : b < n)
    (port low : ℕ) (le : low ≤ a) :
    ∃ xs, ExactRuns P n v a x ys xs ∧ (xs.map Call.count).sum + a = n ∧
      PrefixOf xs (runs n port x low ys) := by
  induction h generalizing low with
  | @nil x a b e lim =>
    exact ⟨[⟨x,n-a,port⟩],.done e (by omega),by simp;omega,
      .step (Nat.sub_le_sub_left le n) .nil⟩
  | @cons x a j z r ys b y e lt step tail ih =>
    obtain ⟨left,right,_⟩ := cell_cover hp (by omega : 0 < j) (tail.bounds.1.trans_lt bn)
    obtain ⟨xs,ok,cost,pre⟩ := ih bn _ left
    refine ⟨⟨x,j-a,r⟩::xs,.change e lt step ok,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons];omega
    · exact .step ((Nat.sub_le_sub_right right a).trans (Nat.sub_le_sub_left le _)) pre

theorem actual_prefix (hp : 2 ≤ P) (u n : ℕ) (hn : 0 < n) (go : ¬v.stop) :
    let H := decode P hp v u n
    let x := first (g P) v u
    ∃ xs, ExactRuns P n v 0 x H.events xs ∧
      ∀ r ≤ n, ((shorten xs r).map Call.count).sum = r ∧
      PrefixOf (shorten xs r) (runs n H.finalPort x 0 H.events) := by
  intro H x
  obtain ⟨xs,ok,len,pre⟩ := cover_exact hp (decode_trail hp u n go)
    (Nat.sub_lt hn (by decide)) H.finalPort 0 le_rfl
  rw [Nat.add_zero] at len
  exact ⟨xs,ok,fun r le => ⟨by rw [shorten_sum,len,min_eq_left le],pre.shorten _ _ r⟩⟩

open FlowShop.CurrentPaths.Joint FlowShop.CurrentPaths.Joint.Kernel
noncomputable section
variable {T : ℕ}
abbrev Calls (T : ℕ) := Node → ℕ → K T

def chain (p : Calls T) : List Call → K T
  | [] => Law.pt
  | a::rest => fun t => (p a.node a.count t).bind (chain p rest)

theorem chain_increasing (q : Calls T) (hq : ∀ v n, Kernel.Ordered (q v n))
    (xs : List Call) : Kernel.Ordered (chain q xs) := by
  induction xs with
  | nil => intro n t u h; rw [chain];simp only [Law.ptE];exact earlier n h
  | cons x l ih =>
    intro n t u h
    have dom : Dominates (fun _ => q x.node x.count t) (fun _ => q x.node x.count u) :=
      fun _ j => hq _ _ j h
    simp only [chain,Law.bindE]
    exact dom.test _ (fun i => (indicator (chain q l i) n).1) (ih n) t

theorem chain_forward (q : Calls T) (hq : ∀ v n, Forward (q v n))
    (xs : List Call) : Forward (chain q xs) := by
  induction xs with
  | nil => exact fun _ _ => le_rfl
  | cons x l ih =>
    intro t z
    exact (hq x.node x.count t z.1).trans (ih _ z.2)

theorem right_to_left (p q : Calls T) (ord : ∀ v n, Kernel.Ordered (q v n))
    (adv : ∀ v n, Forward (q v n)) (dom : ∀ v i j, i ≤ j → Dominates (p v i) (q v j))
    {xs ys : List Call} (h : PrefixOf xs ys) : Dominates (chain p xs) (chain q ys) := by
  induction h with
  | @nil ys =>
    intro t n
    rw [chain,Law.ptE]
    exact ((chain q ys t).mono (f:=bit n) (g:=fun _ => bit n t)
      (fun i => earlier n (chain_forward q adv ys t i))).trans_eq
      ((chain q ys t).constE (bit n t))
  | @step x n m port xs ys u h ih =>
    intro t i
    simp only [chain,Law.bindE]
    exact ((dom x n m u).test _ (fun a => (indicator (chain q ys a) i).1)
      (chain_increasing q ord ys i) t).trans ((p x n t).mono (fun _ => ih _ _))

#print axioms actual_prefix
#print axioms right_to_left
end
end FinalT2.Path

