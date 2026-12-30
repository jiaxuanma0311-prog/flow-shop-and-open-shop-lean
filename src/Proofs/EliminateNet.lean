import AdviceSearch

namespace SharpFlow.Advice
namespace Eliminate

/-- The next gate adds one wire to the context.  Earlier wires remain
accessible via some.  Thus code may share an intermediate bit freely. -/
inductive Net : Type → Type 1 where
  | ret {α : Type} (name : α) : Net α
  | gate {α : Type} (left right : α) (next : Net (Option α)) : Net α

def nand (a b : Bool) : Bool := !(a && b)

def push {α β : Type} (v : β) (f : α → β) : Option α → β
  | none => v
  | some a => f a

namespace Net
variable {α β : Type}

def run {α : Type} : Net α → (α → Bool) → Bool
  | .ret a, f => f a
  | .gate a b g, f => g.run (push (nand (f a) (f b)) f)

def size {α : Type} : Net α → Nat
  | .ret _ => 0
  | .gate _ _ g => g.size + 1

def rename {α β : Type} : Net α → (α → β) → Net β
  | .ret a, f => .ret (f a)
  | .gate a b g, f => .gate (f a) (f b) (g.rename (Option.map f))

@[simp] theorem size_rename (g : Net α) (f : α → β) : (g.rename f).size = g.size := by
  induction g generalizing β with
  | ret => rfl
  | gate a b g ih => simp [size,rename,ih]

theorem run_rename (g : Net α) (f : α → β) (h : β → Bool) :
    (g.rename f).run h = g.run (h ∘ f) := by
  induction g generalizing β with
  | ret => rfl
  | gate a b g ih =>
    simp only [rename,run,ih,Function.comp_apply]
    congr 1
    funext i
    cases i <;> rfl

/-- Evaluate the left circuit once, share its output with the continuation. -/
def bind {α : Type} : Net α → Net (Option α) → Net α
  | .ret a, d => d.rename (push a id)
  | .gate a b g, d => .gate a b (g.bind (d.rename (Option.map some)))

@[simp] theorem size_bind (g : Net α) (d : Net (Option α)) :
    (g.bind d).size = g.size + d.size := by
  induction g with
  | ret => simp [bind,size]
  | gate a b g ih => simp only [bind,size,ih,size_rename]; omega

theorem run_bind (g : Net α) (d : Net (Option α)) (f : α → Bool) :
    (g.bind d).run f = d.run (push (g.run f) f) := by
  induction g with
  | ret a =>
    simp only [bind,run_rename,run]
    congr 1
    funext i
    cases i <;> rfl
  | gate a b g ih =>
    simp only [bind,run,ih,run_rename]
    congr 1
    funext i
    cases i <;> rfl

def neg (g : Net α) : Net α := g.bind (.gate none none (.ret none))
def join (g d : Net α) : Net α :=
  g.bind ((d.rename some).bind (.gate (some none) none (.ret none)))

def conj (g d : Net α) := (g.join d).neg
def disj (g d : Net α) := g.neg.join d.neg

@[simp] theorem neg_eval (g : Net α) (f : α → Bool) :
    g.neg.run f = !(g.run f) := by
  simp [neg,run_bind,run,push,nand]

@[simp] theorem join_eval (g d : Net α) (f : α → Bool) :
    (g.join d).run f = nand (g.run f) (d.run f) := by
  simp only [join,run_bind,run,run_rename]
  have hh (b : Bool) : push b f ∘ some = f := rfl
  rw [hh]
  rfl

@[simp] theorem conj_eval (g d : Net α) (f : α → Bool) :
    (g.conj d).run f = (g.run f && d.run f) := by simp [conj,nand]

@[simp] theorem disj_eval (g d : Net α) (f : α → Bool) :
    (g.disj d).run f = (g.run f || d.run f) := by simp [disj,nand]

@[simp] theorem size_neg (g : Net α) : g.neg.size = g.size + 1 := by
  simp [neg,size]

@[simp] theorem size_join (g d : Net α) : (g.join d).size = g.size + d.size + 1 := by
  simp [join,size,Nat.add_assoc]

@[simp] theorem size_conj (g d : Net α) : (g.conj d).size = g.size + d.size + 2 := by
  simp [conj]

@[simp] theorem size_disj (g d : Net α) : (g.disj d).size = g.size + d.size + 3 := by
  simp [disj]; omega

end Net

inductive Port where
  | lit (b : Bool)
  | key (i : Nat)
  | bit (i : Nat)
  deriving Inhabited

def atBit (v : Bits) (i : Nat) := v[i]?.getD false

def read (x w : Bits) : Port → Bool
  | .lit b => b
  | .key i => atBit x i
  | .bit i => atBit w i

def below (n : Nat) : Port → Prop
  | .bit i => i < n
  | _ => True

def cap (n : Nat) : Port → Port
  | .bit i => if i < n then .bit i else .lit false
  | a => a

theorem cap_bound (n : Nat) (a : Port) : below n (cap n a) := by
  cases a with
  | lit | key => trivial
  | bit i =>
    by_cases h : i < n <;> simp [cap,h,below]

theorem stable {n : Nat} (a : Port) (ha : below n a)
    (x w tail : Bits) (len : w.length = n) :
    read x (w++tail) a = read x w a := by
  cases a with
  | lit | key => rfl
  | bit i =>
    change i < n at ha
    simp only [read,atBit,List.getElem?_append_left (show i < w.length by omega)]

theorem cap_read (x w tail : Bits) :
    (read x (w++tail) ∘ cap w.length) = read x w := by
  funext p
  rw [Function.comp_apply,stable _ (cap_bound _ _) x w tail rfl]
  cases p with
  | lit | key => rfl
  | bit i =>
    simp only [cap]
    split
    · rfl
    · simp [read,atBit,List.getElem?_eq_none (show w.length ≤ i by omega)]

structure Equation where
  left : Port
  right : Port
  output : Port

def Equation.holds (g : Equation) (f : Port → Bool) : Bool :=
  f g.output == nand (f g.left) (f g.right)

structure Formula where
  eqs : List Equation
  output : Port

def Formula.sat (F : Formula) (x w : Bits) : Bool :=
  (F.eqs.all (fun g => g.holds (read x w))) && read x w F.output

def Net.lower {α : Type} : Net α → (α → Port) → Nat → Formula
  | .ret a, f, _ => ⟨[],f a⟩
  | .gate a b g, f, n =>
    let t := g.lower (push (.bit n) f) (n+1)
    ⟨⟨f a,f b,.bit n⟩ :: t.eqs,t.output⟩

theorem lower_len {α : Type} (c : Net α) (f : α → Port) (n : Nat) :
    (c.lower f n).eqs.length = c.size := by
  induction c generalizing n with
  | ret => rfl
  | gate a b g ih => simp [Net.lower,Net.size,ih]

theorem lower_sound {α : Type} (c : Net α) (f : α → Port) (n : Nat) (x w : Bits)
    (sat : (c.lower f n).sat x w = true) :
    c.run (read x w ∘ f) = true := by
  induction c generalizing n with
  | ret => exact sat
  | gate a b g ih =>
    simp only [Net.lower, Formula.sat,List.all_cons,Bool.and_eq_true,Equation.holds,
      beq_iff_eq] at sat
    have h := ih (push (.bit n) f) (n+1) (by
      simp only [Formula.sat,Bool.and_eq_true]
      exact ⟨sat.1.2,sat.2⟩)
    rw [Net.run,← h]
    congr 1
    funext i
    cases i
    · exact sat.1.1.symm
    · rfl

theorem lower_complete {α : Type} (c : Net α) (f : α → Port) (x w : Bits)
    (wf : ∀ a, below w.length (f a))
    (hit : c.run (read x w ∘ f) = true) :
    ∃ t : Bits, t.length = c.size ∧ (c.lower f w.length).sat x (w++t) = true := by
  induction c generalizing w with
  | ret a => exact ⟨[],rfl,by simpa [Net.lower,Formula.sat] using hit⟩
  | gate a b g ih =>
    let d := nand (read x w (f a)) (read x w (f b))
    have gval (t : Bits) : read x (w ++ d::t) (.bit w.length) = d := by
      simp [read,atBit,List.getElem?_append_right]
    have wf' : ∀ a, below (w++[d]).length (push (.bit w.length) f a) := by
      rintro (_|j)
      · simp [push,below]
      · have hf := wf j
        simp only [push]
        cases hf' : f j <;> rw [hf'] at hf <;> simp_all only [below,List.length_append,
          List.length_cons,List.length_nil] <;> omega
    have eval' : (read x (w++[d]) ∘ push (.bit w.length) f) =
        push d (read x w ∘ f) := by
      funext i
      cases i with
      | none => exact gval []
      | some j => exact stable _ (wf j) _ _ _ rfl
    obtain ⟨t,ht,hs⟩ := ih _ (w++[d]) wf' (by rw [eval']; exact hit)
    refine ⟨d::t,by simp [Net.size,ht],?_⟩
    simp only [Formula.sat,Bool.and_eq_true,List.append_assoc,List.cons_append,
      List.nil_append,List.length_append,List.length_cons,List.length_nil] at hs
    simp only [Net.lower,Formula.sat,List.all_cons,Bool.and_eq_true]
    exact ⟨⟨by simp only [Equation.holds,beq_iff_eq,gval t, stable _ (wf a) x w (d::t) rfl,
       stable _ (wf b) x w (d::t) rfl]; rfl,hs.1⟩,hs.2⟩

def encode (c : Net Port) (n : Nat) := c.lower (cap n) n

theorem encode_correct (c : Net Port) (n : Nat) (x : Bits) :
    (∃ y : Bits, y.length = n+c.size ∧ (encode c n).sat x y = true) ↔
    (∃ w : Bits, w.length = n ∧ c.run (read x w) = true) := by
  constructor
  · rintro ⟨y,hy,h⟩
    have e := lower_sound c (cap n) n x y h
    have l : (y.take n).length = n := by simp [hy]
    refine ⟨y.take n,l,?_⟩
    have q := cap_read x (y.take n) (y.drop n)
    rw [List.take_append_drop,l] at q
    rwa [← q]
  · rintro ⟨w,rfl,h⟩
    obtain ⟨t,l,s⟩ := lower_complete c (cap w.length) x w (cap_bound w.length)
      (by simpa using (show c.run (read x (w++[]) ∘ cap w.length) = true from
        (by rw [cap_read];exact h)))
    exact ⟨w++t,by simp [l],s⟩

def Equation.check (g : Equation) : Net Port :=
  let k := (Net.ret g.left).join (.ret g.right)
  let z := Net.ret g.output
  (z.conj k).disj (z.neg.conj k.neg)

theorem check_holds (g : Equation) (f : Port → Bool) :
    g.check.run f = g.holds f := by
  simp only [Equation.check,Net.disj_eval,Net.conj_eval,Net.neg_eval,Net.join_eval,
    Net.run,Equation.holds]
  cases f g.output <;> cases nand (f g.left) (f g.right) <;> rfl

def Formula.check (F : Formula) : Net Port :=
  F.eqs.foldr (fun eq c => eq.check.conj c) (Net.ret F.output)

@[simp] theorem check_sat (F : Formula) (x w : Bits) :
    F.check.run (read x w) = F.sat x w := by
  rcases F with ⟨eqs,out⟩
  simp only [Formula.check,Formula.sat]
  induction eqs with
  | nil => rfl
  | cons g l ih =>
    simp only [List.foldr_cons,Net.conj_eval,check_holds,ih,List.all_cons,Bool.and_assoc]

@[simp] theorem check_size (F : Formula) : F.check.size = F.eqs.length * 13 := by
  rcases F with ⟨eqs,out⟩
  simp only [Formula.check]
  induction eqs with
  | nil => rfl
  | cons g l ih =>
    have eqSize : g.check.size = 11 := by simp [Equation.check,Net.size]
    simp only [List.foldr_cons,Net.size_conj,eqSize,ih,List.length_cons]
    omega

@[simp] theorem encoded_size (c : Net Port) (n : Nat) :
    (encode c n).check.size = c.size * 13 := by simp [encode,lower_len]

/-- The three clauses for a NAND operation. -/
def Equation.clauses (g : Equation) (f : Port → Bool) : Bool :=
  (!f g.left || !f g.right || !f g.output) &&
    (f g.left || f g.output) && (f g.right || f g.output)

theorem clauses_correct (g : Equation) (f : Port → Bool) :
    g.clauses f = g.holds f := by
  simp only [Equation.clauses,Equation.holds,nand]
  cases f g.left <;> cases f g.right <;> cases f g.output <;> rfl

theorem cnf_correct (F : Formula) (x w : Bits) :
    (F.eqs.all (fun e => e.clauses (read x w)) && read x w F.output) = F.sat x w := by
  simp only [Formula.sat, clauses_correct]

end Eliminate
end SharpFlow.Advice

