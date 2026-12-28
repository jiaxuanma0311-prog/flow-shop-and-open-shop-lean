import SearchPolyBase
namespace SharpFlow.Advice.Eliminate.SearchPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
universe u

def eqn (e : Equation) := W.pair (port e.left) (.pair (port e.right) (port e.output))
def fm (F : Formula) := W.pair (codeList eqn F.eqs) (port F.output)

variable {α β : Type}

theorem dump_len (g : Net α) (f : α → Ref) (i : ℕ) :
    (dump g f i).1.length = g.size := by
  induction g generalizing i with
  | ret => rfl
  | gate a b d ih => simp [dump,Net.size,ih]

theorem dump_rename (g : Net α) (k : α → β) (f : β → Ref) (i : ℕ) :
    dump (g.rename k) f i = dump g (f ∘ k) i := by
  induction g generalizing β i with
  | ret => rfl
  | gate a b d ih =>
    have e : push (.inr i) f ∘ Option.map k = push (Sum.inr i) (f ∘ k) := by
      funext p
      cases p <;> rfl
    simp only [Net.rename,dump,ih,e,Function.comp_apply]

def link (a b : Flat) : Flat := (a.1 ++ b.1,b.2)

theorem dump_bind (g : Net α) (d : Net (Option α)) (f : α → Ref) (i : ℕ) :
    dump (g.bind d) f i =
      link (dump g f i) (dump d (push (dump g f i).2 f) (i + g.size)) := by
  induction g generalizing i with
  | ret a =>
    have e : f ∘ push a id = push (f a) f := by funext p; cases p <;> rfl
    simp [Net.bind,dump_rename,e,dump,Net.size,link]
  | gate a b g ih =>
    have e (r : Ref) : push r (push (.inr i) f) ∘ Option.map some = push r f := by
      funext p
      cases p <;> rfl
    simp only [Net.bind,dump,ih,dump_rename,e,Net.size,link,List.cons_append,
      show i+1+g.size = i+(g.size+1) by omega]

def changeRefs (f : Ref → Ref) (a : Flat) : Flat :=
  (a.1.map (fun z => (f z.1,f z.2)),f a.2)

def relocate (f : Port → Ref) (i : ℕ) : Ref → Ref
  | .inl p => f p
  | .inr j => .inr (i+j)

theorem dump_map (g : Net α) (f : α → Ref) (i : ℕ) (k : Port → Ref) (d : ℕ) :
    dump g (relocate k d ∘ f) (d+i) = changeRefs (relocate k d) (dump g f i) := by
  induction g generalizing i with
  | ret => rfl
  | gate a b t ih =>
    have e : push (.inr (d+i)) (relocate k d ∘ f) =
        relocate k d ∘ push (.inr i) f := by funext p; cases p <;> rfl
    simp only [dump,e,Nat.add_assoc,ih,changeRefs,List.map_cons,Function.comp_apply]

theorem dump_flat (g : Net Port) (f : Port → Ref) (i : ℕ) :
    dump g f i = changeRefs (relocate f i) (flat g) :=
  dump_map g Sum.inl 0 f i

def plusGate (a : Flat) (x y : Ref) (i : ℕ) : Flat := (a.1 ++ [(x,y)],.inr i)

theorem flat_neg (g : Net Port) :
    flat g.neg = plusGate (flat g) (flat g).2 (flat g).2 g.size := by
  simp only [Net.neg,flat,dump_bind,dump,link,plusGate,push,Net.size,Nat.zero_add]

theorem flat_join (g t : Net Port) :
    flat (g.join t) = plusGate (link (flat g) (dump t Sum.inl g.size))
      (flat g).2 (dump t Sum.inl g.size).2 (g.size+t.size) := by
  simp only [Net.join,flat,dump_bind,dump_rename,dump,push,Net.size_rename,link,plusGate,
    Nat.zero_add,List.append_assoc]
  rfl

variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}

variable {n : X → ℕ} {p : X → Port} {g t : X → Net Port} {a b : X → Flat} {r s : X → Ref}

theorem Can.nat (M : Machine D) (c : X → W) (i : ℕ) :
    Can M c (fun _ => W.nat i) := Can.const M c (.nat i)

theorem Can.ret (h : Can M c (fun x => port (p x))) :
    Can M c (fun x => flatCode (flat (Net.ret (p x)))) :=
  (Can.const M c .nil).pair ((Can.nat M c 0).pair h)

theorem Can.size (h : Can M c (fun x => flatCode (flat (g x)))) :
    Can M c (fun x => W.nat (g x).size) := by
  have rows : Can M c (fun x => codeList node (flat (g x)).1) := h.fst
  exact rows.len.congr fun x => congrArg W.nat (dump_len _ _ _)

theorem Can.sizeBound (h : Can M c (fun x => flatCode (flat (g x)))) :
    Bound M c (fun x => (g x).size) := by
  have rows : Can M c (fun x => codeList node (flat (g x)).1) := h.fst
  exact rows.length.mono fun x => (dump_len (g x) Sum.inl 0).ge

theorem Can.link (h : Can M c (fun x => flatCode (a x)))
    (j : Can M c (fun x => flatCode (b x))) :
    Can M c (fun x => flatCode (SearchPoly.link (a x) (b x))) := by
  have rows : Can M c (fun x => codeList node (a x).1) := h.fst
  exact (rows.append (ys:=fun x => (b x).1) j.fst).pair j.snd

theorem Can.gate (h : Can M c (fun x => flatCode (a x)))
    (l : Can M c (fun x => ref (r x))) (j : Can M c (fun x => ref (s x)))
    (i : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => flatCode (plusGate (a x) (r x) (s x) (n x))) := by
  have rows : Can M c (fun x => codeList node (a x).1) := h.fst
  exact (rows.append (ys:=fun x => [(r x,s x)]) ((l.pair j).pair (Can.const M c .nil))).pair
    ((Can.nat M c 1).pair i)

theorem Can.notNet (h : Can M c (fun x => flatCode (flat (g x)))) :
    Can M c (fun x => flatCode (flat (g x).neg)) := by
  simp only [flat_neg]
  exact h.gate h.snd h.snd h.size


/-- A local instruction may read the original context and one operand. -/
def LocalOp {A B : Type} (M : Machine D) (c : X → W) (e : A → W) (d : B → W)
    (f : X → A → B) :=
  ∀ {Y : Type u} {z : Y → W} (j : Y → X) (y : Y → A),
    Can M z (fun i => c (j i)) → Can M z (fun i => e (y i)) →
    Can M z (fun i => d (f (j i) (y i)))

theorem Can.inl (h : Can M c (fun x => port (p x))) :
    Can M c (fun x => ref (.inl (p x))) := (Can.nat M c 0).pair h
theorem Can.inr (h : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => ref (.inr (n x))) := (Can.nat M c 1).pair h

theorem Can.change (h : Can M c (fun x => flatCode (a x))) {f : X → Ref → Ref}
    (hf : LocalOp M c ref ref f) :
    Can M c (fun x => flatCode (changeRefs (f x) (a x))) := by
  have rows : Can M c (fun x => codeList node (a x).1) := h.fst
  have step := Can.item M c (fun x => (a x).1) node
  have l := hf Item.x (fun i => i.a.1) ((Can.input M _).lift _ node) step.fst
  have r' := hf Item.x (fun i => i.a.2) ((Can.input M _).lift _ node) step.snd
  exact (rows.map node (fun x z => (f x z.1,f x z.2)) (l.pair r')).pair
    (hf id (fun x => (a x).2) (Can.input M c) h.snd)

def unport (r : Ref) : Port := r.elim id (fun _ => .lit false)
def unidx (r : Ref) : ℕ := r.elim (fun _ => 0) id

theorem Can.caseRef {f : X → Ref → W} (h : Can M c (fun x => ref (r x)))
    (l : ∀ p : X → Port, Can M c (fun x => port (p x)) →
      Can M c (fun x => f x (.inl (p x))))
    (k : ∀ j : X → ℕ, Can M c (fun x => W.nat (j x)) →
      Can M c (fun x => f x (.inr (j x)))) :
    Can M c (fun x => f x (r x)) := by
  have t := h.fst.eq (Can.nat M c 0)
  have a : Can M c (fun x => port (unport (r x))) := by
    apply (t.branch h.snd (Can.const M c (port (.lit false)))).congr
    intro x
    cases r x <;> rfl
  have b : Can M c (fun x => W.nat (unidx (r x))) := by
    apply h.snd.num.congr
    intro x
    cases r x with
    | inr => rfl
    | inl p => cases p <;> rfl
  apply (t.branch (l _ a) (k _ b)).congr
  intro x
  cases r x <;> rfl

theorem Can.dump (h : Can M c (fun x => flatCode (flat (g x))))
    (hi : Can M c (fun x => W.nat (n x))) {f : X → Port → Ref}
    (hf : LocalOp M c port ref f) :
    Can M c (fun x => flatCode (SearchPoly.dump (g x) (f x) (n x))) := by
  simp only [dump_flat]
  apply h.change
  intro Y z j y a b
  apply Can.caseRef (f:=fun i r => ref (relocate (f (j i)) (n (j i)) r)) b
  · exact fun p hp => hf j p a hp
  · exact fun _ hp => ((hi.reindex j a).add hp).inr

theorem Can.join (h : Can M c (fun x => flatCode (flat (g x))))
    (j : Can M c (fun x => flatCode (flat (t x)))) :
    Can M c (fun x => flatCode (flat ((g x).join (t x)))) := by
  simp only [flat_join]
  have d := j.dump h.size (f:=fun _ => Sum.inl) (fun _ _ _ hp => hp.inl)
  exact (h.link d).gate h.snd d.snd (h.size.add j.size)

theorem Can.conj (h : Can M c (fun x => flatCode (flat (g x))))
    (j : Can M c (fun x => flatCode (flat (t x)))) :
    Can M c (fun x => flatCode (flat ((g x).conj (t x)))) :=
  (h.join j).notNet

theorem Can.disj (h : Can M c (fun x => flatCode (flat (g x))))
    (j : Can M c (fun x => flatCode (flat (t x)))) :
    Can M c (fun x => flatCode (flat ((g x).disj (t x)))) :=
  h.notNet.join j.notNet

end SharpFlow.Advice.Eliminate.SearchPoly

