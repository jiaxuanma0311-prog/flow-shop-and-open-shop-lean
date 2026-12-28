import GamePolyState
import UniformWorkSlice
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def idx (a : Work.Index A) (x : A) : ℕ := (a.rank x).val

theorem idx_lt (a : Work.Index A) (x : A) : idx a x < a.items.length :=
  (a.rank x).isLt

theorem idx_inj (a : Work.Index A) {x y : A} : idx a x = idx a y ↔ x = y :=
  ⟨fun h => a.rank.injective (Fin.ext h),congrArg _⟩

theorem idx_eq (a : Work.Index A) (x : A) (n : ℕ) (h : a.items[n]? = some x) :
    idx a x = n := by
  have t : n < a.items.length := List.getElem?_eq_some_iff.mp h |>.choose
  rw [List.getElem?_eq_getElem t,Option.some.injEq] at h
  subst x
  exact List.get_idxOf a.distinct ⟨n,t⟩

@[simp] theorem idx_fin {n : ℕ} (i : Fin n) : idx (Work.Index.fin n) i = i.val := by
  apply idx_eq
  simp only [Work.Index.fin,List.getElem?_eq_getElem (by simp : i.val < (List.finRange n).length)]
  simp

@[simp] theorem idx_inl (a : Work.Index A) (b : Work.Index B) (x : A) :
    idx (a.sum b) (.inl x) = idx a x := by
  apply idx_eq
  have h := idx_lt a x
  rw [Work.Index.sum,List.getElem?_append_left (by simpa using h),List.getElem?_map,
      List.getElem?_eq_getElem h]
  exact congrArg (fun z => some (Sum.inl z)) (a.rank.symm_apply_apply x)

@[simp] theorem idx_inr (a : Work.Index A) (b : Work.Index B) (y : B) :
    idx (a.sum b) (.inr y) = a.items.length + idx b y := by
  apply idx_eq
  have h := idx_lt b y
  simp only [Work.Index.sum,List.getElem?_append_right (by simp :
    (a.items.map (Sum.inl (β:=B))).length ≤ a.items.length + idx b y),
    List.length_map,Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem h]
  exact congrArg (fun z => some (Sum.inr z)) (b.rank.symm_apply_apply y)

def nums (n : ℕ) (f : ℕ → W) : W := seq ((List.range n).map f)

theorem nums_tab (a : Work.Index A) (f : ℕ → W) (g : A → W)
    (h : ∀ x, f (idx a x) = g x) : nums a.items.length f = tab a g := by
  unfold nums tab
  apply congrArg seq
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  rw [List.getElem_map,List.getElem_range,List.getElem_map]
  exact (congrArg f (idx_eq a (a.items[i]) i (List.getElem?_eq_getElem hi)).symm).trans (h _)

variable {D : Class} {m : Native D}

theorem nums_poly {b g : W → W} (hb : m.poly b) (hg : m.poly g) :
    m.poly (fun s => nums (b s).list.length (fun i => g (.pair s (.nat i)))) := by
  have t := m.map (m.tabs hb 1 0) hg
  simp only [list_seq,Nat.one_mul,Nat.add_zero,List.map_map,Function.comp_def] at t
  exact t

theorem ids_poly {b : W → W} (hb : m.poly b) :
    m.poly (fun s => ids (b s).list.length) := by
  simpa only [ids,Nat.one_mul,Nat.add_zero] using m.tabs hb 1 0

theorem pre {f : W → W} (hf : m.poly f) : m.poly (fun s => f s.fst) :=
  m.compose (m.left m.identity) hf

theorem ones {b g : W → W} (hb : m.poly b) (hg : m.poly g) :
    m.poly (fun s => nums (b s).list.length (fun i => g (.pair s (.nat i)))) :=
  nums_poly hb hg

theorem twos {b g : W → W} (hb : m.poly b) (hg : m.poly g) :
    m.poly (fun s => nums (b s).list.length (fun i =>
      nums (b s).list.length (fun j => g (.pair (.pair s (.nat i)) (.nat j))))) :=
  nums_poly hb (nums_poly (pre hb) hg)

theorem threes {b g : W → W} (hb : m.poly b) (hg : m.poly g) :
    m.poly (fun s => nums (b s).list.length (fun i =>
      nums (b s).list.length (fun j => nums (b s).list.length (fun k =>
      g (.pair (.pair (.pair s (.nat i)) (.nat j)) (.nat k)))))) :=
  nums_poly hb (twos (pre hb) hg)

end SharpFlow.Advice.Eliminate.GamePoly
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Closing.Codec

def seed (d : Data) (clock : W) : W := .pair (encData d) clock

namespace Boot
variable {D : Class} (m : Native D)
def vars (s : W) := min s.fst.snd.snd.snd.snd.num s.snd.list.length + 1
def key (s : W) := s.fst.snd.snd.fst
def prefixBits (s : W) := s.fst.snd.snd.snd.fst
def equations (s : W) := s.fst.snd.fst.fst
def literal (n : ℕ) (b : Bool) := W.nat (if b then n+1 else n)

def line (s p : W) : W :=
  let n := vars s
  let i := p.snd.num
  let h := (prefixBits s).list.length
  if p.fst = .nat 0 then literal n p.snd.ok
  else if p.fst = .nat 1 then literal n ((key s).list[i]?.getD (.bit false)).ok
  else if i < h then literal n ((prefixBits s).list[i]?.getD (.bit false)).ok
  else if i-h+1 < n then .nat (i-h)
  else .nat n

theorem vars_poly : m.poly (fun s => W.nat (vars s)) := by
  have n := m.right (m.right (m.right (m.right (m.left m.identity))))
  have c := m.len (m.right m.identity)
  refine native_congr (m.add (m.branch (m.le n c) n c) (m.const (.nat 1))) ?_
  intro s
  have un (i : ℕ) : (W.nat i).num = i := rfl
  simp only [W.ok,un,vars,min_def,decide_eq_true_eq,apply_ite W.num]

theorem eq_poly : m.poly equations :=
  m.left (m.left (m.right (m.left m.identity)))

theorem line_poly : m.poly (fun s => line s.fst s.snd) := by
  have b := m.right (m.right m.identity)
  have t := m.left (m.right m.identity)
  have x := m.right (m.right (m.left (m.left m.identity)))
  have n := pre (vars_poly m)
  have v := m.left (m.right x)
  have l := m.len v
  have j := m.sub b l
  have o := m.const (.nat 1)
  have plus := m.add n o
  have h := m.const (.bit false)
  have e := m.branch (m.eq t (m.const (.nat 0))) (m.branch b plus n)
    (m.branch (m.eq t o) (m.branch (m.key (m.left x) b h) plus n)
      (m.branch (m.lt b l) (m.branch (m.key v b h) plus n)
        (m.branch (m.lt (m.add j o) n) j n)))
  refine native_congr e ?_
  intro s
  simp only [line,key,prefixBits,W.ok,W.num,decide_eq_true_eq,literal,apply_ite W.nat]

def pins (d : Data) : Work.Index (QueryGates.Index d.F d.k) :=
  (Work.Index.fin (d.k+1)).sum (Work.Index.bool.sum (Work.Index.fin d.F.eqs.length))

variable (d : Data) (clock : W) (long : d.k ≤ clock.list.length)

theorem pins_length : (pins d).items.length = d.k + 1 + (2 + d.F.eqs.length) := by
  simp [pins,Work.Index.sum,Work.Index.fin,Work.Index.bool]; omega

theorem idx_lit (b : Bool) :
    W.nat (idx (pins d) (QueryGates.literal d.F d.k b)) = literal (d.k+1) b := by
  simp only [pins,QueryGates.literal,idx_inr,idx_inl,Work.Index.size,Fintype.card_fin]
  cases b
  · rfl
  · rfl

theorem idx_gate (i : Fin d.F.eqs.length) :
    idx (pins d) (QueryGates.gate d.F d.k i) = d.k + 1 + (2+i.val) := by
  simp only [pins,QueryGates.gate,idx_inr,idx_fin,Work.Index.size,Fintype.card_fin,Fintype.card_bool]

theorem read_bits (x : Bits) (i : ℕ) :
    ((bits x).list[i]?.getD (.bit false)).ok = atBit x i := by
  simp only [bits,codeList_read,List.getElem?_map,atBit]
  cases x[i]? <;> rfl

include long in
theorem vars_ok : vars (seed d clock) = d.k+1 := by
  exact congrArg Nat.succ (min_eq_left long)

include long in
theorem line_ok (p : Port) :
    line (seed d clock) (encPort p) = W.nat (idx (pins d) (QueryGates.wire d.F d.x d.v d.k p)) := by
  unfold line
  rw [vars_ok d clock long]
  have vx : prefixBits (seed d clock) = bits d.v := rfl
  have ax : key (seed d clock) = bits d.x := rfl
  cases p with
  | lit b =>
    rw [QueryGates.wire,idx_lit]
    rfl
  | key i =>
    rw [QueryGates.wire,idx_lit]
    simp only [encPort,W.fst,W.snd,W.nat.injEq,W.num,ax,read_bits,↓reduceIte,Nat.one_ne_zero]
  | bit i =>
    simp only [encPort,W.fst,W.snd,W.nat.injEq,W.num,vx,read_bits,
      show (bits d.v).list.length = d.v.length by simp [bits],QueryGates.wire,
      show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,↓reduceIte]
    split
    · exact (idx_lit _ _).symm
    split
    · rw [dif_pos (by omega)]
      simp [pins]
    · rw [dif_neg (by omega),idx_lit]
      rfl
end Boot

end SharpFlow.Advice.Eliminate.GamePoly

namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Closing.Codec

structure Rows where
  band : W → W
  inv : W → W
  cp : W → W
  one : W → W
  zero : W → W

namespace Rows
def build (r : Rows) (s : W) (n : ℕ) : W :=
  .pair (nums n fun i => nums n fun j => nums n fun k =>
      r.band (.pair (.pair (.pair s (.nat i)) (.nat j)) (.nat k)))
    (.pair (nums n fun i => nums n fun j => r.inv (.pair (.pair s (.nat i)) (.nat j)))
      (.pair (nums n fun i => nums n fun j => r.cp (.pair (.pair s (.nat i)) (.nat j)))
        (.pair (nums n fun i => r.one (.pair s (.nat i))) (nums n fun i => r.zero (.pair s (.nat i))))))

structure Ready {D : Class} (m : Native D) (r : Rows) : Prop where
  band : m.poly r.band
  inv : m.poly r.inv
  cp : m.poly r.cp
  one : m.poly r.one
  zero : m.poly r.zero

theorem build_poly {D : Class} {m : Native D} {r : Rows} (h : Ready m r)
    {t : W → W} (ht : m.poly t) : m.poly (fun s => r.build s (t s).list.length) :=
  m.pair (threes ht h.band)
    (m.pair (twos ht h.inv) (m.pair (twos ht h.cp) (m.pair (ones ht h.one) (ones ht h.zero))))

variable {I : Type} [DecidableEq I] {N : FlowShop.Game.Projection.Net I}

structure Match (r : Rows) (s : W) (i : Work.Index I) (g : Build.Mask N) : Prop where
  band : ∀ x y z, r.band (.pair (.pair (.pair s (.nat (idx i x))) (.nat (idx i y))) (.nat (idx i z)))
    = W.bit (@decide _ (g.band x y z))
  inv : ∀ x y, r.inv (.pair (.pair s (.nat (idx i x))) (.nat (idx i y))) = W.bit (@decide _ (g.bnot x y))
  cp : ∀ x y, r.cp (.pair (.pair s (.nat (idx i x))) (.nat (idx i y))) = W.bit (@decide _ (g.copy x y))
  one : ∀ x, r.one (.pair s (.nat (idx i x))) = W.bit (@decide _ (g.one x))
  zero : ∀ x, r.zero (.pair s (.nat (idx i x))) = W.bit (@decide _ (g.zero x))

theorem build_ok {r : Rows} {s : W} {i : Work.Index I} {g : Build.Mask N}
    (h : Match r s i g) : r.build s i.items.length = gateTable i g :=
  congrArg₂ W.pair (nums_tab i _ _ fun x => nums_tab i _ _ fun y => nums_tab i _ _ (h.band x y))
    (congrArg₂ W.pair (nums_tab i _ _ fun x => nums_tab i _ _ (h.inv x))
      (congrArg₂ W.pair (nums_tab i _ _ fun x => nums_tab i _ _ (h.cp x))
        (congrArg₂ W.pair (nums_tab i _ _ h.one) (nums_tab i _ _ h.zero))))
end Rows

theorem bit_iff {P : Prop} {dP : Decidable P} {b : Bool} (h : b = true ↔ P) :
    W.bit b = W.bit (@decide P dP) :=
  congrArg W.bit (Bool.eq_iff_iff.mpr (h.trans (@decide_eq_true_iff P dP).symm))

namespace Boot
variable {D : Class} (m : Native D)
def triples (s : W) : W :=
  nums (equations s).list.length fun i =>
    let e := read (equations s) i
    .pair (line s e.fst) (.pair (line s e.snd.fst) (.nat (vars s + (2+i))))

def negs (s : W) : W :=
  nums (equations s).list.length fun i =>
    let e := read (equations s) i
    .pair (.nat (vars s + (2+i))) (line s e.snd.snd)

def incoming : Rows where
  band p := .bit (decide (.pair p.fst.fst.snd (.pair p.fst.snd p.snd) ∈ (triples p.fst.fst.fst).list))
  inv p := .bit (decide (.pair p.fst.snd p.snd ∈ (negs p.fst.fst).list))
  cp _ := .bit false
  one p := .bit (decide (p.snd = .nat (vars p.fst+1)))
  zero p := .bit (decide (p.snd = .nat (vars p.fst)))

theorem incoming_poly : Rows.Ready m incoming := by
  have t := m.right m.identity
  have h := m.left m.identity
  have e := m.key (pre (eq_poly m)) t (m.const W.nil)
  have l := m.compose (m.pair h (m.left e)) (line_poly m)
  have r := m.compose (m.pair h (m.left (m.right e))) (line_poly m)
  have o := m.compose (m.pair h (m.right (m.right e))) (line_poly m)
  have v := pre (vars_poly m)
  have w := m.add v (m.add (m.const (.nat 2)) t)
  have b : m.poly triples := nums_poly (eq_poly m) (m.pair l (m.pair r w))
  have c : m.poly negs := nums_poly (eq_poly m) (m.pair w o)
  exact ⟨m.mem (m.pair (pre (pre t)) (m.pair (pre t) t)) (pre (pre (pre b))),
    m.mem (m.pair (pre t) t) (pre (pre c)),m.const (.bit false),
    m.eq t (m.add v (m.const (.nat 1))),m.eq t v⟩

variable (d : Data) (clock : W) (long : d.k ≤ clock.list.length)

theorem eq_length : (equations (seed d clock)).list.length = d.F.eqs.length := by
  change (seq (d.F.eqs.map encEquation)).list.length = _
  simp

theorem eq_at (i : Fin d.F.eqs.length) :
    read (equations (seed d clock)) i.val = encEquation (d.F.eqs.get i) := by
  change read (seq (d.F.eqs.map encEquation)) i.val = _
  rw [read,list_seq,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

theorem num_mem (n : ℕ) (w : W) (f : ℕ → W) :
    w ∈ (nums n f).list ↔ ∃ i : Fin n, w = f i.val := by
  simp only [nums,list_seq,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,h⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.isLt,rfl⟩

include long in
theorem incoming_ok : Rows.Match incoming (seed d clock) (pins d)
    (Build.Mask.initial d.F d.x d.v d.k) := by
  constructor
  · intro x y z
    apply bit_iff
    simp only [incoming,W.fst,W.snd,decide_eq_true_eq,triples,eq_length,num_mem,QueryGates.net]
    apply exists_congr
    intro i
    rw [eq_at]
    simp only [encEquation,W.fst,W.snd,line_ok d clock long,vars_ok d clock long,
      ←idx_gate,W.pair.injEq,W.nat.injEq,idx_inj]
  · intro x y
    apply bit_iff
    simp only [incoming,W.fst,W.snd,decide_eq_true_eq,negs,eq_length,num_mem,QueryGates.net]
    apply exists_congr
    intro i
    rw [eq_at]
    simp only [encEquation,W.fst,W.snd,line_ok d clock long,vars_ok d clock long,
      ←idx_gate,W.pair.injEq,W.nat.injEq,idx_inj]
  · intro _ _
    apply bit_iff
    simp [QueryGates.net]
  · intro x
    apply bit_iff
    simp only [incoming,W.fst,W.snd,decide_eq_true_eq,vars_ok d clock long,QueryGates.net]
    rw [show W.nat (d.k+1+1) = W.nat (idx (pins d) (QueryGates.literal d.F d.k true)) from
        (idx_lit d true).symm,W.nat.injEq,idx_inj]
  · intro x
    apply bit_iff
    simp only [incoming,W.fst,W.snd,decide_eq_true_eq,vars_ok d clock long,QueryGates.net]
    rw [show W.nat (d.k+1) = W.nat (idx (pins d) (QueryGates.literal d.F d.k false)) from
        (idx_lit d false).symm,W.nat.injEq,idx_inj]

end Boot

end SharpFlow.Advice.Eliminate.GamePoly

namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Closing.Codec

namespace Boot
variable {D : Class} (m : Native D)
def iCount (s : W) : ℕ := vars s + (2 + (equations s).list.length)

def edgeData (e : ℕ) : W := .pair (.nat 0) (.pair (.nat e) (.pair (.nat e) .nil))

def symbols : W := .pair (.pair (.bit false) .nil) (.pair (.pair (.bit true) .nil) .nil)

def run (s : W) : W :=
  pack (header (vars s) 1 (vars s) 2 (iCount s) 1)
    (line s s.fst.snd.fst.snd)
    (nums (vars s) edgeData)
    symbols (.pair (incoming.build s (iCount s)) .nil)

theorem ids_vars : m.poly (fun s => ids (vars s)) := by
  have t := m.tabs (slice_take (m.right m.identity) (m.right (m.right (m.right
    (m.right (m.left m.identity)))))) 1 1
  simp only [list_seq,List.length_take,one_mul] at t
  exact t

theorem ids_icount : m.poly (fun s => ids (iCount s)) := by
  have t := m.cat (ids_vars m) (m.tabs (eq_poly m) 1 2)
  have j := ids_poly t
  simp only [list_seq,List.length_append,ids_length,List.length_map,List.length_range,one_mul] at j
  unfold iCount
  rw [show (fun s => ids (vars s + (2 + (equations s).list.length))) =
      (fun s => ids (vars s + ((equations s).list.length + 2))) by
    funext s; rw [Nat.add_comm 2]]
  exact j

theorem run_poly : m.poly run := by
  have x := ids_vars m
  have y := ids_icount m
  have h := m.pair x (m.pair (m.const (ids 1)) (m.pair x
    (m.pair (m.const (ids 2)) (m.pair y (m.const (ids 1))))))
  have t := m.compose (m.pair m.identity (m.right (m.left (m.right (m.left m.identity))))) (line_poly m)
  have r := m.right m.identity
  have e := nums_poly x (m.pair (m.const (.nat 0)) (m.pair r (m.pair r (m.const .nil))))
  have g := Rows.build_poly (incoming_poly m) y
  simp only [ids_length] at e g
  exact m.pair h (m.pair t (m.pair e (m.pair (m.const symbols) (m.pair g (m.const .nil)))))

variable (d : Data) (clock : W) (long : d.k ≤ clock.list.length)
  (T a : ℕ) (ht : 2 ≤ T) (ha : 225 ≤ a) (len : (d.F.input d.x d.v d.k).length ≤ T)
local notation "s₀" => Build.start d.F d.x d.v d.k T a ht ha len

theorem initial_dims : dims s₀ = header (d.k+1) 1 (d.k+1) 2 (pins d).items.length 1 := by
  change header (Work.Index.fin (d.k+1)).items.length 1
    (Work.Index.fin (d.k+1)).items.length 2 (pins d).items.length 1 = _
  rw [Work.Index.size,Fintype.card_fin]

theorem initial_edges :
    nums (d.k+1) edgeData = tab (s₀).state.order.E (edge s₀) := by
  let i := Work.Index.fin (d.k+1)
  have n : i.items.length = d.k+1 := i.size.trans (Fintype.card_fin _)
  refine (congrArg (fun j => nums j edgeData) n.symm).trans ?_
  refine nums_tab i edgeData (edge s₀) ?_
  intro e
  change edgeData (idx i e) = W.pair (.nat 0)
    (.pair (.nat (idx i e)) (.pair (.nat (idx (pins d) (.inl e))) .nil))
  simp only [edgeData,pins,idx_inl,i]

include long in
theorem run_ok : run (seed d clock) = state s₀ := by
  have ic : iCount (seed d clock) = (pins d).items.length := by
    rw [iCount,vars_ok d clock long,eq_length,pins_length]
  have out : line (seed d clock) (seed d clock).fst.snd.fst.snd = output s₀ :=
    line_ok d clock long d.F.output
  unfold run state
  rw [ic,vars_ok d clock long,out,initial_dims,initial_edges d T a ht ha len,
    Rows.build_ok (incoming_ok d clock long)]
  rfl

end Boot

end SharpFlow.Advice.Eliminate.GamePoly
