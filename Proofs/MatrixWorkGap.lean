import MatrixWorkData
namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

namespace Source
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
variable [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] [Nonempty Ω]

noncomputable section
variable (s : Source G B Ω)

def lineId (i : ℕ) (x : X) (r : ℕ) (z : Slot B.o → ZMod (t+1)) :=
  ((i*s.width+s.side x)*(t+1)+r)*s.width+s.tag z

theorem represents (y : Y) (u : Seed (ZMod (t+1)) J) :
    s.choices.represents s.inner (s.outer y) s.paths.path
      (code G B s.lineId s.system.linearTest y u) := by
  intro p
  obtain ⟨j,hj,h⟩ := s.all ⟨y,u,p⟩
  refine ⟨j,hj,?_⟩
  intro i _ k _
  let b := Inner.letter (s.outer y) t p.1 p.2 i
  let v := Inner.letter s.inner t b.2.1 b.2.2 k
  let c := code G B s.lineId s.system.linearTest y u i b.1 k v
  have eq : s.total j i k = packedRow (b.1.2 + Slice.move (space G B u b.1.1.val)
      (s.system.linearTest u b.1.1.val v.1)) := by
    funext a
    simp only [total,shiftRow,sample,edgeAt,node]
    rw [h]
    simp only [stepAt_eq]
    try rw [stepAt_eq]
    cases a <;> rfl
  have l : s.level j i k = c.2.1 := by rw [level,eq]; rfl
  refine ⟨?_,l,?_⟩
  · change ((i*s.width+s.side (G.left (s.edgeAt j i)))*(t+1)+k)*s.width+s.digit j i k = c.1
    rw [digit,eq]
    rw [edgeAt,node,h,stepAt_eq]
    rfl
  · intro r
    change pathAt s.paths (s.level j i k) (s.sample j i k).2 r.val = s.paths.path c.2.1 c.2.2 r
    rw [l,pathAt,dif_pos (show r.val < 4^(t+1-c.2.1) from r.isLt)]
    rw [sample,node,h,stepAt_eq,stepAt_eq]
    rfl

def source (l : ℕ) := l/s.width/(t+1)%s.width
def decode (l : ℕ) := Function.invFun s.tag (l % s.width)
def value (L : X → I → ZMod (t+1)) (j : ℕ) :=
  ((s.edges.items.map G.left)[j]?.map L).getD 0

private theorem div_digit {x b y : ℕ} (h : y < b) : (x*b+y)/b = x := by
  rw [Nat.mul_comm x b,Nat.mul_add_div (by omega : b > 0),Nat.div_eq_of_lt h,Nat.add_zero]

theorem recover (L : X → I → ZMod (t+1)) (j i k : ℕ) (hk : k < t+1) :
    let l := s.choices.line ⟨j,i,k,0⟩
    s.value L (s.source l) = L (G.left (s.edgeAt j i)) ∧
    s.decode l = fun x => s.total j i k (some x) := by
  let e := s.edgeAt j i
  let z := fun x => s.total j i k (some x)
  change s.value L (s.source (s.lineId i (G.left e) k z)) = _ ∧
    s.decode (s.lineId i (G.left e) k z) = _
  rw [source,decode,lineId,div_digit (s.tag_lt _),div_digit hk,
    Nat.mul_add_mod_of_lt (s.side_lt _),Nat.mul_add_mod_of_lt (s.tag_lt _)]
  refine ⟨?_,Function.leftInverse_invFun s.tag_inj _⟩
  have h : G.left e ∈ s.edges.items.map G.left := List.mem_map.mpr ⟨e,s.edges.covers e,rfl⟩
  rw [value,side,List.getElem?_idxOf h]; rfl

def xi (R : Y → J → ZMod (t+1)) (j : ℕ) :=
  -lin (R (s.job j).1) (s.job j).2.1
def block (L : X → I → ZMod (t+1)) (R : Y → J → ZMod (t+1)) (j i : ℕ) :=
  eval (pack B.o (L (G.left (s.edgeAt j i))) (s.xi R j)) (packedRow (s.node j i).1.2)
def predict (L : X → I → ZMod (t+1)) (l x y : ℕ) :=
  (Affine.cost (pack B.o (s.value L (s.source l)) (x:ZMod (t+1))) (s.decode l) -
    (y:ZMod (t+1))).val

theorem complete (labels : SharpFlow.Advice.Eliminate.consistent G B) :
    Nonempty (Routes.Layout s.route) := by
  obtain ⟨L,R,hL,hR⟩ := labels
  refine ⟨s.choices.layout s.spectrum (fun j => (s.xi R j).val)
    (fun j i => (s.block L R j i).val) (s.predict L)
    (fun _ _ => ZMod.val_lt _) (fun _ _ _ _ => ZMod.val_lt _) ?_⟩
  intro j i k _ _ hk
  obtain ⟨a,b⟩ := s.recover L j i k hk
  let e := s.edgeAt j i
  have same : G.right e = (s.job j).1 := (s.node j i).1.1.property
  have ortho := FlowShop.Game.complete B.o _ (B.idx e) (s.job j).2.1 (hL (G.left e)) (s.xi R j)
    (by rw [hR,same,xi,neg_add_cancel])
  have h : eval (pack B.o (L (G.left e)) (s.xi R j)) (s.total j i k) = s.block L R j i := by
    have z : s.shiftRow j i k ∈ W B.o (B.C (G.left e)) (B.idx e) (s.job j).2.1 :=
      (s.system.linearTest _ _ _).property
    rw [total,eval_add,ortho _ z,add_zero]
    rfl
  rw [Affine.eval_split] at h
  unfold predict
  rw [a,b,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,← h]
  change (-(s.total j i k none)).val = _
  unfold e
  rw [sub_add_eq_sub_sub,sub_right_comm,sub_self,zero_sub]

variable [Fintype X] [Fintype S] [Nonempty S]
theorem sound {p d C : ℕ} {r : Grid}
    (small : G.Sound (1 / ((t+1:ℕ):ℝ)^2)) (si : Spectral s.inner)
    (so : ∀ y, Spectral (s.outer y))
    (big : 512 ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (s.paths.path e) p d s.paths.size (t+1))
    (run : Compose.Schedule s.route.matrix r s.choices.count s.count C) :
    p*(t+1)^3*volume s.choices.count s.count (t+1) < (4*d*512^2)*C := by
  exact Tests.sound G B s.lineId s.choices s.spectrum s.paths.path s.system.linearTest small
    s.system.onto s.inner s.outer (mix13 _ (Fintype.card_fin _) si)
    (fun y => by
      letI : Nonempty (Tests.Incoming G y) := populated G y
      exact mix13 _ (Fintype.card_fin _) (so y))
    s.represents big s.paths.pos hp ratio bound s.paths.inc run

end
end Source
end MatrixWork

namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

namespace Source
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
variable [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] [Nonempty Ω]

variable (s : Source G B Ω)

def matrix : Array (Array ℕ) :=
  ((s.data.matrix s.describes.valid).1.map List.toArray).toArray

theorem matrix_spec :
    s.matrix = (((List.range s.choices.count).map
      (fun i => (List.range s.count).map (s.route.matrix i))).map List.toArray).toArray := by
  rw [matrix,s.output]

theorem entry (i j : ℕ) (hi : i < s.choices.count) (hj : j < s.count) :
    s.matrix[i]?.bind (fun r => r[j]?) = some (s.route.matrix i j) := by
  simp [s.matrix_spec,List.getElem?_eq_getElem,hi,hj]

theorem dims :
    s.tape.items.length ≤ s.count ∧ s.pins.items.length ≤ s.count ∧
    s.data.layout.coords.length ≤ s.count ∧ s.edges.items.length ≤ s.count := by
  have c : s.data.layout.coords.length = Fintype.card (Option (Slot B.o)) :=
    (optional s.coords).size
  rw [s.size,Index.size,Index.size,c,Index.size]
  exact input_dimensions G B Ω Port Port

theorem rows_bound (j i : ℕ) :
    (s.data.rows j i).length ≤ Elimination.slots s.tape.items.length := by
  rw [s.rows_eq]
  exact equations_size _ _ _ _ _

theorem level_le : t+1 ≤ s.count := s.choices.spectrum_le s.spectrum

theorem scalar (j i r : ℕ) (hi : i < t+1) (hr : r < t+1) :
    s.data.atLetter s.tape.items.length s.pins.items.length (t+1) j i r ≤ 512*s.count^7 := by
  rw [Indexed.atLetter_eq _ s.layout_ok]
  exact Elimination.letter_bound hi hr s.level_le (s.rows_bound _ _)
    s.dims.1 s.dims.2.1 s.dims.2.2.1

noncomputable section
open Finset

def core := s.data.trace s.describes.valid s.tape.items.length s.pins.items.length

theorem core_bound : s.core ≤ 1024*s.choices.count^10 := by
  let m := s.choices.count
  let n := s.count
  let p := t+1
  have hn : n ≤ m := s.route.n_le
  have hp : p ≤ n := s.level_le
  have hm : 1 ≤ m := (show 1 ≤ p from Nat.succ_pos _).trans (hp.trans hn)
  have prep : (∑ j ∈ range n, ∑ i ∈ range p, ∑ k ∈ range p,
      s.data.atLetter s.tape.items.length s.pins.items.length p j i k) ≤ 512*m^10 := by
    calc
      _ ≤ ∑ _j ∈ range n, ∑ _i ∈ range p, ∑ _k ∈ range p, 512*n^7 := by
        exact sum_le_sum (fun j _ => sum_le_sum (fun i hi => sum_le_sum
          (fun k hk => s.scalar j i k (mem_range.mp hi) (mem_range.mp hk))))
      _ = n*(p*(p*(512*n^7))) := by simp
      _ ≤ m*(m*(m*(512*m^7))) := by have := hp.trans hn; gcongr
      _ = 512*m^10 := by ring
  have cmp := (s.choices.emit_spec s.spectrum).2
  have len : s.choices.emit.1.flatten.length = m*n := by
    rw [(s.choices.emit_spec s.spectrum).1,List.length_flatten]
    simp [List.map_map,Function.comp_def,m,n]
  have small := Nat.mul_le_mul_left m hn
  have square : m*m = m^2 := (pow_two _).symm
  have sm : m^2 ≤ m^10 := Nat.pow_le_pow_right hm (by decide)
  rw [core,Indexed.trace,s.describes.agree,s.describes.output,s.choices.roster_length,len]
  apply le_trans (Nat.add_le_add_right prep (64*(m + s.choices.emit.2 + m*n)))
  change 512*m^10 + 64*(m + s.choices.emit.2 + m*n) ≤ 1024*m^10
  change 2*s.choices.emit.2 + m ≤ m^2 at cmp
  omega

omit [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem names : s.marks.items.length ≤ s.count ∧ s.seeds.items.length ≤ s.count ∧
    (MatrixWork.seeds (t+1) s.pins).items.length ≤ s.count ∧
    (MatrixWork.seeds (t+1) s.coords).items.length ≤ s.count ∧
    (words (Index.fin (2^13)) t).items.length ≤ s.count := by
  let u := (MatrixWork.seeds (t+1) s.pins).items.length
  let v := (MatrixWork.seeds (t+1) s.coords).items.length
  let w := s.seeds.items.length
  let k := (words (Index.fin (2^13)) t).items.length
  have count_eq : s.count = s.edges.items.length*(u*(v*((v*w*k)*k))) := by
    simp only [count,items,jobs,u,v,w,k,Index.via,List.length_map,Index.prod,List.length_product]
  have up : 0 < u := by unfold u; rw [Index.size]; exact Fintype.card_pos
  have vp : 0 < v := by unfold v; rw [Index.size]; exact Fintype.card_pos
  have wp : 0 < w := by unfold w; rw [Index.size]; exact Fintype.card_pos
  have kp : 0 < k := by unfold k; rw [Index.size]; exact Fintype.card_pos
  have ep : 0 < s.edges.items.length := by rw [Index.size]; exact Fintype.card_pos
  have part : u*(v*((v*w*k)*k)) ≤ s.count := (Nat.le_mul_of_pos_left _ ep).trans count_eq.ge
  have right := (Nat.le_mul_of_pos_left _ up).trans part
  have tail := (Nat.le_mul_of_pos_left _ vp).trans right
  have base := (Nat.le_mul_of_pos_right _ kp).trans ((Nat.le_mul_of_pos_right _ kp).trans tail)
  have name : s.marks.items.length ≤ v := by
    change _ ≤ ((Index.field (t+1)).prod s.marks).items.length
    rw [Index.prod,List.length_product,(Index.field (t+1)).size,ZMod.card]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have lv : v ≤ s.count := (Nat.le_mul_of_pos_right _ wp).trans base
  exact ⟨name.trans lv,(Nat.le_mul_of_pos_left _ vp).trans base,
    (Nat.le_mul_of_pos_right _ (by positivity)).trans part,lv,
    (Nat.le_mul_of_pos_left _ (by positivity)).trans tail⟩

end
end Source
end MatrixWork

namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

open SharpFlow.Tests.Ports.Numbered
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}

variable [DecidableEq E] [DecidableEq Ω] [DecidableEq Y]

structure Order (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
    (Ω : Type) where
  edges : Index E
  tape : Index I
  pins : Index J
  seeds : Index Ω
  gate : X → Gates I
  ok : ∀ x, (gate x).Correct (B.C x)

namespace Order
variable (o : Order G B Ω)

abbrev coords := slots o.tape B.o
def start := MatrixWork.seeds (t+1) o.coords
def inside : Index (Start G B × Ω) := o.start.prod o.seeds
def outside (y : Y) : Index (Node G B Ω y) :=
  ((o.edges.fibre G.right y).prod o.start).prod
    (o.inside.prod (words (Index.fin (2^13)) t))

def rankI : (Start G B × Ω) ≃ Fin o.inside.items.length :=
  letI := eqFn (Y:=ZMod (t+1)) o.coords
  o.inside.rank

def rankO (y : Y) : Node G B Ω y ≃ Fin (o.outside y).items.length :=
  letI := eqFn (Y:=ZMod (t+1)) o.coords
  letI := eqFn (Y:=Port) (Index.fin t)
  (o.outside y).rank

def load (a : Cache o.inside.items.length)
    (d : ∀ y, Cache (o.outside y).items.length)
    (f : Family (t+1) Ω) : Source G B Ω where
  edges := o.edges
  tape := o.tape
  pins := o.pins
  seeds := o.seeds
  gate := o.gate
  ok := o.ok
  inner := move o.rankI a
  outer y := move (o.rankO y) (d y)
  paths := f

variable [Fintype E] [Fintype I] [Fintype Ω]
omit [DecidableEq J] [DecidableEq X] in
theorem walks (h : Provider) (f : Family (t+1) Ω) :
    let s := o.load (compile h o.inside.items.length (2^13)).1
      (fun y => (compile h (o.outside y).items.length (2^13)).1) f
    Spectral s.inner ∧ ∀ y, Spectral (s.outer y) :=
  ⟨fixed h o.rankI,fun y => fixed h (o.rankO y)⟩
end Order
end MatrixWork

namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

open SharpFlow.Advice SharpFlow.Advice.Eliminate
namespace Source
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
variable [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] [Nonempty Ω]

variable [Fintype X] [Fintype S] [Nonempty S]
  (s : Source G B Ω)
  {a p d b h z L k cutoff : ℕ} {F : Formula} {x v : Bits}
  {A : Algorithm} {j : Scale}

theorem reply
    (yes : Sat (predicate F x v k) → consistent G B)
    (no : ¬ Sat (predicate F x v k) → G.Sound (1 / ((t+1:ℕ):ℝ)^2))
    (jobsBound : s.count ≤ 2^(a*(t+1))) (si : Spectral s.inner)
    (so : ∀ y, Spectral (s.outer y))
    (big : 512 ≤ t+1) (large : L ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (s.paths.path e) p d s.paths.size (t+1))
    (quality : Guarantees A j L p (5*(a+4+2)*(4*d*512^2))) :
    Reply cutoff F x v k (s.data.query s.describes.valid p d A) := by
  let r := s.route
  let m := s.choices.count
  let n := s.count
  have upper := s.choices.machine_bound jobsBound
  have par := Scale.mem j m n r.matrix
  have minScale := (r.common_scale upper _ par).1
  obtain ⟨out,approx⟩ := quality m n r.matrix r.hn r.n_le (large.trans minScale)
    (fun i hi => ⟨(r.restricted i hi).1,fun l _ => (r.restricted i hi).2 l⟩)
  rw [Indexed.query,s.describes.agree,s.grid,s.choices.roster_length]
  refine Reply.scheduled r big hp ratio upper par (RealTimes.integral out) ?_
    (fun sat => s.complete (yes sat))
    (fun neg => s.sound (no neg) si so big hp ratio bound (RealTimes.integral out))
  intro y T run
  have q := approx _ _ (Tests.toReal run)
  have npos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) r.hn
  have mpos : 0 < m := npos.trans_le r.n_le
  have hc : 0 ≤ A.time m n r.matrix := (add_nonneg (out.nonneg _ _ mpos npos)
    (Nat.cast_nonneg _)).trans (out.cap _ _ mpos npos)
  exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le hc) (Nat.cast_nonneg _)).trans q

end Source

section
variable {t a p d b h z L k cutoff : ℕ} [Fact (t+1).Prime] {F : Formula} {x v : Bits}
  {A : Algorithm} {j : Scale}
  (g : Compact F x v k t b h z) (p₀ : g.M.game.Ports g.D)
  (legal : ∀ x, ∃ a, g.M.game.valid x a)
  {Ω : Type} [Fintype Ω] [Nonempty Ω]
  [LinearOrder g.Tape] [DecidableEq g.Readout] [DecidableEq (Fin (4*z) → g.M.X)]
  [DecidableEq (Fin (4*z) → g.M.Y)]
  (s : Source g.game (g.enc p₀ legal) Ω)

theorem generated
    (seed : Fintype.card Ω ≤ 2^(a*(t+1))) (si : Spectral s.inner)
    (so : ∀ y, Spectral (s.outer y))
    (big : 512 ≤ t+1) (large : L ≤ t+1) (hp : 0 < p) (ratio : p ≤ d)
    (bound : ∀ e, e < t+1 → Window.PathBound (s.paths.path e) p d s.paths.size (t+1))
    (quality : Guarantees A j L p (denominator h z a d)) :
    Reply cutoff F x v k (s.data.query s.describes.valid p d A) ∧
      s.choices.count ≤ 2^((Compact.exponent h z a+4)*(t+1)) := by
  have jobsBound : s.count ≤ 2^(Compact.exponent h z a*(t+1)) :=
    s.size.le.trans (g.count p₀ legal seed (Fintype.card_fin _) (Fintype.card_fin _))
  exact ⟨s.reply (labels g.chain.built g.wires.wires p₀ legal)
    (repeated_no g.chain.built legal g.enough g.ds)
    jobsBound si so big large hp ratio bound quality,s.choices.machine_bound jobsBound⟩
end
end MatrixWork


namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

open SharpFlow.Advice.Eliminate

/-- Cost for listing constant-alphabet words of all lengths through n.
    Each extension stores a letter, a pointer to the tail, and a list cell. -/
def wordBill (k : ℕ) : ℕ → ℕ
  | 0 => 8
  | n+1 => wordBill k n + 16*k^(n+1)

theorem wordBill_bound {k : ℕ} (hk : 0 < k) (n : ℕ) :
    wordBill k n ≤ 16*(n+1)*k^n := by
  induction n with
  | zero => simp [wordBill]
  | succ n ih =>
    have le := Nat.pow_le_pow_right hk (Nat.le_succ n)
    rw [wordBill,Nat.mul_succ 16 (n+1),Nat.add_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ le)) le_rfl

namespace Source
variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}
variable [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] [Nonempty Ω]

variable (s : Source G B Ω)

/-- The ranges used for the two vector alphabets and both port strings. -/
def lists :=
  wordBill (t+1) s.pins.items.length +
  wordBill (t+1) s.coords.items.length + 2*wordBill (2^13) t

theorem list_bound : s.lists ≤ 64*(s.count+1)*s.count := by
  have J := s.dims.2.1
  have Q : s.coords.items.length ≤ s.count := by
    have a := s.dims.2.2.1
    change (none :: s.coords.items.map some).length ≤ _ at a
    simp only [List.length_cons,List.length_map] at a
    omega
  have p := s.level_le
  have u : (t+1)^s.pins.items.length ≤ s.count := by
    apply le_trans _ s.names.2.2.1
    simp only [MatrixWork.seeds,vectors,Index.prod,Index.via,List.length_product,List.length_map]
    rw [Index.size (words _ _),Fintype.card_fun,Fintype.card_fin,
      (Index.field (t+1)).size,ZMod.card]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have v : (t+1)^s.coords.items.length ≤ s.count := by
    apply le_trans _ s.names.1
    simp only [marks,vectors,Index.via,List.length_map]
    rw [Index.size (words _ _),Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have k : (2^13)^t ≤ s.count := by
    apply le_trans _ s.names.2.2.2.2
    rw [Index.size,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have bound (d a : ℕ) (ha : 0 < a) (hd : d ≤ s.count) (hw : a^d ≤ s.count) :
      wordBill a d ≤ 16*(s.count+1)*s.count :=
    (wordBill_bound ha d).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hd)) hw)
  have x := bound _ (t+1) (by omega) J u
  have y := bound _ (t+1) (by omega) Q v
  have z := bound _ _ (by decide : 0 < 2^13) (Nat.le_of_succ_le p) k
  unfold lists
  rw [show 64*(s.count+1)*s.count = 4*(16*(s.count+1)*s.count) by ring]
  omega

/-- A rank query is implemented by list search. Each comparison can read
    all coordinates of both finite functions, including a linear address
    search and a descent through all the Fin.cons tails. We also charge a
    complete scan for projecting a path cell or a gate. Here multiplication,
    addition, field arithmetic and comparison of scalar indices are basic. -/
def accessFee (m : ℕ) :=
  256*(m+1)*(m+1)*(m+1)*(m+1)*(m+1)

/-- Counter for the preparation and output loops. A core step includes
    a bounded number of table queries. The second term charges enumeration
    of products and fibres, and the third the two walk alphabets. -/
noncomputable def fee :=
  let m := s.choices.count
  (s.core + (m+1)^4 + s.lists) * accessFee m

theorem paid : s.fee ≤ 2^30*s.choices.count^15 := by
  let m := s.choices.count
  have n : s.count ≤ m := s.route.n_le
  have pos : 1 ≤ m := le_trans (by decide) (s.two.trans n)
  have mp : m+1 ≤ 2*m := by omega
  have u : s.lists ≤ 128*m^10 := by
    apply s.list_bound.trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.succ_le_succ n).trans mp)) n).trans
    rw [show 64*(2*m)*m = 128*m^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  have v : (m+1)^4 ≤ 16*m^10 := by
    apply (Nat.pow_le_pow_left mp 4).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  have x : accessFee m ≤ 8192*m^5 := by
    unfold accessFee
    calc
      _ ≤ 256*(2*m)*(2*m)*(2*m)*(2*m)*(2*m) := by gcongr
      _ = _ := by ring
  have core : s.core ≤ 1024*m^10 := s.core_bound
  apply (Nat.mul_le_mul (by omega : s.core + (m+1)^4 + s.lists ≤ 2048*m^10) x).trans
  change _ ≤ 2^30*m^15
  rw [show 2048*m^10*(8192*m^5) = 16777216*m^15 by ring]
  exact Nat.mul_le_mul_right _ (by decide)

theorem exponential {a : ℕ} (hn : s.count ≤ 2^(a*(t+1))) :
    s.fee ≤ 2^((30+15*(a+4))*(t+1)) := by
  have m := s.choices.machine_bound hn
  apply s.paid.trans
  rw [Nat.add_mul,pow_add, Nat.mul_assoc 15,Nat.mul_comm 15,pow_mul 2 ((a+4)*(t+1)) 15]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))
    (Nat.pow_le_pow_left m _)

theorem polynomial {a q : ℕ} (hn : s.count ≤ 2^(a*(t+1)))
    (prime : t+1 = Prime.row q+2) :
    s.fee ≤ (q+2)^(4*(30+15*(a+4))) := by
  have h := s.exponential hn
  rw [Nat.mul_comm _ (t+1),pow_mul,prime] at h
  rw [pow_mul]
  exact h.trans (Nat.pow_le_pow_left (Prime.radix_bound _) _)
end Source
end MatrixWork
