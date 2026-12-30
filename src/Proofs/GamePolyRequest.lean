import GamePolyIndex
import GamePolyShape
import GamePolyScale
import UniformWorkRead
import UniformWorkFinite
import GapGameWorkBuildFinal

namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Closing.Codec
namespace Input
variable {D : Class} {m : Native D}

def parse (s : W) : W :=
  ((Reader.result (Reader.scan (s.list.map W.ok)).state).map
    (fun b => encData b.view)).getD W.nil

def query (s : W) : W :=
  seq (s.list.take (s.list.length - (parse s).fst.list.length))

def init (z : ℕ) (s : W) : W :=
  let d := parse s.snd
  let n := query s.snd
  .pair (Scale.decode z (.pair s.fst n)) (.pair n (Boot.run (.pair d n)))

theorem init_poly (h : CheckOps m) (z : ℕ) : m.poly (init z) := by
  have b := m.right m.identity
  have a : m.poly (fun s => parse s.snd) := read_run (reader_ops h) b
  have n := slice_take b (m.sub (m.len b) (m.len (m.left a)))
  have g := m.compose (m.pair (m.left m.identity) n) (Scale.decode_poly h z)
  exact m.pair g (m.pair n (m.compose (m.pair a n) (Boot.run_poly m)))

def body (d : Data) := d.F.input d.x d.v d.k

theorem bit_read (v : Bits) : (bits v).list.map W.ok = v := by
  simp only [bits,codeList_read,List.map_map]
  exact List.map_id _

theorem bit_count (v : Bits) : (bits v).list.length = v.length := by simp [bits]

theorem parse_ok (d : Data) : parse (bits (body d ++ d.w)) = encData d := by
  unfold parse
  rw [bit_read]
  have t := Reader.correct (body d ++ d.w)
  rw [body,Closing.Codec.parse_ok] at t
  obtain ⟨p,f,b⟩ := Option.map_eq_some_iff.mp t
  rw [body,f]
  change encData p.view = _
  exact congrArg encData b

theorem query_ok (d : Data) : query (bits (body d ++ d.w)) = bits (body d) := by
  unfold query
  rw [parse_ok,encData_advice,bit_count,bit_count,List.length_append,Nat.add_sub_cancel]
  have take (x : Bits) (i : ℕ) : seq ((bits x).list.take i) = bits (x.take i) := by
    simp only [bits,codeList,list_seq,List.map_take]
  rw [take,List.take_left]

theorem long (d : Data) : d.k ≤ (bits (body d)).list.length := by
  rw [bit_count,body]
  simp only [Formula.input,List.length_append,unary_length]
  omega

variable (d : Data) (P : W) (a z : ℕ)
def baseScale (P : W) (z : ℕ) := 2 * Build.width P.list.length z
def levels (d : Data) (P : W) (z : ℕ) := Build.depth (baseScale P z) (body d).length
def top (d : Data) (P : W) (z : ℕ) := (baseScale P z)^(8^(levels d P z))

theorem init_ok (ht : 2 ≤ top d P z) (ha : 225 ≤ a) (len : (body d).length ≤ top d P z) :
    init z (.pair P (bits (body d ++ d.w))) =
      .pair (.pair (.nat (baseScale P z)) (.pair (.nat (levels d P z)) (.nat (top d P z))))
        (.pair (bits (body d)) (state (Build.start d.F d.x d.v d.k (top d P z) a ht ha len))) := by
  simp only [init,W.fst,W.snd,query_ok,parse_ok,Scale.decode_ok,bit_count]
  rw [show W.pair (encData d) (bits (body d)) = seed d (bits (body d)) from rfl,
    Boot.run_ok d _ (long d) (top d P z) a ht ha len]
  rfl
end Input

end SharpFlow.Advice.Eliminate.GamePoly






namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork CheckWork
namespace Shape
variable {M : Bundle} {N t top a h : ℕ}
  {V : Type} [Fintype V] {φ : (V → Bool) → Bool}
  (s : Build.Source M t a)

theorem state_exact {n : ℕ}
    (e : s.state.order.E.items.length ≤ n) (x : s.state.order.X.items.length ≤ n)
    (y : s.state.order.Y.items.length ≤ n) (b : s.letters.items.length ≤ n)
    (i : s.state.I.items.length ≤ n) (j : s.state.J.items.length ≤ n) :
    stage.clip n (state s) = state s := by
  have head : ids6.clip n (dims s) = dims s :=
    pair_exact (ids_exact e) (pair_exact (ids_exact x) (pair_exact (ids_exact y)
      (pair_exact (ids_exact b) (pair_exact (ids_exact i) (ids_exact j)))))
  letI := s.eqX
  letI := s.eqY
  letI := s.eqI
  have o : nat.clip n (output s) = output s :=
    literal ((s.state.I.rank s.state.P.net.o).isLt.le.trans i)
  have ed (w : M.E) : (pair nat (pair nat (list nat))).clip n (edge s w) = edge s w :=
    pair_exact (literal ((s.state.order.X.rank _).isLt.le.trans x))
      (pair_exact (literal ((s.state.order.Y.rank _).isLt.le.trans y))
        (tab_exact j fun _ => literal ((s.state.I.rank _).isLt.le.trans i)))
  exact pair_exact head (pair_exact o (pair_exact (tab_exact e ed)
    (pair_exact (tab_exact b fun _ => tab_exact j fun _ => rfl)
      (tab_exact x fun z => gate_exact s.state.I (s.masks z) i))))

theorem exact_of_chain {n : ℕ} (c : Bounded φ M.game top t a h)
    (high : top ≤ N^8) (base : Fintype.card V ≤ N) (small : t ≤ top) (extra : Work.cap N a h ≤ n) :
    stage.clip n (state s) = state s := by
  have edgeLimit := (edge_cap (M:=M) c high base).trans extra
  have x := (left_cap s.state.cover).trans edgeLimit
  have y := (Fintype.card_le_of_surjective M.game.right M.game.onto).trans edgeLimit
  have ha := c.large
  have long : t^(9*a) ≤ n := by
    refine le_trans ?_ extra
    have p := Nat.pow_le_pow_left (small.trans high) (9*a)
    rw [←pow_mul] at p
    exact p.trans ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have short := (Nat.pow_le_pow_right c.positive (by omega : 9 ≤ 9*a)).trans long
  exact state_exact s (s.state.order.E.size.le.trans edgeLimit)
    (s.state.order.X.size.le.trans x) (s.state.order.Y.size.le.trans y)
    (s.letters.size.le.trans (s.state.P.symbols.trans short))
    (s.state.I.size.le.trans (s.state.P.tape.trans long))
    (s.state.J.size.le.trans (s.state.P.pins.trans short))

theorem state_mass (c : Bounded φ M.game top t a h)
    (high : top ≤ N^8) (base : Fintype.card V ≤ N) (small : t ≤ top) :
    (state s).mass ≤ stage.size (Work.cap N a h) := by
  have e := mass stage (Work.cap N a h) (state s)
  rwa [exact_of_chain s c high base small le_rfl] at e

end Shape

end SharpFlow.Advice.Eliminate.GamePoly


namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork CheckWork

namespace Loop
variable {D : Class} {m : Native D}

def eighth (N T : ℕ) := ((List.range (N^8)).filter (fun i => decide (i^8 < T))).length

theorem eighth_ok {N u : ℕ} (h : u ≤ N^8) : eighth N (u^8) = u := by
  have e : ∀ k, ((List.range k).filter (fun i => decide (i^8 < u^8))).length = min k u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.filter_append,List.length_append,ih,List.filter_cons]
      simp only [decide_eq_true_eq,Nat.pow_lt_pow_iff_left (by decide : 8 ≠ 0)]
      split <;> simp only [List.filter_nil,List.length_cons,List.length_nil] <;> omega
  exact (e _).trans (min_eq_right h)

theorem eighth_poly (h : CheckOps m) :
    m.poly (fun s => W.nat (eighth s.fst.list.length s.snd.num)) := by
  have r := m.left m.identity
  have s := check_range h r (n:=fun s => s.fst.list.length^8) (Scale.fixed_pow (m.len r) 8)
    (Small.par.pow 8) (fun s => Nat.pow_le_pow_left (s.fst.len_bound.trans (Nat.le_add_right _ _)) _)
  have i := m.right m.identity
  have e := m.len (m.keep s (m.lt (Scale.fixed_pow i 8) (pre i)))
  simp only [list_seq,W.fst,W.snd,W.ok,List.filter_map,Function.comp_def] at e
  simp only [List.length_map,W.num] at e
  exact e

theorem eighth_ids_poly (h : CheckOps m) :
    m.poly (fun s => ids (eighth s.fst.list.length s.snd.num)) := by
  refine check_range h (m.left m.identity) (eighth_poly h) (Small.par.pow 8) ?_
  intro s
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_range]
  exact Nat.pow_le_pow_left (s.fst.len_bound.trans (Nat.le_add_right _ _)) _

theorem monoSize {i j : ℕ} (h : i ≤ j) (a : Shape) : a.size i ≤ a.size j := by
  induction a with
  | flag => exact le_rfl
  | nat => exact Nat.add_le_add_right h _
  | list _ ih => exact Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right ih _)) _
  | pair _ _ ih jh => exact Nat.add_le_add_right (Nat.add_le_add ih jh) _

def ledger := Shape.pair .nat Shape.stage
def limit (a h N : ℕ) := Work.cap N a h + N^8

def advance (f : W → W) (N : ℕ) (t : W) : W :=
  let u := eighth N t.fst.num
  .pair (.nat u) (f (.pair (ids u) t.snd))

def trace (f : W → W) (a h N : ℕ) (init : W) : ℕ → W
  | 0 => ledger.clip (limit a h N) init
  | i+1 => ledger.clip (limit a h N) (advance f N (trace f a h N init i))

def rounds (s : W) := min s.fst.snd.fst.num s.snd.fst.list.length
def initial (s : W) := W.pair s.fst.snd.snd s.snd.snd

def run (f : W → W) (a h : ℕ) (s : W) :=
  trace f a h s.snd.fst.list.length (initial s) (rounds s)

theorem trace_mass (f : W → W) (a h N : ℕ) (init : W) (i : ℕ) :
    (trace f a h N init i).mass ≤ ledger.size (limit a h N) := by
  cases i <;> rw [trace] <;> exact Shape.mass _ _ _

theorem run_poly (ops : CheckOps m) {f : W → W} (hf : m.poly f) (a h : ℕ) :
    m.poly (run f a h) := by
  let N := fun s : W => s.snd.fst.list.length
  let F := fun (s : W) => trace f a h (N s) (initial s)
  have left := m.left m.identity
  have right := m.right m.identity
  have n := m.left right
  have ns := m.len n
  have i := m.left (m.right left)
  have d := m.len (slice_take n i)
  simp only [list_seq,List.length_take] at d
  have dn : m.poly (fun s => W.nat (limit a h (N s))) :=
    m.add (Scale.fixed_pow (m.add ns (m.const (.nat 1))) (1+8*h+240*a)) (Scale.fixed_pow ns 8)
  have initialW := m.pair (m.right (m.right left)) (m.right right)
  have start := Shape.poly dn initialW ledger
  have clock := pre (pre n)
  have u := m.compose (m.pair clock (m.left right)) (eighth_poly ops)
  have idsU := m.compose (m.pair clock (m.left right)) (eighth_ids_poly ops)
  have q := m.pair u (m.compose (m.pair idsU (m.right right)) hf)
  have step := Shape.poly (n:=fun s => limit a h (N s.fst.fst)) (pre (pre dn)) q ledger
  have bound : Small (fun r => (r+2)^(1+8*h+240*a)+(r+2)^8) :=
    (Small.par.pow _).add (Small.par.pow _)
  refine ops.loop (n:=rounds) (F:=F) (Small.par.add (Shape.small bound ledger))
    n d start step ?_ ?_
  · intro s i _
    rfl
  · intro s i _
    have x := s.snd.fst.len_bound
    have lo : rounds s ≤ s.snd.fst.mass + 2 := (min_le_right _ _).trans (x.trans (Nat.le_add_right _ _))
    refine Nat.add_le_add lo ((trace_mass _ _ _ _ _ _).trans (monoSize ?_ ledger))
    exact Nat.add_le_add (Nat.pow_le_pow_left (by unfold N; omega) _)
      (Nat.pow_le_pow_left (by unfold N; omega) _)

end Loop

end SharpFlow.Advice.Eliminate.GamePoly



namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork CheckWork
namespace Loop
open Build
variable {M : Bundle} {N t top u a h : ℕ}
    {V : Type} [Fintype V] {φ : (V → Bool) → Bool}
    {p : Parameters} (H : SharpFlow.Tests.Ports.Numbered.Provider) {D : Work.Provider p}
    (Q : Tables D) (ok : p.Fits a)

def frame {M : Bundle} {t a : ℕ} (s : Source M t a) := W.pair (.nat t) (state s)

theorem clip_frame (s : Source M t a) (c : Bounded φ M.game top t a h)
    (high : top ≤ N^8) (base : Fintype.card V ≤ N) (small : t ≤ top) :
    ledger.clip (limit a h N) (frame s) = frame s :=
  Shape.pair_exact (Shape.literal ((small.trans high).trans (Nat.le_add_left _ _)))
    (Shape.exact_of_chain s c high base small (Nat.le_add_right _ _))

/-- A specification of one update for substitution into the bounded loop.
    This is a proof obligation for the local compiler, not a closure rule. -/
def UpdateExact (f : W → W) (ok : p.Fits a) : Prop :=
  ∀ {M : Bundle} {u : ℕ} (s : Source M (u^8) a) (large : minimum p a ≤ u)
    (old : M.game.LocalSizes (u^8) a),
    f (.pair (ids u) (state s)) = state (s.step H Q ok large old).source

variable {f : W → W}

theorem aligned (step : UpdateExact H Q f ok)
    (init : Source M top a) (old : Bounded φ M.game top top a (overhead a p.A))
    (high : top ≤ N^8) (base : Fintype.card V ≤ N)
    (n u : ℕ) (large : minimum p a ≤ u) (hs : u^(8^n) = top) :
    trace f a (overhead a p.A) N (frame init) n =
      frame (produce H Q ok init old high base n u large hs).source := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero,pow_one] at hs
    subst u
    exact clip_frame init old high base le_rfl
  | succ n ih =>
    have big : minimum p a ≤ u^8 := large.trans (Nat.le_self_pow (by decide) _)
    have prevScale : (u^8)^(8^n) = top := by rw [←pow_mul,←pow_succ',hs]
    let prior := produce H Q ok init old high base n (u^8) big prevScale
    let next := produce H Q ok init old high base (n+1) u large hs
    have small := (Nat.le_self_pow (by positivity : (8:ℕ)^(n+1) ≠ 0) _).trans hs.le
    have t : advance f N (frame prior.source) = frame next.source := by
      change W.pair (.nat (eighth N (u^8)))
        (f (.pair (ids (eighth N (u^8))) (state prior.source))) = _
      rw [eighth_ok (small.trans high),step prior.source large prior.chain.sizes]
      rfl
    rw [trace,ih (u^8) big prevScale,t]
    exact clip_frame next.source next.chain high base small

def program (f : W → W) (a h z : ℕ) (s : W) := run f a h (Input.init z s)

theorem program_poly {C : Class} {m : Native C} (ops : CheckOps m) (hf : m.poly f)
    (a h z : ℕ) : m.poly (program f a h z) :=
  m.compose (f:=Input.init z) (g:=run f a h) (Input.init_poly ops z) (run_poly ops hf a h)

open SharpFlow.Advice.Eliminate.Literature
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 7000

theorem realize_ok (step : UpdateExact H Q f ok) (d : Closing.Codec.Data) (P : W)
    {z t : ℕ} (wp : P.list.length = t+1) (ds : DS14) (hz : 1024*a ≤ z)
    (large : (minimum p a)^z ≤ t+1) (lo : t+1 ≤ (Input.body d).length)
    (hi : (Input.body d).length ≤ 2^(t+1)) :
    program f a (overhead a p.A) z (.pair P (bits (Input.body d ++ d.w))) =
      frame (realize H Q d.F d.x d.v d.k ds ok hz large lo hi).source := by
  have ha := ok.1
  have hb : 10 ≤ a := by omega
  have h₀ : 16 ≤ minimum p a := le_max_left _ _
  let w := Build.width (t+1) z
  have scale := width_ok hb hz
    ((Nat.pow_le_pow_left (show 8 ≤ minimum p a by omega) _).trans large)
  have hw : minimum p a ≤ w :=
    (Nat.pow_le_pow_iff_left (by omega : z ≠ 0)).mp (large.trans scale.1)
  let N := (Input.body d).length
  have hN : 2*w ≤ N := calc
    2*w ≤ (2*w)^(32*a) := Nat.le_self_pow (by omega) _
    _ ≤ ((2*w)^(32*a))^16 := Nat.le_self_pow (by decide) _
    _ ≤ _ := scale.2.2.trans lo
  let n := Build.depth (2*w) N
  let T := (2*w)^(8^n)
  have bd := depth_ok (by omega : 2 ≤ 2*w) hN
  have ht : 2 ≤ T := (show 2 ≤ 2*w by omega).trans (Nat.le_self_pow (by positivity) _)
  have vs := Eliminate.Compact.vars d.F d.x d.v d.k
  let first := Build.start d.F d.x d.v d.k T a ht ha bd.1
  let old := Bounded.start (predicate d.F d.x d.v d.k)
    (by omega : 1 ≤ T) hb (vs.trans bd.1) (h:=overhead a p.A)
  have order := show minimum p a ≤ 2*w by omega
  have tEq : Input.top d P z = T := by
    unfold Input.top Input.levels Input.baseScale
    rw [wp]
  have nEq : Input.levels d P z = n := by
    unfold Input.levels Input.baseScale
    rw [wp]
  have init := Input.init_ok d P a z (tEq.symm ▸ ht) ha (tEq.symm ▸ bd.1)
  simp only [tEq,nEq] at init
  rw [program,init]
  change trace f a _ (bits (Input.body d)).list.length (frame first)
    (min n (bits (Input.body d)).list.length) = _
  rw [Input.bit_count,min_eq_left bd.2.2]
  exact aligned H Q ok step first old bd.2.1 vs n (2*w) order rfl
end Loop

end SharpFlow.Advice.Eliminate.GamePoly
