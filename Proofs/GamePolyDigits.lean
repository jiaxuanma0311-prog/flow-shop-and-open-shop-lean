import GamePolyIndex
import GamePolyScale
import GapGameWorkExpenseRead
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork CheckWork Build
namespace Digits
variable {D : Class} {m : Native D}

def push (q : ℕ) (r : ℕ × Bits) : ℕ × Bits :=
  if r.1 < q then (r.1,r.2 ++ [false]) else (r.1-q,r.2 ++ [true])

def row (w i : ℕ) : ℕ → ℕ × Bits
  | 0 => (i,[])
  | j+1 => push (2^(w-(j+1))) (row w i j)

theorem row_bounds (w i j : ℕ) : (row w i j).1 ≤ i ∧ (row w i j).2.length = j := by
  induction j with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ j ih =>
    rw [row,push]
    split
    · exact ⟨ih.1,by simp [ih.2]⟩
    · exact ⟨(Nat.sub_le _ _).trans ih.1,by simp [ih.2]⟩

theorem row_eq (w i j : ℕ) (small : j ≤ w) :
    (row w i j).2 ++ (RankCost.emit (w-j) (row w i j).1).1 = (RankCost.emit w i).1 := by
  induction j with
  | zero => simp [row]
  | succ j ih =>
    rw [←ih (by omega),show w-j = w-(j+1)+1 by omega,RankCost.emit,RankCost.two_ok,row,push]
    split <;> simp

def entry (r : ℕ × Bits) : W := .pair (.nat r.1) (bits r.2)

theorem bits_mass (xs : Bits) : (bits xs).mass = xs.length * 2 + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (W.pair (.bit b) (bits xs)).mass = _
    simp only [W.mass,ih,List.length_cons,Nat.succ_mul]
    omega

def digitRow (s : W) : W := bits (RankCost.emit s.fst.list.length s.snd.num).1

theorem row_poly (ops : CheckOps m) : m.poly digitRow := by
  have l := m.left m.identity
  have r := m.right m.identity
  have cur := m.left r
  have bitsHere := m.right r
  have pos := m.add (m.right l) (m.const (.nat 1))
  have x := pre (pre l)
  have sub := m.sub (m.len x) pos
  have p := check_pow ops (slice_take x sub)
  have answer := m.branch (m.lt cur p)
    (m.pair cur (m.cat bitsHere (m.const (bits [false]))))
    (m.pair (m.sub cur p) (m.cat bitsHere (m.const (bits [true]))))
  have start := m.pair (m.add r (m.const (.nat 0))) (m.const (bits []))
  have go := ops.loop (n:=fun s => s.fst.list.length)
    (F:=fun s j => entry (row s.fst.list.length s.snd.num j))
    (((Small.const 4).mul Small.par).add (Small.const 4)) (m.pair l r) (m.len l) start answer (by
      intro s i _
      have one (b : Bool) (z : Bits) : seq ((bits z).list ++ (bits [b]).list) = bits (z ++ [b]) := by
        simp [bits,codeList]
      have e := Nat.sub_le s.fst.list.length (i+1)
      have x1 (u v : W) : (W.pair u v).fst = u := rfl
      have x2 (u v : W) : (W.pair u v).snd = v := rfl
      have nu (u : ℕ) : (W.nat u).num = u := rfl
      simp only [x1,x2,nu,list_seq,List.length_take,min_eq_left e,entry,W.ok,
        decide_eq_true_eq,row,push,one]
      split <;> rfl) (by
      intro s j hj
      change j ≤ s.fst.list.length at hj
      have t := row_bounds s.fst.list.length s.snd.num j
      have low := (log_up t.1).trans s.snd.numeric
      have x := s.fst.len_bound
      simp only [entry,W.mass,bits_mass,t.2]
      omega)
  refine native_congr (m.right go) ?_
  intro s
  have e := row_eq s.fst.list.length s.snd.num s.fst.list.length le_rfl
  simp only [Nat.sub_self,RankCost.emit,List.append_nil] at e
  exact congrArg bits e

def words (w n : ℕ) := nums n fun i => bits (RankCost.emit w i).1

/-- Clock dimension and row count are read off explicit arrays. -/
theorem words_poly {a b : W → W} (ops : CheckOps m) (ha : m.poly a) (hb : m.poly b) :
    m.poly fun s => words (a s).list.length (b s).list.length := by
  have t := m.compose (m.pair (pre ha) (m.right m.identity)) (row_poly ops)
  exact nums_poly hb t

theorem raw_bit {w n : ℕ} (i : Fin n) (j : Fin w) :
    read (read (words w n) i.val) j.val = W.bit (Raw.Indexed.word w i.val j) := by
  simp [read,words,nums, i.isLt, j.isLt,(RankCost.emit_ok w i.val).1,bits]

theorem letter_bit {M : Bundle} {T a : ℕ} {s : State M T a} (b : Build.Data s)
    (u : Alphabet M) (j : Build.Field M) :
    read (read (words (Bundle.Apply.degree (Fintype.card (Alphabet M)) 1+1) (Fintype.card (Alphabet M)))
      (b.ordinal u).val) j.val = W.bit (b.bits u j) :=
  raw_bit (b.ordinal u) j

theorem proof_bit {n A : ℕ} (d : Deck n A) (num : d.S ≃ Fin (Fintype.card d.S))
    (u : d.S) (j : Fin (Bundle.Apply.degree n A + 1)) :
    read (read (words (Bundle.Apply.degree n A+1) (Fintype.card d.S)) (num u).val) j.val =
      W.bit (Raw.encoding d num u j) :=
  raw_bit (num u) j

theorem materialized (ops : CheckOps m) (A : ℕ) :
    m.poly (fun s => words (Bundle.Apply.degree s.fst.list.length A + 1) s.snd.list.length) := by
  have n := m.left m.identity
  have v := check_range ops n (n:=fun s => s.fst.list.length^A)
    (Scale.fixed_pow (m.len n) A) (Small.par.pow A)
    (fun s => Nat.pow_le_pow_left (s.fst.len_bound.trans (Nat.le_add_right _ _)) _)
  have l := check_log ops v
  have f := check_range ops v (n:=fun s => (s.fst.list.length^A).log2+1)
    (by
      have p := m.add l (m.const (.nat 1))
      simp only [W.num,list_seq,List.length_map,List.length_range] at p
      exact p)
    Small.par (by
      intro s
      have b := (seq ((List.range (s.fst.list.length^A)).map W.nat)).len_bound
      simp only [list_seq,List.length_map,List.length_range] at b
      have e := Nat.log2_le_self (s.fst.list.length^A)
      exact (Nat.add_le_add (e.trans b) (show 1 ≤ 2 by decide)))
  have k := words_poly ops f (m.right m.identity)
  simp only [list_seq,List.length_map,List.length_range] at k
  exact k

end Digits

end SharpFlow.Advice.Eliminate.GamePoly
