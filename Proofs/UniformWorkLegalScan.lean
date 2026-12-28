import UniformWorkLegalPoly

namespace SharpFlow.Advice.Eliminate.UniformWork
open SharpFlow.Tests.Ports.Numbered
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection.Bundle.Apply.Work
open MatrixWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 7000

variable {D : Class} {m : Native D} {I X : Type} [DecidableEq I]

namespace Legal

/-- The input clock can be the actual request. The rest of the
    record is the field size, wire count, output position, and a
    row-major table of triples for each vertex. -/
def encode (clock : W) (P : ℕ) (xs : Index X) (w : Index I) (o : I) (g : X → Gates I) :=
  W.pair clock (.pair (.nat P) (.pair (addr w.items.length)
    (.pair (addr (w.rank o)) (seq (xs.items.map fun x =>
      seq ((LocalLegal.triples w).items.map fun t => record w (LocalLegal.capture (g x) t)))))))

def limit (e : ℕ) (s : W) :=
  min (s.snd.fst.num ^ s.snd.snd.fst.list.length) ((s.fst.list.length+2)^e)

def words (e : ℕ) (s : W) := seq ((List.range (limit e s)).map W.nat)

def accepts (P z : ℕ) (out tbl : W) :=
  decide (digit P z out.list.length = 1) && tbl.list.all (test P z)

/-- All vertices use the same list of candidates. -/
def scan (s : W) : W :=
  let args := s.fst
  let P := args.snd.fst.num
  let output := args.snd.snd.snd.fst
  let tables := args.snd.snd.snd.snd
  let candidates := s.snd
  W.bit (tables.list.all fun tbl =>
    candidates.list.any fun z => accepts P z.num output tbl)

def program (e : ℕ) (s : W) := scan (.pair s (words e s))

theorem fixed_poly {u : W → ℕ} (hu : m.poly fun s => W.nat (u s)) (e : ℕ) :
    m.poly fun s => W.nat ((u s)^e) := by
  induction e with
  | zero => simp only [pow_zero]; exact m.const (.nat 1)
  | succ e ih =>
    simp only [pow_succ]
    exact m.mul ih hu

theorem words_poly (ops : CheckOps m) (e : ℕ) : m.poly (words e) := by
  have p := m.left (m.right m.identity)
  have width := m.left (m.right (m.right m.identity))
  have n := check_power ops p width
  have upper := fixed_poly (m.add (m.len (m.left m.identity)) (m.const (.nat 2))) e
  have choose := m.branch (m.le n upper) n upper
  have size : m.poly fun x => W.nat (limit e x) := by
    simp only [W.num,W.ok,decide_eq_true_eq] at choose
    simp only [limit,min_def,apply_ite W.nat]
    exact choose
  exact check_range ops (m.left m.identity) size (CheckWork.Small.par.pow e)
    (fun s => (min_le_right _ _).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right s.fst.len_bound _) _))

theorem accepts_poly (ops : CheckOps m) {p z o t : W → W}
    (hp : m.poly p) (hz : m.poly z) (ho : m.poly o) (ht : m.poly t) :
    m.poly fun x => W.bit (accepts (p x).num (z x).num (o x) (t x)) := by
  have out := nat_eq (digit_poly ops hp hz ho) (m.const (.nat 1))
  have tests := test_poly ops (m.compose (m.left m.identity) hp)
    (m.compose (m.left m.identity) hz) (m.right m.identity)
  have good := all_poly (p:=fun x => test (p x).num (z x).num) ht tests
  exact m.both out good

theorem scan_poly (ops : CheckOps m) : m.poly scan := by
  have args := m.left m.identity
  have context := m.left (m.left args)
  have p := m.left (m.right context)
  have o := m.left (m.right (m.right (m.right context)))
  have testBit := accepts_poly ops p (m.right m.identity) o (m.right args)
  have someWord := any_poly
    (p:=fun x z => accepts x.fst.fst.snd.fst.num z.num x.fst.fst.snd.snd.snd.fst x.snd)
    (m.right args) testBit
  have allTables := all_poly (p:=fun x tbl => x.snd.list.any fun z =>
    accepts x.fst.snd.fst.num z.num x.fst.snd.snd.snd.fst tbl)
    (m.right (m.right (m.right (m.right args)))) someWord
  exact allTables

theorem program_poly (ops : CheckOps m) (e : ℕ) : m.poly (program e) := by
  have result := m.compose (m.pair m.identity (words_poly ops e)) (scan_poly ops)
  exact result

variable {P : ℕ} [Fact P.Prime]

theorem accepts_eq (w : Index I) (o : I) (g : Gates I) (z : ℕ) :
    accepts P z (addr (w.rank o))
      (seq ((LocalLegal.triples w).items.map fun t => record w (LocalLegal.capture g t))) =
    (decide (values P w z o = 1) &&
      ((LocalLegal.triples w).items.map (LocalLegal.capture g)).all
        (LocalLegal.check (values P w z))) := by
  haveI : Fact (1 < P) := ⟨(Fact.out : P.Prime).one_lt⟩
  have output : values P w z o = 1 ↔ digit P z (w.rank o) = 1 := by
    rw [← (ZMod.val_injective P).eq_iff,digit_eq,ZMod.val_one]
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,addr_length,list_seq,Bool.and_eq_true,decide_eq_true_eq,output,
    List.all_eq_true,List.forall_mem_map,test_eq]

theorem any_eq (w : Index I) (o : I) (g : Gates I) :
    (((List.range (P^w.items.length)).map W.nat).any fun z =>
      accepts P z.num (addr (w.rank o))
        (seq ((LocalLegal.triples w).items.map fun t => record w (LocalLegal.capture g t)))) =
    ((vectors w (Index.field P)).items.any fun v =>
      decide (v o = 1) &&
        ((LocalLegal.triples w).items.map (LocalLegal.capture g)).all (LocalLegal.check v)) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_map]
  simp only [List.any_eq_true,Function.comp_def,List.mem_range,W.num,accepts_eq,
    (vectors w (Index.field P)).covers,true_and]
  constructor
  · rintro ⟨z,_,h⟩
    exact ⟨values P w z,h⟩
  · rintro ⟨v,h⟩
    obtain ⟨z,bound,rfl⟩ := onto w v
    exact ⟨z,bound,h⟩

theorem program_eq (clock : W) (e : ℕ) (xs : Index X) (w : Index I) (o : I)
    (g : X → Gates I) (bound : P^w.items.length ≤ (clock.list.length+2)^e) :
    program e (encode clock P xs w o g) = W.bit (LocalLegal.run P xs w o g).1 := by
  have le : limit e (encode clock P xs w o g) = P^w.items.length := by
    simp only [limit,encode,W.fst,W.snd,W.num,addr_length,min_eq_left bound]
  unfold program words
  rw [le]
  simp only [scan,encode,W.fst,W.snd,list_seq,LocalLegal.run,LocalLegal.scan]
  rw [List.all_map]
  change W.bit (xs.items.all (fun x =>
    ((List.range (P^w.items.length)).map W.nat).any fun z =>
      accepts P z.num (addr (w.rank o))
        (seq ((LocalLegal.triples w).items.map fun t => record w (LocalLegal.capture (g x) t))))) = _
  simp only [any_eq]

end Legal
end SharpFlow.Advice.Eliminate.UniformWork

