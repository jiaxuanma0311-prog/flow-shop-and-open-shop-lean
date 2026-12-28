import GamePolyDigits
import GamePolySlots
namespace SharpFlow.Advice.Eliminate.GamePoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Registers
open FlowShop.Game.Projection Bundle Bundle.Apply Bundle.Apply.Work
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

open UniformWork Build Slots
namespace Book
variable {A : Type} [DecidableEq A]
theorem locate (I : Work.Index A) {f : A → W} (inj : Function.Injective f) (x : A) :
    (tab I f).list.idxOf (f x) = idx I x := by
  rw [tab_list]
  have ne := I.distinct.map inj
  let r : Fin (I.items.map f).length := ⟨idx I x,by simpa using idx_lt I x⟩
  have t : (I.items.map f).get r = f x := by
    rw [List.get_eq_getElem,List.getElem_map]
    exact congrArg f (I.rank.symm_apply_apply x)
  exact (congrArg (List.idxOf · (I.items.map f)) t.symm).trans (List.get_idxOf ne r)

def pairs (l : W) : W :=
  cross l.fst.fst.snd.snd.snd.fst (seq [.bit false,.bit true])

def words (l : W) :=
  Digits.words (Bundle.Apply.degree (pairs l).list.length 1+1) (pairs l).list.length

def symbol (l y : W) :=
  W.pair (get (words l) (.nat ((pairs l).list.idxOf y)))
    (.pair y.snd (get l.fst.snd.snd.snd.fst y.fst))

def book (l : W) := seq ((pairs l).list.map (symbol l))

variable {D : Class} {m : Native D}

theorem pairs_poly (m : Native D) : m.poly pairs :=
  cross_poly (m.left (m.right (m.right (m.right (m.left (m.left m.identity))))))
    (m.const (seq [.bit false,.bit true]))

theorem words_poly (ops : CheckOps m) : m.poly words := by
  have y := m.compose (m.pair (pairs_poly m) (pairs_poly m)) (Digits.materialized ops 1)
  exact y

theorem book_poly (ops : CheckOps m) : m.poly book := by
  have p := pairs_poly m
  have k := m.left (m.right (m.right (m.right (m.left m.identity))))
  have y := m.right m.identity
  exact m.map p (m.pair (get_poly (pre (words_poly ops)) (m.pos y (pre p)))
    (m.pair (m.right y) (get_poly (pre k) (m.left y))))

variable {M : Bundle} {T a : ℕ} (s : Source M T a) (x : M.X)
def code (z : Alphabet M) :=
  letI := s.eqS
  W.pair (addr s.letters z.1) (.bit z.2)

def alphabet := s.letters.prod Work.Index.bool

theorem pairs_ok : pairs (localState s x) = tab (alphabet s) (code s) := by
  letI := s.eqS
  change cross (ids s.letters.items.length) (tab Work.Index.bool W.bit) = _
  rw [ids_addr,cross_tab]
  rfl

theorem code_inj : Function.Injective (code s) := by
  letI := s.eqS
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [code,addr_eq]

def input : Build.Data s.state := by
  letI := s.eqI
  exact Build.Mask.data s.masks s.letters s.eqS

def wordBits (z : Alphabet M) := tab (Work.Index.fin (Batch.scaleWidth M+1))
  (fun j => W.bit ((input s).bits z j))

def record (z : Alphabet M) := W.pair (wordBits s z) (W.pair (.bit z.2) (label s z.1))

theorem words_ok : words (localState s x) =
    Digits.words (Batch.scaleWidth M+1) (Fintype.card (Alphabet M)) := by
  rw [words,pairs_ok,tab_list,List.length_map,Work.Index.size]

theorem digit_ok (z : Alphabet M) :
    get (words (localState s x)) (.nat ((input s).ordinal z).val) = wordBits s z := by
  rw [words_ok]
  let i := (input s).ordinal z
  let w := Batch.scaleWidth M+1
  change read (Digits.words w (Fintype.card (Alphabet M))) i.val =
    tab (Work.Index.fin w) (fun j => W.bit (Raw.Indexed.word w i.val j))
  rw [read,Digits.words,nums,list_seq,List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; exact i.isLt : i.val < (List.range (Fintype.card (Alphabet M))).length),
    List.getElem_range]
  change bits (RankCost.emit w i.val).1 = _
  rw [(RankCost.emit_ok _ _).1,←RankCost.list_form]
  simp only [bits,codeList,List.map_map,Function.comp_def,tab,Work.Index.fin]

theorem symbol_ok (z : Alphabet M) :
    symbol (localState s x) (code s z) = record s z := by
  letI := s.eqS
  rw [symbol,pairs_ok,locate _ (code_inj s)]
  exact congrArg₂ W.pair (digit_ok s x z) (congrArg (W.pair (.bit z.2)) (read_label s z.1))

theorem book_ok : book (localState s x) = tab (alphabet s) (record s) := by
  rw [book,pairs_ok,tab_list,List.map_map]
  exact congrArg seq (List.map_congr_left fun z _ => symbol_ok s x z)

end Book

end SharpFlow.Advice.Eliminate.GamePoly
