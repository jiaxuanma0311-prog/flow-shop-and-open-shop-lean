import MatrixWorkRows
namespace MatrixWork
open SharpFlow SharpFlow.Tests FlowShop FlowShop.Game FlowShop.Game.Projection
open FlowShop.Game.Projection.Bundle.Apply.Work
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4200

variable {E X Y H S I J Ω : Type} {t : ℕ} [Fact (t+1).Prime]
  [LinearOrder I] [DecidableEq J] [DecidableEq X]
  {G : Projection E X Y H S} {B : G.Encoding (ZMod (t+1)) I J}

abbrev Node (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
    (Ω : Type) (y : Y) :=
  Base G B y × Paths (Start G B × Ω) Port t

structure Source (G : Projection E X Y H S) (B : G.Encoding (ZMod (t+1)) I J)
    (Ω : Type) where
  edges : Index E
  tape : Index I
  pins : Index J
  seeds : Index Ω
  gate : X → Gates I
  ok : ∀ x, (gate x).Correct (B.C x)
  inner : Start G B × Ω → Port → Start G B × Ω
  outer : ∀ y, Node G B Ω y → Port → Node G B Ω y
  paths : Family (t+1) Ω

namespace Source
variable (s : Source G B Ω)

abbrev coords := slots s.tape B.o
abbrev items := jobs G B s.edges s.pins s.coords s.seeds
abbrev count := s.items.items.length
abbrev marks := vectors s.coords (Index.field (t+1))
def tag (a : Slot B.o → ZMod (t+1)) : ℕ :=
  letI := eqFn (Y:=ZMod (t+1)) s.coords
  (s.marks.rank a).val
def width := s.edges.items.length+s.marks.items.length

def side (x : X) := (s.edges.items.map G.left).idxOf x

omit [DecidableEq J] in
theorem side_lt (e : E) : s.side (G.left e) < s.width := by
  have z := List.idxOf_lt_length (List.mem_map.mpr ⟨e,s.edges.covers e,rfl⟩ :
    G.left e ∈ s.edges.items.map G.left)
  rw [List.length_map] at z
  exact z.trans_le (Nat.le_add_right _ _)

omit [DecidableEq J] [DecidableEq X] in
theorem tag_lt (a : Slot B.o → ZMod (t+1)) : s.tag a < s.width := by
  letI := eqFn (Y:=ZMod (t+1)) s.coords
  exact (s.marks.rank a).isLt.trans_le (Nat.le_add_left _ _)

omit [DecidableEq J] [DecidableEq X] in
theorem tag_inj : Function.Injective s.tag := by
  letI := eqFn (Y:=ZMod (t+1)) s.coords
  exact Fin.val_injective.comp s.marks.rank.injective

variable [Fintype E] [Nonempty E] [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] [Nonempty Ω]

omit [DecidableEq X] [Nonempty E] [Nonempty Ω] in
theorem size : s.count = Fintype.card (Job G B (Start G B) Ω Port Port) :=
  s.items.size

omit [DecidableEq X] in
theorem two : 2 ≤ s.count := by
  rw [s.size]
  have inj : Function.Injective (Tests.first G B (Start G B) Ω Port Port) :=
    fun _ _ h => congrArg (fun j => j.2.2.1.1.2.1) h
  have lo := Fintype.card_le_of_injective _ inj
  rw [ZMod.card] at lo
  exact (Fact.out : (t+1).Prime).two_le.trans lo

def job := get s.items (lt_of_lt_of_le (by decide : 0 < 2) s.two)

omit [DecidableEq X] in
theorem all (v : Job G B (Start G B) Ω Port Port) :
    ∃ j, j < s.count ∧ s.job j = v := get_all _ _ v

def node (j i : ℕ) :=
  let q := s.job j
  stepAt (s.outer q.1) t q.2.2.1 q.2.2.2 i

def edgeAt (j i : ℕ) := (s.node j i).1.1.val
def sample (j i r : ℕ) :=
  let q := (s.node j i).2
  stepAt s.inner t q.1 q.2 r

def data : Indexed (Slot B.o) (ZMod (t+1)) where
  width := s.width
  window := s.paths.size
  layout := axis (optional s.coords)
  left j i := s.side (G.left (s.edgeAt j i))
  base j i := packedRow (s.node j i).1.2
  rows j i :=
    let e := s.edgeAt j i
    cached B.o s.tape s.pins (s.gate (G.left e)) (B.idx e) (s.job j).2.1
  probe j i r := packedRow (s.sample j i r).1
  tag := s.tag
  val := ZMod.val
  stream j i r e := pathAt s.paths e (s.sample j i r).2

noncomputable section

def system := circuitRows G B s.tape.items s.tape.covers (optional s.coords).items
  (optional s.coords).covers

def shiftRow (j i r : ℕ) :=
  (s.system.linearTest (s.job j).2.1 (s.edgeAt j i) (s.sample j i r).1).val
def total (j i r : ℕ) := packedRow (s.node j i).1.2 + s.shiftRow j i r
def level (j i r : ℕ) := (-(s.total j i r none)).val
def digit (j i r : ℕ) := s.tag (fun a => s.total j i r (some a))

theorem layout_ok : s.data.layout.Correct := axis_ok _
theorem rows_eq (j i : ℕ) :
    s.data.rows j i = s.system.rows (s.job j).2.1 (s.edgeAt j i) := by
  exact cached_eq _ _ _ (s.ok _) _ _

theorem apply_eq (j i r : ℕ) :
    (s.data.layout.applyRows (s.data.rows j i) (s.data.probe j i r)).1 = s.shiftRow j i r := by
  have eq : s.data.probe j i r = Rows.packRow (G:=G) (B:=B) (s.sample j i r).1 := by
    funext a; cases a <;> rfl
  rw [Elimination.Layout.applyRows_spec _ s.layout_ok,s.rows_eq,eq]
  rfl

def choices : Choices s.count (t+1) where
  hp := Nat.succ_pos _
  hn := s.two
  B := s.width
  J := s.paths.size
  left := s.data.left
  shift := s.digit
  exp := s.level
  path j i r := pathAt s.paths (s.level j i r) (s.sample j i r).2
  left_lt _ _ := s.side_lt _
  shift_lt _ _ _ := s.tag_lt _
  exp_lt _ _ _ := ZMod.val_lt _
  path_lt := by
    intro j i r k
    unfold pathAt
    split
    · exact s.paths.bounded _ (ZMod.val_lt _) _ _
    · exact s.paths.pos
  increasing := by
    intro j i r a b ab hb
    rw [pathAt,pathAt,dif_pos hb,dif_pos (ab.trans hb)]
    exact s.paths.inc _ (ZMod.val_lt _) _ ab

theorem describes : s.data.Describes s.choices := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩ <;> intro j i r <;>
    simp only [Indexed.signal,s.apply_eq] <;> rfl

theorem spectrum : s.choices.fullSpectrum := by
  intro e he
  obtain ⟨j,hj,h⟩ := s.all (Tests.first G B (Start G B) Ω Port Port (-(e:ZMod (t+1))))
  refine ⟨j,hj,?_⟩
  change (-(s.total j 0 0 none)).val = e
  simp only [total,shiftRow,sample,edgeAt,node]
  rw [h]
  simp [stepAt,Tests.first,packedRow,ZMod.val_natCast_of_lt he]

abbrev route := s.choices.routes s.spectrum

theorem output : (s.data.matrix s.describes.valid).1 =
    (List.range s.choices.count).map (fun i => (List.range s.count).map (s.route.matrix i)) := by
  rw [s.describes.output]
  exact (s.choices.emit_spec s.spectrum).1

theorem grid : s.data.grid s.describes.valid = s.route.matrix :=
  s.data.grid_eq s.describes s.spectrum

end
end Source
end MatrixWork
