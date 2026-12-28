import GapGameWorkBuildCall
namespace FlowShop.Game.Projection.Bundle.Apply.Work.Build
open Classical
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
noncomputable section

variable {M : Bundle} {u a A C k : ℕ} {s : State M (u^8) a}
    [DecidableEq M.X] [DecidableEq M.E] [DecidableEq s.P.I]
    [DecidableEq M.S] [DecidableEq s.P.J]
    (b : Data s) (D : Decoder (length (u^8) a) (u^8) A C k (M.S × Bool))
    (key : Key D.D D.number)

/-- No graph or prime is an input here. Parallel occurrences use
    different pair indices even when they query the same right vertex. -/
def Data.round (H : SharpFlow.Tests.Ports.Numbered.Provider)
    (ha : 225 ≤ a) (hu : 16 ≤ u) (dim : degree (length (u^8) a) A + 4 ≤ u^4) :
    Round M u a (overhead a A) C k := by
  have ht : 16 ≤ u^8 := hu.trans (Nat.le_self_pow (by decide) _)
  let P := s.P
  let L := b.pack D ht ha
  let d := degree (length (u^8) a) A
  let bin := key.words
  have sz : Fintype.card D.D.S ≤ (u^8)^(d+1) := by
    have c := Fintype.card_le_of_injective _ bin.injective
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at c
    exact c.trans (Nat.pow_le_pow_left (by omega) _)
  let q := Trial.candidate (u^8)
  have hq := Trial.found ht
  letI : Fact q.Prime := ⟨hq.1⟩
  letI : Nonempty P.I := ⟨P.net.o⟩
  letI : DecidableEq D.D.R := D.eqR
  letI : DecidableEq D.D.J := D.eqJ
  letI : DecidableEq D.D.Z := D.eqZ
  let seed := s.I.prod D.seed
  let rows := D.query.prod (s.order.E.prod seed)
  let f := L.decoder.compose.right
  let fibres : Index L.Used := rows.mapOnto f L.decoder.compose.onto
  have nq := shrink ha ht D.D.queries
  let r : M.Input u a (overhead a A) :=
    { R := P.I × D.D.R, J := D.D.J, A := D.D.S, Z := L.Used
      D := L.decoder
      good := P.toCompact.glue L.decoder (fun z => z.val.1) (fun _ _ _ => rfl) (L.perfect)
      dec := P.toCompact.transfer L.decoder (L.sound)
      step := Ports.moveAt H rows f u
      perm := fun y => (Ports.correct H rows f hu y).1
      gap := by
        intro y
        have g := (Ports.correct H rows f hu y).2
        convert g using 2 <;> congr!
      d := d, ds := dim, size := sz
      queries := nq.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
      seeds := by
        rw [Fintype.card_prod,overhead,pow_mul,pow_add,exponent,pow_mul (u^8) (30*a)]
        exact Nat.mul_le_mul P.tape D.D.random
      q := q, pr := hq.2.1, limit := hq.2.2, digits := digits bin }
  let data : Packet r := ⟨s.order,seed,D.query,fibres⟩
  let chips (e : M.E) (s : P.I × D.D.R) :=
    b.chip D ht ha key (M.game.left e) (⟨e,rfl⟩,s.1) s.2
  let B : Check r (Chip.Layout (Batch.guardedLength P D) D.D.J P.J d) P.J :=
    { net := fun e s => (chips e s).extend
      yes := none, sym := Chip.out, digit := Chip.field, common := P.net.bits
      sound := fun e s z hz => (chips e s).project (q:=q) hz
      complete := fun e s row t h => (chips e s).supply (q:=q) (row:=row) (s:=t) h }
  have dim' : d+4 ≤ u^8 := dim.trans (Nat.pow_le_pow_right (by omega) (by decide))
  let cells : SmallCheck r :=
    { I := Chip.Layout (Batch.guardedLength P D) D.D.J P.J d, C := P.J, localCheck := B
      tape := Chip.count ht ha (Batch.length_ok (P:=P) D ha ht dim') nq (by omega) P
      symbol := P.pins.trans (Nat.pow_le_pow_right (by omega) (by omega)) }
  exact ⟨r,data,cells,fun x => (b.run D ht ha x).2,b.fee D ht ha,
    inferInstanceAs (DecidableEq (P.I × D.D.R)), D.eqJ, inferInstanceAs (DecidableEq L.Used)⟩

#print axioms Data.round
end
end FlowShop.Game.Projection.Bundle.Apply.Work.Build
