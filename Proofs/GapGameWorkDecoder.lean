import GapGameWorkIndex
namespace FlowShop.Game.Projection.Bundle.Apply.Work
variable {M : Bundle} {T n a A k C : ℕ}

def Index.mapOnto {X Y : Type} [DecidableEq Y] (s : Index X) (f : X → Y)
    (onto : Function.Surjective f) : Index Y where
  items := (s.items.map f).dedup
  distinct := List.nodup_dedup _
  covers y := by
    obtain ⟨x,rfl⟩ := onto y
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨x,s.covers _,rfl⟩)

/-- A supplied decoder gets an actual gate list, not just the
    proposition that a short encoding exists. -/
structure Description (n : ℕ) {X S : Type} [Fintype X] [Fintype S] [Nonempty S]
    (f : (X → S) → Prop)
    (ordinal : S ≃ Fin (Fintype.card S) := Fintype.equivFin S) where
  axis : Index X
  net : SharpFlow.Advice.Eliminate.Net (Bool ⊕ X × Fin (degree (Fintype.card S) 1 + 1))
  width : ℕ
  wide : records net ≤ 2^width
  size : records net * (4 + 2*width) ≤ n
  ok : ∀ y, net.run (Sum.elim id (fun z => Raw.coded S ordinal (y z.1) z.2)) = true ↔ f y

theorem description {X S : Type} [Fintype X] [Fintype S] [Nonempty S]
    {f : (X → S) → Prop} {ordinal : S ≃ Fin (Fintype.card S)} :
    Nonempty (Description n f ordinal) ↔ Described n (Raw.coded S ordinal) f := by
  exact ⟨fun ⟨D⟩ => ⟨D.net,D.width,D.wide,D.size,D.ok⟩,
    fun ⟨v,w,a,b,h⟩ => ⟨⟨(Index.fin _).via (Fintype.equivFin X).symm,v,w,a,b,h⟩⟩⟩

/-- The polynomial-time version of the single-circuit FHY
    constructor. The types of the alphabet and the seed are common.
    The cost includes emitting the query and local circuit tables. -/
structure Decoder (n T A C k : ℕ) (S : Type) [Fintype S] [Nonempty S] where
  D : Deck n A
  seed : Index D.R
  query : Index D.J
  [eqR : DecidableEq D.R]
  [eqJ : DecidableEq D.J]
  [eqZ : DecidableEq D.Z]
  number : D.S ≃ Fin (Fintype.card D.S)
  l : ℕ
  qsmall : Fintype.card D.J ^64 ≤ n
  short : l^64 ≤ n
  run : ∀ (X : Type) [Fintype X] [Nonempty X] (f : (X → S) → Prop),
    Fintype.card X ≤ n → ∀ {ordinal : S ≃ Fin (Fintype.card S)}, Description n f ordinal →
      (Σ V : Local D T f, ∀ i ρ, Raw.Gate l (Raw.encoding D number) (Raw.coded S ordinal)
        (V.dec i ρ)) × ℕ
  charge : ∀ (X : Type) [Fintype X] [Nonempty X] (f : (X → S) → Prop) h
    {ordinal : S ≃ Fin (Fintype.card S)} (d : Description n f ordinal),
    (run X f h d).2 ≤ C*(n+1)^k

/-- One uniform provider. This hypothesis does not mention a
    scheduling instance, a game, or a sequence of scales. -/
structure Provider (p : Parameters) where
  constant : ℕ
  exponent : ℕ
  make : ∀ n T : ℕ, p.first ≤ n → (n:ℝ)^(-p.α) ≤ 1/(T:ℝ) → 1/(T:ℝ) ≤ 1/2 →
    16 ≤ T → 2 ≤ n → degree n p.A + 4 ≤ T →
    ∀ (S : Type) [Fintype S] [Nonempty S],
    (Fintype.card S:ℝ) ≤ (n:ℝ)^p.γ → Fintype.card S ≤ T^10 →
    T^4096 ≤ n → Decoder n T p.A constant exponent S

variable {p : Parameters}
theorem Provider.weak (P : Provider p) : FHY p := by
  intro n T st small half ht hn dim S _ _ ab size large
  let H := P.make n T st small half ht hn dim S ab size large
  refine ⟨H.D,H.l,H.number,H.qsmall,H.short,?_⟩
  intro X _ _ f ar d
  obtain ⟨v⟩ := (description (ordinal:=Fintype.equivFin S)).mpr d
  let out := H.run X f ar v
  exact ⟨out.1.1,fun i ρ => ⟨out.1.2 i ρ⟩⟩

end FlowShop.Game.Projection.Bundle.Apply.Work
