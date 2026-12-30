import OpenCore

namespace FlowShop.OpenShop.Global.Assembly
open Padding

def uniqueEdges : List Edge → List Edge
  | [] => []
  | e :: es => if e ∈ es then uniqueEdges es else e :: uniqueEdges es

theorem mem_unique (e : Edge) (es : List Edge) : e ∈ uniqueEdges es ↔ e ∈ es := by
  induction es with
  | nil => simp [uniqueEdges]
  | cons f fs ih =>
    rw [uniqueEdges]
    split
    · rename_i hf
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun he => he.symm ▸ hf) id⟩
    · simp [ih]

theorem nodup_unique (es : List Edge) : (uniqueEdges es).Nodup := by
  induction es with
  | nil => simp [uniqueEdges]
  | cons f fs ih =>
    rw [uniqueEdges]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by rw [mem_unique]; assumption,ih⟩

theorem weight_erase {A : Type} [BEq A] [LawfulBEq A] {a : A} {xs : List A}
    (f : A → Nat) (ha : a ∈ xs) :
    (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    by_cases eq : b = a
    · subst b; simp
    · have h := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm eq))
      rw [List.erase_cons_tail (by simpa using eq)]
      simp only [List.map_cons,List.sum_cons]
      omega

theorem budget {A B : Type} (f : A → B) (d : B → Nat) (p : A → Nat)
    (xs : List A) (ys : List B) (nd : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (incl : ∀ x ∈ xs, f x ∈ ys) (eq : ∀ x ∈ xs, p x = d (f x)) :
    xs.length ≤ ys.length ∧ (xs.map p).sum ≤ (ys.map d).sum := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have hx := incl x (by simp)
    have ins : ∀ y ∈ xs, y ∈ x :: xs := fun y hy => List.mem_cons_of_mem _ hy
    have sub : ∀ y ∈ xs, f y ∈ ys.erase (f x) := by
      intro y hy
      have ne : f y ≠ f x := fun he => hn (inj y (ins y hy) x (by simp) he ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (incl y (ins y hy))
    obtain ⟨l,w⟩ := ih _ hd (fun y hy z hz => inj y (ins y hy) z (ins z hz))
      sub (fun y hy => eq y (ins y hy))
    have np := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at l
    rw [List.length_cons,List.map_cons,List.sum_cons,weight_erase d hx,eq x (by simp)]
    exact ⟨by omega,Nat.add_le_add_left w _⟩

theorem frame_bounds {V C : Type} (i j k : C → V) (fr : Frame V C) :
    (pattern i j k fr).length ≤ 4 ∧
    ((pattern i j k fr).map duration).sum ≤ 6 := by
  cases fr <;> simp [pattern,duration]

namespace Network
variable {N V C : Type} (g : Network N V C) (i j k : C → V)

noncomputable def edgesAt (z : Vertex) :=
  uniqueEdges ((g.candidates i j k z).filter (fun e => decide (0 < g.matrix i j k e)))

noncomputable def loadAt (z : Vertex) := ((g.edgesAt i j k z).map (g.matrix i j k)).sum

theorem candidate_touch {z e} (h : e ∈ g.candidates i j k z) : Touch z e := by
  rw [candidates] at h
  split at h
  · rename_i he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact Eq.mp (congrArg (fun v => Touch v (g.edge he.choose (g.peer he.choose a))) he.choose_spec)
      (g.touch he.choose (g.peer he.choose a))
  · simp at h

theorem edgesAt_spec {z e} :
    e ∈ g.edgesAt i j k z ↔ Touch z e ∧ 0 < g.matrix i j k e := by
  rw [edgesAt,mem_unique,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => ⟨g.candidate_touch i j k h.1,h.2⟩,
         fun h => ⟨g.candidates_cover i j k z e h.1 h.2,h.2⟩⟩

theorem edgesAt_nodup (z : Vertex) : (g.edgesAt i j k z).Nodup := nodup_unique _

theorem limits (z : Vertex) :
    (g.edgesAt i j k z).length ≤ 4 ∧ g.loadAt i j k z ≤ 6 := by
  let L := g.layout i j k
  have h := budget L.label duration (g.matrix i j k) (g.edgesAt i j k z)
    (pattern i j k (L.frame z)) (g.edgesAt_nodup i j k z)
  have ok := fun (e : Edge) (he : e ∈ g.edgesAt i j k z) => (g.edgesAt_spec i j k).mp he
  obtain ⟨l,w⟩ := h
    (fun e he f hf => L.distinct z e f (ok e he).1 (ok f hf).1 (ok e he).2 (ok f hf).2)
    (fun e he => L.member z e (ok e he).1 (ok e he).2)
    (fun e he => L.weight e (ok e he).2)
  obtain ⟨a,b⟩ := frame_bounds i j k (L.frame z)
  exact ⟨Nat.le_trans l a,Nat.le_trans w b⟩

end Network

def Heavy (P : Matrix) (z : Vertex) :=
  (∃ e, Touch z e ∧ 3 ≤ P e) ∨ (∃ e f, Touch z e ∧ Touch z f ∧ e ≠ f ∧ 2 ≤ P e ∧ 2 ≤ P f)

theorem unit_lower (P : Matrix) {xs : List Edge} (pos : ∀ e ∈ xs, 0 < P e) :
    xs.length ≤ (xs.map P).sum := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    have h := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
    have p := pos e (by simp)
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem extra_load {P : Matrix} {z : Vertex} {xs : List Edge}
    (ok : ∀ e, e ∈ xs ↔ Touch z e ∧ 0 < P e) (heavy : Heavy P z) :
    3 ≤ (xs.map P).sum ∧ xs.length + 2 ≤ (xs.map P).sum := by
  have pos : ∀ e ∈ xs, 0 < P e := fun e he => ((ok e).mp he).2
  rcases heavy with ⟨e,t,p⟩ | ⟨e,f,t,u,ne,p,q⟩
  · have he := (ok e).mpr ⟨t,by omega⟩
    have b := unit_lower P (xs:=xs.erase e) (fun a h => pos a (List.mem_of_mem_erase h))
    rw [List.length_erase_of_mem he] at b
    rw [weight_erase P he]
    omega
  · have he := (ok e).mpr ⟨t,by omega⟩
    have hf := (List.mem_erase_of_ne (Ne.symm ne)).mpr ((ok f).mpr ⟨u,by omega⟩)
    have b := unit_lower P (xs:=(xs.erase e).erase f)
      (fun a h => pos a (List.mem_of_mem_erase (List.mem_of_mem_erase h)))
    rw [List.length_erase_of_mem hf,List.length_erase_of_mem he] at b
    rw [weight_erase P he,weight_erase P hf]
    omega

namespace Network
variable {N V C : Type} (g : Network N V C) (i j k : C → V)

theorem active_bounds {z : Vertex} (heavy : Heavy (g.matrix i j k) z) :
    3 ≤ g.loadAt i j k z ∧ g.loadAt i j k z ≤ 6 ∧
    (g.edgesAt i j k z).length + 2 ≤ g.loadAt i j k z ∧
    (g.edgesAt i j k z).length + (6 - g.loadAt i j k z) ≤ 4 := by
  obtain ⟨a,b⟩ := extra_load (fun _ => g.edgesAt_spec i j k) heavy
  have c := (g.limits i j k z).2
  unfold loadAt at *
  exact ⟨a,c,b,by omega⟩

theorem padding_iff {T : Nat} (hT : 6 ≤ T) :
    (∃ S, Padded (g.matrix i j k) (g.loadAt i j k) T S) ↔ ∃ s, Base (g.matrix i j k) T s :=
  feasible_iff hT (g.edgesAt i j k) (fun _ _ v p => (g.edgesAt_spec i j k).mpr ⟨v,p⟩)

end Network

def source (b : Bool) (i : Fin 3) (t : Nat) : Fin 3 :=
  if b then ⟨(i.val+3-t)%3,by omega⟩ else i

def localOps (z : Vertex) (b : Bool) (i : Fin 3) (xs : List Edge) (d : Nat) :=
  xs.map (Op.old b i) ++ (List.range d).map (fun t => Op.add z (source b i t) t)

theorem local_exact {P : Matrix} {L : Vertex → Nat} {z : Vertex} {xs : List Edge}
    (ok : ∀ e, e ∈ xs ↔ Touch z e ∧ 0 < P e)
    (low : 3 ≤ L z) (b : Bool) (i : Fin 3) (a : Op) :
    a ∈ localOps z b i xs (6-L z) ↔ Inc z b i a ∧ 0 < cost P L a := by
  cases a with
  | old c j e =>
    simp only [localOps,List.mem_append,List.mem_map,Op.old.injEq,Inc,cost]
    constructor
    · rintro (⟨a,ha,bc,ij,ae⟩ | ⟨_,_,bad⟩)
      · subst a; exact ⟨⟨bc,ij,((ok e).mp ha).1⟩,((ok e).mp ha).2⟩
      · cases bad
    · rintro ⟨⟨bc,ij,t⟩,p⟩
      exact Or.inl ⟨e,(ok e).mpr ⟨t,p⟩,bc,ij,rfl⟩
  | add v j t =>
    simp only [localOps,List.mem_append,List.mem_map,Inc,cost,Padding.active]
    constructor
    · rintro (⟨_,_,h⟩ | ⟨u,hu,eq⟩)
      · cases h
      · cases eq
        rw [List.mem_range] at hu
        refine ⟨⟨rfl,?_⟩,hu⟩
        cases b
        · exact Or.inl ⟨rfl,rfl⟩
        · right
          refine ⟨rfl,?_⟩
          simp only [source,if_true]
          omega
    · rintro ⟨⟨rfl,h⟩,ht⟩
      right
      refine ⟨t,List.mem_range.mpr ht,?_⟩
      have eq : source b i t = j := by
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,h⟩
        · rfl
        · apply Fin.ext
          simp only [source,if_true]
          omega
      rw [eq]

theorem local_nodup (z : Vertex) (b : Bool) (i : Fin 3)
    {xs : List Edge} (nd : xs.Nodup) (d : Nat) : (localOps z b i xs d).Nodup := by
  induction xs with
  | nil =>
    simp only [localOps,List.map_nil,List.nil_append,List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun {x y} h eq => h (Op.add.inj eq).2.2) List.nodup_range
  | cons e es ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    exact ⟨by simp [List.mem_map,absent],ih nd⟩

theorem local_sum (P : Matrix) (L : Vertex → Nat) (z : Vertex) (b : Bool) (i : Fin 3)
    (xs : List Edge) :
    ((localOps z b i xs (6-L z)).map (cost P L)).sum = (xs.map P).sum + (6-L z) := by
  induction xs with
  | nil =>
    have eq : ∀ ts : List Nat, (∀ t ∈ ts, t < 6-L z) →
        ((ts.map (fun t => Op.add z (source b i t) t)).map (cost P L)).sum = ts.length := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih =>
        intro ht
        have ok := ih (fun k hk => ht k (List.mem_cons_of_mem _ hk))
        rw [List.map_cons,List.map_cons,List.sum_cons,ok,List.length_cons,cost,
          if_pos (ht t (by simp))]
        omega
    simp only [localOps,List.map_nil,List.nil_append,List.sum_nil,Nat.zero_add]
    rw [eq _ (fun _ h => List.mem_range.mp h),List.length_range]
  | cons e es ih =>
    change P e + ((localOps z b i es (6-L z)).map (cost P L)).sum = _
    rw [ih,List.map_cons,List.sum_cons,Nat.add_assoc]

namespace Network
variable {N V C : Type} (g : Network N V C) (i j k : C → V)

theorem final_lists {z : Vertex} (heavy : Heavy (g.matrix i j k) z)
    (b : Bool) (q : Fin 3) :
    ∃ xs : List Op, xs.Nodup ∧ xs.length ≤ 4 ∧
      (xs.map (cost (g.matrix i j k) (g.loadAt i j k))).sum = 6 ∧
      ∀ a, a ∈ xs ↔ Inc z b q a ∧ 0 < cost (g.matrix i j k) (g.loadAt i j k) a := by
  obtain ⟨lo,hi,_,bd⟩ := g.active_bounds i j k heavy
  refine ⟨localOps z b q (g.edgesAt i j k z) (6-g.loadAt i j k z),
    local_nodup _ _ _ (g.edgesAt_nodup i j k z) _,?_,?_,
    local_exact (fun _ => g.edgesAt_spec i j k) lo b q⟩
  · simpa [localOps] using bd
  · rw [local_sum]
    change g.loadAt i j k z + (6-g.loadAt i j k z) = 6
    omega

end Network

abbrev CopyVertex := Vertex × Bool × Fin 3

def ends : Op → CopyVertex × CopyVertex
  | .old b i e => (((false,e.1),b,i),((true,e.2),b,i))
  | .add v j t => ((v,false,j),(v,true,⟨(j.val+t)%3,by omega⟩))

theorem ends_exact (z : Vertex) (b : Bool) (i : Fin 3) (a : Op) :
    Inc z b i a ↔ (z,b,i) = (ends a).1 ∨ (z,b,i) = (ends a).2 := by
  rcases z with ⟨b',v⟩
  cases a with
  | old => cases b' <;> simp [Inc,Touch,ends,and_assoc,and_comm,and_left_comm]
  | add z j t =>
    rcases z with ⟨d,w⟩
    simp only [Inc,ends,Prod.mk.injEq,Fin.ext_iff]
    cases b <;> simp [and_assoc,and_comm,and_left_comm]

theorem ends_simple {P : Matrix} {L : Vertex → Nat} (h : ∀ z, 3 ≤ L z)
    {a c : Op} (ha : 0 < cost P L a) (hc : 0 < cost P L c)
    (eq : ends a = ends c ∨ ends a = (ends c).swap) : a = c := by
  cases a <;> cases c
  · rename_i b i e d j f
    rcases e with ⟨u,v⟩
    rcases f with ⟨x,y⟩
    simp [ends] at eq
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl,_⟩ := eq
    rfl
  · rename_i b i e v j t
    cases b <;> simp [ends] at eq
  · rename_i v j t b i e
    cases b <;> simp [ends] at eq
  · rename_i v i t w j s
    rw [cost,Padding.active] at ha hc
    simp [ends] at eq
    obtain ⟨⟨rfl,rfl⟩,hh⟩ := eq
    have low := h v
    have m := hh.2
    have same : t = s := by omega
    rw [same]

#print axioms Network.final_lists
#print axioms ends_simple

end FlowShop.OpenShop.Global.Assembly
