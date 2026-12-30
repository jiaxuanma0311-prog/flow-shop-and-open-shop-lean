import T4.Uniform

namespace FinalT4.Uniform

variable {A B X Y : Type}
private theorem pairMap (u : X → A) (s : List X) :
    (s.map u ×ˢ List.finRange 3) =
      (s ×ˢ List.finRange 3).map (fun p => (u p.1,p.2)) := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [List.product_cons,ih,List.map_map,Function.comp_def]

private theorem sumMap [Catalog X] [DecidableEq X] [Fintype X] (f : X → Nat) :
    (Catalog.ls.map f).sum = load f := by
  rw [← List.sum_toFinset f Catalog.nodup]
  rw [show (Catalog.ls (A:=X)).toFinset = Finset.univ by ext; simp [Catalog.mem]]
  rfl

private theorem rect_eq [Catalog X] [Catalog Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq A] [DecidableEq B] [Fintype X] [Fintype Y]
    (u : X → A) (v : Y → B) (hu : Function.Injective u) (hv : Function.Injective v)
    (p : A → B → Nat) :
    rect (Catalog.ls.map u) (Catalog.ls.map v) p =
      dense (pad (fun x y => p (u x) (v y))) := by
  let h : X ⊕ Y → A ⊕ B := Sum.map u v
  have list :
      ((Catalog.ls.map u).map Sum.inl ++ (Catalog.ls.map v).map Sum.inr) =
        (Catalog.ls (A:=X ⊕ Y)).map h := by
    change _ = (Catalog.ls.map Sum.inl ++ Catalog.ls.map Sum.inr).map h
    rw [List.map_append]
    simp only [List.map_map]
    rfl
  unfold rect dense
  rw [list, pairMap]
  simp only [List.map_map]
  apply congrArg (fun f => (Catalog.ls (A:=PadIndex X Y)).map f)
  funext x
  apply congrArg (fun f => (Catalog.ls (A:=PadIndex X Y)).map f)
  funext y
  rcases x with ⟨x|x,i⟩ <;> rcases y with ⟨y|y,k⟩ <;>
    simp [Function.comp_def,h,pad,hu.eq_iff,hv.eq_iff,sumMap]

theorem uniform_output (i : Input) : table ms js weight i () = dense (output i.f) := by
  have hu : (Catalog.ls (A:=M (transform i.f))).map Subtype.val = ms i () := by
    simp only [mCatalog,tagged,List.attachWith_map_subtype_val,ms]
  have hv : (Catalog.ls (A:=J (transform i.f))).map Subtype.val = js i () := by
    simp only [jCatalog,tagged,List.attachWith_map_subtype_val,js]
  rw [table, ← hu, ← hv]
  exact rect_eq _ _ Subtype.val_injective Subtype.val_injective
    (fun x y => weight i (x,y))

def build : Fn One Mat := fun i _ => (compileSAT i.f).1

theorem uniform_compile : Code (A:=One) (B:=Mat) build := by
  have h : build = table ms js weight := by
    funext i u
    cases u
    exact (compile_eq i.f).trans (uniform_output i).symm
  rw [h]
  exact source_code

end FinalT4.Uniform
