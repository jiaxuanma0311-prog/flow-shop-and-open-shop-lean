import CurrentCostOpenVolume
namespace FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open Padding
open FlowShop.OpenShop.Global.Assembly.Construction.Work

namespace Registers

variable {p a b c : P}

theorem immediate (k : Nat) (e : ∀ n x, p.steps n x = n+x.mass+(p.go n x).mass+1 + 0)
    (h : ∀ n x, (p.go n x).mass ≤ n+x.mass+k) : Fits p := by
  refine ⟨_,(Poly.arg.add (Poly.arg.add (.lit k))).add (.lit 1),?_⟩
  intro m n x hx
  rw [e]
  have hh := h n x
  omega

theorem unary (ha : Fits a)
    (e : ∀ n x, p.steps n x = n+x.mass+(p.go n x).mass+1 + a.steps n x)
    (h : ∀ n x, (p.go n x).mass ≤ 2*(a.go n x).mass+2) : Fits p := by
  obtain ⟨_,f,u⟩ := ha
  refine ⟨_,((Poly.arg.add ((Poly.lit 3).mul f)).add (.lit 3)),?_⟩
  intro m n x hx
  rw [e]
  have hh := h n x
  have q := (result a n x).trans (u m n x hx)
  have r := u m n x hx
  omega

theorem binary (ha : Fits a) (hb : Fits b)
    (e : ∀ n x, p.steps n x = n+x.mass+(p.go n x).mass+1 + (a.steps n x + b.steps n x))
    (h : ∀ n x, (p.go n x).mass ≤ (a.go n x).mass+(b.go n x).mass+4) : Fits p := by
  obtain ⟨_,f,u⟩ := ha
  obtain ⟨_,g,v⟩ := hb
  refine ⟨_,(Poly.arg.add ((Poly.lit 2).mul (f.add g))).add (.lit 5),?_⟩
  intro m n x hx
  rw [e]
  have hh := h n x
  have q := result a n x
  have r := result b n x
  have hu := u m n x hx
  have hv := v m n x hx
  omega

theorem ternary (ha : Fits a) (hb : Fits b) (hc : Fits c)
    (e : ∀ n x, p.steps n x = n+x.mass+(p.go n x).mass+1 +
        (a.steps n x + b.steps n x + c.steps n x))
    (h : ∀ n x, (p.go n x).mass ≤ (a.go n x).mass+(b.go n x).mass+(c.go n x).mass) :
    Fits p := by
  obtain ⟨_,f,u⟩ := ha
  obtain ⟨_,g,v⟩ := hb
  obtain ⟨_,t,w⟩ := hc
  refine ⟨_,(Poly.arg.add ((Poly.lit 2).mul ((f.add g).add t))).add (.lit 1),?_⟩
  intro m n x hx
  rw [e]
  have hh := h n x
  have q := result a n x
  have r := result b n x
  have s := result c n x
  have hu := u m n x hx
  have hv := v m n x hx
  have hw := w m n x hx
  omega

theorem rangeL_fit (ha : Fits a) (k l : Nat) : Fits (a.rangeL k l) := by
  obtain ⟨f,h,u⟩ := ha
  have y := ((Poly.lit k).mul h).add (.lit l)
  refine ⟨_,(((Poly.arg.add h).add (.lit 2)).add (y.mul (y.add (.lit 3)))),?_⟩
  intro m n x hx
  rw [P.steps,P.go]
  have h1 := u m n x hx
  have h2 := (a.go n x).len_bound.trans ((result a n x).trans h1)
  have h3 := Nat.add_le_add_right (Nat.mul_le_mul_left k h2) l
  have h4 := Nat.mul_le_mul h3 (Nat.add_le_add_right h3 3)
  have h5 := range_bound (k*(a.go n x).list.length+l)
  omega

theorem rangeN_fit (k l : Nat) : Fits (.rangeN k l) := by
  have y := ((Poly.lit k).mul .arg).add (.lit l)
  refine ⟨_,(Poly.arg.add (.lit 2)).add (y.mul (y.add (.lit 3))),?_⟩
  intro m n x hx
  rw [P.steps,P.go]
  have h3 := Nat.add_le_add_right (Nat.mul_le_mul_left k (show n ≤ m by omega)) l
  have h4 := Nat.mul_le_mul h3 (Nat.add_le_add_right h3 3)
  have h5 := range_bound (k*n+l)
  omega

def bodyCost (a b : P) (n : Nat) (x : W) :=
  ((a.go n x).list.map (fun y => b.steps n (.pair x y))).sum

theorem loop_fit (ha : Fits a) (hb : Fits b)
    (e : ∀ n x, p.steps n x = n+x.mass+(p.go n x).mass+1 +
        (a.steps n x + bodyCost a b n x))
    (h : ∀ n x, (p.go n x).mass ≤ (seq (a.go n x).list).mass+bodyCost a b n x) :
    Fits p := by
  obtain ⟨f,hf,u⟩ := ha
  obtain ⟨g,hg,v⟩ := hb
  have hloop := hf.mul (hg.plug ((Poly.arg.add hf).add (.lit 1)))
  refine ⟨_,(Poly.arg.add ((Poly.lit 2).mul (hf.add hloop))).add (.lit 1),?_⟩
  intro m n x hx
  have c := u m n x hx
  have d := (result a n x).trans c
  have cost : bodyCost a b n x ≤ f m * g (m+f m+1) := by
    refine Nat.le_trans (charges _ _ (g (m+f m+1)) ?_)
      (Nat.mul_le_mul_right _ ((a.go n x).len_bound.trans d))
    intro y hy
    apply v
    have t := ((a.go n x).member y hy).trans d
    rw [W.mass]
    omega
  rw [e]
  have y := h n x
  have z := (a.go n x).seq_bound
  omega

theorem bind_fit (ha : Fits a) (hb : Fits b) : Fits (a.bind b) := by
  obtain ⟨f,hf,u⟩ := ha
  obtain ⟨g,hg,v⟩ := hb
  refine ⟨_,((Poly.arg.add hf).add ((Poly.lit 2).mul (hg.plug (Poly.arg.add hf)))).add (.lit 1),?_⟩
  intro m n x hx
  have c := u m n x hx
  have d := (result a n x).trans c
  have t := v (m+f m) n (a.go n x) (by omega)
  have h := result b n (a.go n x)
  rw [P.steps,P.go]
  omega

end Registers
end FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
