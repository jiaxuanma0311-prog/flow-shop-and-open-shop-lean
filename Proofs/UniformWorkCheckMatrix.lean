import UniformWorkCheckWidth

namespace SharpFlow.Advice.Eliminate.UniformWork
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named.Uniform.Registers
open CheckWork
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {D : Class} {m : Native D}


namespace Checker

def values (u x w env : W → W) (e : Code) (s : W) (xs : List Nat) : Nat :=
  e.eval (u s).list.length ((x s).list.map W.ok) ((w s).list.map W.ok)
    (xs ++ numbers (env s))

def stripes (u x w env : W → W) (l : Dim) (a c : Code) (s : W) :=
  layers (l.val (u s).list.length)
    (fun q => values u x w env a s [q])
    (fun k q j => values u x w env c s [j,q,k])

def stripeWidth (n l : Dim) (a c : Code) (B : Nat) :=
  a.width B (B+2+l.val B) +
    n.val B * (c.width B (B+2+n.val B+l.val B) + l.val B + 1)

def budget (n l : Dim) (a c : Code) (B : Nat) :=
  n.val B + (l.val B * (stripeWidth n l a c B + 3) + 1)

theorem budget_small (n l : Dim) (a c : Code) : Small (budget n l a c) := by
  have h1 := a.width_small (Small.par.add l.small)
  have h2 := c.width_small ((Small.par.add n.small).add l.small)
  have h3 := h1.add (n.small.mul ((h2.add l.small).add (Small.const 1)))
  exact n.small.add ((l.small.mul (h3.add (Small.const 3))).add (Small.const 1))

theorem stripe_length (u x w env : W → W) (l : Dim) (a c : Code) (s : W) (k : Nat) :
    (stripes u x w env l a c s k).length = l.val (u s).list.length := by
  cases k <;> simp only [stripes,layers,List.length_ofFn]

theorem stripe_bound (u x w env : W → W) (n l : Dim) (a c : Code) (s : W) (k : Nat)
    (hk : k ≤ n.val (u s).list.length) :
    n.val (u s).list.length + (seq ((stripes u x w env l a c s k).map W.nat)).mass ≤
      budget n l a c (W.pair (u s) (env s)).mass := by
  let B := (W.pair (u s) (env s)).mass
  let i := (u s).list.length
  have hB : i ≤ B := (u s).len_bound.trans (by simp only [B,W.mass]; omega)
  have henv := scope (env s) (v:=B+2) (by simp only [B,W.mass]; omega)
  have hn := val_mono n hB
  have hl := val_mono l hB
  have init (q : Nat) (hq : q < l.val i) :
      Fits (values u x w env a s [q]) (a.width B (B+2+l.val B)) :=
    (a.fits i _ _ (henv.push (w:=B+2+l.val B) q
      ((Nat.le_of_lt hq).trans (hl.trans (Nat.le_add_left _ _))) (Nat.le_add_right _ _))).mono
        (width_mono a hB (Nat.le_refl _))
  have coef (t q j : Nat) (ht : t < n.val i) (hq : q < l.val i) (hj : j < l.val i) :
      Fits (values u x w env c s [j,q,t]) (c.width B (B+2+n.val B+l.val B)) := by
    let V := B+2+n.val B+l.val B
    have p1 := henv.push (w:=V) t (by unfold V; omega) (by unfold V; omega)
    have p2 := p1.push (w:=V) q (by unfold V; omega) (Nat.le_refl _)
    have p3 := p2.push (w:=V) j (by unfold V; omega) (Nat.le_refl _)
    exact (c.fits i _ _ p3).mono (width_mono c hB (Nat.le_refl _))
  have all : ∀ y ∈ stripes u x w env l a c s k, y.log2 ≤ stripeWidth n l a c B := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hy
    have hq' : q < l.val i := (stripe_length u x w env l a c s k) ▸ hq
    have b := Fits.layers_at (n:=n.val i) (m:=l.val i)
      (fun q => values u x w env a s [q]) (fun t q j => values u x w env c s [j,q,t])
      init coef k hk q hq'
    change Fits ((stripes u x w env l a c s k)[q]?.getD 0) _ at b
    rw [List.getElem?_eq_getElem hq,Option.getD_some] at b
    have c' := log_up b
    rw [Nat.log2_two_pow] at c'
    exact c'.trans (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (hk.trans hn)
      (Nat.succ_le_succ (Nat.add_le_add (Nat.le_refl _) hl))))
  have sz := check_array_bound _ _ all
  rw [stripe_length] at sz
  exact Nat.add_le_add hn (sz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _))

end Checker

end SharpFlow.Advice.Eliminate.UniformWork
