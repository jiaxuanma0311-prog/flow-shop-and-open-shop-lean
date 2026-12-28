import SearchPolyNet
namespace SharpFlow.Advice.Eliminate.SearchPoly
open FlowShop.OpenShop.Global.Assembly.Construction.Sparse.Current.Named
open Uniform Uniform.Registers
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
universe u

variable {D : Class} {M : Machine D} {X : Type u} {c : X → W}

variable {n : X → ℕ} {g : X → Net Port} {p : X → Port} {v : X → Bits}

theorem Can.lit {v' : X → Bool} (h : Can M c (fun x => W.bit (v' x))) :
    Can M c (fun x => port (.lit (v' x))) := (Can.nat M c 0).pair h
theorem Can.keyPort (h : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => port (.key (n x))) := (Can.nat M c 1).pair h
theorem Can.bitPort (h : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => port (.bit (n x))) := (Can.nat M c 2).pair h

def portNum (p : Port) := (port p).snd.num

theorem Can.portCase {f : X → Port → W} (h : Can M c (fun x => port (p x)))
    (l : Can M c (fun x => f x (.lit (port (p x)).snd.ok)))
    (k : Can M c (fun x => f x (.key (portNum (p x)))))
    (b : Can M c (fun x => f x (.bit (portNum (p x))))) :
    Can M c (fun x => f x (p x)) := by
  apply ((h.fst.eq (Can.nat M c 0)).branch l ((h.fst.eq (Can.nat M c 1)).branch k b)).congr
  intro x
  cases p x <;> rfl

theorem Can.rename (h : Can M c (fun x => flatCode (flat (g x)))) {f : X → Port → Port}
    (hf : LocalOp M c port port f) :
    Can M c (fun x => flatCode (flat ((g x).rename (f x)))) := by
  simp only [flat,dump_rename]
  exact h.dump (Can.nat M c 0) (f:=fun x => Sum.inl ∘ f x)
    (fun j p hc hp => (hf j p hc hp).inl)

theorem Can.limit (h : Can M c (fun x => flatCode (flat (g x))))
    (a : Can M c (fun x => W.nat (n x))) :
    Can M c (fun x => flatCode (flat ((g x).rename (Advised.limit (n x))))) := by
  apply h.rename
  intro Y z j y r t
  have u := t.snd.num
  apply t.portCase (f:=fun i p => port (Advised.limit (n (j i)) p)) t.snd.ok.lit _ u.bitPort
  apply ((u.lt (a.reindex j r)).branch u.keyPort (Can.const M z (port (.lit false)))).congr
  intro i
  simp only [Advised.limit,portNum,decide_eq_true_eq,apply_ite port]

theorem Can.switch (h : Can M c (fun x => flatCode (flat (g x)))) :
    Can M c (fun x => flatCode (flat ((g x).rename Test.switch))) := by
  apply h.rename (f:=fun _ => Test.switch)
  intro Y z j y _ t
  exact t.portCase (f:=fun _ p => port (Test.switch p)) t.snd.ok.lit
    t.snd.num.bitPort (Can.const M z (port (.lit false)))

theorem Can.fixed {ps : X → List Port} (h : Can M c (fun x => flatCode (flat (g x))))
    (a : Can M c (fun x => codeList port (ps x))) :
    Can M c (fun x => flatCode (flat ((g x).rename
      (wire (fun _ => .lit false) Port.lit (ps x))))) := by
  apply h.rename
  intro Y z j y r t
  have d := Can.const M z (port (.lit false))
  exact t.portCase (f:=fun i p => port (wire (fun _ => .lit false) Port.lit (ps (j i)) p))
    t.snd.ok.lit d ((a.reindex j r).key t.snd.num (d:=fun _ => .lit false) d)

theorem Can.unary (h : Can M c (fun x => W.nat (n x))) (b : Bound M c n) :
    Can M c (fun x => bits (Eliminate.unary (n x))) := by
  have a := (h.range b).map W.bit (fun _ _ => true) (Can.const _ _ (.bit true))
  apply (a.append (ys:=fun _ => [false]) (Can.const _ _ (bits [false]))).congr
  simp [Eliminate.unary,bits,List.map_const']

theorem Can.literals (h : Can M c (fun x => bits (v x))) :
    Can M c (fun x => codeList port ((v x).map Port.lit)) :=
  h.map port (fun _ => Port.lit) (Can.item M c v W.bit).lit

theorem Can.keys (h : Can M c (fun x => W.nat (n x))) (b : Bound M c n) :
    Can M c (fun x => codeList port ((List.range (n x)).map Port.key)) :=
  (h.range b).map port (fun _ => Port.key) (Can.item M c _ W.nat).keyPort

theorem Can.positions (h : Can M c (fun x => W.nat (n x))) (b : Bound M c n) :
    Can M c (fun x => codeList port ((List.range (n x)).map Port.bit)) :=
  (h.range b).map port (fun _ => Port.bit) (Can.item M c _ W.nat).bitPort

end SharpFlow.Advice.Eliminate.SearchPoly

