import GapGameTrackParseGame

namespace SharpFlow.Advice.Eliminate.Closing.Codec.Reader

theorem count_rewind {s r : Bits} {n : ℕ} (read : Codec.count s = some (n,r)) :
    s = unary n ++ r := by
  induction s generalizing n with
  | nil => simp [Codec.count] at read
  | cons b s ih =>
    cases b with
    | false =>
      simp only [Codec.count,Option.some.injEq,Prod.mk.injEq] at read
      rw [←read.1,read.2]
      rfl
    | true =>
      rw [Codec.count] at read
      obtain ⟨⟨k,t⟩,h,u⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      rw [ih h]
      simp [unary,List.replicate_succ]

theorem port_rewind {s r : Bits} {p : Port} (read : Codec.port s = some (p,r)) :
    s = p.code ++ r := by
  rcases s with _|⟨a,_|⟨b,u⟩⟩
  · contradiction
  · cases a <;> contradiction
  cases a with
  | false =>
    simp only [Codec.port,Option.some.injEq,Prod.mk.injEq] at read
    rw [←read.1,read.2]
    rfl
  | true =>
    cases b <;> rw [Codec.port] at read
    all_goals
      obtain ⟨⟨k,t⟩,h,u'⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u'
      rw [count_rewind h]
      rfl

theorem eqns_rewind {s r : Bits} {n : ℕ} {es : List Equation}
    (read : Codec.eqns n s = some (es,r)) :
    es.length = n ∧ s = es.flatMap Codec.code ++ r := by
  induction n generalizing es s with
  | zero =>
    simp only [Codec.eqns,Option.some.injEq,Prod.mk.injEq] at read
    rw [←read.1,read.2]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Codec.eqns] at read
    obtain ⟨⟨a,t⟩,fa,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨b,u⟩,fb,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨c,v⟩,fc,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨tail,z⟩,ft,read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
    obtain ⟨len,out⟩ := ih ft
    rw [port_rewind fa,port_rewind fb,port_rewind fc,out]
    simp [len,Codec.code,List.append_assoc]

theorem formula_rewind {s r : Bits} {F : Formula}
    (read : Codec.formula s = some (F,r)) : s = F.code ++ r := by
  rw [Codec.formula] at read
  obtain ⟨⟨n,t⟩,hn,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨es,u⟩,he,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨p,v⟩,hp,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
  obtain ⟨len,out⟩ := eqns_rewind he
  change s = (unary es.length ++ es.flatMap Codec.code ++ p.code) ++ v
  rw [count_rewind hn,out,port_rewind hp]
  simp [len,List.append_assoc]

theorem payload_rewind {s x r : Bits} (read : Codec.payload s = some (x,r)) :
    s = unary x.length ++ (x ++ r) := by
  rw [Codec.payload] at read
  obtain ⟨⟨n,t⟩,hn,read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
    rw [count_rewind hn,List.length_take,min_eq_left h,List.take_append_drop]
  · contradiction

theorem parse_rewind {s : Bits} {u : Data} (read : Codec.parse s = some u) :
    s = u.F.input u.x u.v u.k ++ u.w := by
  rw [Codec.parse] at read
  obtain ⟨⟨F,t⟩,hf,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨x,r⟩,hx,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨v,z⟩,hv,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨k,w⟩,hk,read⟩ := Option.bind_eq_some_iff.mp read
  obtain rfl := Option.some.inj read
  rw [formula_rewind hf,payload_rewind hx,payload_rewind hv,count_rewind hk]
  simp [Formula.input,List.append_assoc]

def Parsed.requestBits (b : Parsed) := b.view.F.input b.view.x b.view.v b.view.k

theorem successful {s : Bits} {b : Parsed} (read : result (scan s).state = some b) :
    s = b.requestBits ++ b.advice.toList := by
  have h := correct s
  rw [read] at h
  exact parse_rewind h.symm

theorem request_size {s : Bits} {b : Parsed} (read : result (scan s).state = some b) :
    (b.view.F.input b.view.x b.view.v b.view.k).length + b.advice.size = s.length := by
  rw [successful read,List.length_append,Array.length_toList]
  rfl

theorem reencode_le {s : Bits} {b : Parsed} (read : result (scan s).state = some b) :
    (b.view.F.input b.view.x b.view.v b.view.k).length ≤ s.length := by
  have h := request_size read
  omega

/-- Compute the request length by subtracting the stored suffix size.
For a successful parse the request is already present contiguously. -/
def cut (s : Bits) (b : Parsed) := s.length - b.advice.size

theorem cut_correct {s : Bits} {b : Parsed} (read : result (scan s).state = some b) :
    cut s b = b.requestBits.length ∧ s.take (cut s b) = b.requestBits ∧
    s.drop (cut s b) = b.advice.toList := by
  have h : cut s b = b.requestBits.length := by
    rw [cut,←request_size read,Nat.add_sub_cancel]
    rfl
  rw [h,successful read,List.take_left,List.drop_left]
  exact ⟨rfl,rfl,rfl⟩

#print axioms successful
#print axioms request_size
end SharpFlow.Advice.Eliminate.Closing.Codec.Reader
