module

public import ProverAsm.Commit.X64.RunLayers.Lone.MulKit

/-!
# `run_layers`' fused closures: a butterfly's lanes, multiplied or skipped

The fused sweeps (`butterfly_regs`) test each twiddle once: nonzero, the top row's lane `u` becomes
`u + t · v` (`mulQ`, the code's `vpclmulqdq` reduction, the twiddle the word `T`) and the bottom
row's `v` that plus `v`; zero, the top row's is kept and the bottom row's is `v + u`. Either way the
pair is `bfly t u v` (`bfly_mul`, `bfly_skip`).

The code xors a reduction's words, and the words it multiplies, in varying orders: `xeq` compares
two words as the same tree up to the order of each xor's leaves (`xeq_eval`).

The lanes as `K`: `kOf s E`, the word `s` evaluates to; `kg g j`, ghost `j`.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Commit.X64.RunLayers.Lone (hiQ loQ foldQ nibQ eval_red kAt_xor)

set_option Elab.async false

@[expose] public section

/-- **The top row's lane `t`** after a multiplied butterfly: `((lo ^ spill) ^ fold << 3) ^ (fold ^ u)`,
the bottom row's lanes `vs`, the top row's `us`, the twiddle `T`. -/
def mulQ (T : Sym) (us vs : Nat → Sym) (t : Nat) : Sym :=
  mkBin .xor .W64 (mkBin .xor .W64 (mkBin .xor .W64 (loQ T (vs t))
      (shufLaneSym tabL (nibQ T vs) t)) (mkBin .shl .W64 (foldQ T (vs t)) (.lit 3)))
    (mkBin .xor .W64 (foldQ T (vs t)) (us t))

/-- A ghost as `K`. -/
def kg (g : Nat → BitVec 64) (j : Nat) : K := K.ofLane (UInt64.ofBitVec (g j))

/-- The leaves of a word's tree of 64-bit xors. -/
def xorLeaves : Sym → List Sym
  | .bin .xor .W64 a b => xorLeaves a ++ xorLeaves b
  | s => [s]

/-- The first word of `l` that `p` accepts, and the others. -/
def takeBy (p : Sym → Bool) : List Sym → Option (Sym × List Sym)
  | [] => none
  | y :: l => if p y then some (y, l) else (takeBy p l).map fun q => (q.1, y :: q.2)

/-- `l` and `l'` are the same words up to order, each pair equal by `eq`. -/
def permBy (eq : Sym → Sym → Bool) : List Sym → List Sym → Bool
  | [], l' => l'.isEmpty
  | x :: l, l' =>
    match takeBy (eq x) l' with
    | some q => permBy eq l q.2
    | none => false

mutual
/-- **Two words, the same tree up to the order of each xor's leaves**, `n` levels deep. -/
def xeq : Nat → Sym → Sym → Bool
  | 0, a, b => decide (a = b)
  | n + 1, a, b =>
    decide (a = b) ||
      match a, b with
      | .bin .xor .W64 _ _, .bin .xor .W64 _ _ => permBy (xeq n) (xorLeaves a) (xorLeaves b)
      | .bin o w a1 a2, .bin o' w' b1 b2 => decide (o = o') && decide (w = w') && xeq n a1 b1 && xeq n a2 b2
      | .un o w a1, .un o' w' b1 => decide (o = o') && decide (w = w') && xeq n a1 b1
      | .ite c a1 a2, .ite c' b1 b2 => xeqB n c c' && xeq n a1 b1 && xeq n a2 b2
      | _, _ => false

/-- `xeq` on conditions. -/
def xeqB : Nat → SBool → SBool → Bool
  | 0, a, b => decide (a = b)
  | n + 1, a, b =>
    decide (a = b) ||
      match a, b with
      | .cmp o w a1 a2, .cmp o' w' b1 b2 => decide (o = o') && decide (w = w') && xeq n a1 b1 && xeq n a2 b2
      | .not a1, .not b1 => xeqB n a1 b1
      | .and a1 a2, .and b1 b2 => xeqB n a1 b1 && xeqB n a2 b2
      | _, _ => false
end

section
variable [Kraken.Labels] {E : Env}

/-- A word as `K`. -/
def kOf (s : Sym) (E : Env) : K := K.ofLane (UInt64.ofBitVec (s.eval E))

theorem kOf_var (j : Nat) : kOf (.var j) E = kg E.vars j := rfl

theorem kOf_xor (a b : Sym) : kOf (mkBin .xor .W64 a b) E = kOf a E + kOf b E := by
  unfold kOf
  rw [eval_mkBin, xor64]
  have := kAt_xor (x := a.eval E) (y := b.eval E)
  simpa using this

theorem kOf_bxor (a b : Sym) : kOf (.bin .xor .W64 a b) E = kOf a E + kOf b E := by
  unfold kOf
  rw [show (Sym.bin .xor .W64 a b).eval E = BinOp.apply .xor .W64 (a.eval E) (b.eval E) from rfl, xor64]
  have := kAt_xor (x := a.eval E) (y := b.eval E)
  simpa using this

/-- The xor of the leaves' words. -/
def xorF (E : Env) (l : List Sym) : BitVec 64 := l.foldr (fun x acc => x.eval E ^^^ acc) 0

theorem xorF_append (l l' : List Sym) : xorF E (l ++ l') = xorF E l ^^^ xorF E l' := by
  induction l with
  | nil => simp [xorF]
  | cons x l ih =>
    simp only [xorF, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

theorem eval_xorLeaves (s : Sym) : s.eval E = xorF E (xorLeaves s) := by
  fun_induction xorLeaves s with
  | case1 a b iha ihb =>
    rw [xorF_append, ← iha, ← ihb]
    exact xor64 _ _
  | case2 s _ => simp [xorF]

theorem takeBy_spec {p : Sym → Bool} : ∀ {l : List Sym} {z : Sym} {r : List Sym},
    takeBy p l = some (z, r) → p z = true ∧ xorF E l = z.eval E ^^^ xorF E r
  | [], _, _, h => nomatch h
  | y :: l, z, r, h => by
    unfold takeBy at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨by assumption, rfl⟩
    · obtain ⟨⟨z', r'⟩, hq, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hp, hx⟩ := takeBy_spec hq
      refine ⟨hp, ?_⟩
      simp only [xorF, List.foldr_cons] at hx ⊢
      rw [hx, ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (y.eval E)]

theorem permBy_spec {eq : Sym → Sym → Bool} (heq : ∀ x y, eq x y = true → x.eval E = y.eval E) :
    ∀ {l l' : List Sym}, permBy eq l l' = true → xorF E l = xorF E l'
  | [], l', h => by
    unfold permBy at h
    rw [List.isEmpty_iff.mp h]
  | x :: l, l', h => by
    unfold permBy at h
    split at h
    · rename_i q hq
      obtain ⟨hp, hx⟩ := takeBy_spec hq
      rw [hx, ← permBy_spec heq h, ← heq _ _ hp]
      rfl
    · cases h

/-- **`xeq` words are the same.** -/
theorem xeq_eval : ∀ n, (∀ a b, xeq n a b = true → a.eval E = b.eval E) ∧
    (∀ c d, xeqB n c d = true → c.eval E = d.eval E)
  | 0 => ⟨fun a b h => by simp only [xeq, decide_eq_true_eq] at h; rw [h],
      fun c d h => by simp only [xeqB, decide_eq_true_eq] at h; rw [h]⟩
  | n + 1 => by
    obtain ⟨ih, ihB⟩ := xeq_eval n
    refine ⟨fun a b h => ?_, fun c d h => ?_⟩
    · simp only [xeq, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · rfl
      split at h
      · rw [eval_xorLeaves, eval_xorLeaves]
        exact permBy_spec ih h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
        simp only [Sym.eval]
        rw [ih _ _ h1, ih _ _ h2]
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h1⟩ := h
        simp only [Sym.eval]
        rw [ih _ _ h1]
      · simp only [Bool.and_eq_true] at h
        obtain ⟨⟨h0, h1⟩, h2⟩ := h
        simp only [Sym.eval]
        rw [ihB _ _ h0, ih _ _ h1, ih _ _ h2]
      · cases h
    · simp only [xeqB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · rfl
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
        simp only [SBool.eval]
        rw [ih _ _ h1, ih _ _ h2]
      · simp only [SBool.eval]
        rw [ihB _ _ h]
      · simp only [Bool.and_eq_true] at h
        simp only [SBool.eval]
        rw [ihB _ _ h.1, ihB _ _ h.2]
      · cases h

/-- **`xeq` words are the same lane.** -/
theorem kOf_xeq {n : Nat} {s s' : Sym} (h : xeq n s s' = true) : kOf s E = kOf s' E := by
  unfold kOf
  rw [(xeq_eval n).1 _ _ h]

/-- **A multiplied butterfly's top lane** is `u + t · v`. -/
theorem kOf_mulQ {T : Sym} {us vs : Nat → Sym} {t : Nat} (ht : t < 4) :
    kOf (mulQ T us vs t) E = kOf (us t) E + K.ofLane (UInt64.ofBitVec (T.eval E)) * kOf (vs t) E := by
  have hr := eval_red (E := E) (T := T) (vs := vs) ht
  have he : (mulQ T us vs t).eval E = ((loQ T (vs t)).eval E ^^^
      (shufLaneSym tabL (nibQ T vs) t).eval E ^^^ ((foldQ T (vs t)).eval E <<< 3) ^^^
      (foldQ T (vs t)).eval E) ^^^ (us t).eval E := by
    simp only [mulQ, eval_mkBin, xor64]
    rw [show (Sym.lit 3).eval E = BitVec.ofNat 64 3 from rfl, shl64 _ 3 (by decide)]
    ac_rfl
  unfold kOf
  rw [he, hr]
  apply K.ext
  simp [K.toBitVec_add, mul_comm, BitVec.xor_comm]
  rfl

/-- **A multiplied butterfly**, the twiddle nonzero: the top lane `mulQ`, the bottom lane it plus
`v`, are `bfly`. -/
theorem bfly_mul {T : Sym} {us vs : Nat → Sym} {t : Nat} (ht : t < 4) {T' : K}
    (hT : K.ofLane (UInt64.ofBitVec (T.eval E)) = T') :
    kOf (mulQ T us vs t) E = (bfly T' (kOf (us t) E) (kOf (vs t) E)).1 ∧
      kOf (mkBin .xor .W64 (mulQ T us vs t) (vs t)) E =
        (bfly T' (kOf (us t) E) (kOf (vs t) E)).2 := by
  have h1 : kOf (mulQ T us vs t) E = (bfly T' (kOf (us t) E) (kOf (vs t) E)).1 := by
    rw [kOf_mulQ ht, hT, bfly_fst]
  refine ⟨h1, ?_⟩
  rw [kOf_xor, h1, bfly_snd, bfly_fst]

/-- **A skipped butterfly**, the twiddle zero: the top lane kept, the bottom lane `v + u`, are
`bfly`. -/
theorem bfly_skip {u v : Sym} :
    kOf u E = (bfly 0 (kOf u E) (kOf v E)).1 ∧
      kOf (mkBin .xor .W64 v u) E = (bfly 0 (kOf u E) (kOf v E)).2 := by
  refine ⟨by rw [bfly_fst, zero_mul, add_zero], ?_⟩
  rw [kOf_xor, bfly_snd, zero_mul, add_zero, add_comm]

end

end

end ProverAsm.Commit.X64.RunLayers
