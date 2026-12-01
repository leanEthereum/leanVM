module

public import X86.Pilot.StackOpenBasisModel
public import X86.Pilot.StackOpenHead47Defs
public import X86.Pilot.StackOpenHeadKit3

/-!
# `stack_open::open`'s basis, directives 281 to 798 (interface)

The asm by phases:

1. **281 to 353**: `sample` (`lambda`), `field::powers` (out frame 1128, `n + 1 + p` of them; its pointer copied to
   frame 136, `lane_vars = log_n - 6` to 624), the assertions (`claims.len() == lambdas.len()`, `lane_vars >= 6`),
   `__rust_alloc(40 (n + 1), 8)` for the claims' blocks, `dispatch` of their pool task (the closure at frame 1264),
   the `Terms` at frame 304 (claims at 304, patterns at 328, rings at 352, `lane_vars` at 376).
2. **The patterns' loop** (353, `.LStack_open_open_f2283302_45`, claim `c` in RBX, RBP its slot of the `Vec<&StackClaim>`):
   `eq_part(point, offset, 0..6)` into frame 688 (a block: `try_into` checks 64), `memcpy` of its 1024 bytes to frame
   1264, `free`; the search (380, 385: each pattern's `pi` against frame 1264); a match pushes `c` on its claims
   (`grow_one`), else `malloc(8)` for `vec![c]`, `grow_one` of the patterns, `memcpy` of `pi`.
3. **`A`** (`from_elem` of `n_terms << (log_n - lane_vars)` zeros, frame 560), then **the claims' rows** (479,
   `.LStack_open_open_f2283302_60`, claim `c` in RDX): `eq_part(point, offset, lane_vars..log_n)` into frame 688, for each lane
   (508) `a[l n_terms + c] = mul(lambda, lane)` (`field::mul`), `free`.
4. **The rings** (547, `.LStack_open_open_f2283302_87`, point `i` in RDX): `eq_part(.., lane_vars..log_n)`, for each nonzero
   lane (582) and `w < 128` (601) `mul(1 << w, lane)`, its `apply` over `phi` at frame 3320 (621, its set bits),
   `mul(lambda, ..)`; `free`; `eq_part(.., 0..6)` (frame 192), `BitFold::new` (frame 688), `eq_part(.., 6..lane_vars)`
   (712), `Vec::clone` of the point (736), `grow_one` of the rings, the `Ring` pushed, `free`.
5. **733 to 798** (`.LStack_open_open_f2283302_69`): `LaneRounds::new` at frame 688 (its assertions), `folds[0]` to frame 160.

Cuts `At353 c`, `At479 c`, `At547 i`, `At733` sharing `FixB` (the body, the config, the claims' `Vec`, the vectors
apart, the frame's values, `phi`, the powers of `lambda`, the rest of the program); the terms (`TermsAt` of
`termsAt`), the table (`aAt`) and their blocks (`TermsOwn`, `OwnV`) as built so far. Steps `B281`, `B353`, `B479`,
`B547`, `B733`; `basisOk` composes them (`loop_up` per loop).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead

@[expose] public section

/-! ## The model's values -/

/-- `lambda`'s powers, one per ring point then per claim. -/
def lamsOf [XHostV] (m : MachineData) (lam : V) : List V :=
  powersE lam ((ringOf m).points.length + (claimsOf m).length)

/-- `lane_vars`. -/
def lvOf [XHostV] (m : MachineData) : Nat := logN m - 6

/-- The terms with the patterns of the first `pc` claims and the first `rd` rings. -/
def tAt [XHostV] (m : MachineData) (pc rd : Nat) : Terms := termsAt (lvOf m) (claimsOf m) (ringOf m) pc rd

/-- The table with the rows of the first `cd` claims and the first `rd` rings. -/
def aOf [XHostV] (m : MachineData) (lam : V) (phi : List V) (cd rd : Nat) : List V :=
  aAt (logN m) (lvOf m) (claimsOf m) (lamsOf m lam) (ringOf m) phi cd rd

/-- `n_terms`. -/
def ntOf [XHostV] (m : MachineData) : Nat := clN m + 1 + 128 * nPts m

/-- The frame words `Fix281` reads: the frame's values, the config's, the claims' `Vec`'s. -/
def kbO : List Nat := fwO ++ [952, 880, 960, 944, 280, 288, 968, 976, 296, 936, 168]

/-- The frame words the basis' cuts read: `kbO`'s and `phi`'s (3320 to 5368). -/
def KeepB (o : Nat) : Prop := o ∈ kbO ∨ 3320 ≤ o ∧ o + 8 ≤ 5368

/-- Their range: `64 ≤ o`, `o + 8 ≤ 5368`, and none from 1088 to 3320. -/
theorem keepB_le {o : Nat} (h : KeepB o) : 64 ≤ o ∧ o + 8 ≤ 5368 ∧ (o + 8 ≤ 1088 ∨ 3320 ≤ o) := by
  rcases h with h | h
  · simp only [kbO, fwO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

/-- A step's writes: the stack, the registry, bytes that were not data memory. -/
def WrC [AllocModel] (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InStk K m q ∨ InRange base size q ∨ d.get? q = none

section
variable [XHostV] [AllocModel]

/-! ## Owned blocks -/

/-- **A vector the body owns** (`e`-byte elements): `VecAt`, its block (if any) no data byte of the entry outside the
freed and reallocated blocks. Distinct live blocks are apart by the registry's invariant (`Body.ri`). -/
structure OwnV (m : MachineData) (d : DataMem) (v : BitVec 64) (e : Nat) : Prop where
  vec : VecAt d v e
  fr : capAt d v ≠ 0 → ∀ q, InRange (ptrAt d v) (capAt d v * e) q → (mE m).dmem.get? q = none

/-- **The terms' vectors owned** (`Terms` at `a`): the claims' blocks and each `gamma`, the patterns and each one's
claims, the rings and each one's `fold` tables, `e_hi` and point. -/
structure TermsOwn (m : MachineData) (d : DataMem) (a : BitVec 64) : Prop where
  claims : OwnV m d a 40
  gamma : ∀ c < lenAt d a, OwnV m d (at' (ptrAt d a) (40 * c)) 16
  pats : OwnV m d (at' a 24) 1048
  patCl : ∀ p < lenAt d (at' a 24), OwnV m d (at' (ptrAt d (at' a 24)) (1048 * p)) 8
  rings : OwnV m d (at' a 48) 88
  fold : ∀ b < lenAt d (at' a 48), OwnV m d (at' (ptrAt d (at' a 48)) (88 * b)) 4096
  eHi : ∀ b < lenAt d (at' a 48), OwnV m d (at' (ptrAt d (at' a 48)) (88 * b + 24)) 16
  point : ∀ b < lenAt d (at' a 48), OwnV m d (at' (ptrAt d (at' a 48)) (88 * b + 48)) 16

/-! ## What every cut keeps -/

/-- The frame's values the basis keeps: the head's (`headWs`), the ring's points' count (112), offset (120) and
points' block (144), the stack's length (160). -/
def basWs (m : MachineData) : List (Nat × BitVec 64) := headWs m ++ (loopWs m).drop 2

/-- **What every cut of the basis keeps**, `lambda` and `phi`: the body, the config, the claims' `Vec`, the vectors
apart, the frame's values, `phi` at frame 3320, `lane_vars` at 624, `lambda`'s powers (owned, at frame 1128, their
pointer at 136), the rest of the program from `initial_basis`'s result. -/
structure FixB (C : Callees) (K : Nat) (m : MachineData) (lam : V) (phi : List V) (st : MachineState) : Prop where
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  clv : ClV m st.data.dmem
  sep : ∃ dg, PsSep K m dg st.data.dmem
  ws : WordsAt st.data.dmem (B m) (basWs m)
  phiAt : esAt st.data.dmem (at' (B m) 3320) 128 = phi
  w624 : word st.data.dmem (at' (B m) 624) = BitVec.ofNat 64 (lvOf m)
  lams : vecE st.data.dmem (at' (B m) 1128) = lamsOf m lam
  lamO : OwnV m st.data.dmem (at' (B m) 1128) 16
  w136 : word st.data.dmem (at' (B m) 136) = ptrAt st.data.dmem (at' (B m) 1128)
  cont : Cont (whole C m) (psOf m.dmem (psP m))
    (whirOpen C (cfgOf m) (LR.new (stackOf m) (tAt m (clN m + 1) (nPts m)) (aOf m lam phi (clN m + 1) (nPts m)))
      (oracleAt m.dmem (comP m)))
    (psOf st.data.dmem (psP m))

/-! ## Since a base state -/

/-- **What holds since a base state `sb`**: written only the stack, the registry and bytes not data memory at `sb`;
data memory and its registry entries kept; the frame words `FixB` reads (but 64 and 96), 136, 624, the powers', the
claims' and the rings' `Vec` headers kept. `FixB` at `sb` gives it at the later state (`FixB.moveW`). -/
structure Since (K : Nat) (m : MachineData) (sb st : MachineState) : Prop where
  fr : SameOutside sb.data.dmem st.data.dmem (WrC K m sb.data.dmem)
  kp : Kept sb.data.dmem st.data.dmem
  lv : ∀ q, (sb.data.dmem.get? q).isSome → live st.data.dmem q = live sb.data.dmem q
  kw : ∀ o, KeepB o → o ≠ 64 → o ≠ 96 → word st.data.dmem (at' (B m) o) = word sb.data.dmem (at' (B m) o)
  k136 : word st.data.dmem (at' (B m) 136) = word sb.data.dmem (at' (B m) 136)
  k624 : word st.data.dmem (at' (B m) 624) = word sb.data.dmem (at' (B m) 624)
  kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
    st.data.dmem.get? q = sb.data.dmem.get? q

/-- Pattern `p`'s claims' `Vec` (the terms at `a`). -/
def patV (d : DataMem) (a : BitVec 64) (p : Nat) : BitVec 64 := at' (ptrAt d (at' a 24)) (1048 * p)

/-- A byte of the block of the vector at `v` (`e`-byte elements). -/
def InBlk (d : DataMem) (v : BitVec 64) (e : Nat) (q : BitVec 64) : Prop := InRange (ptrAt d v) (capAt d v * e) q

/-- **The patterns' blocks fresh since `d0`** (the terms at `a`): the patterns' block and each pattern's claims'
block not data memory at `d0`; the claims' blocks apart from the patterns' block and from each other. -/
structure PatsFresh (d0 d : DataMem) (a : BitVec 64) : Prop where
  pats : ∀ q, InBlk d (at' a 24) 1048 q → d0.get? q = none
  cl : ∀ p < lenAt d (at' a 24), ∀ q, InBlk d (patV d a p) 8 q → d0.get? q = none
  clP : ∀ p < lenAt d (at' a 24), ∀ q, InBlk d (patV d a p) 8 q → ¬InBlk d (at' a 24) 1048 q
  clQ : ∀ p < lenAt d (at' a 24), ∀ p' < lenAt d (at' a 24), p ≠ p' → ∀ q, InBlk d (patV d a p) 8 q →
    ¬InBlk d (patV d a p') 8 q

/-- **A base state `sb` of the patterns' loop**: `FixB` and the terms' blocks owned there, `Since` it, the patterns'
blocks fresh since. -/
structure BaseB (C : Callees) (K : Nat) (m : MachineData) (lam : V) (phi : List V) (sb st : MachineState) :
    Prop where
  fx : FixB C K m lam phi sb
  own : TermsOwn m sb.data.dmem (at' (B m) 304)
  since : Since K m sb st
  pf : PatsFresh sb.data.dmem st.data.dmem (at' (B m) 304)

/-- **A base of the table's loops**: a state before `A`'s allocation with `FixB`, the terms (patterns done, no ring)
and their blocks owned; `Since` it, the terms' frame bytes kept; `A`'s block (frame 560) none there. -/
structure BaseA (C : Callees) (K : Nat) (m : MachineData) (lam : V) (phi : List V) (sb st : MachineState) :
    Prop where
  fx : FixB C K m lam phi sb
  terms : TermsAt sb.data.dmem (at' (B m) 304) (tAt m (clN m + 1) 0)
  own : TermsOwn m sb.data.dmem (at' (B m) 304)
  since : Since K m sb st
  kt : ∀ q, InRange (at' (B m) 304) 80 q → st.data.dmem.get? q = sb.data.dmem.get? q
  aF : ∀ q, InBlk st.data.dmem (at' (B m) 560) 16 q → sb.data.dmem.get? q = none

/-! ## The cuts -/

/-- **Cut 353**, the patterns' loop head, claim `c < n + 1` next: RBP its slot, RBX `c`, R12 the patterns' pointer,
frame 8 the slots' end, 96 `n`; the terms with the first `c` claims' patterns, no ring. -/
structure At353 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 353)
  fx : FixB C K m lam phi st
  lt : c < clN m + 1
  rbp : reg st.data .rbp = at' (word st.data.dmem (at' (B m) 296)) (8 * c)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  r12 : reg st.data .r12 = word st.data.dmem (at' (B m) 336)
  w8 : word st.data.dmem (at' (B m) 8) = at' (word st.data.dmem (at' (B m) 296)) (8 * (clN m + 1))
  w96 : word st.data.dmem (at' (B m) 96) = BitVec.ofNat 64 (clN m)
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  own : TermsOwn m st.data.dmem (at' (B m) 304)
  base : ∃ sb, BaseB C K m lam phi sb st

/-- What the table's cuts keep: the terms (patterns done, the first `rd` rings), `A` at frame 560 owned with the rows
of the first `cd` claims and `rd` rings, `n_terms` at frame 80. -/
structure TabB (m : MachineData) (lam : V) (phi : List V) (cd rd : Nat) (d : DataMem) : Prop where
  terms : TermsAt d (at' (B m) 304) (tAt m (clN m + 1) rd)
  own : TermsOwn m d (at' (B m) 304)
  aV : vecE d (at' (B m) 560) = aOf m lam phi cd rd
  aO : OwnV m d (at' (B m) 560) 16
  w80 : word d (at' (B m) 80) = BitVec.ofNat 64 (ntOf m)

/-- **Cut 479**, the claims' rows' loop head, claim `c < n + 1` next: RDX `c`; frame 128 the claims' powers, 48 the
index bound's start `2^64 - n_terms + c`, 64 the slot `a[c]`'s high limb, 24 `A`'s length, 16 `16 n_terms`, 96 `n`;
a base before `A`. -/
structure At479 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 479)
  fx : FixB C K m lam phi st
  tb : TabB m lam phi c 0 st.data.dmem
  lt : c < clN m + 1
  rdx : reg st.data .rdx = BitVec.ofNat 64 c
  w128 : word st.data.dmem (at' (B m) 128) = at' (ptrAt st.data.dmem (at' (B m) 1128)) (16 * nPts m)
  w48 : word st.data.dmem (at' (B m) 48) = BitVec.ofNat 64 (2 ^ 64 - ntOf m + c)
  w64 : word st.data.dmem (at' (B m) 64) = at' (ptrAt st.data.dmem (at' (B m) 560)) (16 * c + 8)
  w24 : word st.data.dmem (at' (B m) 24) = BitVec.ofNat 64 (lenAt st.data.dmem (at' (B m) 560))
  w16 : word st.data.dmem (at' (B m) 16) = BitVec.ofNat 64 (16 * ntOf m)
  w96 : word st.data.dmem (at' (B m) 96) = BitVec.ofNat 64 (clN m)
  base : ∃ sb, BaseA C K m lam phi sb st

/-- **Cut 547**, the rings' loop head, point `i < p` next: RDX `i`, R13 frame 688, R15 the ring's offset; frame 64
`A`'s pointer, 48 its length. -/
structure At547 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 547)
  fx : FixB C K m lam phi st
  tb : TabB m lam phi (clN m + 1) i st.data.dmem
  lt : i < nPts m
  rdx : reg st.data .rdx = BitVec.ofNat 64 i
  r13 : reg st.data .r13 = at' (B m) 688
  r15 : reg st.data .r15 = word m.dmem (at' (rgP m) 24)
  w64 : word st.data.dmem (at' (B m) 64) = ptrAt st.data.dmem (at' (B m) 560)
  w48 : word st.data.dmem (at' (B m) 48) = BitVec.ofNat 64 (lenAt st.data.dmem (at' (B m) 560))

/-- **Cut 733**, the terms and the table built: R9 `A`'s length, R14 the rings'. -/
structure At733 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 733)
  fx : FixB C K m lam phi st
  tb : TabB m lam phi (clN m + 1) (nPts m) st.data.dmem
  r9 : reg st.data .r9 = BitVec.ofNat 64 (lenAt st.data.dmem (at' (B m) 560))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (nPts m)

/-! ## The steps -/

/-- **To the patterns' loop**: `lambda`, its powers, the assertions, the claims' blocks. -/
def B281 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ phi st, At281 C K k m phi st → Eventually stepX (fun st' => ∃ lam, At353 C K k m lam phi 0 st') st

/-- **A claim's pattern**: the next claim, or after the last `A` and the claims' rows' loop. -/
def B353 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At353 C K k m lam phi c st →
    Eventually stepX (fun st' => At353 C K k m lam phi (c + 1) st' ∨ At479 C K k m lam phi 0 st') st

/-- **A claim's rows**: the next claim, or after the last the rings (none: cut 733). -/
def B479 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At479 C K k m lam phi c st →
    Eventually stepX (fun st' => At479 C K k m lam phi (c + 1) st' ∨ At547 C K k m lam phi 0 st' ∨
      At733 C K k m lam phi st') st

/-- **A ring**: its rows and its term; the next ring, or after the last cut 733. -/
def B547 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi i st, At547 C K k m lam phi i st →
    Eventually stepX (fun st' => At547 C K k m lam phi (i + 1) st' ∨ At733 C K k m lam phi st') st

/-- **`LaneRounds::new`**, to level 0's first round. -/
def B733 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi st, At733 C K k m lam phi st →
    Eventually stepX (fun st' => ∃ lr, At798 C K k m 0 lr st') st

/-! ## The composition -/

/-- **`BasisOk` from its steps.** -/
theorem basisOk {C : Callees} {K k : Nat} (h281 : B281 C K k) (h353 : B353 C K k) (h479 : B479 C K k)
    (h547 : B547 C K k) (h733 : B733 C K k) : BasisOk C K k := by
  intro m hpre phi st a
  refine Eventually.bind (h281 m hpre phi st a) fun st1 ⟨lam, a1⟩ => ?_
  have hp := loop_up (I := fun c st => At353 C K k m lam phi c st) (Q := At479 C K k m lam phi 0)
    (N := clN m + 1) (fun _ _ h => h.lt) (fun c st h => h353 m hpre lam phi c st h)
  have hc := loop_up (I := fun c st => At479 C K k m lam phi c st)
    (Q := fun st => At547 C K k m lam phi 0 st ∨ At733 C K k m lam phi st) (N := clN m + 1)
    (fun _ _ h => h.lt) (fun c st h => h479 m hpre lam phi c st h)
  have hr := loop_up (I := fun i st => At547 C K k m lam phi i st) (Q := At733 C K k m lam phi) (N := nPts m)
    (fun _ _ h => h.lt) (fun i st h => h547 m hpre lam phi i st h)
  refine Eventually.bind (hp 0 st1 a1) fun st2 a2 => Eventually.bind (hc 0 st2 a2) fun st3 a3 => ?_
  rcases a3 with a3 | a3
  · exact Eventually.bind (hr 0 st3 a3) fun st4 a4 => h733 m hpre lam phi st4 a4
  · exact h733 m hpre lam phi st3 a3

end

end

end X86.Pilot.StackOpenBasis
