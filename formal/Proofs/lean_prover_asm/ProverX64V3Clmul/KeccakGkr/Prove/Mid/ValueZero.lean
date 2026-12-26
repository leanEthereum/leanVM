module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueZeroWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueAllocStep
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopExit

/-!
# `AtInstance::value`'s dispatch: the accumulators' tags zeroed (x86-64)

From `posix_memalign`'s return (`c1309`, `PPm`) to `.LBB220_252` (`c1394`): the buffer's `T` slots
of `128` bytes, each slot's tag (its first word) zeroed (`Tags0`).

- `PBuf`: `PPm`'s facts after a success: the buffer (`131`) a block of the run of `128 T` bytes;
- `P1372`: at the turn `j` of four, `4 j + 4 ≤ T & ~3`, the first `4 j` tags zero;
- `P1389`: at the turn `i` of one, `i < T & 3`, the first `T & ~3 + i` tags zero;
- `P1394`: every tag zero.

A turn's walk writes only its region `10` (the turn's slots, inside the buffer), which the next cut
drops or renews: the frame, the run's other blocks and the earlier tags are as they were
(`PBuf.keepBuf`, `Tags0.keepBuf`).

`c1309_step`, `c1372_step`, `c1389_step`: the steps; `zero_steps` the loops together.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get wordAt_zero_iff)

/-! ## The states -/

@[expose] public section

variable [Kraken.Labels]

/-- The tags of the first `n` slots of `128` bytes from `b` are `0`. -/
def Tags0 (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ t < n, WordAt d (b + BitVec.ofNat 64 (128 * t)) 8 0

/-- **The buffer's facts**, from `posix_memalign`'s success on: `PPm`'s, the buffer (ghost `131`,
`128`-aligned) a block of the run of `128 T` bytes. -/
structure PBuf (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  tls : g 112 = c.X.it ∧ g 113 = c.X.tb + BitVec.ofNat 64 c.X.dtp
  chunk : g 122 = 512#64
  tasks : g 123 = BitVec.ofNat 64 (tasksM c)
  rem : g 124 = 0#64
  T : g 127 = BitVec.ofNat 64 c.X.T
  T57 : c.X.T < 2 ^ 57
  T1 : 1 ≤ c.X.T
  cnt : g 128 + g 129 = BitVec.ofNat 64 c.X.T
  al : (g 131).toNat % 128 = 0
  run : MidRun c ((g 131, 128 * c.X.T) :: blk1239 c g) d

/-- **Four slots a turn** (`c1372`), the turn `j`: RAX `T & 3` (`132`), RCX `4 j` (`133`), R13
`T & ~3` (`135`), the turn's slots at `512 j` (`136`); a turn left; the first `4 j` tags zero. -/
def P1372 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf c g d ∧ ∃ j, 4 * j + 4 ≤ c.X.T / 4 * 4 ∧ g 132 = BitVec.ofNat 64 (c.X.T % 4) ∧
    g 133 = BitVec.ofNat 64 (4 * j) ∧ g 135 = BitVec.ofNat 64 (c.X.T / 4 * 4) ∧
    g 136 = g 131 + BitVec.ofNat 64 (512 * j) ∧ Tags0 d.dmem (g 131) (4 * j)

/-- **One slot a turn** (`c1389`), the turn `i`: RCX the rest's first slot (`137`), RAX
`128 (T & 3)` (`138`), RDX `128 i` (`139`), the slot (`140`); `i < T & 3`; the first `T & ~3 + i`
tags zero. -/
def P1389 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf c g d ∧ ∃ i, i < c.X.T % 4 ∧ g 137 = g 131 + BitVec.ofNat 64 (128 * (c.X.T / 4 * 4)) ∧
    g 138 = BitVec.ofNat 64 (128 * (c.X.T % 4)) ∧ g 139 = BitVec.ofNat 64 (128 * i) ∧
    g 140 = g 137 + g 139 ∧ Tags0 d.dmem (g 131) (c.X.T / 4 * 4 + i)

/-- **The tags zeroed** (`c1394`). -/
def P1394 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBuf c g d ∧ Tags0 d.dmem (g 131) c.X.T

end

/-! ## Values -/

public section

/-- `T & 3`, as `1361`–`1362` compute it. -/
theorem and3_apply (T : Nat) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 T)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (T % 4) := by
  have h3 : ∀ x : Nat, x &&& 3 = x % 4 := fun x ↦ Nat.and_two_pow_sub_one_eq_mod x 2
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Width.bits, Nat.reduceMod, Nat.reducePow, h3]
  omega

/-- `2^57 - 4` masks `T` below `2^57` to `T & ~3`. -/
theorem mask_land {T : Nat} (hT : T < 2 ^ 57) : 144115188075855868 &&& T = T / 4 * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hq : T / 4 * 4 = (T >>> 2) <<< 2 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hq, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h2 : 2 ≤ i
  · rw [Nat.add_sub_cancel' h2]
    by_cases h57 : i < 57
    · have hc : (144115188075855868 : Nat).testBit i = true := by
        interval_cases i <;> rfl
      simp [hc, h2]
    · have hc : (144115188075855868 : Nat).testBit i = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 144115188075855868 < 2 ^ 57)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have ht : T.testBit i = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hc, ht]
  · have hc : (144115188075855868 : Nat).testBit i = false := by
      interval_cases i <;> rfl
    simp [hc, h2]

/-- `T & ~3`, as `1368` computes it. -/
theorem mask_apply {T : Nat} (hT : T < 2 ^ 57) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855868) (BitVec.ofNat 64 T) =
      BitVec.ofNat 64 (T / 4 * 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    mask_land hT]

/-- `128 x`, as `1386` computes it in 32 bits, for `x < 4`. -/
theorem shl32_apply {x : Nat} (hx : x < 4) :
    BinOp.apply .shl .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x) := by
  interval_cases x <;> decide

/-- `x << 7` in 64 bits, for `128 x < 2^64`. -/
theorem shl64_apply {x : Nat} (hx : 128 * x < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x) := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofNat_lt hx]
  simp only [BinOp.apply, low_W64, ext_W64, h7, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    toNat_ofNat_lt (show x < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt] <;> omega

/-- Two words below `2^64` are equal as numbers. -/
theorem ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this)
    simp [this, h]

variable [Kraken.Labels]

/-- `T - 1 < 3` (`1359`–`1364`), from `TOPOLOGY`'s two counts. -/
theorem cnt_ult {env : Env} {T : Nat} (hT1 : 1 ≤ T) (hT : T < 2 ^ 64)
    (h : env.vars 128 + env.vars 129 = BitVec.ofNat 64 T) :
    (SBool.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.var 128) (.var 129)) (.lit 1))
      (.lit 3)).eval env = decide (T - 1 < 3) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h, BitVec.ult]
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt hT, toNat_ofNat_lt (by decide)]; omega),
    toNat_ofNat_lt hT, toNat_ofNat_lt (by decide), toNat_ofNat_lt (by decide)]

/-- `posix_memalign`'s result tested (`1309`): `0` in EAX. -/
theorem cond_eax {env : Env}
    (h : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 130) (.var 130)) (.lit 0)).not.eval env = false) :
    (env.vars 130).setWidth 32 = 0 := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits] using h

/-- **A tag written**: a leaf's write of `0` to the `8` bytes at `o` of region `10`. -/
theorem tag_of_write {env : Env} {S : SState} {d' : MachineData} (hm : Match env S d')
    {b : BitVec 64} {n o : Nat} (hb : env.regions[10]? = some (b, n)) (hle : o + 8 ≤ n)
    (hw : wroteAt 10 o 8 (.lit 0) S.mem = true) : WordAt d'.dmem (b + BitVec.ofNat 64 o) 8 0 := by
  have h := hm.bytesAt_write hb hle (wroteAt_get hw)
  refine wordAt_zero_iff.mpr fun i hi ↦ ?_
  rw [h i (by simp; exact hi), List.getElem_map, List.getElem_range]
  show some (Sym.byteOf (BitVec.ofNat 64 0) i) = some 0
  simp [Sym.byteOf]

end

/-! ## The facts across a change of memory -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem PBuf.congr (h : PBuf c g d) (e : ∀ i < 132, g' i = g i) : PBuf c g' d where
  k := h.k.congr fun i hi ↦ e i (by omega)
  ai := h.ai.congr fun i hi ↦ e i (by omega)
  tls := by rw [e 112 (by decide), e 113 (by decide)]; exact h.tls
  chunk := (e 122 (by decide)).trans h.chunk
  tasks := (e 123 (by decide)).trans h.tasks
  rem := (e 124 (by decide)).trans h.rem
  T := (e 127 (by decide)).trans h.T
  T57 := h.T57
  T1 := h.T1
  cnt := by rw [e 128 (by decide), e 129 (by decide)]; exact h.cnt
  al := by rw [e 131 (by decide)]; exact h.al
  run := by rw [blk1239_congr fun i hi ↦ e i (by omega), e 131 (by decide)]; exact h.run

/-- `PPm`'s facts after a success. -/
theorem PPm.buf (h : PPm c g d) (h0 : (g 130).setWidth 32 = 0) : PBuf c g d := by
  rcases h.run with ⟨-, hal, hrun⟩ | ⟨hne, -⟩
  · exact ⟨h.k, h.ai, h.tls, h.chunk, h.tasks, h.rem, h.T, h.T57, h.T1, h.cnt, hal, hrun⟩
  · exact absurd h0 hne

omit [Kraken.Labels] in
theorem Tags0.mono {b : BitVec 64} {n m : Nat} {dd : DataMem} (h : Tags0 dd b n) (hm : m ≤ n) :
    Tags0 dd b m := fun t ht ↦ h t (by omega)

/-- The buffer's bytes, by their offsets: no wrap-around. -/
theorem PBuf.nw (h : PBuf c g d) : (g 131).toNat + 128 * c.X.T ≤ 2 ^ 64 := by
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := h.run
  have hl := (hr.blocks _ List.mem_cons_self).1
  exact (hr.frame.2.2.1.2.2 _ hl).2.1

/-- **`PBuf` across writes in the buffer** (the function's own): the run, its other blocks and the
first claim's `mu` (in the frame) kept. -/
theorem PBuf.keepBuf (he : Entry c) (h : PBuf c g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → InRange (g 131) (128 * c.X.T) p) (hdf : d'.df = false) : PBuf c g d' := by
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h.run
  have hb0 : (g 131, 128 * c.X.T) ∈ (g 131, 128 * c.X.T) :: blk1239 c g := List.mem_cons_self
  have hrt : RtAt c.rt σc d.dmem := hr.frame.rtAt
  have hf : Frame c.rt σc σc W (fun _ ↦ False) d d' := by
    refine Frame.of_same hrt hk hs (fun p hp ↦ (hr.block_off hb0 (hW p hp)).1) fun l hl i hi hp ↦ ?_
    exact (Frame.live_off hr.frame (hr.blocks _ hb0).1 (hW _ hp)).2 l hl i hi rfl
  have hr' : RunAt c lines (blk1239 c g) (sp1 c) σc d :=
    { hr with
      blocks := fun b hb ↦ hr.blocks b (.tail _ hb)
      blOff := fun b hb ↦ hr.blOff b (.tail _ hb) }
  have hnw : ∀ b ∈ (g 131, 128 * c.X.T) :: blk1239 c g, NoWrap b.1 b.2 := fun b hb ↦
    (hrt.2.1.2.2 _ (hr.blocks b hb).1).2.1
  have hag : AgreeBl (blk1239 c g) d.dmem d'.dmem :=
    hr'.agree_frame hf fun b hb p hp ↦ ⟨fun hw ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.rel_of_pairwise_cons hdj hb) (hnw _ hb0)
        (hnw b (.tail _ hb)) hp (hW p hw), id⟩
  -- The frame is the call's stack, none of the buffer's.
  have hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) 384 :=
    agree_mu hs fun i hi hw ↦
      he.block_not_stack hr hb0 (hW _ hw) (he.frame_stack (i := 1576 + i) (by omega))
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  exact { h with
    k := h.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) (by rw [hmuL]; exact hmu) hdf
    ai := h.ai.keep hag
    run := ⟨⟨lines, σc, hr.write he hk hs fun p hp ↦ .inr ⟨_, hb0, hW p hp⟩⟩, hpos, hdj⟩ }

/-- **`PBuf` across writes on the stack** (a walk's in the frame) that keep the first claim's
`mu`. -/
theorem PBuf.keepStack (he : Entry c) (h : PBuf c g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) 384) (hdf : d'.df = false) :
    PBuf c g d' := by
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := h.run
  have hag : AgreeBl ((g 131, 128 * c.X.T) :: blk1239 c g) d.dmem d'.dmem := hr.agree_stack he hs hW
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  have hag' : AgreeBl (blk1239 c g) d.dmem d'.dmem := hag.of_sub fun b hb ↦ .tail _ hb
  exact { h with
    k := h.k.keep (hag'.of_sub fun b hb ↦ by simp [blk1239, hb]) (by rw [hmuL]; exact hmu) hdf
    ai := h.ai.keep hag'
    run := ⟨⟨lines, σc, hr.write he hk hs fun p hp ↦ .inl (hW p hp)⟩, hpos, hdj⟩ }

omit [Kraken.Labels] in
/-- **Tags across a change of memory** that misses their words. -/
theorem Tags0.keep {b : BitVec 64} {n : Nat} {W : BitVec 64 → Prop} (h : Tags0 d.dmem b n)
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ t < n, ∀ i < 8, ¬W (b + BitVec.ofNat 64 (128 * t) + BitVec.ofNat 64 i)) :
    Tags0 d'.dmem b n := fun t ht ↦ (h t ht).of_agree fun i hi ↦ hs _ (hW t ht i hi)

end

/-! ## The regions of the loops' cuts -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **The turn's slots, the one region a loop's cut adds** (index `10`, born): data memory, apart
from the cut's other regions (clean: `topoRegs_clean`), outer memory or unmapped at the entry. -/
theorem fresh_slots (he : Entry c) {B : Cut2} {g' : Nat → BitVec 64} {s : BitVec 64} {n : Nat}
    (hB : B.regions g' = entryC.regions (gE c) ++
      [(addrOf topologyLabel, topoBytes), (gotAddr "posix_memalign", 8), (s, n)])
    (hborn : B.born = [10]) {d : MachineData} {lines : Nat → BitVec 64 × Nat}
    {bl : List Region} {sp : Sponge} {σc : RtState} (hr : RunAt c lines bl sp σc d)
    {b0 : Region} (hb0 : b0 ∈ bl) (hn : 0 < n) (hnw : NoWrap s n)
    (hin : ∀ i < n, InRange b0.1 b0.2 (s + BitVec.ofNat 64 i)) :
    Fresh2 c.m0 d (Out c) B g' 10 := by
  have hlen : (entryC.regions (gE c) ++
      [(addrOf topologyLabel, topoBytes), (gotAddr "posix_memalign", 8)]).length = 10 := rfl
  rw [show entryC.regions (gE c) ++
      [(addrOf topologyLabel, topoBytes), (gotAddr "posix_memalign", 8), (s, n)] =
      (entryC.regions (gE c) ++ [(addrOf topologyLabel, topoBytes),
        (gotAddr "posix_memalign", 8)]) ++ [(s, n)] by simp] at hB
  intro r hr10 b nn hb
  rw [hB, List.getElem?_append_right (by omega), hlen] at hb
  obtain rfl : r = 10 := by
    rcases Nat.lt_or_ge (r - 10) 1 with h | h
    · omega
    · rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi ↦ (hr.block_off hb0 (hin i hi)).2, hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_,
    fun h ↦ absurd (by rw [hborn]; simp) h,
    fun _ i hi ↦ (hr.block_out hb0 (hin i hi)).imp_right Option.isNone_iff_eq_none.mp⟩
  rw [hB] at hb2
  rcases Nat.lt_or_ge r2 10 with h10 | h10
  · rw [List.getElem?_append_left (by omega)] at hb2
    obtain ⟨hpos, hcl⟩ := topoRegs_clean he hb2
    refine apart_of_bytes hn hpos fun i hi hin' ↦ ?_
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin'
    rcases hr.block_out hb0 (hin j hj) with h1 | h1
    · exact (hcl i hi).1 (e ▸ h1)
    · exact not_unm_of_isSome (hcl i hi).2 (e ▸ h1)
  · rw [List.getElem?_append_right (by omega), hlen] at hb2
    obtain rfl : r2 = 10 := by
      rcases Nat.lt_or_ge (r2 - 10) 1 with h | h
      · omega
      · rw [List.getElem?_eq_none (by simp; omega)] at hb2; cases hb2
    exact absurd rfl hne

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- The first ten regions of a loop's cut at `g'`, its slots `(s, n)`: from `A`'s at `g`. -/
theorem zero_regions {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {ex : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ topoRs ++ ex) (hlab : A.labels = entryC.labels ++ topoLabs)
    {B : Cut2} {gb n : Nat} (hBrs : B.rs = rs0 ++ topoRs ++ [(gb, n)]) {g' : Nat → BitVec 64}
    (e : ∀ i < 127, g' i = g i) :
    B.regions g' = entryC.regions (gE c) ++
      [(addrOf topologyLabel, topoBytes), (gotAddr "posix_memalign", 8), (g' gb, n)] := by
  show B.rs.map (fun p ↦ (g' p.1, p.2)) = _
  rw [hBrs, List.map_append, topo_map_congr e, topoRegs hA hrs hlab]
  simp

/-- The alignment bound of a cut over the frame, at ghosts that keep `17`. -/
theorem bound_frame (he : Entry c) {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c))) (hB0 : B.rs[0]? = some (17, 2016))
    (hBbd : B.bounds = [alignFact 0 16]) (h17 : g' 17 = g 17) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := fun q hq ↦ by
  rw [hBbd, List.mem_singleton] at hq
  subst hq
  refine align0 he ?_
  show (B.regions g')[0]? = _
  rw [Cut.regions_get, hB0]
  show some (g' 17, 2016) = _
  rw [h17, hA.fixed.base_eq]

/-- **From `posix_memalign`'s return** (`c1309`): its failure or a null buffer stops; with `T ≥ 4`
at the turns of four (`c1372`, `j = 0`), else at the turns of one (`c1389`, `i = 0`). -/
theorem c1309_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1309 (PPm c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1372 (P1372 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1389 (P1389 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨r0, r1, mu3, mu4, w3, w4⟩ := w1309_ok
  obtain ⟨x3, c3, d3, m3, x4, c4, d4⟩ := w1309_regs
  have hP := hA.p
  have hT64 : c.X.T < 2 ^ 64 := by have := hP.T57; omega
  have hb0 := region0 hA rfl
  -- A success leaf: `PBuf`, its memory the frame's but the walk's writes in it.
  have hbuf : ∀ {S : SState} {st1 : MachineState},
      Match (c1309.envAt k g st.data) S st1.data → writesWithin S lim0 = true →
      writesWithin S [(0, 8, 1576)] = true →
      (SBool.cmp .eq .W32 (.bin .and .W32 (.var 130) (.var 130)) (.lit 0)).not.eval
        (c1309.envAt k g st.data) = false → PBuf c g st1.data := fun hm hw hw' hc ↦
    (hP.buf (cond_eax hc)).keepStack he (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw)
      (fun p hp ↦ lim0_stack he hb0 hp) (mu_walk he hA rfl hm hw') (hm.df.trans hP.k.df)
  refine At2.walk hp hA w1309 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `T = 0`: infeasible
    exfalso
    have h0 : g 127 = 0 := cond_and0 hc.1
    rw [hP.T] at h0
    have h1 := congrArg BitVec.toNat h0
    rw [toNat_ofNat_lt hT64] at h1
    have := hP.T1
    simp at h1
    omega
  · -- four slots or more
    have hB := hbuf hm w3 mu3 hc.2.2.2.1
    have hc1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.var 128) (.var 129))
        (.lit 1)) (.lit 3)).eval (c1309.envAt k g st.data)) = true := hc.1
    rw [cnt_ult hB.T1 hT64 hB.cnt] at hc1
    have hT4 : 4 ≤ c.X.T := by simp at hc1; omega
    set g' := gOf σ1372a (c1309.envAt k g st.data) with hg'
    have hlow : ∀ i < 132, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σ1372a, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    have e132 : g' 132 = BitVec.ofNat 64 (c.X.T % 4) := by
      show (regOf w1309.S3 .rax).eval _ = _
      rw [x3]
      show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (g 127)) (BitVec.ofNat 64 3) = _
      rw [hB.T, and3_apply]
    have e133 : g' 133 = BitVec.ofNat 64 (4 * 0) := by
      show (regOf w1309.S3 .rcx).eval _ = _
      rw [c3]
      rfl
    have e134 : g' 134 = g 131 + BitVec.ofNat 64 384 := by
      show (regOf w1309.S3 .rdx).eval _ = _
      rw [d3]
      show BinOp.apply .add .W64 (g 131) (BitVec.ofNat 64 384) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have e135 : g' 135 = BitVec.ofNat 64 (c.X.T / 4 * 4) := by
      show (regOf w1309.S3 .r13).eval _ = _
      rw [m3]
      show BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855868) (g 127) = _
      rw [hB.T, mask_apply hB.T57]
    have e136 : g' 136 = g 131 + BitVec.ofNat 64 (512 * 0) := by
      show g 131 = _
      rw [Nat.mul_zero, ProverX64V3Clmul.Trace.add_ofNat_zero]
    have hnw := hB.nw
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hB.run
    have hreg := zero_regions (B := c1372) (gb := 136) (n := 512) hA (ex := []) (by simp; rfl) rfl
      rfl fun i hi ↦ hlow i (by omega)
    have hfr : Fresh2 c.m0 st1.data (Out c) c1372 g' 10 := by
      rw [e136, Nat.mul_zero, ProverX64V3Clmul.Trace.add_ofNat_zero] at hreg
      refine fresh_slots he hreg rfl hr List.mem_cons_self (by decide) ?_ fun i hi ↦ ?_
      · unfold NoWrap; omega
      · exact inRange_of_lt _ (by omega)
    have hal : ∀ q ∈ c1372.aliases, q.1.eval (c1372.envAt k g' st1.data) =
        (c1372.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      rw [show c1372.aliases = [(.var 134, 10, 384)] from rfl, List.mem_singleton] at hq
      subst hq
      show g' 134 = (c1372.envAt k g' st1.data).base 10 + BitVec.ofInt 64 384
      rw [Env.base_eq (b := g' 136) (n := 512) (by
        show (c1372.regions g')[10]? = _
        rw [Cut.regions_get]
        rfl), e134, e136, Nat.mul_zero, ProverX64V3Clmul.Trace.add_ofNat_zero]
      rfl
    have hbd := bound_frame (B := c1372) (d := st1.data) he hA rfl rfl (hlow 17 (by decide))
    have hcov : ∀ a, InLim (c1309.envAt k g st.data) (c1309.dirty ++ lim0) a ∨ NoH g a →
        InLim (c1372.envAt k g' st1.data) c1372.dirty a ∨ NoH g' a :=
      covered_cov (fun _ _ ↦ rfl) e1372a_cov fun a h ↦ h
    have hP' : P1372 c g' st1.data :=
      ⟨hB.congr hlow, 0, by omega, e132, e133, e135, e136, fun t ht ↦ absurd ht (by omega)⟩
    exact .done _ (.inr (.inl ⟨g', At2.nextF (S := w1309.S3) (k0 := 18) (σ := σ1372a) (p := 10)
      (lim := lim0) (B := c1372) hA hm hpc e1372a hfr hal hbd hcov hP'⟩))
  · -- fewer than four
    have hB := hbuf hm w4 mu4 hc.2.2.2.1
    have hc1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.var 128) (.var 129))
        (.lit 1)) (.lit 3)).eval (c1309.envAt k g st.data)) = false := hc.1
    rw [cnt_ult hB.T1 hT64 hB.cnt] at hc1
    have hT3 : c.X.T < 4 := by simp at hc1; omega
    have hT1 := hB.T1
    have hq0 : c.X.T / 4 * 4 = 0 := by omega
    have hr4 : c.X.T % 4 = c.X.T := by omega
    set g' := gOf (σRest w1309.S4) (c1309.envAt k g st.data) with hg'
    have hlow : ∀ i < 132, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σRest, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp <;> omega
    have e137 : g' 137 = g 131 + BitVec.ofNat 64 (128 * (c.X.T / 4 * 4)) := by
      show (regOf w1309.S4 .rcx).eval _ = _
      rw [c4, hq0, Nat.mul_zero, ProverX64V3Clmul.Trace.add_ofNat_zero]
      rfl
    have e138 : g' 138 = BitVec.ofNat 64 (128 * (c.X.T % 4)) := by
      show (regOf w1309.S4 .rax).eval _ = _
      rw [x4]
      show BinOp.apply .shl .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (g 127))
        (BitVec.ofNat 64 3)) (BitVec.ofNat 64 7) = _
      rw [hB.T, and3_apply, shl32_apply (by omega)]
    have e139 : g' 139 = BitVec.ofNat 64 (128 * 0) := by
      show (regOf w1309.S4 .rdx).eval _ = _
      rw [d4]
      rfl
    have e140 : g' 140 = g' 137 + g' 139 := by
      show (Sym.bin .add .W64 (regOf w1309.S4 .rcx) (regOf w1309.S4 .rdx)).eval _ = _
      show BinOp.apply .add .W64 _ _ = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hnw := hB.nw
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hB.run
    have hreg := zero_regions (B := c1389) (gb := 140) (n := 128) hA (ex := []) (by simp; rfl) rfl
      rfl fun i hi ↦ hlow i (by omega)
    have h140 : g' 140 = g 131 := by
      rw [e140, e137, e139, hq0, Nat.mul_zero, ProverX64V3Clmul.Trace.add_ofNat_zero,
        ProverX64V3Clmul.Trace.add_ofNat_zero]
    have hfr : Fresh2 c.m0 st1.data (Out c) c1389 g' 10 := by
      rw [h140] at hreg
      refine fresh_slots he hreg rfl hr List.mem_cons_self (by decide) ?_ fun i hi ↦ ?_
      · unfold NoWrap; omega
      · exact inRange_of_lt _ (by omega)
    have hbd := bound_frame (B := c1389) (d := st1.data) he hA rfl rfl (hlow 17 (by decide))
    have hcov : ∀ a, InLim (c1309.envAt k g st.data) (c1309.dirty ++ lim0) a ∨ NoH g a →
        InLim (c1389.envAt k g' st1.data) c1389.dirty a ∨ NoH g' a :=
      covered_cov (fun _ _ ↦ rfl) e1389a_cov fun a h ↦ h
    have hP' : P1389 c g' st1.data :=
      ⟨hB.congr hlow, 0, by omega, e137, e138, e139, e140, fun t ht ↦ absurd ht (by omega)⟩
    refine .done _ (.inr (.inr ⟨g', At2.nextF (S := w1309.S4) (k0 := 18) (σ := σRest w1309.S4) (p := 10)
      (lim := lim0) (B := c1389) hA hm hpc e1389a hfr ?_ hbd hcov hP'⟩))
    · intro q hq
      rw [show c1389.aliases = [(restAddr, 10, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g' 137) (g' 139) =
        (c1389.envAt k g' st1.data).base 10 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := g' 140) (n := 128) (by
        show (c1389.regions g')[10]? = _
        rw [Cut.regions_get]
        rfl), e140]
      simp [BinOp.apply]

end

/-! ## The loops -/

public section

variable [Host] {k : Nat} {c : Call}

omit [Host] in
theorem inLim_append {env : Env} {l l' : List (Nat × Nat × Nat)} {a : BitVec 64}
    (h : InLim env (l ++ l') a) : InLim env l a ∨ InLim env l' a := by
  obtain ⟨q, hq, rest⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact .inl ⟨q, hq, rest⟩
  · exact .inr ⟨q, hq, rest⟩

/-- **A turn's leaf**: its writes in the turn's slots (region `10`, `o` bytes into the buffer) keep
`PBuf` and the tags below them. -/
theorem slots_keep (he : Entry c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c)))
    (hB : PBuf c g st.data) {o n : Nat}
    (hb10 : (A.envAt k g st.data).regions[10]? = some (g 131 + BitVec.ofNat 64 o, n))
    (hon : o + n ≤ 128 * c.X.T) (hn : 0 < n) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hw : writesWithin S [(10, 0, n)] = true) :
    PBuf c g st1.data ∧ ∀ m, 128 * m ≤ o → Tags0 st.data.dmem (g 131) m →
      Tags0 st1.data.dmem (g 131) m := by
  have hnw := hB.nw
  have hs := hm.sameOutside_within hA.wf hw
  have hlim : ∀ p, InLim (A.envAt k g st.data) [(10, 0, n)] p →
      (g 131).toNat + o ≤ p.toNat ∧ p.toNat < (g 131).toNat + o + n := fun p hp ↦ by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hb10] at hb
    cases hb
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    simp only at h1 h2
    omega
  refine ⟨hB.keepBuf he (hm.kept_ro hA.wf) hs (fun p hp ↦ ?_) (hm.df.trans hB.k.df),
    fun m hmo ht ↦ ht.keep hs fun t htm i hi hl ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hlim p hp
    rw [inRange_iff (by omega)]
    omega
  · have := hlim _ hl
    rw [add_add_ofNat, toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **A tag a turn's leaf writes**, at the turn's `o` bytes into the buffer. -/
theorem slots_tag {A : Cut2} {g : Nat → BitVec 64} {st : MachineState} {d1 : MachineData}
    {S : SState} (hm : Match (A.envAt k g st.data) S d1) {o n e : Nat}
    (hb10 : (A.envAt k g st.data).regions[10]? = some (g 131 + BitVec.ofNat 64 o, n))
    (hle : e + 8 ≤ n) (hw : wroteAt 10 e 8 (.lit 0) S.mem = true) :
    WordAt d1.dmem (g 131 + BitVec.ofNat 64 (o + e)) 8 0 := by
  have := tag_of_write hm hb10 hle hw
  rwa [add_add_ofNat] at this

/-- **A loop's edge's frame**: `A`'s dirty ranges are `c1309`'s and its turn's slots (born), the
leaf writes the slots only; `B` covers the rest. -/
theorem cov_drop {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A P g st (rtRel (RelC c)))
    {n : Nat} (hAd : A.dirty = c1309.dirty ++ [(10, 0, n)]) (h10 : 10 ∈ A.born)
    (hsz : ∀ b sz, (A.regions g)[10]? = some (b, sz) → sz = n) {σ : List (Nat × Sym)}
    (hcv : (c1309.dirty ++ lim0).all (covered σ [] A B) = true) :
    ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ [(10, 0, n)]) a ∨ NoH g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        NoH (gOf σ (A.envAt k g st.data)) a ∨ Out c a ∨ Unm c.m0 a := by
  rintro a (ha | ha)
  · rw [hAd, List.append_assoc] at ha
    rcases inLim_append ha with ha | ha
    · exact (covered_cov (fun _ _ ↦ rfl) hcv (H' := NoH (gOf σ (A.envAt k g st.data)))
        (fun a h ↦ h) a (.inl (inLim_mono (fun q hq ↦ List.mem_append_left _ hq) ha))).elim
        .inl fun h ↦ .inr (.inl h)
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
      have hq' : q = (10, 0, n) := by simpa using hq
      subst hq'
      have hb' : (A.regions g)[10]? = some (b, sz) := hb
      rw [hsz b sz hb'] at hb'
      simp only at h1 h2
      obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega) h2
      rcases hA.born 10 h10 b n hb' i hi with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (Option.isNone_iff_eq_none.mpr h)))
  · exact ha.elim

theorem cond_and0_ne {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = false) :
    env.vars j ≠ 0 := by
  simpa [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64] using h

/-- The exit's comparison (`1379`, `1392`): two words below `2^64`, one plus a literal. -/
theorem cond_eqAdd {env : Env} {i j : Nat} {a b m : Nat} (ha : a < 2 ^ 64) (hb : m + b < 2 ^ 64)
    (hi : env.vars i = BitVec.ofNat 64 a) (hj : env.vars j = BitVec.ofNat 64 b) :
    (SBool.cmp .eq .W64 (.var i) (.bin .add .W64 (.lit m) (.var j))).eval env =
      decide (a = m + b) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hi, hj]
  rw [← BitVec.ofNat_add, ofNat_beq ha hb]

/-- **A turn of four** (`c1372`): the next (`c1372`), the end with no rest (`c1394`), the rest
(`c1389`). -/
theorem c1372_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1372 (P1372 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1372 (P1372 c) g' st' (rtRel (RelC c)) ∧
        (g' 133).toNat = (g 133).toNat + 4) ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g' st' (rtRel (RelC c))) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1389 (P1389 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨z0, z1, z2, w0, w1, w2⟩ := w1372_ok
  obtain ⟨c0, d0, x2, c2, d2⟩ := w1372_regs
  obtain ⟨hB, j, hj, h132, h133, h135, h136, htags⟩ := hA.p
  have hT64 : c.X.T < 2 ^ 64 := by have := hB.T57; omega
  have hT := Nat.div_mul_le_self c.X.T 4
  have hnw := hB.nw
  have hb10 : (c1372.envAt k g st.data).regions[10]? =
      some (g 131 + BitVec.ofNat 64 (512 * j), 512) := by
    show (c1372.regions g)[10]? = _
    rw [Cut.regions_get]
    show some (g 136, 512) = _
    rw [h136]
  have hsz : ∀ b sz, (c1372.regions g)[10]? = some (b, sz) → sz = 512 := fun b sz h ↦ by
    rw [Cut.regions_get] at h
    cases h
    rfl
  -- The four tags of the turn and the earlier ones.
  have hturn : ∀ {S : SState} {st1 : MachineState}, Match (c1372.envAt k g st.data) S st1.data →
      writesWithin S lim1372 = true → zero4 S = true →
      PBuf c g st1.data ∧ Tags0 st1.data.dmem (g 131) (4 * j + 4) := fun {S} {st1} hm hw hz ↦ by
    obtain ⟨hB1, hT0⟩ := slots_keep he hA hB hb10 (by omega) (by decide) hm hw
    simp only [zero4, Bool.and_eq_true] at hz
    obtain ⟨⟨⟨t0, t1⟩, t2⟩, t3⟩ := hz
    have hold := hT0 (4 * j) (by omega) htags
    refine ⟨hB1, fun t ht ↦ ?_⟩
    rcases Nat.lt_or_ge t (4 * j) with h | h
    · exact hold t h
    · obtain ⟨e, he', rfl⟩ : ∃ e, e < 4 ∧ t = 4 * j + e := ⟨t - 4 * j, by omega, by omega⟩
      have hw : ∀ e' ∈ [0, 1, 2, 3], wroteAt 10 (128 * e') 8 (.lit 0) S.mem = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro e' (rfl | rfl | rfl | rfl)
        exacts [t0, t1, t2, t3]
      have := slots_tag hm hb10 (e := 128 * e) (by omega) (hw e (by simp; omega))
      rwa [show 512 * j + 128 * e = 128 * (4 * j + e) by omega] at this
  refine At2.walk hp hA w1372 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next turn
    obtain ⟨hB1, hT1⟩ := hturn hm w0 z0
    have hc1 : (!(SBool.cmp .eq .W64 (.var 135) (.bin .add .W64 (.lit 4) (.var 133))).eval
        (c1372.envAt k g st.data)) = true := hc.1
    rw [cond_eqAdd (by omega) (by omega) h135 h133] at hc1
    have hj' : 4 * (j + 1) + 4 ≤ c.X.T / 4 * 4 := by simp at hc1; omega
    set g' := gOf σ1372b (c1372.envAt k g st.data) with hg'
    have hlow : ∀ i, i ≠ 133 → i ≠ 134 → i ≠ 136 → g' i = g i := fun i h1 h2 h3 ↦
      gOf_keep fun q hq ↦ by
        simp only [σ1372b, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact Ne.symm h1
        · exact Ne.symm h2
        · exact Ne.symm h3
    have hlow' : ∀ i < 132, g' i = g i := fun i hi ↦ hlow i (by omega) (by omega) (by omega)
    have e133 : g' 133 = BitVec.ofNat 64 (4 * (j + 1)) := by
      show (regOf w1372.S0 .rcx).eval _ = _
      rw [c0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 133) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h133, ← BitVec.ofNat_add]
      congr 1
      omega
    have e136 : g' 136 = g 131 + BitVec.ofNat 64 (512 * (j + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (g 136) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h136, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hal134 : g 134 = g 136 + BitVec.ofInt 64 384 := by
      have := hA.m.aliases (.var 134) 10 384 (by decide)
      rwa [Env.base_eq (b := g 136) (n := 512) (by
        show (c1372.regions g)[10]? = _
        rw [Cut.regions_get]
        rfl)] at this
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hB1.run
    have hreg := zero_regions (B := c1372) (gb := 136) (n := 512) hA (ex := [(136, 512)]) rfl rfl
      rfl fun i hi ↦ hlow i (by omega) (by omega) (by omega)
    have hfr : Fresh2 c.m0 st1.data (Out c) c1372 g' 10 := by
      rw [e136] at hreg
      refine fresh_slots he hreg rfl hr List.mem_cons_self (by decide) ?_ fun i hi ↦ ?_
      · unfold NoWrap
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [add_add_ofNat]
        exact inRange_of_lt _ (by omega)
    have hal : ∀ q ∈ c1372.aliases, q.1.eval (c1372.envAt k g' st1.data) =
        (c1372.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      rw [show c1372.aliases = [(.var 134, 10, 384)] from rfl, List.mem_singleton] at hq
      subst hq
      show g' 134 = (c1372.envAt k g' st1.data).base 10 + BitVec.ofInt 64 384
      rw [Env.base_eq (b := g' 136) (n := 512) (by
        show (c1372.regions g')[10]? = _
        rw [Cut.regions_get]
        rfl)]
      show (regOf w1372.S0 .rdx).eval _ = _
      rw [d0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (g 134) =
        BinOp.apply .add .W64 (BitVec.ofNat 64 512) (g 136) + _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hal134, BitVec.add_assoc]
    have hbd := bound_frame (B := c1372) (d := st1.data) he hA rfl rfl
      (hlow 17 (by decide) (by decide) (by decide))
    have hcov := cov_drop (B := c1372) (st' := st1) hA rfl (by decide) hsz e1372b_cov
    have hP' : P1372 c g' st1.data :=
      ⟨hB1.congr hlow', j + 1, hj', (hlow 132 (by decide) (by decide) (by decide)).trans h132,
        e133, (hlow 135 (by decide) (by decide) (by decide)).trans h135, e136,
        hT1.mono (by omega)⟩
    exact .done _ (.inl ⟨g', At2.nextFO (S := w1372.S0) (k0 := 18) (σ := σ1372b) (p := 10)
      (lim := lim1372) (B := c1372) hA hm hpc e1372b hfr hal hbd hcov hP', by
        rw [e133, h133, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        omega⟩)
  · -- no rest
    obtain ⟨hB1, hT1⟩ := hturn hm w1 z1
    have h0 : g 132 = 0 := cond_and0 hc.1
    have hc2 : (!(SBool.cmp .eq .W64 (.var 135) (.bin .add .W64 (.lit 4) (.var 133))).eval
        (c1372.envAt k g st.data)) = false := hc.2.1
    rw [cond_eqAdd (by omega) (by omega) h135 h133] at hc2
    have hq : c.X.T / 4 * 4 = 4 + 4 * j := by simpa using hc2
    have hr4 : c.X.T % 4 = 0 := by
      rw [h132] at h0
      have := congrArg BitVec.toNat h0
      rw [toNat_ofNat_lt (by omega)] at this
      simpa using this
    have hg : gOf [] (c1372.envAt k g st.data) = g := funext fun _ ↦ rfl
    have hP' : P1394 c (gOf [] (c1372.envAt k g st.data)) st1.data := by
      rw [hg]
      exact ⟨hB1, hT1.mono (by omega)⟩
    have hbd := bound_frame (B := c1394) (d := st1.data) (g' := gOf [] (c1372.envAt k g st.data))
      he hA rfl rfl rfl
    have hcov := cov_drop (B := c1394) (st' := st1) hA rfl (by decide) hsz e1394b_cov
    exact .done _ (.inr (.inl ⟨_, At2.nextFO (S := w1372.S1) (k0 := 18) (σ := []) (p := 10)
      (lim := lim1372) (B := c1394) hA hm hpc e1394b (fresh2_none (by decide))
      (fun q hq ↦ by rw [show c1394.aliases = [] from rfl] at hq; cases hq) hbd hcov hP'⟩))
  · -- the rest
    obtain ⟨hB1, hT1⟩ := hturn hm w2 z2
    have h0 : g 132 ≠ 0 := cond_and0_ne hc.1
    have hc2 : (!(SBool.cmp .eq .W64 (.var 135) (.bin .add .W64 (.lit 4) (.var 133))).eval
        (c1372.envAt k g st.data)) = false := hc.2.1
    rw [cond_eqAdd (by omega) (by omega) h135 h133] at hc2
    have hq : c.X.T / 4 * 4 = 4 + 4 * j := by simpa using hc2
    have hr4 : c.X.T % 4 ≠ 0 := fun h ↦ h0 (by rw [h132, h]; rfl)
    set g' := gOf (σRest w1372.S2) (c1372.envAt k g st.data) with hg'
    have hlow : ∀ i < 137, g' i = g i := fun i hi ↦ gOf_keep fun q hq ↦ by
      simp only [σRest, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp <;> omega
    have e137 : g' 137 = g 131 + BitVec.ofNat 64 (128 * (c.X.T / 4 * 4)) := by
      show (regOf w1372.S2 .rcx).eval _ = _
      rw [c2]
      show BinOp.apply .add .W64 (g 131) (BinOp.apply .shl .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 133)) (BitVec.ofNat 64 7)) = _
      have h4 : BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 133) = BitVec.ofNat 64 (4 + 4 * j) := by
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h133, ← BitVec.ofNat_add]
      rw [h4, shl64_apply (by omega), hq]
      simp only [BinOp.apply, low_W64, ext_W64]
    have e138 : g' 138 = BitVec.ofNat 64 (128 * (c.X.T % 4)) := by
      show (regOf w1372.S2 .rax).eval _ = _
      rw [x2]
      show BinOp.apply .shl .W32 (g 132) (BitVec.ofNat 64 7) = _
      rw [h132, shl32_apply (by omega)]
    have e139 : g' 139 = BitVec.ofNat 64 (128 * 0) := by
      show (regOf w1372.S2 .rdx).eval _ = _
      rw [d2]
      rfl
    have e140 : g' 140 = g' 137 + g' 139 := by
      show (Sym.bin .add .W64 (regOf w1372.S2 .rcx) (regOf w1372.S2 .rdx)).eval _ = _
      show BinOp.apply .add .W64 _ _ = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have h140 : g' 140 = g 131 + BitVec.ofNat 64 (128 * (c.X.T / 4 * 4)) := by
      rw [e140, e137, e139, Nat.mul_zero, ProverX64V3Clmul.Trace.add_ofNat_zero]
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hB1.run
    have hreg := zero_regions (B := c1389) (gb := 140) (n := 128) hA (ex := [(136, 512)]) rfl rfl
      rfl fun i hi ↦ hlow i (by omega)
    have hfr : Fresh2 c.m0 st1.data (Out c) c1389 g' 10 := by
      rw [h140] at hreg
      refine fresh_slots he hreg rfl hr List.mem_cons_self (by decide) ?_ fun i hi ↦ ?_
      · unfold NoWrap
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [add_add_ofNat]
        exact inRange_of_lt _ (by omega)
    have hal : ∀ q ∈ c1389.aliases, q.1.eval (c1389.envAt k g' st1.data) =
        (c1389.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      rw [show c1389.aliases = [(restAddr, 10, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g' 137) (g' 139) =
        (c1389.envAt k g' st1.data).base 10 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := g' 140) (n := 128) (by
        show (c1389.regions g')[10]? = _
        rw [Cut.regions_get]
        rfl), e140]
      simp [BinOp.apply]
    have hbd := bound_frame (B := c1389) (d := st1.data) he hA rfl rfl (hlow 17 (by decide))
    have hcov := cov_drop (B := c1389) (st' := st1) hA rfl (by decide) hsz e1389b_cov
    have hP' : P1389 c g' st1.data :=
      ⟨hB1.congr fun i hi ↦ hlow i (by omega), 0, by omega, e137, e138, e139, e140,
        hT1.mono (by omega)⟩
    exact .done _ (.inr (.inr ⟨g', At2.nextFO (S := w1372.S2) (k0 := 18) (σ := σRest w1372.S2)
      (p := 10) (lim := lim1372) (B := c1389) hA hm hpc e1389b hfr hal hbd hcov hP'⟩))

/-- **A turn of one** (`c1389`): the next (`c1389`), or the end (`c1394`). -/
theorem c1389_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1389 (P1389 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c1389 (P1389 c) g' st' (rtRel (RelC c)) ∧
        (g' 139).toNat = (g 139).toNat + 128) ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨z0, w0⟩ := w1389_ok
  have d0 := w1389_regs
  obtain ⟨hB, i, hi, h137, h138, h139, h140, htags⟩ := hA.p
  have hT64 : c.X.T < 2 ^ 64 := by have := hB.T57; omega
  have hnw := hB.nw
  have hm4 : c.X.T % 4 < 4 := Nat.mod_lt _ (by decide)
  have hoff : g 140 = g 131 + BitVec.ofNat 64 (128 * (c.X.T / 4 * 4 + i)) := by
    rw [h140, h137, h139, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hb10 : (c1389.envAt k g st.data).regions[10]? =
      some (g 131 + BitVec.ofNat 64 (128 * (c.X.T / 4 * 4 + i)), 128) := by
    show (c1389.regions g)[10]? = _
    rw [Cut.regions_get]
    show some (g 140, 128) = _
    rw [hoff]
  have hsz : ∀ b sz, (c1389.regions g)[10]? = some (b, sz) → sz = 128 := fun b sz h ↦ by
    rw [Cut.regions_get] at h
    cases h
    rfl
  -- The leaf: `PBuf`, one more tag.
  have hleaf : ∀ {st1 : MachineState}, Match (c1389.envAt k g st.data) w1389.S0 st1.data →
      PBuf c g st1.data ∧ Tags0 st1.data.dmem (g 131) (c.X.T / 4 * 4 + i + 1) := fun hm ↦ by
    obtain ⟨hB1, hT0⟩ := slots_keep he hA hB hb10 (by omega) (by decide) hm w0
    refine ⟨hB1, fun t ht ↦ ?_⟩
    rcases Nat.lt_or_ge t (c.X.T / 4 * 4 + i) with h | h
    · exact hT0 _ le_rfl htags t h
    · obtain rfl : t = c.X.T / 4 * 4 + i := by omega
      have := slots_tag hm hb10 (e := 0) (by omega) z0
      rwa [Nat.add_zero] at this
  have hc1 : (SBool.cmp .eq .W64 (.var 138) (.bin .sub .W64 (.var 139)
      (.lit 18446744073709551488))).eval (c1389.envAt k g st.data) =
      decide (128 * (c.X.T % 4) = 128 * i + 128) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    show (g 138 == g 139 - BitVec.ofNat 64 18446744073709551488) = _
    rw [h138, h139, show BitVec.ofNat 64 (128 * i) - BitVec.ofNat 64 18446744073709551488 =
      BitVec.ofNat 64 (128 * i + 128) by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega, ofNat_beq (by omega) (by omega)]
  refine At2.walk hp hA w1389 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the next slot
    obtain ⟨hB1, hT1⟩ := hleaf hm
    have hcn : (!(SBool.cmp .eq .W64 (.var 138) (.bin .sub .W64 (.var 139)
        (.lit 18446744073709551488))).eval (c1389.envAt k g st.data)) = true := hc.1
    rw [hc1] at hcn
    have hi' : i + 1 < c.X.T % 4 := by simp at hcn; omega
    set g' := gOf σ1389c (c1389.envAt k g st.data) with hg'
    have hlow : ∀ j, j ≠ 139 → j ≠ 140 → g' j = g j := fun j h1 h2 ↦
      gOf_keep fun q hq ↦ by
        simp only [σ1389c, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact Ne.symm h1
        · exact Ne.symm h2
    have e139 : g' 139 = BitVec.ofNat 64 (128 * (i + 1)) := by
      show (regOf w1389.S0 .rdx).eval _ = _
      rw [d0]
      show g 139 - BitVec.ofNat 64 18446744073709551488 = _
      rw [h139]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have e140 : g' 140 = g' 137 + g' 139 := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (g 140) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hlow 137 (by decide) (by decide), e139, h140, h139, BitVec.add_comm,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hoff' : g' 140 = g 131 + BitVec.ofNat 64 (128 * (c.X.T / 4 * 4 + (i + 1))) := by
      rw [e140, hlow 137 (by decide) (by decide), h137, e139, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
      omega
    obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hB1.run
    have hreg := zero_regions (B := c1389) (gb := 140) (n := 128) hA (ex := [(140, 128)]) rfl
      rfl rfl fun j hj ↦ hlow j (by omega) (by omega)
    have hfr : Fresh2 c.m0 st1.data (Out c) c1389 g' 10 := by
      rw [hoff'] at hreg
      refine fresh_slots he hreg rfl hr List.mem_cons_self (by decide) ?_ fun j hj ↦ ?_
      · unfold NoWrap
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [add_add_ofNat]
        exact inRange_of_lt _ (by omega)
    have hal : ∀ q ∈ c1389.aliases, q.1.eval (c1389.envAt k g' st1.data) =
        (c1389.envAt k g' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      rw [show c1389.aliases = [(restAddr, 10, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g' 137) (g' 139) =
        (c1389.envAt k g' st1.data).base 10 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := g' 140) (n := 128) (by
        show (c1389.regions g')[10]? = _
        rw [Cut.regions_get]
        rfl), e140]
      simp [BinOp.apply]
    have hbd := bound_frame (B := c1389) (d := st1.data) he hA rfl rfl
      (hlow 17 (by decide) (by decide))
    have hcov := cov_drop (B := c1389) (st' := st1) hA rfl (by decide) hsz e1389c_cov
    have hP' : P1389 c g' st1.data :=
      ⟨hB1.congr fun j hj ↦ hlow j (by omega) (by omega), i + 1, hi',
        (hlow 137 (by decide) (by decide)).trans h137,
        (hlow 138 (by decide) (by decide)).trans h138, e139, e140, hT1⟩
    exact .done _ (.inl ⟨g', At2.nextFO (S := w1389.S0) (k0 := 18) (σ := σ1389c) (p := 10)
      (lim := lim1389) (B := c1389) hA hm hpc e1389c hfr hal hbd hcov hP', by
        rw [e139, h139, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        omega⟩)
  · -- the end
    obtain ⟨hB1, hT1⟩ := hleaf hm
    have hcn : (!(SBool.cmp .eq .W64 (.var 138) (.bin .sub .W64 (.var 139)
        (.lit 18446744073709551488))).eval (c1389.envAt k g st.data)) = false := hc.1
    rw [hc1] at hcn
    have hi' : i + 1 = c.X.T % 4 := by simp at hcn; omega
    have hg : gOf [] (c1389.envAt k g st.data) = g := funext fun _ ↦ rfl
    have hP' : P1394 c (gOf [] (c1389.envAt k g st.data)) st1.data := by
      rw [hg]
      exact ⟨hB1, hT1.mono (by omega)⟩
    have hbd := bound_frame (B := c1394) (d := st1.data)
      (g' := gOf [] (c1389.envAt k g st.data)) he hA rfl rfl rfl
    have hcov := cov_drop (B := c1394) (st' := st1) hA rfl (by decide) hsz e1394c_cov
    exact .done _ (.inr ⟨_, At2.nextFO (S := w1389.S0) (k0 := 18) (σ := []) (p := 10)
      (lim := lim1389) (B := c1394) hA hm hpc e1394c (fresh2_none (by decide))
      (fun q hq ↦ by rw [show c1394.aliases = [] from rfl] at hq; cases hq) hbd hcov hP'⟩)

/-- **The tags zeroed**: from `posix_memalign`'s return (`c1309`), a stop or `c1394`. -/
theorem zero_steps (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1309 (PPm c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g' st' (rtRel (RelC c))) st := by
  -- The turns of one: `512 - RDX` falls by `128` a turn.
  have rest : ∀ (n : Nat) {g : Nat → BitVec 64} {st : MachineState},
      At2 k c.m0 2008 (Out c) NoH c1389 (P1389 c) g st (rtRel (RelC c)) → 512 - (g 139).toNat ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦
        ∃ g', At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g' st' (rtRel (RelC c))) st := by
    intro n
    induction n with
    | zero =>
      intro g st h hn
      obtain ⟨hB, i, hi, -, -, h139, -, -⟩ := h.p
      have : c.X.T % 4 < 4 := Nat.mod_lt _ (by decide)
      rw [h139, toNat_ofNat_lt (by omega)] at hn
      omega
    | succ n ih =>
      intro g st h hn
      refine (c1389_step hp he h).bind fun st' h' ↦ ?_
      rcases h' with ⟨g', h', e⟩ | h'
      · exact ih h' (by omega)
      · exact .done _ h'
  -- The turns of four: `T - RCX` falls by `4` a turn.
  have four : ∀ (n : Nat) {g : Nat → BitVec 64} {st : MachineState},
      At2 k c.m0 2008 (Out c) NoH c1372 (P1372 c) g st (rtRel (RelC c)) → c.X.T - (g 133).toNat ≤ n →
      Eventually (step1 Host.exe) (fun st' ↦
        ∃ g', At2 k c.m0 2008 (Out c) NoH c1394 (P1394 c) g' st' (rtRel (RelC c))) st := by
    intro n
    induction n with
    | zero =>
      intro g st h hn
      obtain ⟨hB, j, hj, -, h133, -, -, -⟩ := h.p
      have := Nat.div_mul_le_self c.X.T 4
      have := hB.T57
      rw [h133, toNat_ofNat_lt (by omega)] at hn
      omega
    | succ n ih =>
      intro g st h hn
      refine (c1372_step hp he h).bind fun st' h' ↦ ?_
      rcases h' with ⟨g', h', e⟩ | h' | ⟨g', h'⟩
      · exact ih h' (by omega)
      · exact .done _ h'
      · exact rest 512 h' (by omega)
  refine (c1309_step hp he hA).bind fun st' h ↦ ?_
  rcases h with h | ⟨g', h⟩ | ⟨g', h⟩
  · exact .done _ (.inl h)
  · exact (four c.X.T h (Nat.sub_le _ _)).mono fun _ h ↦ .inr h
  · exact (rest 512 h (by omega)).mono fun _ h ↦ .inr h

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.zero_steps

end ProverX64V3Clmul.KeccakGkr.Prove
