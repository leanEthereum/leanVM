module

public import NativeRustcVmX64.Sumcheck.Leaf.Exec
public import NativeRustcVmX64.Sumcheck.RowsLeaf.Base
public import NativeRustcVmX64.Sumcheck.Common
public import NativeRustcVmX64.Spec.Keccak
public import NativeRustcVm.Keccak.Leaf
public import Elf.X64.Got

/-!
# `keccak256_words::<query_openings's closure>` on x86-64: what its blocks keep

The precondition's parts (`Geo`): the `Rows` (`P` the row bytes' address, `L` their count), the
leaf's width `W = zeros + row` and its bytes `8 W`, position `k`. The word the function hashes is
`wv i`, `rows.leafWord k i` below `W` and `0` past it. The frame's base `fb` is 336 bytes below the
entry's RSP. What holds between the blocks (`Cm`): the frame (`Frame m0 336 slots o`, `o = 8` in
the body, `0` at a call) and no byte changed outside the stack the function uses. The lanes
(`LanesAt`) are 25 words from the frame's byte 88; `pre A w base j` is the state `A` with the words
`w (base + i)` XORed into its first `j` lanes.

A block's registers (`keepR`), a lane written by a block without the frame (`lane_write`, the
frame kept by `Frame.of_write`), the lanes and the frame's other bytes kept by a block that does not
write them (`lanes_keep`, `bytes_keep`), and the conditions the blocks test (`zeroC_eval`,
`leC_eval`).
-/

namespace NativeRustcVmX64.Sumcheck.Leaf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Keccak256WordsOfQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model LeanVM.Semantics
open NativeRustcVmX64.Sumcheck.RowsLeaf (leafWord_zero leafWord_row rowEnd_le shl3 sub_ofNat
  add_ofNat mul_ofNat ult_ofNat beq_ofNat toBitVec_toUInt64 mapped_of_word mapped48)
open NativeRustcVmX64.Sumcheck.InsD (add64 mul64 keep_reg)

@[expose] public section

variable [Kraken.Labels]

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 336

/-- The leaf's width. -/
abbrev wid (rows : RowsW) : Nat := rows.zeros + rows.row

/-- The word the function hashes. -/
def wv (rows : RowsW) (k : Nat) (i : Nat) : UInt64 := if i < wid rows then rows.leafWord k i else 0

/-- The 25 lanes from the frame's byte 88 hold `f`. -/
def LanesAt (d : Mem 64) (b : BitVec 64) (f : Nat → UInt64) : Prop :=
  ∀ i < 25, NativeRustcVm.WordAt d (off b (88 + 8 * i)) (f i)

/-- The state `A` with the words `w (base + i)` XORed into its first `j` lanes. -/
def pre (A : KeccakState) (w : Nat → UInt64) (base j : Nat) (i : Nat) : UInt64 :=
  if i < j then Keccak.lane A i ^^^ w (base + i) else Keccak.lane A i

/-- The stack the function uses. -/
abbrev Stk (m0 : MachineData) : BitVec 64 → Prop :=
  NativeRustcVm.InRange (stackBelow m0 816) 816

/-- **What holds between the blocks.** -/
structure Cm (m0 : MachineData) (o : Nat) (d : MachineData) : Prop where
  fr : Frame m0 336 slots o d
  so : NativeRustcVm.SameOutside m0.dmem d.dmem (Stk m0)

/-- **The precondition's parts.** -/
structure Geo (a : NativeRustcVm.Region) (rows : RowsW) (m0 : MachineData) (P : BitVec 64) :
    Prop where
  stk : StackOk m0 816
  rc : RcAt m0 816
  hB : NativeRustcVm.BytesAt m0.dmem P rows.bytes
  hIn : InArea a P rows.bytes.length
  w0 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rcx) 0) (UInt64.ofBitVec P)
  w8 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rcx) 8) rows.bytes.length.toUInt64
  w32 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rcx) 32) rows.row.toUInt64
  w40 : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rcx) 40) rows.zeros.toUInt64
  mRows : NativeRustcVm.Mapped m0.dmem (reg m0 .rcx) 48
  nwR : NativeRustcVm.NoWrap (reg m0 .rcx) 48
  apR : NativeRustcVm.Apart (reg m0 .rcx) 48 (stackBelow m0 816) 824
  hW : wid rows ≤ 64
  hlen : rows.bytes.length = 8 * rows.row * rows.positions.size
  hk : (reg m0 .r8).toNat < rows.positions.size
  hsz : rows.positions.size ≤ 226
  rsi : (reg m0 .rsi).toNat = wid rows
  rdx : (reg m0 .rdx).toNat = 8 * wid rows
  apA : NativeRustcVm.Apart a.addr a.size (stackBelow m0 816) 824
  nwA : NativeRustcVm.NoWrap a.addr a.size
  mO : NativeRustcVm.Mapped m0.dmem (reg m0 .rdi) 32
  nwO : NativeRustcVm.NoWrap (reg m0 .rdi) 32
  apO : NativeRustcVm.Apart (reg m0 .rdi) 32 (stackBelow m0 816) 824
  apORc : NativeRustcVm.Apart (reg m0 .rdi) 32 rcAddr 192
  got : GotAt m0 816 [(reg m0 .rdi, 32), (rcAddr, 192)] ["memcpy", "memset"]

end

/-! ## Numbers -/

public section

theorem stk_eq : keccak256WordsLeafStack = 816 := rfl

variable [Kraken.Labels]

variable {a : NativeRustcVm.Region} {rows : RowsW} {m0 : MachineData} {P : BitVec 64}

theorem geo {q : BitVec 64} (h : Keccak256WordsLeafPre a q rows m0) :
    ∃ P, Geo a rows m0 P := by
  obtain ⟨hst, hrc, hR, hnwR, hrsi, hrdx, hk, hapR, hapA, hnwA, hmO, hnwO, hapO, hapORc, hgot⟩ := h
  obtain ⟨P, -, hw0, hw8, hB, hIn⟩ := hR.bytes
  have hsz : rows.positions.size ≤ 226 := by
    have := hR.positions.1; simpa [queryCap] using this
  have hw0' : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rcx) 0) (UInt64.ofBitVec P) := by
    rw [off_zero]; exact hw0
  have hm := mapped48 (d := m0.dmem) (x := reg m0 .rcx) fun j hj ↦ by
    interval_cases j
    · exact ⟨_, hw0'⟩
    · exact ⟨_, hw8⟩
    · exact ⟨_, hR.positions_ptr⟩
    · exact ⟨_, hR.positions_len⟩
    · exact ⟨_, hR.row⟩
    · exact ⟨_, hR.zeros⟩
  exact ⟨P, hst, hrc, hB, hIn, hw0', hw8, hR.row, hR.zeros, hm, hnwR, hapR, hR.width_le,
    hR.bytes_len, hk, hsz, hrsi, hrdx, hapA, hnwA, hmO, hnwO, hapO, hapORc, hgot⟩

theorem Geo.rsp (g : Geo a rows m0 P) : 816 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨g.stk.1, g.stk.2.1⟩

theorem Geo.fb_toNat (g : Geo a rows m0 P) : (fb m0).toNat = (rspOf m0).toNat - 336 :=
  stackBelow_toNat (by have := g.stk.1; omega)

theorem Geo.sb_toNat (g : Geo a rows m0 P) :
    (stackBelow m0 816).toNat = (rspOf m0).toNat - 816 :=
  stackBelow_toNat g.stk.1

theorem Geo.fnw (g : Geo a rows m0 P) : NativeRustcVm.NoWrap (fb m0) 344 :=
  frame_noWrap g.stk (by decide)

theorem Geo.off_toNat (g : Geo a rows m0 P) {j : Nat} (hj : j < 344) :
    (off (fb m0) j).toNat = (fb m0).toNat + j := by
  have := g.fnw; unfold NativeRustcVm.NoWrap at this
  exact toNat_off (by omega)

/-- A byte of the frame below its return address is in the stack the function uses. -/
theorem Geo.stk_of (g : Geo a rows m0 P) {j : Nat} (hj : j < 336) : Stk m0 (off (fb m0) j) := by
  have h1 := g.fb_toNat
  have h2 := g.sb_toNat
  have h3 := g.off_toNat (j := j) (by omega)
  have := g.rsp
  show NativeRustcVm.InRange _ _ _
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)]
  omega

/-- The output, the row bytes and the `Rows` are apart from the stack. -/
theorem Geo.notStk (g : Geo a rows m0 P) {x : BitVec 64} {n : Nat}
    (hnw : NativeRustcVm.NoWrap x n) (hap : NativeRustcVm.Apart x n (stackBelow m0 816) 824)
    {i : Nat} (hi : i < n) : ¬ Stk m0 (x + BitVec.ofNat 64 i) := fun h ↦ by
  have hin : NativeRustcVm.InRange x n (off x i) :=
    inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hnw; omega)
  exact not_inRange_of_apart hap hnw (frame_noWrap g.stk le_rfl) hin (inRange_mono h (by omega))

/-- **Bytes apart from the stack** are the entry's. -/
theorem Geo.keepB (g : Geo a rows m0 P) {d : MachineData} {o : Nat} (hc : Cm m0 o d)
    {x : BitVec 64} {n : Nat} (hnw : NativeRustcVm.NoWrap x n)
    (hap : NativeRustcVm.Apart x n (stackBelow m0 816) 824) {bs : List UInt8}
    (hle : bs.length ≤ n) (h : NativeRustcVm.BytesAt m0.dmem x bs) :
    NativeRustcVm.BytesAt d.dmem x bs :=
  bytesAt_congr h fun i hi ↦ hc.so _ (g.notStk hnw hap (by omega))

theorem Geo.lanes_nw (g : Geo a rows m0 P) : NativeRustcVm.NoWrap (off (fb m0) 88) 200 := by
  have := g.fnw; have := g.off_toNat (j := 88) (by omega)
  unfold NativeRustcVm.NoWrap at *; omega

end

/-! ## The frame through a block or a write -/

public section

variable {m0 : MachineData}

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 336 := by decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide
theorem slots_ge : ∀ p ∈ slots, 288 ≤ p.1 := by decide

/-- **The frame kept** where only bytes below the pushed registers changed. -/
theorem frame_of_write {o : Nat} {d d' : MachineData} (hf : Frame m0 336 slots o d)
    (hrsp : rspOf d' = rspOf d) (hcs : ∀ r, calleeSaved r = true → reg d' r = reg d r)
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem R)
    (hR : ∀ j, 288 ≤ j → j < 344 → ¬ R (off (fb m0) j)) : Frame m0 336 slots o d' := by
  refine ⟨hrsp.trans hf.sp, fun p hp ↦ ?_, fun j hj ↦ ?_, kept_trans hf.kept hk,
    fun r hr hsl ↦ (hcs r hr).trans (hf.regs r hr hsl)⟩
  · refine bytesAt_congr (hf.slot p hp) fun i hi ↦ ?_
    have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    rw [off_add]
    exact hso _ (hR _ (by have := slots_ge p hp; omega) (by have := slots_le p hp; omega))
  · rw [hso _ (hR _ (by omega) (by omega))]
    exact hf.ret j hj

/-- The lanes' bytes, in the stack the function uses. -/
theorem stk_lanes [Kraken.Labels] {a : NativeRustcVm.Region} {rows : RowsW} {P : BitVec 64}
    (g : Geo a rows m0 P) {q : BitVec 64} (h : NativeRustcVm.InRange (off (fb m0) 88) 200 q) :
    Stk m0 q := by
  have hnw := g.lanes_nw
  have h1 := g.fb_toNat
  have h2 := g.sb_toNat
  have h3 := g.off_toNat (j := 88) (by omega)
  have := g.rsp
  rw [inRange_iff' hnw] at h
  show NativeRustcVm.InRange _ _ _
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)]
  omega

/-- A lane's bytes are among the lanes'. -/
theorem lane_in {c : Nat} (hc : c < 25) {q : BitVec 64} (hnw : NativeRustcVm.NoWrap (fb m0) 344)
    (h : NativeRustcVm.InRange (off (fb m0) (88 + 8 * c)) 8 q) :
    NativeRustcVm.InRange (off (fb m0) 88) 200 q := by
  have : NativeRustcVm.InRange (fb m0) 344 q := inRange_of_off hnw (by omega) h
  have ht := touch_of_inRange hnw (o := 88 + 8 * c) (n := 8) (by omega) h
  obtain ⟨j, hj, hW, rfl⟩ := ht
  rw [show j = 88 + (j - 88) by omega, ← off_off]
  exact inRange_off_self (by omega) (by omega)

/-- A lane's bytes are not a pushed register's or the return address. -/
theorem lane_notTop {c : Nat} (hc : c < 25) {j : Nat} (hj1 : 288 ≤ j) (hj2 : j < 344) :
    ¬ NativeRustcVm.InRange (off (fb m0) (88 + 8 * c)) 8 (off (fb m0) j) := by
  rw [inRange_off_iff (by omega) (by omega)]
  omega

/-! ## Registers -/

/-- **The registers a block keeps.** -/
theorem keepR [Kraken.Labels] {env : Env} {S0 S : SState} {d d' : MachineData} {rs : List Reg64}
    (hm0 : Match env S0 d) (hm : Match env S d') (hk : KeepOk S0 S rs)
    (hs : ∀ r ∈ allRegs, (S0.reg r).isSome) :
    ∀ r, rs.contains r = false → reg d' r = reg d r :=
  fun r hr ↦ keep_reg hm0 hm (hk r (mem_allRegs r) hr) (hs r (mem_allRegs r))

theorem keepR_of_regs {S0 S : SState} {rs : List Reg64} (h : RegsOk S0 S rs) : KeepOk S0 S rs :=
  h.2.2

theorem cs_of {rs : List Reg64} (h : rs.all (fun r ↦ !calleeSaved r) = true) :
    ∀ r, calleeSaved r = true → rs.contains r = false := by
  intro r hr
  induction rs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.contains_cons, Bool.or_eq_false_iff]
    refine ⟨?_, ih h.2⟩
    cases hb : (r == x)
    · rfl
    · have := h.1
      rw [← Reg64.eq_of_beq hb, hr] at this
      exact absurd this (by decide)

theorem cs_keep {d d' : MachineData} {rs : List Reg64}
    (h : ∀ r, rs.contains r = false → reg d' r = reg d r)
    (hrs : ∀ r, calleeSaved r = true → rs.contains r = false) :
    ∀ r, calleeSaved r = true → reg d' r = reg d r := fun r hr ↦ h r (hrs r hr)

/-! ## Bytes a block keeps -/

/-- **Bytes of the frame** at `[lo, hi)` a block in the frame's environment does not write. -/
theorem bytes_keep [Kraken.Labels] {d d' : MachineData} {rest : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (frameEnv m0 d 336 rest vars ret).WF)
    (hm : Match (frameEnv m0 d 336 rest vars ret) S d') (hin : writesIn S = true) {lo hi : Nat}
    (hhi : hi ≤ 344) (hmiss : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ lo ∨ hi ≤ w.off) :
    ∀ j, lo ≤ j → j < hi → d'.dmem.get? (off (fb m0) j) = d.dmem.get? (off (fb m0) j) :=
  fun j h1 h2 ↦ hm.get?_mem0 hwf (not_written0 hwf hm hin (by omega) fun w hw hr ↦ by
    have := hmiss w hw hr; omega)

/-- A word of the frame, kept where its bytes are. -/
theorem word_keep {d d' : Mem 64} {o : Nat} {x : UInt64}
    (h : ∀ j, o ≤ j → j < o + 8 → d'.get? (off (fb m0) j) = d.get? (off (fb m0) j))
    (hw : NativeRustcVm.WordAt d (off (fb m0) o) x) : NativeRustcVm.WordAt d' (off (fb m0) o) x :=
  bytesAt_congr hw fun i hi ↦ by
    have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    rw [off_add]; exact h _ (by omega) (by omega)

/-- **The lanes kept** where their bytes are. -/
theorem lanes_keep {d d' : Mem 64} {f : Nat → UInt64}
    (h : ∀ j, 88 ≤ j → j < 288 → d'.get? (off (fb m0) j) = d.get? (off (fb m0) j))
    (hl : LanesAt d (fb m0) f) : LanesAt d' (fb m0) f :=
  fun i hi ↦ word_keep (fun j h1 h2 ↦ h j (by omega) (by omega)) (hl i hi)

/-- **A lane written**, the others kept. -/
theorem lanes_set {d d' : Mem 64} {f : Nat → UInt64} {c : Nat} (hc : c < 25) {x : UInt64}
    (hso : NativeRustcVm.SameOutside d d' (NativeRustcVm.InRange (off (fb m0) (88 + 8 * c)) 8))
    (hx : NativeRustcVm.WordAt d' (off (fb m0) (88 + 8 * c)) x) (hl : LanesAt d (fb m0) f) :
    LanesAt d' (fb m0) (fun i ↦ if i = c then x else f i) := fun i hi ↦ by
  by_cases h : i = c
  · subst h; simpa using hx
  · simp only [h, ↓reduceIte]
    refine word_keep (fun j h1 h2 ↦ hso _ ?_) (hl i hi)
    rw [inRange_off_iff (by omega) (by omega)]
    omega

theorem pre_succ (A : KeccakState) (w : Nat → UInt64) (base j : Nat) :
    (fun i ↦ if i = j then pre A w base j j ^^^ w (base + j) else pre A w base j i) =
      pre A w base (j + 1) := by
  funext i
  unfold pre
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    by_cases h' : i < j
    · simp [h', show i < j + 1 by omega]
    · simp [h', show ¬ i < j + 1 by omega]

theorem pre_zero (A : KeccakState) (w : Nat → UInt64) (base : Nat) :
    pre A w base 0 = Keccak.lane A := by
  funext i; simp [pre]

theorem pre_17 (A : KeccakState) (w : Nat → UInt64) (base : Nat) {i : Nat} (hi : i < 25) :
    pre A w base 17 i = Keccak.lane (Native.Keccak.Proof.xorRate A fun k ↦ w (base + k)) i := by
  rw [Native.Keccak.Proof.lane_xorRate _ _ hi, pre]

/-! ## Conditions -/

theorem low8_ite (c : Bool) :
    low .W8 (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = if c then 1 else 0 := by
  cases c <;> rfl

/-- **`setb`, `setae`, `or`, `jne`**: a word below the zeros or past the count. -/
theorem zeroC_eval [Kraken.Labels] {env : Env} {i : Sym} {r : Reg64} {n z W : Nat} (hn : n < 2 ^ 64)
    (hz : z < 2 ^ 64) (hW : W < 2 ^ 64) (hi : i.eval env = BitVec.ofNat 64 n)
    (hbx : env.regs .rbx = BitVec.ofNat 64 z) (h15 : env.regs .r15 = BitVec.ofNat 64 W) :
    (zeroC i r).eval env = decide (n < z ∨ W ≤ n) := by
  simp only [zeroC, SBool.eval, Sym.eval, hi, hbx, h15, CmpOp.apply, BinOp.apply, low_W64,
    BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt hW, NativeRustcVmX64.Sumcheck.low8_merge, low_ext]
  by_cases h1 : n < z
  · simp [h1]
  · by_cases h2 : n < W
    · simp [h1, h2]
    · simp [h1, h2]; omega

/-- **`cmp`, `jbe`**: `x ≤ y`. -/
theorem leC_eval [Kraken.Labels] {env : Env} {x y : Sym} {n n' : Nat} (hn : n < 2 ^ 64)
    (hn' : n' < 2 ^ 64) (hx : x.eval env = BitVec.ofNat 64 n) (hy : y.eval env = BitVec.ofNat 64 n') :
    (leC x y).eval env = decide (n ≤ n') := by
  simp only [leC, SBool.eval, hx, hy]
  rw [ult_ofNat hn hn', beq_ofNat hn hn']
  by_cases h : n < n' <;> by_cases h' : n = n' <;> simp [h, h'] <;> omega

end

end NativeRustcVmX64.Sumcheck.Leaf
