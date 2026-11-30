module

public import X86.Pilot.WhirCommitPDSDefs

/-!
# `stable_pcs::whir::commit_words`: the cuts of the tree

`MerkleTree::from_leaves` inlined, after the blocks: the levels' `Vec` at `G + 16` (capacity, pointer, length), level 0
the leaves, the loop at `.LWhir_commit_words_84` (directive 538) pushing level `n` while level `n - 1` has two nodes or
more. `M538 n`: its head with `n` levels (`LevelAt`), the codeword (`cwM`) at `G + 40` with its items at `G + 96` and
length at `G + 88`; each level's block ends below `2^64` (`hash_many` reads a level as children). From
`.LWhir_commit_words_69` on, the frame words of `log_domain` (`G + 8`) and of the message (`G + 56`, `G + 72`) are
reused, so the cuts keep `Fx2`: `Fx` with only `row_words` (`G + 192`) and `out` (`G + 280`) of the stored arguments.

The steps: `BlkOk` (`L421` to `M538 1`: the blocks' `Vec`, `New_call_27`'s dispatch, the frees, the levels' `Vec`),
`MTurnOk` (a turn of the loop: `from_elem`, `New_call_24`'s dispatch, `grow_one`, the push), `MExitOk` (the last level:
the result written, the return). `restL_of`: `RestLOk` from them, the loop by the levels left. `PostL`, `RetL`,
`MExitOkL`, `restLL_of`: the same with the registry's entries at the entry's data bytes kept.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **What the cuts past the blocks keep**: `Fx` but the reused argument words. -/
structure Fx2 (SX : Nat) (m : MachineData) (d : MachineData) : Prop where
  cf : CallFrame m (G m) (ws m) d
  fr : SameOutside m.dmem d.dmem (Xf SX m)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q
  w192 : fw m d.dmem 192 = reg m .rcx
  w280 : fw m d.dmem 280 = outOf m

omit [XHost] in
theorem Fx.fx2 {SX : Nat} {m d : MachineData} (h : Fx SX m d) : Fx2 SX m d := by
  refine ⟨h.cf, h.fr, h.lv, ?_, ?_⟩
  · exact h.ew (192, reg m .rcx) (by unfold etbl; simp)
  · exact h.ew (280, outOf m) (by unfold etbl; simp)

/-- Level `t`'s block in the levels at `lp`. -/
def lvP (d : DataMem) (lp : BitVec 64) (t : Nat) : BitVec 64 := word d (lp + BitVec.ofNat 64 (24 * t + 8))

/-- **The tree's loop head with `n` levels.** -/
structure M538 (SX k : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 538)
  fx : Fx2 SX m st.data
  rsp : rspOf st.data = G m
  n1 : 1 ≤ n
  nle : n ≤ (argsOf m).ld + 1
  cap : n ≤ (fw m st.data.dmem 16).toNat
  cb : 24 * (fw m st.data.dmem 16).toNat < 2 ^ 63
  lb : Blk m.dmem st.data.dmem (fw m st.data.dmem 24) (24 * (fw m st.data.dmem 16).toNat)
  len : fw m st.data.dmem 32 = BitVec.ofNat 64 n
  lv : ∀ t < n, LevelAt (argsOf m) m.dmem st.data.dmem (fw m st.data.dmem 24) t
  apL : ∀ t < n, Apart (fw m st.data.dmem 24) (24 * (fw m st.data.dmem 16).toNat)
    (lvP st.data.dmem (fw m st.data.dmem 24) t) (32 * 2 ^ ((argsOf m).ld - t))
  apP : ∀ t u, t < u → u < n → Apart (lvP st.data.dmem (fw m st.data.dmem 24) t) (32 * 2 ^ ((argsOf m).ld - t))
    (lvP st.data.dmem (fw m st.data.dmem 24) u) (32 * 2 ^ ((argsOf m).ld - u))
  lt : ∀ t < n, (lvP st.data.dmem (fw m st.data.dmem 24) t).toNat + 32 * 2 ^ ((argsOf m).ld - t) < 2 ^ 64
  ci : fw m st.data.dmem 96 = BitVec.ofNat 64 (argsOf m).items
  cl : fw m st.data.dmem 88 = BitVec.ofNat 64 (argsOf m).cwLen
  cB : Blk m.dmem st.data.dmem (fw m st.data.dmem 40) (8 * (argsOf m).cwCap)
  cw : ∀ i < (argsOf m).cwLen, word st.data.dmem (fw m st.data.dmem 40 + BitVec.ofNat 64 (8 * i)) = (argsOf m).cwM i
  apC : Apart (fw m st.data.dmem 40) (8 * (argsOf m).cwCap) (fw m st.data.dmem 24)
    (24 * (fw m st.data.dmem 16).toNat)
  apCL : ∀ t < n, Apart (fw m st.data.dmem 40) (8 * (argsOf m).cwCap) (lvP st.data.dmem (fw m st.data.dmem 24) t)
    (32 * 2 ^ ((argsOf m).ld - t))
  lw : fw m st.data.dmem 272 = reg m .r8
  rax : st.data.regs.get64 .rax = fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * n)
  rbx : st.data.regs.get64 .rbx = fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * (n - 1))
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (24 * n)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 n
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 112
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 336
  r15 : st.data.regs.get64 .r15 = fw m st.data.dmem 24

def BlkOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, L421 SX k m st → Eventually stepX (M538 SX k m 1) st

def MTurnOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ n st, M538 SX k m n st → n ≤ (argsOf m).ld → Eventually stepX (M538 SX k m (n + 1)) st

def MExitOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, M538 SX k m ((argsOf m).ld + 1) st → Eventually stepX (Ret SX m) st

/-- **`Post` with the registry's entries at the entry's data bytes kept.** -/
def PostL (SX : Nat) (m m' : MachineData) : Prop :=
  Post SX m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

/-- At the return, with `PostL`. -/
def RetL (SX : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostL SX m st.data

omit [XHost] in
theorem RetL.ret {SX : Nat} {m : MachineData} {st : MachineState} (h : RetL SX m st) : Ret SX m st :=
  ⟨h.1, h.2.1, h.2.2.1⟩

def MExitOkL (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, M538 SX k m ((argsOf m).ld + 1) st → Eventually stepX (RetL SX m) st

def RestLOkL (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, L421 SX k m st → Eventually stepX (RetL SX m) st

/-- The tree's loop to the return with `PostL`. -/
theorem loopML {SX k : Nat} (ht : MTurnOk SX k) (he : MExitOkL SX k) {m : MachineData} (hpre : Pre SX m) :
    ∀ c n st, (argsOf m).ld + 1 - n = c → M538 SX k m n st → Eventually stepX (RetL SX m) st := by
  intro c
  induction c with
  | zero =>
    intro n st hc hM
    have : n = (argsOf m).ld + 1 := by have := hM.nle; omega
    subst this
    exact he m hpre st hM
  | succ c ih =>
    intro n st hc hM
    exact (ht m hpre n st hM (by omega)).bind fun s1 h1 => ih (n + 1) s1 (by omega) h1

theorem restLL_of {SX k : Nat} (hb : BlkOk SX k) (ht : MTurnOk SX k) (he : MExitOkL SX k) : RestLOkL SX k :=
  fun m hpre st hL => (hb m hpre st hL).bind fun s1 h1 => loopML ht he hpre _ 1 s1 rfl h1

/-- The tree's loop: from `n` levels, to the return. -/
theorem loopM {SX k : Nat} (ht : MTurnOk SX k) (he : MExitOk SX k) {m : MachineData} (hpre : Pre SX m) :
    ∀ c n st, (argsOf m).ld + 1 - n = c → M538 SX k m n st → Eventually stepX (Ret SX m) st := by
  intro c
  induction c with
  | zero =>
    intro n st hc hM
    have : n = (argsOf m).ld + 1 := by have := hM.nle; omega
    subst this
    exact he m hpre st hM
  | succ c ih =>
    intro n st hc hM
    exact (ht m hpre n st hM (by omega)).bind fun s1 h1 => ih (n + 1) s1 (by omega) h1

/-- **`RestLOk` from the steps.** -/
theorem restL_of {SX k : Nat} (hb : BlkOk SX k) (ht : MTurnOk SX k) (he : MExitOk SX k) : RestLOk SX k :=
  fun m hpre st hL => (hb m hpre st hL).bind fun s1 h1 => loopM ht he hpre _ 1 s1 rfl h1

end

end

end X86.Pilot.WhirCommit
