module

public import NativeRustcVmArm.Arrays.Common

/-!
# `Buf<EW, N>::extend` on AArch64, for every `N`

rustc compiles `Buf<EW, N>::extend(self, xs)` to the same code for every `N` but the constant `N`
and the local labels: `b0` returns `Some` at once for an empty `xs` (`b4`); `b1` loads the count
`c` and sets X10 = `c + 1`, X11 = `-max(c, N)`, X8 = the byte offset of entry `c`, X1 = `xs`,
and X9 = `24·|xs|`. The loop head `b2` returns `None` (`b5`) when the buffer is full, else `b3`
copies element `j` into entry `c + j`, stores the count `c + j + 1` and loops while elements
remain, then returns `Some` (`b4`).

**`spec_of`**: given an instance's blocks, placed, and the executor's runs of them (`Runs`, its
facts decided per instance), the instance meets `BufEWExtendPre N`/`BufEWExtendPost N`. The loop
head's invariant (`Inv`): `j` elements copied, the count word `c + j`, the entries the buffer's
then `xs`'s first `j`; each turn runs `b3` with three regions, the entry written, the count word
and the element read.
-/

namespace NativeRustcVmArm.Arrays.BufEW

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVm (ewsOf ewOf wordOf bufEWOf BufEWAt EWsAt EWAt WordAt)

@[expose] public section

/-- At the entry (`b0`, `b1`): region 0 the count word, X0 its address. -/
def entryS : SState := init [(8, false)] .sp [(.X0, .ptr 0 0)]
/-- Registers only (`b2`, `b4`, `b5`). -/
def regsS : SState := init [] .sp
/-- A turn of the loop (`b3`): region 0 the entry written, 1 the count word, 2 the element read. -/
def dstSym : Sym := .bin .add .W64 (.ptr 1 0) (.reg .X8)

def bodyS : SState :=
  init [(24, false), (8, false), (24, false)] .sp [(.X0, .ptr 1 0), (.X1, .ptr 2 0)]
    [] [] [(dstSym, 0, 0)]

/-- `b0`'s branch: `xs` empty. -/
def c0 : SBool := .cmp .eq .W64 (.reg .X2) (.lit 0)
/-- `b2`'s branch: the buffer full. -/
def c2 : SBool := .cmp .eq .W64 (.bin .add .W64 (.reg .X11) (.reg .X10)) (.lit 1)
/-- `b3`'s branch: elements remain. -/
def c3 : SBool := .not (.cmp .eq .W64 (.reg .X9) (.lit 24))

/-- `b1`'s X11: minus the larger of the count and `N`. -/
def x11Sym (N : Nat) : Sym :=
  .bin .sub .W64 (.lit 0) (.ite (.and (.not (.cmp .ult .W64 (.load 0 0 8) (.lit N)))
    (.not (.cmp .eq .W64 (.load 0 0 8) (.lit N)))) (.load 0 0 8) (.lit N))

/-- `b1`'s X8: the byte offset of entry `c`. -/
def x8Sym : Sym := .bin .add .W64 (.bin .mul .W64 (.load 0 0 8) (.lit 24)) (.lit 8)

/-- `b1`'s X9: three eight-byte words per source element. -/
def x9Sym : Sym := .un (.ubfm 61 60) .W64
  (.bin .add .W64 (.reg .X2) (.un (.shift .LSL 1) .W64 (.reg .X2)))

/-- The registers the blocks keep: the arguments, the callee-saved registers, X30. -/
def keptRegs : List XReg :=
  [.X0, .X1, .X2, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30]

/-- The loop head's registers `b2` keeps. -/
def loopRegs : List XReg := [.X8, .X9, .X10, .X11] ++ keptRegs

/-- What the executor's runs of an instance's blocks give. -/
structure Runs [Host] (N : Nat) (b0 b1 b2 b3 b4 b5 : List Directive) (k k2 k3 k4 k5 : Nat)
    (l2 l4 l5 : Label) (S0 S1 S2 S3 S4 S5 : SState) : Prop where
  hb0 : b0.IsInfixAt Host.prog k
  hb1 : b1.IsInfixAt Host.prog (k + b0.length)
  hb2 : b2.IsInfixAt Host.prog k2
  hb3 : b3.IsInfixAt Host.prog k3
  hb4 : b4.IsInfixAt Host.prog k4
  hb5 : b5.IsInfixAt Host.prog k5
  e2 : k + b0.length + b1.length = k2
  e3 : k2 + b2.length = k3
  e4 : k3 + b3.length = k4
  hl2 : Kraken.Labels.label! l2 = Host.addrOf k2
  hl4 : Kraken.Labels.label! l4 = Host.addrOf k4
  hl5 : Kraken.Labels.label! l5 = Host.addrOf k5
  x0 : exec b0 entryS = some (S0, .cond c0 l4)
  x1 : exec b1 S0 = some (S1, .fall)
  x2 : exec b2 regsS = some (S2, .cond c2 l5)
  x3 : exec b3 bodyS = some (S3, .cond c3 l2)
  x4 : exec b4 regsS = some (S4, .ret)
  x5 : exec b5 regsS = some (S5, .ret)
  f0 : keepsAll entryS S0 keptRegs = true
  f1 : S1.reg .X8 = some x8Sym ∧ S1.reg .X9 = some x9Sym ∧
    S1.reg .X10 = some (.bin .add .W64 (.load 0 0 8) (.lit 1)) ∧ S1.reg .X11 = some (x11Sym N) ∧
    keepsAll entryS S1 keptRegs = true
  f2 : keepsAll regsS S2 loopRegs = true
  f3 : S3.reg .X1 = some (.ptr 2 24) ∧
    S3.reg .X9 = some (.bin .sub .W64 (.reg .X9) (.lit 24)) ∧
    S3.reg .X10 = some (.bin .add .W64 (.reg .X10) (.lit 1)) ∧
    S3.reg .X8 = some (.bin .add .W64 (.reg .X8) (.lit 24)) ∧ S3.reg .X0 = some (.ptr 1 0) ∧
    keepsAll bodyS { S3 with mem := [] } (.X11 :: keptRegs.drop 2) = true ∧
    (∀ w ∈ S3.mem, (w.r = 0 ∧ w.off + w.n ≤ 24) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8)) ∧
    (∀ i < 8, findWrite 0 (0 + i) S3.mem = some (.load 2 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) S3.mem = some (.load 2 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) S3.mem = some (.load 2 16 8, i)) ∧
    (∀ i < 8, findWrite 1 (0 + i) S3.mem = some (.reg .X10, i))
  f4 : S4.reg .X0 = some (.lit 1) ∧ keepsAll regsS S4 (keptRegs.drop 1) = true
  f5 : S5.reg .X0 = some (.lit 0) ∧ keepsAll regsS S5 (keptRegs.drop 1) = true

end

public section

/-- The buffer. -/
abbrev buf (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- `xs`. -/
abbrev src (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
/-- `|xs|`. -/
abbrev len (m : MachineData) : Nat := m.regs.X2.toNat
/-- The buffer's count. -/
abbrev cnt (m : MachineData) : Nat := (wordOf m.dmem (buf m)).toNat
/-- `xs`'s elements. -/
abbrev xs (m : MachineData) : List EW := ewsOf m.dmem (src m) (len m)

theorem slice_toList (m : MachineData) : (slice m m.regs.X1 m.regs.X2).toList = xs m := rfl

/-- **The loop head**, `j` elements copied. -/
structure Inv (N : Nat) (m0 : MachineData) (j : Nat) (s : MachineData) : Prop where
  lt : j < len m0
  le : cnt m0 + j ≤ N
  x0 : s.regs.X0 = m0.regs.X0
  x1 : s.regs.X1.toBitVec = src m0 + BitVec.ofNat 64 (24 * j)
  x9 : s.regs.X9.toBitVec = BitVec.ofNat 64 (24 * (len m0 - j))
  x10 : s.regs.X10.toNat = cnt m0 + j + 1
  x11 : s.regs.X11.toBitVec = BitVec.ofNat 64 (2 ^ 64 - N)
  x8 : s.regs.X8.toBitVec = BitVec.ofNat 64 (8 + 24 * (cnt m0 + j))
  x30 : s.regs.X30 = m0.regs.X30
  saved : Saved m0 s
  same : Changes m0 s bufExtendStack (buf m0) (8 + 24 * N)
  count : WordAt s.dmem (buf m0) (cnt m0 + j).toUInt64
  ents : EWsAt s.dmem (buf m0 + 8#64) (bufEWOf m0.dmem (buf m0) ++ (xs m0).take j)

/-- The postcondition, reached. -/
abbrev Post (N : Nat) (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ BufEWExtendPost N m0 s.data

theorem not_inRange_zero (a p : BitVec 64) : ¬InRange a 0 p := by
  unfold InRange; omega

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem lt_of_noWrap {a : BitVec 64} {n : Nat} (h : NoWrap a n) : n ≤ 2 ^ 64 := by
  unfold NoWrap at h; omega

/-- The bytes no write of a block covers, with writes in regions 0 and 1 only. -/
theorem same_of_regions01 [Kraken.Labels] {st m : MachineData} {a0 a1 : BitVec 64} {n0 n1 : Nat}
    {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine st ((a0, n0) :: (a1, n1) :: rs)) S m)
    (hwf : (Env.ofMachine st ((a0, n0) :: (a1, n1) :: rs)).WF)
    (hw : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ n0) ∨ (w.r = 1 ∧ w.off + w.n ≤ n1)) :
    ∀ p, ¬InRange a0 n0 p → ¬InRange a1 n1 p → m.dmem.get? p = st.dmem.get? p :=
  fun p hp0 hp1 ↦ hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb', h1, h2⟩ ↦ by
    rcases hw w hw' with ⟨hr0, hoff⟩ | ⟨hr1, hoff⟩
    · rw [hr0] at hb'
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact hp0 (by rw [inRange_iff (hwf.noWrap 0 _ _ rfl)]; omega)
    · rw [hr1] at hb'
      simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact hp1 (by rw [inRange_iff (hwf.noWrap 1 _ _ rfl)]; omega)

/-- A word stored from a value `v` the block computed: its bytes. -/
theorem wordAt_of_writeSym [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz)
    {v : Sym} (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env)) := by
  have := hm.bytesAt_write hb hle hw
  rw [show v.eval env = (UInt64.ofBitVec (v.eval env)).toBitVec from rfl, byteOf_wordBytes] at this
  exact this

/-- The buffer at the entry. -/
theorem bufEWAt_entry {N : Nat} {m0 : MachineData} (hc : cnt m0 ≤ N)
    (hm : Mapped m0.dmem (buf m0) (8 + 24 * N)) :
    BufEWAt m0.dmem (buf m0) N (bufEWOf m0.dmem (buf m0)) := by
  have hc' : (wordOf m0.dmem (buf m0)).toNat ≤ N := hc
  refine ⟨by simp [bufEWOf]; exact hc, ?_, ?_⟩
  · simp only [bufEWOf, NativeRustcVm.length_ewsOf, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    exact NativeRustcVm.wordAt_of_mapped fun i hi ↦ hm i (by omega)
  · refine NativeRustcVm.ewsAt_of_mapped fun i hi ↦ ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add]
    exact hm _ (by omega)

/-- The buffer's changes and the saved registers after a return from the loop head. -/
theorem post_of {N : Nat} {m0 s s' : MachineData} (hsame : Changes m0 s bufExtendStack (buf m0) (8 + 24 * N))
    (hsaved : Saved m0 s) (hdm : s'.dmem = s.dmem) (hs' : Saved s s') :
    Changes m0 s' bufExtendStack (buf m0) (8 + 24 * N) ∧ Saved m0 s' :=
  ⟨fun p hp ↦ by rw [hdm]; exact hsame p hp, hsaved.trans hs'⟩

theorem mem_keptRegs1 {r : XReg} (h : calleeSaved r = true) : r ∈ keptRegs.drop 1 := by
  cases r <;> first | exact absurd h (by decide) | simp [keptRegs]

theorem mem_keptRegs {r : XReg} (h : calleeSaved r = true) : r ∈ keptRegs :=
  List.mem_of_mem_drop (mem_keptRegs1 h)

theorem mem_keptRegs2 {r : XReg} (h : calleeSaved r = true) : r ∈ keptRegs.drop 2 := by
  cases r <;> first | exact absurd h (by decide) | simp [keptRegs]

theorem mem_loopRegs {r : XReg} (h : calleeSaved r = true) : r ∈ loopRegs :=
  List.mem_append_right _ (mem_keptRegs h)

variable [Host] {N : Nat} {b0 b1 b2 b3 b4 b5 : List Directive} {k k2 k3 k4 k5 : Nat}
  {l2 l4 l5 : Label} {S0 S1 S2 S3 S4 S5 : SState}

/-- **A return** (`b4`, `b5`): X0 = `v`, memory and the saved registers kept. -/
theorem ret_block {b : List Directive} {kb : Nat} {S : SState} {v : Nat}
    (hb : b.IsInfixAt Host.prog kb) (hx : exec b regsS = some (S, .ret))
    (hf : S.reg .X0 = some (.lit v) ∧ keepsAll regsS S (keptRegs.drop 1) = true)
    {s : MachineState} (hpc : s.pc = Host.addrOf kb) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf s.data ∧
      s'.data.regs.X0 = UInt64.ofBitVec (BitVec.ofNat 64 v) ∧ s'.data.dmem = s.data.dmem ∧
      Saved s.data s'.data) s :=
  exec_at hb hx (Env.wf_nil _) hpc (match_nil _) fun s' hm' hpc' ↦ by
    obtain ⟨h0, hk⟩ := hf
    have hk' := hk
    simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at hk'
    obtain ⟨⟨hr, hsp⟩, hmem⟩ := hk'
    have e : ∀ r ∈ keptRegs.drop 1, s'.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr' ↦ by
      obtain ⟨hs, he⟩ := hr r hr'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact Match.reg_eq (match_nil _) hm' hv (he.trans hv)
    refine .done _ ⟨?_, toBitVec_eq (hm'.regs .X0 _ h0), hm'.dmem_eq (Env.wf_nil _) hmem,
      fun r hr ↦ e r ?_, Match.sp_eq (match_nil _) hm' hsp, ?_⟩
    · simp only [PcOk] at hpc'
      rw [hpc']
      simp only [retOf]
      rw [show s'.data.regs.X30 = s.data.regs.X30 from e .X30 (by simp [keptRegs])]
    · exact mem_keptRegs1 hr
    · rw [hm'.dmem_eq (Env.wf_nil _) hmem]; exact fun _ h ↦ h

/-- **A turn of the loop**: the buffer full and `None` returned, or element `j` copied, then back
at the head or `Some` returned. -/
theorem step (R : Runs N b0 b1 b2 b3 b4 b5 k k2 k3 k4 k5 l2 l4 l5 S0 S1 S2 S3 S4 S5)
    {m0 : MachineData} (hpre : BufEWExtendPre N m0) {j : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf k2) (hI : Inv N m0 j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post N m0 s' ∨
      (s'.pc = Host.addrOf k2 ∧ Inv N m0 (j + 1) s'.data)) s := by
  obtain ⟨hc, ⟨hmB, hnB⟩, ⟨hmS, hnS⟩, hap⟩ := hpre
  have aC : (wordOf m0.dmem m0.regs.X0.toBitVec).toNat = cnt m0 := rfl
  have aC' : (wordOf m0.dmem (buf m0)).toNat = cnt m0 := rfl
  have aB : m0.regs.X0.toBitVec.toNat = (buf m0).toNat := rfl
  have aS : m0.regs.X1.toBitVec.toNat = (src m0).toNat := rfl
  have aL : m0.regs.X2.toNat = len m0 := rfl
  have hnB' : (buf m0).toNat + (8 + 24 * N) ≤ 2 ^ 64 := hnB
  have hnS' : (src m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hnS
  have hN := lt_of_noWrap hnB
  have hlt := hI.lt
  have hle := hI.le
  have hL : len m0 = m0.regs.X2.toNat := rfl
  have hlS := lt_of_noWrap hnS
  refine exec_at R.hb2 R.x2 (Env.wf_nil _) hpc (match_nil _) fun s2 hm2 hpc2 ↦ ?_
  have hk2 := R.f2
  simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at hk2
  obtain ⟨⟨hr2, hsp2⟩, hmem2⟩ := hk2
  have e2 : ∀ r ∈ loopRegs, s2.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr' ↦ by
    obtain ⟨hs, he⟩ := hr2 r hr'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact Match.reg_eq (match_nil _) hm2 hv (he.trans hv)
  have hdm2 : s2.data.dmem = s.data.dmem := hm2.dmem_eq (Env.wf_nil _) hmem2
  have hsv2 : Saved s.data s2.data :=
    ⟨fun r hr ↦ e2 r (mem_loopRegs hr),
      Match.sp_eq (match_nil _) hm2 hsp2, by rw [hdm2]; exact fun _ h ↦ h⟩
  simp only [PcOk, c2] at hpc2
  sym_simp at hpc2
  have hpc2' := pc_cond hpc2
  have hfull : ((s.data.regs.getXReg .X11).toBitVec + (s.data.regs.getXReg .X10).toBitVec ==
      BitVec.ofNat 64 1) = true ↔ cnt m0 + j = N := by
    rw [beq_iff_eq]
    show s.data.regs.X11.toBitVec + s.data.regs.X10.toBitVec = _ ↔ _
    rw [hI.x11]
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      have h10 := hI.x10
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec] at h'
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      have h10 := hI.x10
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
      omega
  by_cases hF : cnt m0 + j = N
  · -- the buffer full: `None`.
    have hpc2 := (hpc2'.1 (hfull.mpr hF)).trans R.hl5
    refine Eventually.mono (ret_block R.hb5 R.x5 R.f5 hpc2) fun s' ⟨h1, h2, h3, h4⟩ ↦ Or.inl ?_
    obtain ⟨hc', hs'⟩ := post_of hI.same hI.saved (h3.trans hdm2) (hsv2.trans h4)
    refine ⟨by rw [h1]; simp only [retOf]; rw [show s2.data.regs.X30 = s.data.regs.X30 from
      e2 .X30 (by simp [loopRegs, keptRegs]), hI.x30], ?_, hc', hs'⟩
    split
    · rename_i hn; exfalso; omega
    · rw [h2]; rfl
  have hpc3 := hpc2'.2 (fun h ↦ hF (hfull.mp h))
  rw [R.e3] at hpc3
  -- the turn: three regions
  have hcj : cnt m0 + j < N := by omega
  let dst : BitVec 64 := buf m0 + BitVec.ofNat 64 (8 + 24 * (cnt m0 + j))
  let sj : BitVec 64 := src m0 + BitVec.ofNat 64 (24 * j)
  have hkept : Kept m0.dmem s2.data.dmem := by rw [hdm2]; exact hI.saved.2.2
  have hnD : NoWrap dst 24 := by
    unfold NoWrap at hnB ⊢; rw [toNat_add_ofNat' (by omega)]; omega
  have hnC : NoWrap (buf m0) 8 := by unfold NoWrap at hnB ⊢; omega
  have hnJ : NoWrap sj 24 := by
    unfold NoWrap at hnS ⊢; rw [toNat_add_ofNat' (by omega)]; omega
  have hmD : Mapped s2.data.dmem dst 24 := fun i hi ↦ by
    rw [NativeRustcVm.addr_add]; exact hkept _ (hmB _ (by omega))
  have hmC : Mapped s2.data.dmem (buf m0) 8 := fun i hi ↦ hkept _ (hmB _ (by omega))
  have hmJ : Mapped s2.data.dmem sj 24 := fun i hi ↦ by
    rw [NativeRustcVm.addr_add]; exact hkept _ (hmS _ (by omega))
  have hdD : (dst).toNat = (buf m0).toNat + 8 + 24 * (cnt m0 + j) := by
    rw [toNat_add_ofNat' (by unfold NoWrap at hnB; omega)]; omega
  have hdJ : (sj).toNat = (src m0).toNat + 24 * j := by
    rw [toNat_add_ofNat' (by unfold NoWrap at hnS; omega)]
  have hap' : (buf m0).toNat + (8 + 24 * N) ≤ (src m0).toNat ∨
      (src m0).toNat + 24 * len m0 ≤ (buf m0).toNat := hap
  have hwf : (Env.ofMachine s2.data [(dst, 24), (buf m0, 8), (sj, 24)]).WF := by
    refine Env.wf_of ⟨⟨hmD, hnD⟩, ⟨hmC, hnC⟩, ⟨hmJ, hnJ⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons nofun .nil))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · show Apart dst 24 (buf m0) 8
        unfold Apart; omega
      · show Apart dst 24 sj 24
        unfold Apart; omega
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      show Apart (buf m0) 8 sj 24
      unfold Apart; omega
  have hm3 : Match (Env.ofMachine s2.data [(dst, 24), (buf m0, 8), (sj, 24)]) bodyS s2.data := by
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, rfl, nofun, trivial⟩ rfl ⟨?_, ?_, trivial⟩
      trivial trivial ⟨?_, trivial⟩
    · show (s2.data.regs.getXReg .X0).toBitVec = buf m0 + BitVec.ofInt 64 0
      rw [e2 .X0 (by simp [loopRegs, keptRegs])]
      change s.data.regs.X0.toBitVec = _
      rw [hI.x0]
      simp
    · show (s2.data.regs.getXReg .X1).toBitVec = sj + BitVec.ofInt 64 0
      rw [e2 .X1 (by simp [loopRegs, keptRegs])]
      change s.data.regs.X1.toBitVec = _
      rw [hI.x1]
      simp [sj]
    · simp only [dstSym, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      change buf m0 + BitVec.ofInt 64 0 + (s2.data.regs.getXReg .X8).toBitVec = dst + BitVec.ofInt 64 0
      rw [e2 .X8 (by simp [loopRegs])]
      change buf m0 + BitVec.ofInt 64 0 + s.data.regs.X8.toBitVec = _
      rw [hI.x8]
      simp [dst]
  refine exec_at R.hb3 R.x3 hwf hpc3 hm3 fun s3 hm3' hpc3' ↦ ?_
  obtain ⟨g1, g9, g10, g8, g0, gk, gw, gw0, gw1, gw2, gwc⟩ := R.f3
  have gk' := gk
  simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at gk'
  obtain ⟨⟨gr, gsp⟩, -⟩ := gk'
  have e3 : ∀ r ∈ (.X11 :: keptRegs.drop 2), s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr' ↦ by
      obtain ⟨hs, he⟩ := gr r hr'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact Match.reg_eq hm3 hm3' hv (he.trans hv)
  have hsv3 : Saved s2.data s3.data :=
    ⟨fun r hr ↦ e3 r (List.mem_cons_of_mem _ (mem_keptRegs2 hr)),
      Match.sp_eq hm3 hm3' gsp, hm3'.kept hwf⟩
  have hsame3 := same_of_regions01 hm3' hwf gw
  -- the element read, unchanged since the entry
  have hJ : ewOf s2.data.dmem sj = (xs m0)[j]'(by simp; exact hlt) := by
    rw [NativeRustcVm.getElem_ewsOf]
    refine NativeRustcVm.ewOf_congr fun i hi ↦ ?_
    rw [NativeRustcVm.addr_add, hdm2]
    refine hI.same _ fun h ↦ h.elim (fun h ↦ ?_) (not_inRange_zero _ _)
    have hp : (src m0 + BitVec.ofNat 64 (24 * j + i)).toNat = (src m0).toNat + (24 * j + i) :=
      toNat_add_ofNat' (by omega)
    rw [inRange_iff hnB] at h
    omega
  -- the entry written
  have hD : EWAt s3.data.dmem dst ((xs m0)[j]'(by simp; exact hlt)) := by
    rw [← hJ, NativeRustcVm.ewAt_iff]
    have l (o : Nat) : (Sym.load 2 o 8).eval (Env.ofMachine s2.data [(dst, 24), (buf m0, 8), (sj, 24)]) =
        (wordOf s2.data.dmem (sj + BitVec.ofNat 64 o)).toBitVec := by
      show Env.load _ 2 o 8 = _
      rw [load8_eq]; rfl
    have a0 := wordAt_of_writeSym hm3' (r := 0) rfl (by decide) gw0
    have a1 := wordAt_of_writeSym hm3' (r := 0) rfl (by decide) gw1
    have a2 := wordAt_of_writeSym hm3' (r := 0) rfl (by decide) gw2
    rw [l, UInt64.ofBitVec_toBitVec, add_ofNat_zero, add_ofNat_zero] at a0
    rw [l, UInt64.ofBitVec_toBitVec] at a1 a2
    exact ⟨a0, a1, a2⟩
  -- the count written
  have hC : WordAt s3.data.dmem (buf m0) (cnt m0 + j + 1).toUInt64 := by
    have a := wordAt_of_writeSym hm3' (r := 1) rfl (by decide) gwc
    simp only [Sym.eval, Env.ofMachine_regs, add_ofNat_zero, UInt64.ofBitVec_toBitVec] at a
    rw [e2 .X10 (by simp [loopRegs])] at a
    have h10 := hI.x10
    rw [show s.data.regs.getXReg .X10 = (cnt m0 + j + 1).toUInt64 by
      apply UInt64.toNat_inj.mp
      show s.data.regs.X10.toNat = _
      rw [h10, Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact (Nat.mod_eq_of_lt (by omega)).symm] at a
    exact a
  have hlen0 : (bufEWOf m0.dmem (buf m0) ++ (xs m0).take j).length = cnt m0 + j := by
    simp [bufEWOf]; omega
  have hE : EWsAt s3.data.dmem (buf m0 + 8#64) (bufEWOf m0.dmem (buf m0) ++ (xs m0).take (j + 1)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact hlt), Option.toList_some,
      ← List.append_assoc, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, hlen0]
    constructor
    · refine bytesAt_congr hI.ents fun i hi ↦ ?_
      rw [length_flatMap_ewBytes, hlen0] at hi
      have hp : (buf m0 + BitVec.ofNat 64 (8 + i)).toNat = (buf m0).toNat + (8 + i) :=
        toNat_add_ofNat' (by omega)
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add]
      rw [hsame3 _ ?_ ?_, hdm2]
      · rw [inRange_iff hnD]; omega
      · rw [inRange_iff hnC]; omega
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add]
      exact hD
  have hsameT : Changes m0 s3.data bufExtendStack (buf m0) (8 + 24 * N) := fun p hp ↦ by
    have hp' : ¬InRange (buf m0) (8 + 24 * N) p := fun h ↦ hp (Or.inl h)
    rw [hsame3 p (fun h ↦ hp' ?_) (fun h ↦ hp' ?_), hdm2]
    · exact hI.same p hp
    · rw [inRange_iff hnD] at h; rw [inRange_iff hnB]; omega
    · rw [inRange_iff hnC] at h; rw [inRange_iff hnB]; omega
  have hsv : Saved m0 s3.data := hI.saved.trans (hsv2.trans hsv3)
  have hx30 : s3.data.regs.X30 = m0.regs.X30 := by
    rw [show s3.data.regs.X30 = s2.data.regs.getXReg .X30 from e3 .X30 (by simp [keptRegs]),
      e2 .X30 (by simp [loopRegs, keptRegs])]
    exact hI.x30
  -- the loop test
  have hbytes : 24 * (len m0 - j) < 2 ^ 64 := by omega
  have hnextbytes : 24 * (len m0 - (j + 1)) < 2 ^ 64 := by omega
  have q9 : s3.data.regs.X9.toBitVec = BitVec.ofNat 64 (24 * (len m0 - (j + 1))) := by
    rw [show s3.data.regs.X9.toBitVec = (s3.data.regs.getXReg .X9).toBitVec from rfl, hm3'.regs .X9 _ g9]
    sym_simp
    rw [Env.ofMachine_regs, e2 .X9 (by simp [loopRegs])]
    show s.data.regs.X9.toBitVec - BitVec.ofNat 64 24 = _
    rw [hI.x9]
    apply BitVec.eq_of_toNat_eq
    have hle : BitVec.ofNat 64 24 ≤ BitVec.ofNat 64 (24 * (len m0 - j)) := by
      rw [BitVec.le_def, toNat_ofNat_lt (by decide : 24 < 2 ^ 64), toNat_ofNat_lt hbytes]
      omega
    rw [BitVec.toNat_sub_of_le hle, toNat_ofNat_lt hbytes,
      toNat_ofNat_lt (by decide : 24 < 2 ^ 64), toNat_ofNat_lt hnextbytes]
    omega
  simp only [PcOk, c3] at hpc3'
  sym_simp at hpc3'
  have hpc3'' := pc_cond hpc3'
  have hmore : ((!((s2.data.regs.getXReg .X9).toBitVec == BitVec.ofNat 64 24)) = true) ↔
      j + 1 < len m0 := by
    rw [Bool.not_eq_true', beq_eq_false_iff_ne, e2 .X9 (by simp [loopRegs])]
    show s.data.regs.X9.toBitVec ≠ _ ↔ _
    rw [hI.x9]
    constructor
    · intro h
      by_contra h'
      exact h (by rw [show 24 * (len m0 - j) = 24 by omega])
    · intro h h'
      have := congrArg BitVec.toNat h'
      rw [toNat_ofNat_lt hbytes, toNat_ofNat_lt (by decide : 24 < 2 ^ 64)] at this
      omega
  by_cases hM : j + 1 < len m0
  · have hpc4 := (hpc3''.1 (hmore.mpr hM)).trans R.hl2
    refine .done _ (Or.inr ⟨hpc4, hM, by omega, ?_, ?_, q9, ?_, ?_, ?_, hx30, hsv, hsameT, ?_, hE⟩)
    · show s3.data.regs.getXReg .X0 = _
      apply UInt64.toBitVec_inj.mp
      rw [hm3'.regs .X0 _ g0]
      simp [Sym.eval]
    · rw [show s3.data.regs.X1.toBitVec = (s3.data.regs.getXReg .X1).toBitVec from rfl,
        hm3'.regs .X1 _ g1]
      show src m0 + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 24 = _
      rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, NativeRustcVm.addr_add,
        show 24 * j + 24 = 24 * (j + 1) by omega]
    · show (s3.data.regs.getXReg .X10).toNat = _
      rw [← UInt64.toNat_toBitVec, hm3'.regs .X10 _ g10]
      sym_simp
      rw [Env.ofMachine_regs, e2 .X10 (by simp [loopRegs])]
      have h10 := hI.x10
      rw [BitVec.toNat_add, UInt64.toNat_toBitVec]
      show (s.data.regs.X10.toNat + _) % _ = _
      rw [h10, BitVec.toNat_ofNat]
      omega
    · show (s3.data.regs.getXReg .X11).toBitVec = _
      rw [e3 .X11 (by simp), e2 .X11 (by simp [loopRegs])]
      exact hI.x11
    · rw [show s3.data.regs.X8.toBitVec = (s3.data.regs.getXReg .X8).toBitVec from rfl,
        hm3'.regs .X8 _ g8]
      sym_simp
      rw [Env.ofMachine_regs, e2 .X8 (by simp [loopRegs])]
      change s.data.regs.X8.toBitVec + BitVec.ofNat 64 24 = _
      rw [hI.x8, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    · rw [show cnt m0 + (j + 1) = cnt m0 + j + 1 by omega]; exact hC
  · have hpc4 := hpc3''.2 (fun h ↦ hM (hmore.mp h))
    rw [R.e4] at hpc4
    refine Eventually.mono (ret_block R.hb4 R.x4 R.f4 hpc4) fun s' ⟨h1, h2, h3, h4⟩ ↦ Or.inl ?_
    have hj : j + 1 = len m0 := by omega
    obtain ⟨hc', hs'⟩ := post_of hsameT hsv h3 h4
    refine ⟨by rw [h1]; simp only [retOf]; rw [hx30], ?_, hc', hs'⟩
    rw [slice_toList]
    split
    rotate_left
    · rename_i hn; exfalso; omega
    refine ⟨by rw [h2]; rfl, ?_, ?_, ?_⟩
    · simp [bufEWOf]; omega
    · rw [h3]
      have : (bufEWOf m0.dmem (buf m0) ++ xs m0).length = cnt m0 + j + 1 := by
        simp [bufEWOf]; omega
      rw [this]; exact hC
    · rw [h3, ← List.take_of_length_le (l := xs m0) (i := j + 1) (by simp; omega)]
      exact hE

/-- **`Buf<EW, N>::extend` meets its contract**, from an instance's runs. -/
theorem spec_of (R : Runs N b0 b1 b2 b3 b4 b5 k k2 k3 k4 k5 l2 l4 l5 S0 S1 S2 S3 S4 S5)
    {l0 : Label} (hl0 : Kraken.Labels.label! l0 = Host.addrOf k) :
    Spec (Kraken.Labels.label! l0) (BufEWExtendPre N) (BufEWExtendPost N) := by
  intro m0 hpre
  rw [hl0]
  have hpre' := hpre
  obtain ⟨hc, ⟨hmB, hnB⟩, ⟨hmS, hnS⟩, hap⟩ := hpre
  have aC : (wordOf m0.dmem m0.regs.X0.toBitVec).toNat = cnt m0 := rfl
  have aC' : (wordOf m0.dmem (buf m0)).toNat = cnt m0 := rfl
  have aB : m0.regs.X0.toBitVec.toNat = (buf m0).toNat := rfl
  have aS : m0.regs.X1.toBitVec.toNat = (src m0).toNat := rfl
  have aL : m0.regs.X2.toNat = len m0 := rfl
  have hnB' : (buf m0).toNat + (8 + 24 * N) ≤ 2 ^ 64 := hnB
  have hnS' : (src m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hnS
  have hN := lt_of_noWrap hnB
  have hwf : (Env.ofMachine m0 [(buf m0, 8)]).WF :=
    wf_one (fun i hi ↦ hmB i (by omega)) (by unfold NoWrap at hnB ⊢; omega)
  have hm : Match (Env.ofMachine m0 [(buf m0, 8)]) entryS m0 :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial
      trivial
  refine exec_then R.hb0 R.x0 hwf hm fun s1 hm1 hpc1 ↦ ?_
  simp only [PcOk, c0] at hpc1
  sym_simp at hpc1
  have hpc1' := pc_cond hpc1
  have hk0 := R.f0
  simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at hk0
  obtain ⟨⟨hr0, hsp0⟩, hmem0⟩ := hk0
  have e1 : ∀ r ∈ keptRegs, s1.data.regs.getXReg r = m0.regs.getXReg r := fun r hr' ↦ by
    obtain ⟨hs, he⟩ := hr0 r hr'
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact Match.reg_eq hm hm1 hv (he.trans hv)
  have hdm1 : s1.data.dmem = m0.dmem := hm1.dmem_eq hwf hmem0
  have hsv1 : Saved m0 s1.data :=
    ⟨fun r hr ↦ e1 r (mem_keptRegs hr),
      Match.sp_eq hm hm1 hsp0, by rw [hdm1]; exact fun _ h ↦ h⟩
  by_cases hz : len m0 = 0
  · -- `xs` empty: `Some`.
    have hpc1 := (hpc1'.1 (by
      show ((m0.regs.getXReg .X2).toBitVec == 0#64) = true
      rw [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      exact hz)).trans R.hl4
    refine Eventually.mono (ret_block R.hb4 R.x4 R.f4 hpc1) fun s' ⟨h1, h2, h3, h4⟩ ↦ ?_
    refine ⟨by rw [h1]; simp only [retOf]; rw [show s1.data.regs.X30 = m0.regs.X30 from
      e1 .X30 (by simp [keptRegs])], ?_, fun p _ ↦ by rw [h3, hdm1], hsv1.trans h4⟩
    rw [slice_toList]
    split
    rotate_left
    · rename_i hn; exfalso; omega
    refine ⟨by rw [h2]; rfl, ?_⟩
    rw [h3, hdm1, show xs m0 = [] from List.eq_nil_of_length_eq_zero (by simp; exact hz),
      List.append_nil]
    exact bufEWAt_entry hc hmB
  · have hpc1 := hpc1'.2 (by
      show ¬((m0.regs.getXReg .X2).toBitVec == 0#64) = true
      rw [beq_iff_eq]
      intro h
      exact hz (congrArg BitVec.toNat h))
    refine exec_at R.hb1 R.x1 hwf hpc1 hm1 fun s2 hm2 hpc2 ↦ ?_
    simp only [PcOk, R.e2] at hpc2
    obtain ⟨g8, g9, g10, g11, gk⟩ := R.f1
    have gk' := gk
    simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at gk'
    obtain ⟨⟨gr, gsp⟩, gmem⟩ := gk'
    have e2 : ∀ r ∈ keptRegs, s2.data.regs.getXReg r = m0.regs.getXReg r := fun r hr' ↦ by
      obtain ⟨hs, he⟩ := gr r hr'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      exact Match.reg_eq hm hm2 hv (he.trans hv)
    have hdm2 : s2.data.dmem = m0.dmem := hm2.dmem_eq hwf gmem
    have hc' : (wordOf m0.dmem (buf m0)).toNat ≤ N := hc
    have hc8 : (wordOf m0.dmem (buf m0)).toNat < 2 ^ 60 := by omega
    have hload : (Env.ofMachine m0 [(buf m0, 8)]).load 0 0 8 = (wordOf m0.dmem (buf m0)).toBitVec := by
      rw [load8_eq]; simp
    refine Sym.loop (fun n s ↦ s.pc = Host.addrOf k2 ∧ ∃ j, len m0 - j = n ∧ Inv N m0 j s.data)
      (fun n s ⟨hpc, j, hn, hI⟩ ↦ ?_) ⟨hpc2, 0, rfl, ?inv⟩
    case inv =>
      refine ⟨Nat.pos_of_ne_zero hz, by simpa using hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsv1.trans ?_,
        ?_, ?_, ?_⟩
      · exact e2 .X0 (by simp [keptRegs])
      · show (s2.data.regs.getXReg .X1).toBitVec = _
        rw [e2 .X1 (by simp [keptRegs])]
        change src m0 = src m0 + BitVec.ofNat 64 0
        exact (add_ofNat_zero _).symm
      · rw [show s2.data.regs.X9.toBitVec = (s2.data.regs.getXReg .X9).toBitVec from rfl,
          hm2.regs .X9 _ g9, x9Sym]
        simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
        let x := m0.regs.X2.toBitVec
        change UnOp.apply (.ubfm 61 60) .W64 (x + UnOp.apply (.shift .LSL 1) .W64 x) = _
        have hshiftOp : UnOp.apply (.shift .LSL 1) .W64 x = x <<< (1 : Nat) := by
          simp only [UnOp.apply, shiftW, low_W64, ext_W64]
        rw [hshiftOp]
        have hshift : x <<< 1 = BitVec.ofNat 64 (2 * len m0) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
          change (len m0 * 2 ^ 1) % 2 ^ 64 = _
          rw [Nat.mul_comm (len m0) (2 ^ 1)]
        have hx : x = BitVec.ofNat 64 (len m0) := (BitVec.ofNat_toNat 64 x).symm
        rw [lsl3, hshift, hx, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
        change BitVec.ofNat 64 (8 * ((len m0 + 2 * len m0) % 2 ^ 64)) = _
        rw [Nat.mod_eq_of_lt (by omega : len m0 + 2 * len m0 < 2 ^ 64)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      · show (s2.data.regs.getXReg .X10).toNat = _
        rw [← UInt64.toNat_toBitVec, hm2.regs .X10 _ g10]
        sym_simp
        rw [hload, BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
        omega
      · show (s2.data.regs.getXReg .X11).toBitVec = _
        rw [hm2.regs .X11 _ g11]
        simp only [x11Sym]
        sym_simp
        rw [hload]
        have hb : (!(wordOf m0.dmem (buf m0)).toBitVec.ult (BitVec.ofNat 64 N) &&
            !((wordOf m0.dmem (buf m0)).toBitVec == BitVec.ofNat 64 N)) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases h : cnt m0 < N
          · left
            rw [Bool.not_eq_false', BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
              UInt64.toNat_toBitVec]
            omega
          · right
            rw [Bool.not_eq_false', beq_iff_eq]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, UInt64.toNat_toBitVec]
            omega
        rw [ite_bool, hb, Bool.cond_false]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, MemWidth.bits]
        omega
      · rw [show s2.data.regs.X8.toBitVec = (s2.data.regs.getXReg .X8).toBitVec from rfl,
          hm2.regs .X8 _ g8, x8Sym]
        sym_simp
        rw [hload]
        change (wordOf m0.dmem (buf m0)).toBitVec * BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = _
        have hx : (wordOf m0.dmem (buf m0)).toBitVec = BitVec.ofNat 64 (cnt m0) := by
          change _ = BitVec.ofNat 64 (wordOf m0.dmem (buf m0)).toBitVec.toNat
          exact (BitVec.ofNat_toNat 64 (wordOf m0.dmem (buf m0)).toBitVec).symm
        rw [hx, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
        change BitVec.ofNat 64 (cnt m0 * 24 + 8) = _
        exact congrArg (BitVec.ofNat 64) (by omega)
      · exact e2 .X30 (by simp [keptRegs])
      · exact ⟨fun r hr ↦ (e2 r (mem_keptRegs hr)).trans (e1 r (mem_keptRegs hr)).symm,
          (Match.sp_eq hm hm2 gsp).trans (Match.sp_eq hm hm1 hsp0).symm,
          by rw [hdm2, hdm1]; exact fun _ h ↦ h⟩
      · intro p _; rw [hdm2]
      · rw [hdm2, Nat.add_zero, Nat.toUInt64_eq, UInt64.ofNat_toNat]
        exact NativeRustcVm.wordAt_of_mapped fun i hi ↦ hmB i (by omega)
      · rw [hdm2, List.take_zero, List.append_nil]
        exact (bufEWAt_entry hc hmB).2.2
    refine Eventually.mono (step R hpre' hpc hI) fun s' h ↦ ?_
    rcases h with h | ⟨hpc', hI'⟩
    · exact Or.inl h
    · exact Or.inr ⟨len m0 - (j + 1), by have := hI'.lt; omega, hpc', j + 1, rfl, hI'⟩

end

end NativeRustcVmArm.Arrays.BufEW
