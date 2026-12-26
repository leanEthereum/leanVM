module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.Hole
public import Elf.X64.Frame
public import Elf.X64.Got
public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Walk
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.FirstDispatch

/-!
# What the runtime's contracts need at a call site

A call into the C library from the prover's code applies the callee's contract (`Spec.apply`) at a
state that the caller's own blocks reach. These lemmas carry the caller's facts there:

- `StackOk.mono`, `StackOk.of_same`: a smaller stack, and the stack after writes elsewhere.
- `scratch_mono`, `scratchRet_mono`: the scratch stack (and the return address) of a smaller stack
  is in that of a larger one.
- `RtPre.of_same`: the runtime's precondition survives the caller's writes outside the runtime's
  memory and the scratch stack, with RSP unchanged.
- `retOf_congr`: the return address of states with the same RSP and the same bytes there.
- `RtPre.of_push`, `RtPre.of_pushW`: the runtime's precondition after a push, and writes off the runtime.
- `df_then`: the direction flag kept along a run, where every step keeps it (`DfKept`).
- `rtStep_of_offRt`: a job's run that writes only bytes off the runtime's state keeps it and the
  workers' scratches (`RtStep` to `σ` and `lines`).
- `inRange_iff`: `InRange` as an interval of `toNat`s.
- `inRange_add`: the bytes from an address are in its range.
- `GotApart.mono`, `RtPre.gotApart_live`, `GotOffStack.gotApart`: no byte of the runtime's GOT slots in a part of a
  region apart from them, of a live heap block, or of the call's stack and return address.
- `BytesAt.of_same`, `bytesOf_congr`: bytes read where memory is the same.
- `walk_df`: a walk's leaves, the direction flag kept (`DfKept`).
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

/-- A byte not mapped any more was not mapped, or was one that may be unmapped. -/
theorem isNone_of_keptOff {R : BitVec 64 → Prop} {d d' : DataMem} (hk : KeptOff R d d') {p : BitVec 64}
    (h : (d'.get? p).isNone = true) : R p ∨ (d.get? p).isNone = true := by
  by_cases hr : R p
  · exact .inl hr
  cases hd : d.get? p with
  | none => exact .inr rfl
  | some _ => have := hk p hr (by rw [hd]; rfl); revert h this; cases d'.get? p <;> simp

/-- Memory kept is memory kept off any bytes. -/
theorem _root_.ProverAsm.Runtime.Kept.off {R : BitVec 64 → Prop} {d d' : DataMem} (h : Kept d d') : KeptOff R d d' :=
  fun p _ ↦ h p

theorem _root_.ProverAsm.Runtime.KeptOff.mono {R R' : BitVec 64 → Prop} {d d' : DataMem} (h : KeptOff R d d')
    (hR : ∀ p, R p → R' p) : KeptOff R' d d' := fun p hp ↦ h p fun h ↦ hp (hR p h)

/-- Memory kept off `R` across a step that unmaps only bytes `O`, each in `R` or not mapped at the start. -/
theorem _root_.ProverAsm.Runtime.KeptOff.step {R O : BitVec 64 → Prop} {d0 d d' : DataMem} (h : KeptOff R d0 d)
    (h' : KeptOff O d d') (hO : ∀ q, O q → R q ∨ (d0.get? q).isNone) : KeptOff R d0 d' := fun q hq hm ↦
  h' q (fun ho ↦ (hO q ho).elim hq fun hn ↦ by revert hn hm; cases d0.get? q <;> simp) (h q hq hm)

/-- Two runs in turn: what the second unmaps, the caller may unmap or it was no data memory at the start. -/
theorem _root_.ProverAsm.Runtime.KeptOff.trans_off {R O R' : BitVec 64 → Prop} {d0 d d' : DataMem} (h : KeptOff R d0 d)
    (h' : KeptOff O d d') (hR : ∀ q, R q → R' q) (hO : ∀ q, O q → R' q ∨ (d0.get? q).isNone) : KeptOff R' d0 d' :=
  (h.mono hR).step h' hO

theorem _root_.ProverAsm.Runtime.KeptOff.trans_kept {R : BitVec 64 → Prop} {d0 d d' : DataMem} (h : KeptOff R d0 d) (h' : Kept d d') :
    KeptOff R d0 d' := fun q hq hm ↦ h' q (h q hq hm)

/-- Bytes of `R` that are data memory at the end, if they were at the start, need not be among those that may be unmapped. -/
theorem _root_.ProverAsm.Runtime.KeptOff.shrink {R R' : BitVec 64 → Prop} {d d' : DataMem} (h : KeptOff R d d')
    (hs : ∀ q, R q → R' q ∨ ((d.get? q).isSome → (d'.get? q).isSome)) : KeptOff R' d d' := fun q hq hm ↦
  Classical.byContradiction fun hn ↦ hn (h q (fun hr ↦ (hs q hr).elim hq fun h' ↦ hn (h' hm)) hm)

theorem _root_.ProverAsm.Runtime.SavedOff.of {R : BitVec 64 → Prop} {m m' : MachineData}
    (hr : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) (hk : KeptOff R m.dmem m'.dmem) : SavedOff R m m' := ⟨hr, hk⟩

theorem _root_.ProverAsm.Runtime.SavedOff.regs {R : BitVec 64 → Prop} {m m' : MachineData} (h : SavedOff R m m') :
    ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r := h.1

theorem _root_.ProverAsm.Runtime.SavedOff.keep {R : BitVec 64 → Prop} {m m' : MachineData} (h : SavedOff R m m') :
    KeptOff R m.dmem m'.dmem := h.2

theorem _root_.ProverAsm.Runtime.SavedOff.mono {R R' : BitVec 64 → Prop} {m m' : MachineData} (h : SavedOff R m m')
    (hR : ∀ p, R p → R' p) : SavedOff R' m m' := ⟨h.1, h.2.mono hR⟩

/-- Data memory across a call that releases none of what it is given. -/
theorem _root_.ProverAsm.Runtime.RtPost.keepOff [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') : KeptOff σ.own m.dmem m'.dmem :=
  fun p hp ↦ h.1.2 p fun h ↦ h.elim hp False.elim

theorem _root_.ProverAsm.Runtime.SameThreads.trans {σ σ' σ'' : RtState} (h : SameThreads σ σ') (h' : SameThreads σ' σ'') :
    SameThreads σ σ'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem StackOk.mono {m : MachineData} {S S' : Nat} (h : StackOk m S) (hle : S' ≤ S) :
    StackOk m S' := by
  refine ⟨by have := h.1; omega, h.2.1, fun i hi ↦ ?_⟩
  have := h.2.2 (S - S' + i) (by omega)
  have hS := h.1
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - S' + i) =
    rspOf m - BitVec.ofNat 64 S' + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (rspOf m).isLt
      omega] at this

/-- `p - (rsp - S)` is `p - (rsp - S')` and `S - S'`. -/
theorem scratch_off {m : MachineData} {S S' : Nat} {p : BitVec 64} (hs : StackOk m S)
    (hle : S' ≤ S) :
    (p - (rspOf m - BitVec.ofNat 64 S)).toNat =
      ((p - (rspOf m - BitVec.ofNat 64 S')).toNat + (S - S')) % 2 ^ 64 := by
  have := hs.1
  have := (rspOf m).isLt
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The scratch stack of `S'` bytes is in that of `S ≥ S'`. -/
theorem scratch_mono {m : MachineData} {S S' : Nat} {p : BitVec 64} (hs : StackOk m S)
    (hle : S' ≤ S) (h : scratch m S' p) : scratch m S p := by
  unfold scratch InRange at h ⊢
  rw [scratch_off hs hle]
  have := hs.1
  omega

/-- The scratch stack and return address of `S'` bytes are in those of `S ≥ S'`. -/
theorem scratchRet_mono {m : MachineData} {S S' : Nat} {p : BitVec 64} (hs : StackOk m S)
    (hle : S' ≤ S) (h : scratchRet m S' p) : scratchRet m S p := by
  unfold scratchRet InRange at h ⊢
  rw [scratch_off hs hle]
  have := hs.1
  have := hs.2.1
  omega

/-- `StackOk.of_same` for a run that states what it keeps with `rtRel R`: no byte of the stack is in `R`. -/
theorem StackOk.of_same_rt {m m' : MachineData} {S : Nat} {R : BitVec 64 → Prop} (h : StackOk m S)
    (hr : rspOf m' = rspOf m) (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel R) m.dmem m'.dmem)
    (hR : ∀ i < S + 8, ¬R (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i)) : StackOk m' S := by
  rw [StackOk, hr]
  exact ⟨h.1, h.2.1, fun i hi ↦ hk.getRt (hR i hi) (h.2.2 i hi)⟩

/-- The stack of a state with the same RSP whose memory keeps the mapped bytes. -/
theorem StackOk.of_same {m m' : MachineData} {S : Nat} (h : StackOk m S)
    (hr : rspOf m' = rspOf m) (hk : Kept m.dmem m'.dmem) : StackOk m' S :=
  StackOk.of_same_rt h hr (Kept.toRel hk) (R := fun _ ↦ False) fun _ _ h ↦ h

/-- The scratch stack depends only on RSP. -/
theorem scratch_congr {m m' : MachineData} {S : Nat} (hr : rspOf m' = rspOf m) :
    scratch m' S = scratch m S := by
  unfold scratch
  rw [hr]

/-- `LiveApart.of_kept` for a run that states what it keeps with `rtRel R`: no byte of a live block is in `R`. -/
theorem LiveApart.of_kept_rt {σ : RtState} {d d' : DataMem} {R : BitVec 64 → Prop} (h : LiveApart σ d)
    (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel R) d d')
    (hR : ∀ b ∈ σ.live, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i)) : LiveApart σ d' :=
  ⟨h.1, h.2.1, fun b hb ↦ ⟨fun i hi ↦ hk.getRt (hR b hb i hi) ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

/-- The live blocks stay mapped where memory keeps the mapped bytes. -/
theorem LiveApart.of_kept {σ : RtState} {d d' : DataMem} (h : LiveApart σ d) (hk : Kept d d') :
    LiveApart σ d' :=
  LiveApart.of_kept_rt h (R := fun _ ↦ False) (Kept.toRel hk) fun _ _ _ _ h ↦ h

/-- The runtime's GOT slots survive a change of memory that keeps mapped memory mapped and writes
none of their bytes. -/
theorem GotSlots.of_sameOutside [Kraken.Labels] {σ : RtState} {d d' : DataMem} {W : BitVec 64 → Prop}
    (h : GotSlots σ d) (hw : SameOutside d d' W)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : GotSlots σ d' :=
  ⟨fun l hl ↦ ⟨WordAt.of_agree (h.1 l hl).1 fun i hi ↦ hw _ (hgot l hl i hi), (h.1 l hl).2⟩, h.2⟩

/-- **The runtime's precondition after the caller's writes**: RSP unchanged, the mapped bytes
kept, and memory changed only at bytes `W` that the runtime does not own, none of its GOT slots. -/
theorem RtPre.of_same_rt [Kraken.Labels] {R : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    {W : BitVec 64 → Prop} (h : RtPre rt S σ m) (hr : rspOf m' = rspOf m)
    (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel R) m.dmem m'.dmem)
    (hRs : ∀ i < S + 8, ¬R (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i))
    (hRl : ∀ b ∈ σ.live, ∀ i < b.2, ¬R (b.1 + BitVec.ofNat 64 i)) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtPre rt S σ m' :=
  ⟨StackOk.of_same_rt h.1 hr hk hRs, rt.inv_frame σ _ _ h.2.1 fun p hp ↦ hw p fun hW ↦ hown p hW hp,
    LiveApart.of_kept_rt h.2.2.1 hk hRl,
    fun p hp ↦ h.2.2.2.1 p (by unfold scratchRet at hp ⊢; rwa [hr] at hp),
    GotSlots.of_sameOutside h.2.2.2.2.1 hw hgot,
    fun l hl i hi hp ↦ h.2.2.2.2.2 l hl i hi (by unfold scratchRet at hp ⊢; rwa [hr] at hp)⟩

/-- **The runtime's precondition after the caller's writes**: RSP unchanged, the mapped bytes
kept, and memory changed only at bytes `W` that the runtime does not own, none of its GOT slots. -/
theorem RtPre.of_same [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    {W : BitVec 64 → Prop} (h : RtPre rt S σ m) (hr : rspOf m' = rspOf m)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtPre rt S σ m' :=
  RtPre.of_same_rt h (R := fun _ ↦ False) hr (Kept.toRel hk) (fun _ _ h ↦ h) (fun _ _ _ _ h ↦ h) hw hown hgot

/-- **The runtime's precondition after a push and writes `W`**: RSP `j` bytes lower, the mapped bytes
kept, and memory changed only in the `j` bytes below the old RSP, the old scratch stack's top, and in `W`,
none of the runtime's and apart from its GOT slots. -/
theorem RtPre.of_pushW_rt [Kraken.Labels] {rt : Runtime} {S j : Nat} {σ : RtState} {m m' : MachineData}
    {W : BitVec 64 → Prop} (h : RtPre rt (S + j) σ m) (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j)
    (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ.own) m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem (fun q ↦ InRange (rspOf m - BitVec.ofNat 64 j) j q ∨ W q))
    (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    RtPre rt S σ m' := by
  obtain ⟨⟨hS, hr8, hmap⟩, hinv, hla, hsc, hgs, hgo⟩ := h
  unfold scratchRet at hsc
  -- The bytes below the old RSP and the new call's stack are inside the old call's stack.
  have hin : ∀ q, InRange (rspOf m - BitVec.ofNat 64 j) j q →
      InRange (rspOf m - BitVec.ofNat 64 (S + j)) (S + j + 8) q := fun q hq ↦ by
    clear hinv hla hsc hw hmap hk hgs hgo hown hgot
    generalize rspOf m = r at *
    unfold InRange at hq ⊢
    bv_omega
  have hnew : ∀ q, scratchRet m' S q → InRange (rspOf m - BitVec.ofNat 64 (S + j)) (S + j + 8) q :=
    fun q hp ↦ by
      unfold scratchRet at hp
      rw [hr] at hp
      unfold InRange at hp ⊢
      rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm j S] at hp
      omega
  refine ⟨?_, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun hW ↦ hW.elim (fun hW ↦ hsc p (hin p hW) hp)
      fun hW ↦ hown p hW hp,
    hla.kept_rt hk, fun p hp ↦ hsc p (hnew p hp),
    GotSlots.of_sameOutside hgs hw fun l hl i hi hW ↦ hW.elim (fun hW ↦ hgo l hl i hi (hin _ hW))
      (hgot l hl i hi),
    fun l hl i hi hp ↦ hgo l hl i hi (hnew _ hp)⟩
  have hoff : ∀ i < S + 8, ¬ σ.own (rspOf m - BitVec.ofNat 64 (S + j) + BitVec.ofNat 64 i) := fun i hi ↦
    hsc _ (by
      rw [InRange, show ∀ a b : BitVec 64, a + b - a = b from fun a b ↦ by bv_omega, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
  rw [StackOk, hr]
  clear hinv hla hsc hw hgs hgo hin hnew hown hgot
  generalize rspOf m = r at *
  have hj : (r - BitVec.ofNat 64 j).toNat = r.toNat - j := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, by omega, fun i hi ↦ ?_⟩
  have := hk.getRt (hoff i hi) (hmap i (by omega))
  rwa [show r - BitVec.ofNat 64 (S + j) + BitVec.ofNat 64 i =
    r - BitVec.ofNat 64 j - BitVec.ofNat 64 S + BitVec.ofNat 64 i by
      rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm j S]] at this

/-- `RtPre.of_pushW_rt` where all data memory is kept. -/
theorem RtPre.of_pushW [Kraken.Labels] {rt : Runtime} {S j : Nat} {σ : RtState} {m m' : MachineData}
    {W : BitVec 64 → Prop} (h : RtPre rt (S + j) σ m) (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j)
    (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem (fun q ↦ InRange (rspOf m - BitVec.ofNat 64 j) j q ∨ W q))
    (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    RtPre rt S σ m' :=
  RtPre.of_pushW_rt h hr (Kept.toRel hk) hw hown hgot

/-- **The runtime's precondition after a push**: RSP `j` bytes lower, the mapped bytes kept, and
memory changed only in the `j` bytes below the old RSP, the old scratch stack's top. -/
theorem RtPre.of_push [Kraken.Labels] {rt : Runtime} {S j : Nat} {σ : RtState} {m m' : MachineData}
    (h : RtPre rt (S + j) σ m) (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j)
    (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem (InRange (rspOf m - BitVec.ofNat 64 j) j)) :
    RtPre rt S σ m' :=
  RtPre.of_pushW (W := fun _ ↦ False) h hr hk (fun p hp ↦ hw p fun h ↦ hp (.inl h)) (fun _ h ↦ h.elim)
    fun _ _ _ _ h ↦ h

/-- `RtPre.of_push` in a function that states what it keeps with `rtRel`. -/
theorem RtPre.of_push_rt [Kraken.Labels] {rt : Runtime} {S j : Nat} {σ : RtState} {m m' : MachineData}
    (h : RtPre rt (S + j) σ m) (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j)
    (hk : KeptRel (NativeRustcX64.Sym.Cfg.rtRel σ.own) m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem (InRange (rspOf m - BitVec.ofNat 64 j) j)) :
    RtPre rt S σ m' :=
  RtPre.of_pushW_rt (W := fun _ ↦ False) h hr hk (fun p hp ↦ hw p fun h ↦ hp (.inl h)) (fun _ h ↦ h.elim)
    fun _ _ _ _ h ↦ h

/-- **A call through a procedure linkage table entry**: `l@PLT` jumps through `l`'s GOT slot
(`PltJmp`), which the runtime's precondition holds (`GotSlots`, `l` among `runtimeSyms`), so `l`'s
contract is the stub's. -/
theorem Spec.plt [Host] {l : Label} (hplt : PltJmp l) (hl : l ∈ runtimeSyms) {rt : Runtime}
    {S : Nat} {σ : RtState} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec (Kraken.label! l) P Q) (hP : ∀ m, P m → RtPre rt S σ m) :
    Spec (Kraken.label! (l ++ "@PLT")) P Q := fun m hm ↦
  (hplt m ((hP m hm).2.2.2.2.1.1 l hl).1).bind fun _ e ↦ e ▸ h m hm

/-- `__tls_get_addr`'s contract at its procedure linkage table entry, which the prover calls
(`callq __tls_get_addr@PLT`), with the hole left alone (`HoleKept`). -/
theorem TlsGetAddrSpec.plt [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S tb) (hplt : PltJmp "__tls_get_addr") (σ : RtState) :
    Spec (Kraken.label! "__tls_get_addr@PLT")
      (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧
        m.df = false)
      (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
        reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧
        m'.df = false) :=
  Spec.plt hplt (by decide) (htls σ) fun _ h ↦ h.1

/-- **The direction flag along a run**: where every step keeps it, a run's continuation may assume
the flag as at the run's start. -/
theorem df_then [Host] (hk : DfKept) {Q R : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) Q s)
    (cont : ∀ st, Q st → st.data.df = s.data.df → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R s :=
  Eventually.bind (h.dfKept hk) fun st hq ↦ cont st hq.1 hq.2

/-- **A job's run keeps the runtime's state**: from the runtime's state `σ` and the workers'
scratches `lines` in place, a run that keeps mapped memory mapped and writes only bytes `W` off
them (`OffRt`) leaves both as they were (`RtStep` to `σ` and `lines`). -/
theorem rtStep_of_offRt [Kraken.Labels] {rt : Runtime} {T off : Nat} {tbs : Nat → BitVec 64}
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m m' : MachineData} {W : BitVec 64 → Prop}
    (hrt : RtAt rt σ m.dmem) (htls : TlsScratch σ T tbs off lines m.dmem)
    (hk : Kept m.dmem m'.dmem) (hW : SameOutside m.dmem m'.dmem W)
    (hoff : ∀ p, W p → OffRt σ T tbs off lines p) : RtStep rt T tbs off σ lines σ lines m m' := by
  have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ by simp [InRange]
  exact ⟨⟨rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hW p fun h ↦ (hoff p h).1 hp,
    LiveApart.of_kept hrt.2.1 hk,
    GotSlots.of_sameOutside hrt.2.2 hW fun l hl i hi h ↦ (hoff _ h).2.1 l hl i hi (hin1 _)⟩,
    fun i hi ↦ ⟨(htls i hi).1.of_sameOutside hk hW fun j hj _ h ↦ (hoff _ h).2.2 i hi
      (Or.inl (by
        rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        simp only [scratchCellBytes] at hj ⊢
        omega)), (htls i hi).2.1, (htls i hi).2.2.1, (htls i hi).2.2.2.1, (htls i hi).2.2.2.2.1,
      fun p hp ↦ ((htls i hi).2.2.2.2.2.1 p hp).imp_left (hk p), (htls i hi).2.2.2.2.2.2⟩,
    fun i hi _ hp ↦ Or.inr (Or.inr ⟨i, hi, hp⟩), fun b hb _ ↦ hb, fun p hp ↦ Or.inl hp,
    fun _ hb hn ↦ absurd hb hn, rfl, rfl⟩

/-- A byte in `n` mapped bytes from `a` is data memory. -/
theorem Mapped.get_of_inRange {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  have := h (p - a).toNat hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- A part of a region apart from the runtime's GOT slots is apart from them. -/
theorem GotApart.mono [Kraken.Labels] {a b : BitVec 64} {n k : Nat} (h : GotApart a n)
    (hsub : ∀ p, InRange b k p → InRange a n p) : GotApart b k :=
  fun l hl i hi hp ↦ h l hl i hi (hsub _ hp)

/-- **A part of a live heap block holds no byte of the runtime's GOT slots**: the runtime's
precondition keeps every live block apart from them (`GotSlots`). -/
theorem RtPre.gotApart_live [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}
    (h : RtPre rt S σ m) {blk : BitVec 64 × Nat} (hb : blk ∈ σ.live) {a : BitVec 64} {n : Nat}
    (hsub : ∀ p, InRange a n p → InRange blk.1 blk.2 p) : GotApart a n :=
  GotApart.mono (h.2.2.2.2.1.2.1 blk hb) hsub

/-- **A part of the call's stack holds no byte of the runtime's GOT slots**: the `S` bytes below
RSP and the return address are apart from them (`GotOffStack`). -/
theorem GotOffStack.gotApart [Kraken.Labels] {m : MachineData} {S : Nat} (h : GotOffStack m S)
    {a : BitVec 64} {n : Nat} (hsub : ∀ p, InRange a n p → scratchRet m S p) : GotApart a n :=
  fun l hl i hi hp ↦ h l hl i hi (hsub _ hp)

/-- The return address of states with the same RSP and the same bytes there. -/
theorem retOf_congr {m m' : MachineData} (hr : rspOf m' = rspOf m)
    (h : ∀ j < 8, m'.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j)) : retOf m' = retOf m := by
  unfold retOf
  rw [hr, loadInt_congr h]

/-- Bytes kept where memory is the same. -/
theorem BytesAt.of_same {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (hs i hi).trans (h i hi)

/-- `bytesOf` reads only its bytes. -/
theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (hs : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' a n = NativeRustcX64.bytesOf d a n := by
  unfold NativeRustcX64.bytesOf
  exact List.map_congr_left fun i hi ↦ by rw [hs i (List.mem_range.mp hi)]

/-- `InRange` on addresses that do not wrap around, as an interval of `toNat`s. -/
theorem inRange_iff {a q : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 2 ^ 64) :
    InRange a n q ↔ a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := a.isLt
  constructor <;> intro h' <;> omega

/-- The bytes `[a, a + n)` are all of `InRange a n`'s. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hn : n < 2 ^ 64) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

end

end ProverX64V3Clmul.Runtime

namespace ProverX64V3Clmul

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_df [Host] {k : Nat} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    (hp : Placed code k) (hdk : DfKept) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match env S st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  ((walk_cases hp hw hwf hret hpc hm (R := fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st')
    fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h⟩).dfKept hdk).mono fun _ ⟨⟨lf, hlf, h⟩, hdf⟩ ↦
      ⟨lf, hlf, h, hdf⟩

end

end ProverX64V3Clmul
