module

public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public meta import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockBox
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockBox

/-!
# The drop of a `Box<SkipBlock>` (x86-64)

`core::ptr::drop_glue::<Box<keccak_gkr::skip_clmul::SkipBlock>>`, ingested as
`ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockBox`: the drop of the `SkipBlock` at RDI
(`DropSkipBlock`), its third `free` a call rather than a tail call, then the tail call of `free`
on the box itself:

- `b0` to `b4` as in `DropSkipBlock`; `b5`: `free` of the third buffer; `b6`: `mov %rbx, %rdi`,
  `pop %rbx`, `jmp *free`.

`drop_box_spec` proves the whole function under `FreeSpec`, from `DropSkipBlock`'s steps
(`test_step`, `call_step`, `tail_free`): it returns with the runtime's `RtPostFree` for a stack budget
of `S + 16` bytes, the vectors' buffers with a nonzero capacity and the box's `nBox` bytes given
back and no longer live.
-/

namespace ProverX64V3Clmul.KeccakGkr.DropBox

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockBox ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock
open NativeRustcX64.Sym.Cfg (RtPostFree)

@[expose] public section

/-- The drop's precondition: the `SkipBlock`'s (`DropPre`), the box a live block of `nBox` bytes at
RDI, off the stack and the return address, other than the vectors' buffers. -/
def BoxPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v1 v2 v3 : VecBuf) (nBox : Nat)
    (m : MachineData) : Prop :=
  DropPre rt S σ v1 v2 v3 m ∧ (reg m .rdi, nBox) ∈ σ.live ∧
    (∀ i < nBox, ¬ scratchRet m (S + 16) (reg m .rdi + BitVec.ofNat 64 i)) ∧
    (v1.cap ≠ 0 → v1.buf ≠ reg m .rdi) ∧ (v2.cap ≠ 0 → v2.buf ≠ reg m .rdi) ∧
    (v3.cap ≠ 0 → v3.buf ≠ reg m .rdi)

/-- The drop's postcondition: the runtime's `RtPostFree` with the buffers and the box given back, and
the live blocks without them. -/
def BoxPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v1 v2 v3 : VecBuf) (nBox : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPostFree rt (S + 16) σ σ' (fun a ↦ Gall v1 v2 v3 a ∨ InRange (reg m .rdi) nBox a) m m' ∧
    σ'.live = (v3.freed (v2.freed (v1.freed σ.live))).erase (reg m .rdi, nBox) ∧ m'.df = false

end

set_option Elab.async false

sym_part p0 := exec b0 entryS
sym_part p1 := exec b1 midS
sym_part p2 := exec b2 midS
sym_part p3 := exec b3 midS
sym_part p4 := exec b4 midS
sym_part p5 := exec b5 midS
sym_part p6 := exec b6 midS

public section

theorem p0_exit : p0.exit = .cond (capZero 0) label_2 := by decide +kernel
theorem p0_mem : p0.out.mem = [⟨0, 8, 8, .reg .rbx⟩] := by decide +kernel
theorem p0_regs : p0.out.reg .rsp = some (.ptr 0 8) ∧ p0.out.reg .rbx = some (.ptr 1 (-30016)) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p0.out.reg r = some (.reg r) := by decide +kernel

theorem p1_exit : p1.exit = .call "free" := by decide +kernel
theorem p1_mem : p1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p1_regs : p1.out.reg .rsp = some (.ptr 0 0) ∧ p1.out.reg .rdi = some (.load 1 8 8) :=
  by decide +kernel
theorem p1_keeps : keeps midS p1.out = true := by decide +kernel

theorem p2_exit : p2.exit = .cond (capZero 24) label_4 := by decide +kernel
theorem p2_mem : p2.out.mem = [] := by decide +kernel
theorem p2_rsp : p2.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p2_keeps : keeps midS p2.out = true := by decide +kernel

theorem p3_exit : p3.exit = .call "free" := by decide +kernel
theorem p3_mem : p3.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p3_regs : p3.out.reg .rsp = some (.ptr 0 0) ∧ p3.out.reg .rdi = some (.load 1 32 8) :=
  by decide +kernel
theorem p3_keeps : keeps midS p3.out = true := by decide +kernel

theorem p4_exit : p4.exit = .cond (capZero 48) label_6 := by decide +kernel
theorem p4_mem : p4.out.mem = [] := by decide +kernel
theorem p4_rsp : p4.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p4_keeps : keeps midS p4.out = true := by decide +kernel

theorem p5_exit : p5.exit = .call "free" := by decide +kernel
theorem p5_mem : p5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p5_regs : p5.out.reg .rsp = some (.ptr 0 0) ∧ p5.out.reg .rdi = some (.load 1 56 8) :=
  by decide +kernel
theorem p5_keeps : keeps midS p5.out = true := by decide +kernel

theorem p6_exit : p6.exit = .jump "free" := by decide +kernel
theorem p6_mem : p6.out.mem = [] := by decide +kernel
theorem p6_regs : p6.out.reg .rsp = some (.ptr 0 ((16 + 0 : Nat) : Int)) ∧
    p6.out.reg .rdi = some (.ptr 1 (-30016)) ∧ p6.out.reg .rbx = some (.load 0 8 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p6.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b4Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b6Offset := by decide +kernel

section
variable [Host] {k : Nat} {m0 mp : MachineData} {S : Nat} {rt : Runtime} {σ0 : RtState}
  {v1 v2 v3 : VecBuf} {nBox : Nat}

/-- The drop's end: back at the entry's return address, RSP 8 above, `BoxPost`. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (v1 v2 v3 : VecBuf) (nBox : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ BoxPost rt S σ0 v1 v2 v3 nBox m0 st.data

/-- The live blocks before the box's `free`. -/
abbrev live3 (σ0 : RtState) (v1 v2 v3 : VecBuf) : List (BitVec 64 × Nat) :=
  v3.freed (v2.freed (v1.freed σ0.live))

/-- **The box's `free`**, at `b6`: the tail call of `free` on the box. -/
theorem phase4 (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset))
    (M : Mid rt S σ0 m0 mp (Gall v1 v2 v3) (live3 σ0 v1 v2 v3) st)
    (hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a) (hlb : (reg m0 .rdi, nBox) ∈ live3 σ0 v1 v2 v3)
    (hbo : ∀ i < nBox, ¬ scratchRet m0 (S + 16) (reg m0 .rdi + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (Done rt S σ0 v1 v2 v3 nBox m0) st := by
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hm := M.match C P hG 0
  have hwf := Mid.wf C (M.kept P) (st := st) hG 0
  obtain ⟨σ', hf, hl⟩ := M.frame0 C P
  refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st.data 0) p6.out st'.data ∧
      PcOk (midEnv m0 st.data 0) p6.exit (Host.addrOf (k + b6Offset + b6.length)) st') hk6 p6.run
    hwf (fun _ h ↦ by rw [p6_exit] at h; cases h) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st6 ⟨hm6, hpc6⟩ hdf6 ↦ ?_
  rw [p6_exit] at hpc6
  obtain ⟨hrsp6, hrdi6, hrbx6, hkr6⟩ := p6_regs
  have hd6 : st6.data.dmem = st.data.dmem := hm6.dmem_eq hwf p6_mem
  have ersp : rspOf st6.data = rspOf m0 := by
    show st6.data.regs.get64 .rsp = _
    rw [hm6.regs .rsp _ hrsp6]
    exact (frame_rsp (rest := [(hdrOf m0, 72), (gotAddr "free", 8)]) 16 0).trans (BitVec.add_zero _)
  have erdi : reg st6.data .rdi = reg m0 .rdi := by
    show st6.data.regs.get64 .rdi = _
    rw [hm6.regs .rdi _ hrdi6]
    exact ofInt_neg _
  have hsv6 : ∀ r, calleeSaved r = true → st6.data.regs.get64 r = m0.regs.get64 r := by
    intro r hr
    by_cases hrb : r = .rbx
    · subst hrb
      rw [hm6.regs .rbx _ hrbx6]
      exact rbx_restored C P M hG
    · rw [hm6.regs r _ (hkr6 r (calleeSaved_other hr hrb))]
      exact M.regs r hr hrb
  refine Eventually.mono (tail_free C hfree hpc6 ersp hsv6 (hdf6.trans M.df) (hf.congr hd6)
    (fun p h ↦ (hG p h).1) (retOf_congr ersp fun j hj ↦ by rw [hd6]; exact M.ret C P hG hj)
    (n := nBox) (by rw [erdi, hl]; exact hlb) (by rw [erdi]; exact hbo)) fun st7 ⟨h1, h2, σ'', hpost, hl7, hdf7⟩ ↦
    ⟨h1, h2, σ'', ?_, by rw [hl7, erdi, hl], hdf7⟩
  rwa [erdi] at hpost

/-- **The last test**, at `b4`: the third buffer freed (`b5`) unless its capacity is zero, then
`phase4`. -/
theorem phase3 (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv3 : VecOk σ0 m0 S v3 48) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset))
    (M : Mid rt S σ0 m0 mp (Gall v1 v2 v3) (v2.freed (v1.freed σ0.live)) st)
    (hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a)
    (hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ0.live))
    (hlb : (reg m0 .rdi, nBox) ∈ live3 σ0 v1 v2 v3)
    (hbo : ∀ i < nBox, ¬ scratchRet m0 (S + 16) (reg m0 .rdi + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (Done rt S σ0 v1 v2 v3 nBox m0) st := by
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (test_step C P hdk hk4 (p4_exit ▸ p4.run) p4_mem p4_rsp p4_keeps (by decide)
    hv3.1 hpc M hG) fun st4 ⟨hbr, M4⟩ ↦ ?_
  rcases hbr with ⟨hc, hpc4⟩ | ⟨hc, hpc4⟩
  · rw [hp.label label_6_at, label_6_eq] at hpc4
    exact phase4 hp hdk hfree C P hpc4 (M4.weaken (fun _ h ↦ h) (freed_zero hc _)) hG hlb hbo
  · rw [Nat.add_assoc, b4_next] at hpc4
    have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine Eventually.bind (call_step C P hdk hfree hk5 (p5_exit ▸ p5.run) p5_mem p5_regs.1
      p5_regs.2 p5_keeps (by decide) hv3.2.1 hc (hl3 hc) (C.pre.2.2.1.2.2 _ (hv3.2.2 hc).1).2.1
      (hv3.2.2 hc).2.2 hpc4 M4 hG) fun st5 ⟨hpc5, M5⟩ ↦ ?_
    rw [Nat.add_assoc, b5_next] at hpc5
    exact phase4 hp hdk hfree C P hpc5
      (M5.weaken (fun _ h ↦ h.elim id fun h ↦ .inr (.inr h)) rfl) hG hlb hbo

/-- **The second test**, at `b2`. -/
theorem phase2 (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv2 : VecOk σ0 m0 S v2 24) (hv3 : VecOk σ0 m0 S v3 48)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset))
    (M : Mid rt S σ0 m0 mp (Gall v1 v2 v3) (v1.freed σ0.live) st)
    (hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a)
    (hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ0.live)
    (hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ0.live))
    (hlb : (reg m0 .rdi, nBox) ∈ live3 σ0 v1 v2 v3)
    (hbo : ∀ i < nBox, ¬ scratchRet m0 (S + 16) (reg m0 .rdi + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (Done rt S σ0 v1 v2 v3 nBox m0) st := by
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (test_step C P hdk hk2 (p2_exit ▸ p2.run) p2_mem p2_rsp p2_keeps (by decide)
    hv2.1 hpc M hG) fun st2 ⟨hbr, M2⟩ ↦ ?_
  rcases hbr with ⟨hc, hpc2⟩ | ⟨hc, hpc2⟩
  · rw [hp.label label_4_at, label_4_eq] at hpc2
    exact phase3 hp hdk hfree C P hv3 hpc2 (M2.weaken (fun _ h ↦ h) (freed_zero hc _)) hG hl3 hlb hbo
  · rw [Nat.add_assoc, b2_next] at hpc2
    have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine Eventually.bind (call_step C P hdk hfree hk3 (p3_exit ▸ p3.run) p3_mem p3_regs.1
      p3_regs.2 p3_keeps (by decide) hv2.2.1 hc (hl2 hc) (C.pre.2.2.1.2.2 _ (hv2.2.2 hc).1).2.1
      (hv2.2.2 hc).2.2 hpc2 M2 hG) fun st3 ⟨hpc3, M3⟩ ↦ ?_
    rw [Nat.add_assoc, b3_next] at hpc3
    exact phase3 hp hdk hfree C P hv3 hpc3
      (M3.weaken (fun _ h ↦ h.elim id fun h ↦ .inr (.inl h)) rfl) hG hl3 hlb hbo

/-- **The first call**, at `b1`. -/
theorem phase1 (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (C : Ctx rt S σ0 m0)
    (P : Pushed rt S σ0 m0 mp) (hv1 : VecOk σ0 m0 S v1 0) (hv2 : VecOk σ0 m0 S v2 24)
    (hv3 : VecOk σ0 m0 S v3 48) (hc : v1.cap ≠ 0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (M : Mid rt S σ0 m0 mp (Gall v1 v2 v3) σ0.live st)
    (hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a)
    (hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ0.live)
    (hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ0.live))
    (hlb : (reg m0 .rdi, nBox) ∈ live3 σ0 v1 v2 v3)
    (hbo : ∀ i < nBox, ¬ scratchRet m0 (S + 16) (reg m0 .rdi + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (Done rt S σ0 v1 v2 v3 nBox m0) st := by
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (call_step C P hdk hfree hk1 (p1_exit ▸ p1.run) p1_mem p1_regs.1
    p1_regs.2 p1_keeps (by decide) hv1.2.1 hc (hv1.2.2 hc).1 (C.pre.2.2.1.2.2 _ (hv1.2.2 hc).1).2.1
      (hv1.2.2 hc).2.2 hpc M hG) fun st1 ⟨hpc1, M1⟩ ↦ ?_
  rw [Nat.add_assoc, b1_next] at hpc1
  exact phase2 hp hdk hfree C P hv2 hv3 hpc1 (M1.weaken (fun _ h ↦ h.elim id .inl) rfl) hG hl2 hl3
    hlb hbo

/-- **The drop of a `Box<SkipBlock>` meets its contract**, using `free`'s (`FreeSpec`). -/
theorem drop_box_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (σ : RtState) :
    Spec (Kraken.label! entryLabel) (BoxPre rt S σ v1 v2 v3 nBox) (BoxPost rt S σ v1 v2 v3 nBox) := by
  intro m0 ⟨⟨hpre, hdf, hm, hnw, hap, hown, hgot, hv1, hv2, hv3, h12, h13, h23⟩, hbox, hbo, hb1, hb2, hb3⟩
  have C : Ctx rt S σ m0 := ⟨hpre, hm, hnw, hap, hown, hgot⟩
  have hG : ∀ a, Gall v1 v2 v3 a → Off m0 S a := fun a h ↦
    h.elim (vec_off C hv1) fun h ↦ h.elim (vec_off C hv2) (vec_off C hv3)
  have hl2 : v2.cap ≠ 0 → (v2.buf, v2.n) ∈ v1.freed σ.live := fun hc ↦
    mem_freed (hv2.2.2 hc).1 fun hc1 ↦ pair_ne (h12 hc1 hc).symm
  have hl3 : v3.cap ≠ 0 → (v3.buf, v3.n) ∈ v2.freed (v1.freed σ.live) := fun hc ↦
    mem_freed (mem_freed (hv3.2.2 hc).1 fun hc1 ↦ pair_ne (h13 hc1 hc).symm)
      fun hc2 ↦ pair_ne (h23 hc2 hc).symm
  have hlb : (reg m0 .rdi, nBox) ∈ live3 σ v1 v2 v3 :=
    mem_freed (mem_freed (mem_freed hbox fun hc ↦ pair_ne (hb1 hc).symm)
      fun hc ↦ pair_ne (hb2 hc).symm) fun hc ↦ pair_ne (hb3 hc).symm
  rw [hp.label entry_at, entry_eq]
  have hwf := Mid.wf C (G := fun _ ↦ False) (st := ⟨m0, Host.addrOf k⟩) (fun _ _ h ↦ h) (fun _ h ↦ h.elim) 0
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (midEnv m0 m0 0) p0.out st.data ∧
      PcOk (midEnv m0 m0 0) p0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 p0.run hwf
    (fun _ h ↦ by rw [p0_exit] at h; cases h) (match_entry C) fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [p0_exit] at hpc1
  obtain ⟨hrsp0, hrbx0, hkr0⟩ := p0_regs
  obtain ⟨P, M⟩ := pushed_of (G := Gall v1 v2 v3) C hwf hm1 p0_mem hrsp0 hrbx0 hkr0 (hdf1.trans hdf)
  have hcap : (capZero 0).eval (midEnv m0 m0 0) = (v1.cap == 0) := by
    simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64,
      KeccakF.load_of_wordAt (env := midEnv m0 m0 0) (r := 1) (off := 0) hv1.1]
    rfl
  simp only [PcOk, hcap] at hpc1
  by_cases hc : v1.cap = 0
  · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_2_at, label_2_eq] at hpc1
    exact phase2 hp hdk hfree C P hv2 hv3 hpc1 (M.weaken (fun _ h ↦ h) (freed_zero hc _)) hG hl2 hl3
      hlb hbo
  · simp only [beq_iff_eq, hc, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b0_next] at hpc1
    exact phase1 hp hdk hfree C P hv1 hv2 hv3 hc hpc1 M hG hl2 hl3 hlb hbo

end

end

/-- info: 'ProverX64V3Clmul.KeccakGkr.DropBox.drop_box_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drop_box_spec

end ProverX64V3Clmul.KeccakGkr.DropBox
