module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Prologue
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.Prologue
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# `PolyEval::new` from `powers`' return to the chunks

**`from_b1`**: from `b1`, `In` past `powers`, the machine stops at `handle_error` (a size past
`isize::MAX`, a failed `malloc`), or reaches the end `b19` with no table (`n_bytes = 0`, `Ed`), or
the first chunk at `b12` with the tables' buffer allocated (`AtC` at chunk `0`).

- `b1`: the size check of `powers`' length `8 n`; `b2`, `b3`: `handle_error`.
- `b5`: `out` saved at offset 152; `n = 0`: `b10`, the dangling buffer `8`, to `b19`.
- `b6`: `malloc(6144 n)` (`MallocSpec`); `b7`: its pointer and the count saved, `b22` on failure;
  `b8`, `b11`: the loop's start.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.Powers ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.PolyEvalNew

set_option Elab.async false

@[expose] public section

/-- **The tables below chunk `c`** at `buf`: table `k`'s entry `b` the model's. -/
def Tabs (s : F192) (m0 : MachineData) (buf : BitVec 64) (c : Nat) (d : DataMem) : Prop :=
  ∀ k < c, ∀ b < 256, ∃ e : F192, F192At d (buf + BitVec.ofNat 64 (6144 * k + 24 * b)) e ∧
    e.toE = ProverAsm.Model.KeccakGkr.Clmul.PolyEval.new s.toE (nOf m0) k b

/-- **The tables' buffer**: `6144 n` bytes, live before `powers`' buffer, handed out by `malloc`
(`Fresh`). -/
def BufOk (σ : RtState) (m0 : MachineData) (pbuf buf : BitVec 64) (σc : RtState) : Prop :=
  σc.live = (buf, 6144 * nOf m0) :: (pbuf, 192 * nOf m0) :: σ.live ∧
    ∀ i < 6144 * nOf m0, Fresh σ m0 (buf + BitVec.ofNat 64 i)

/-- **At chunk `c`** (`b12`): RAX `c`, RBX the table's address, R14 `n`; the frame's words: the
powers' pointer (16), the tables' pointer (24) and capacity (32), `out` (152), the count (160). -/
structure AtC [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192) (m0 : MachineData)
    (pbuf : BitVec 64) (σc : RtState) (buf : BitVec 64) (c : Nat) (d : MachineData) : Prop where
  I : In rt S σ s m0 pbuf σc d
  rax : reg d .rax = BitVec.ofNat 64 c
  rbx : reg d .rbx = fw m0 400
  r14 : reg d .r14 = reg m0 .rdx
  w16 : KeccakF.WordAt d.dmem (fw m0 16) pbuf
  w24 : KeccakF.WordAt d.dmem (fw m0 24) buf
  w32 : KeccakF.WordAt d.dmem (fw m0 32) (reg m0 .rdx)
  w152 : KeccakF.WordAt d.dmem (fw m0 152) (reg m0 .rdi)
  w160 : KeccakF.WordAt d.dmem (fw m0 160) (reg m0 .rdx)
  tabs : Tabs s m0 buf c d.dmem
  buf : BufOk σ m0 pbuf buf σc
  lt : c < nOf m0

/-- **At the end** (`b19`): R14 `n`, the tables' pointer and capacity, `out`, all tables. -/
structure Ed [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192) (m0 : MachineData)
    (pbuf : BitVec 64) (σc : RtState) (buf cap : BitVec 64) (d : MachineData) : Prop where
  I : In rt S σ s m0 pbuf σc d
  r14 : reg d .r14 = reg m0 .rdx
  w24 : KeccakF.WordAt d.dmem (fw m0 24) buf
  w32 : KeccakF.WordAt d.dmem (fw m0 32) cap
  w152 : KeccakF.WordAt d.dmem (fw m0 152) (reg m0 .rdi)
  tabs : Tabs s m0 buf (nOf m0) d.dmem
  live : (nOf m0 = 0 ∧ cap = 0#64 ∧ buf = 8#64 ∧ σc.live = σ.live) ∨
    (0 < nOf m0 ∧ cap = reg m0 .rdx ∧ BufOk σ m0 pbuf buf σc)

end

/-! ## Values -/

public section

theorem shr3_eval {n : Nat} (h : 8 * n < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 (8 * n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 n := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  apply BitVec.eq_of_toNat_eq
  have hu : ∀ (x : BitVec 64) (j : Nat), x.ushiftRight j = x >>> j := fun _ _ ↦ rfl
  simp only [BinOp.apply, low_W64, ext_W64, hc, hu, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

theorem size_eval (x : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 11))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 11)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (6144 * x.toNat) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 11) = 11 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem size_check {n : Nat} (h : 8 * n < 2 ^ 64) :
    ((BitVec.ofNat 64 (8 * n)).ult (BitVec.ofNat 64 maxLen) ||
      BitVec.ofNat 64 (8 * n) == BitVec.ofNat 64 maxLen) = decide (8 * n ≤ maxLen) := by
  have hx : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by simp only [BitVec.toNat_ofNat]; omega
  have hy : (BitVec.ofNat 64 maxLen).toNat = maxLen := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold maxLen; norm_num)
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, BitVec.ult]
  rw [← BitVec.toNat_inj, hx, hy]
  omega

end

/-! ## The stops -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 : MachineData}

/-- **`b3`**: `handle_error`, a stop entry. -/
theorem stop_b3 (hp : Placed code k) (hdk : DfKept) (P : PolyEvalPre rt S σ s m0) {st : MachineState}
    (hk : Kept m0.dmem st.data.dmem) (hrsp : rspOf st.data = spOf m0) (hg : GotBytes st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + b3Offset)) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hk hrsp hg hpc
  subst hpc
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine run_fS hdk P hk hrsp hg hk3 p3.run (ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec)
    (fun _ _ ↦ rfl) fun st' _ hpc' _ ↦ ?_
  rw [p3_exit] at hpc'
  exact .done _ (hstop _ ⟨_, by simp [stopEntries], hpc'.1⟩)

/-- **`b2`**, then `b3`. -/
theorem stop_b2 (hp : Placed code k) (hdk : DfKept) (P : PolyEvalPre rt S σ s m0) {st : MachineState}
    (hk : Kept m0.dmem st.data.dmem) (hrsp : rspOf st.data = spOf m0) (hg : GotBytes st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + b2Offset)) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hk hrsp hg hpc
  subst hpc
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := fEnv_wf (ret := 0) P hk
  refine run_fS hdk P hk hrsp hg hk2 p2.run (ret := 0) (fun _ h ↦ by rw [p2_exit] at h; cases h)
    fun st' hm hpc' _ ↦ ?_
  rw [p2_exit] at hpc'
  have hd : st'.data.dmem = d.dmem := hm.dmem_eq hwf p2_mem
  refine stop_b3 hp hdk P (by rw [hd]; exact hk) (rsp_fw8 hm p2_rsp) (by rw [hd]; exact hg)
    (by simp only [PcOk] at hpc'; rw [hpc', Nat.add_assoc, b2_next]) hstop

/-- **`b22`**: a failed `malloc`, then `b3`. -/
theorem stop_b22 (hp : Placed code k) (hdk : DfKept) (P : PolyEvalPre rt S σ s m0)
    {st : MachineState} (hk : Kept m0.dmem st.data.dmem) (hrsp : rspOf st.data = spOf m0)
    (hg : GotBytes st.data.dmem) (hpc : st.pc = Host.addrOf (k + b22Offset)) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hk hrsp hg hpc
  subst hpc
  have hk22 : b22.IsInfixAt Host.prog (k + b22Offset) := b22_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := fEnv_wf (ret := 0) P hk
  refine run_fS hdk P hk hrsp hg hk22 p22.run (ret := 0) (fun _ h ↦ by rw [p22_exit] at h; cases h)
    fun st' hm hpc' _ ↦ ?_
  rw [p22_exit] at hpc'
  have hd : st'.data.dmem = d.dmem := hm.dmem_eq hwf p22_mem
  refine stop_b3 hp hdk P (by rw [hd]; exact hk) (rsp_fw8 hm p22_regs.1) (by rw [hd]; exact hg)
    (by simp only [PcOk] at hpc'; rw [hpc', hp.label label_18_at, label_18_eq]) hstop

/-- Frame bytes are not on a callee's stack below the frame. -/
theorem not_scr_fw (P : PolyEvalPre rt S σ s m0) {c : MachineData} (hrc : rspOf c = stkBase m0)
    {T o : Nat} (hT : T ≤ (stkBase m0).toNat) (ho : o < 6600) : ¬ scratch c T (fw m0 o) := by
  have := P.T'
  have hsb := stkBase_toNat P
  rw [scratch_iff (by rw [hrc]; exact hT), hrc, hsb, fw_toNat P ho]
  omega

/-- A callee's stack below the frame is the entry's scratch stack. -/
theorem scratch_call (P : PolyEvalPre rt S σ s m0) {c : MachineData} (hrc : rspOf c = stkBase m0)
    {p : BitVec 64} (hp : scratch c S p) : scratch m0 (Tb S) p := by
  have := P.T'
  have hsb := stkBase_toNat P
  rw [scratch_iff (by rw [hrc, hsb]; omega), hrc, hsb] at hp
  rw [scratch_iff P.T]
  unfold Tb frameBytes powersFrame
  omega

/-- A callee's stack below the frame is in `Wr` and avoids `In`. -/
theorem In.avoid_call (P : PolyEvalPre rt S σ s m0) {pbuf : BitVec 64} {σc : RtState}
    {d : MachineData} (I : In rt S σ s m0 pbuf σc d) {c : MachineData} (hrc : rspOf c = stkBase m0)
    {p : BitVec 64} (hp : scratch c S p) : Wr S σ m0 p ∧ Avoid m0 pbuf p := by
  have := P.T'
  have hsb := stkBase_toNat P
  have hS : S ≤ (rspOf c).toNat := by rw [hrc, hsb]; omega
  refine I.avoid_below P (scratch_call P hrc hp) ?_
  rw [scratch_iff hS, hrc, hsb] at hp
  rw [hsb]
  omega

/-- **`malloc`'s call** (`b6`) and the loop's start (`b7`, `b8`, `b11`), for `n > 0`. -/
theorem from_b6 (hp : Placed code k) (hdk : DfKept) (hmal : MallocSpec rt S)
    (P : PolyEvalPre rt S σ s m0) {pbuf : BitVec 64} {σ1 : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (I : In rt S σ s m0 pbuf σ1 st.data)
    (hL : σ1.live = (pbuf, 192 * nOf m0) :: σ.live) (hn : 0 < nOf m0)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (6144 * nOf m0)) (h6144 : 6144 * nOf m0 < 2 ^ 64)
    (hr14 : reg st.data .r14 = reg m0 .rdx) (w16 : KeccakF.WordAt st.data.dmem (fw m0 16) pbuf)
    (w152 : KeccakF.WordAt st.data.dmem (fw m0 152) (reg m0 .rdi)) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → R st)
    (hloop : ∀ st σc buf, st.pc = Host.addrOf (k + b12Offset) →
      AtC rt S σ s m0 pbuf σc buf 0 st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hT := P.T'
  have hsb := stkBase_toNat P
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := fEnv_wf (ret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec) P I.fr.1
  refine I.run hdk P hpc hk6 p6.run (ret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec)
    (fun _ _ ↦ rfl) fun c hm hpc1 hdf1 ↦ ?_
  rw [p6_exit] at hpc1
  obtain ⟨hr_sp, hr_di, -, hr_14⟩ := p6_regs
  obtain ⟨hfb, hWb⟩ := I.block P hm (by rw [p6_mem]; decide)
  have hfr1 : Fr rt S σ m0 σ1 c.data := I.fr.step hfb fun p h ↦ (hWb p h).1
  have hrc : rspOf c.data = stkBase m0 := by
    have := reg_fw (o := 0) hm hr_sp
    rw [show fw m0 0 = stkBase m0 by simp [fw]] at this
    exact this
  have hpre : RtPre rt S σ1 c.data := by
    have h0 : RtPre rt (S + 160 + 6592) σ m0 := by
      rw [show S + 160 + 6592 = S + frameBytes + powersFrame by unfold frameBytes powersFrame; omega]
      exact P.rt
    exact RtPre.mono (RtPre.at_frame h0 hfr1 (fun _ h ↦ h.elim) (by rw [hrc]; rfl)) (by omega)
  refine call_then hpc1 (hmal σ1) ⟨hpre, by
    show (c.data.regs.get64 .rdi).toNat > 0
    rw [show c.data.regs.get64 .rdi = reg st.data .rsi from hm.regs .rdi _ hr_di, hrsi, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h6144]
    omega, hdf1⟩ fun st2 hpc2 hrsp2 ⟨⟨σ2, hal⟩, hdf2⟩ ↦ ?_
  have hrdi : (reg c.data .rdi).toNat = 6144 * nOf m0 := by
    rw [show reg c.data .rdi = reg st.data .rsi from hm.regs .rdi _ hr_di, hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h6144
  rw [hrdi] at hal
  obtain ⟨hpost, hal2⟩ := hal
  have hfm : Frame rt σ1 σ2 (scratch c.data S) (fun _ ↦ False) c.data st2.data := Frame.of_post hpost
  have hlive2 : ∀ b ∈ σ1.live, b ∈ σ2.live := by
    rcases hal2 with ⟨-, hl⟩ | ⟨-, -, -, hl⟩
    · rw [hl]; exact fun b hb ↦ hb
    · rw [hl]; exact fun b hb ↦ List.mem_cons_of_mem _ hb
  have I2 : In rt S σ s m0 pbuf σ2 st2.data :=
    I.step P ((hfb.trans hfm).mono (fun _ h ↦ h) fun _ h ↦ h.elim id id)
      (fun p h ↦ h.elim (hWb p) (I.avoid_call P hrc)) (by rw [hrsp2, hrc, stk8]) hdf2
      (fun _ ↦ hlive2 _ (hL ▸ List.mem_cons_self))
  have hsv := hpost.1
  have hr14_2 : reg st2.data .r14 = reg m0 .rdx :=
    (hsv.1 .r14 rfl).trans ((hm.regs .r14 _ hr_14 : reg c.data .r14 = reg st.data .r14).trans hr14)
  have hkw : ∀ {o v}, o + 8 ≤ 6600 → p6.out.mem.all (fun w ↦ w.r == 0 &&
      (decide (w.off + w.n ≤ o) || decide (o + 8 ≤ w.off))) = true →
      KeccakF.WordAt st.data.dmem (fw m0 o) v → KeccakF.WordAt st2.data.dmem (fw m0 o) v :=
    fun ho hall hw ↦ keep_fw P hfr1 hfm ho (fun i _ ↦ not_scr_fw P hrc (by rw [hsb]; omega) (by omega))
      (word_after hm hwf ho hall hw)
  have w16_2 := hkw (o := 16) (by omega) (by rw [p6_mem]; decide) w16
  have w152_2 := hkw (o := 152) (by omega) (by rw [p6_mem]; decide) w152
  -- `b7`: the pointer and the count saved; a null pointer is a failure.
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf2 := fEnv_wf (ret := 0) P I2.fr.1
  refine I2.run hdk P (by rw [hpc2, Nat.add_assoc, b6_next]) hk7 p7.run (ret := 0)
    (fun _ h ↦ by rw [p7_exit] at h; cases h) fun st3 hm3 hpc3 hdf3 ↦ ?_
  rw [p7_exit] at hpc3
  have hm2 := match_fS (ret := 0) I2.rsp (I2.fr.got P)
  have hkeep7 : ∀ r ∈ [Reg64.rsp, .rbx, .r14], reg st3.data r = reg st2.data r := fun r hr ↦
    reg_kept hm2 hm3 (p7_regs r hr) (by simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
  have I3 := I2.after P hm3 (by rw [p7_mem]; decide)
    (by rw [show rspOf st3.data = rspOf st2.data from hkeep7 .rsp (by simp)]; exact I2.rsp) hdf3
  have w24 : KeccakF.WordAt st3.data.dmem (fw m0 24) (reg st2.data .rax) :=
    word_write hm3 (o := 24) (v := .reg .rax) (by omega) (by rw [p7_mem]; decide)
  have w32 : KeccakF.WordAt st3.data.dmem (fw m0 32) (reg m0 .rdx) := by
    rw [← hr14_2]; exact word_write hm3 (o := 32) (v := .reg .r14) (by omega) (by rw [p7_mem]; decide)
  have w16_3 := word_after hm3 hwf2 (o := 16) (by omega) (by rw [p7_mem]; decide) w16_2
  have w152_3 := word_after hm3 hwf2 (o := 152) (by omega) (by rw [p7_mem]; decide) w152_2
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self] at hpc3
  rcases hal2 with ⟨h0, -⟩ | ⟨hne, hhd, -, hl⟩
  · -- A failed `malloc`: `handle_error`.
    have h0' : reg st2.data .rax = 0#64 := h0
    rw [show (fEnv m0 st2.data 0).regs .rax = reg st2.data .rax from rfl, h0'] at hpc3
    simp only [beq_self_eq_true, ↓reduceIte] at hpc3
    exact stop_b22 hp hdk P I3.fr.1 I3.rsp (I3.fr.got P)
      (by rw [hpc3, hp.label label_17_at, label_17_eq]) hstop
  have hne' : reg st2.data .rax ≠ 0#64 := hne
  rw [show (fEnv m0 st2.data 0).regs .rax = reg st2.data .rax from rfl] at hpc3
  simp only [beq_iff_eq, hne', ↓reduceIte] at hpc3
  -- `b8`: `n > 0`, to `b11`.
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf3 := fEnv_wf (ret := 0) P I3.fr.1
  refine I3.run hdk P (by rw [hpc3, Nat.add_assoc, b7_next]) hk8 p8.run (ret := 0)
    (fun _ h ↦ by rw [p8_exit] at h; cases h) fun st4 hm4 hpc4 hdf4 ↦ ?_
  rw [p8_exit] at hpc4
  have hm3' := match_fS (ret := 0) I3.rsp (I3.fr.got P)
  have hkeep8 : ∀ r ∈ [Reg64.rsp, .r14], reg st4.data r = reg st3.data r := fun r hr ↦
    reg_kept hm3' hm4 (p8_regs r hr) (by simp at hr; rcases hr with rfl | rfl <;> decide)
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 p8_mem
  have I4 := I3.after P hm4 (by rw [p8_mem]; rfl)
    (by rw [show rspOf st4.data = rspOf st3.data from hkeep8 .rsp (by simp)]; exact I3.rsp) hdf4
  have hr14_3 : reg st3.data .r14 = reg m0 .rdx := by rw [hkeep7 .r14 (by simp), hr14_2]
  have hn0 : reg m0 .rdx ≠ 0#64 := fun h ↦ by
    have : nOf m0 = 0 := by unfold nOf; rw [h]; rfl
    omega
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self] at hpc4
  rw [show (fEnv m0 st3.data 0).regs .r14 = reg st3.data .r14 from rfl, hr14_3] at hpc4
  have hb : (reg m0 .rdx == 0#64) = false := by simpa using hn0
  simp only [hb, Bool.not_false, ↓reduceIte] at hpc4
  rw [hp.label label_8_at, label_8_eq] at hpc4
  -- `b11`: the count saved, RAX `0`, RBX the table; to `b12`.
  have hk11 : b11.IsInfixAt Host.prog (k + b11Offset) := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf4 := fEnv_wf (ret := 0) P I4.fr.1
  refine I4.run hdk P hpc4 hk11 p11.run (ret := 0) (fun _ h ↦ by rw [p11_exit] at h; cases h)
    fun st5 hm5 hpc5 hdf5 ↦ ?_
  rw [p11_exit] at hpc5
  obtain ⟨hr5_sp, hr5_ax, hr5_bx, hr5_14⟩ := p11_regs
  have I5 := I4.after P hm5 (by rw [p11_mem]; decide) (rsp_fw8 hm5 hr5_sp) hdf5
  have hr14_4 : reg st4.data .r14 = reg m0 .rdx := by rw [hkeep8 .r14 (by simp), hr14_3]
  have hw4 : ∀ {o v}, KeccakF.WordAt st3.data.dmem (fw m0 o) v → KeccakF.WordAt st4.data.dmem (fw m0 o) v :=
    fun h ↦ by rw [hd4]; exact h
  refine hloop st5 σ2 (reg st2.data .rax) (by simp only [PcOk] at hpc5; rw [hpc5, Nat.add_assoc, b11_next])
    ⟨I5, hm5.regs .rax _ hr5_ax, reg_fw (o := 400) hm5 hr5_bx,
      by rw [← hr14_4]; exact hm5.regs .r14 _ hr5_14,
      word_after hm5 hwf4 (o := 16) (by omega) (by rw [p11_mem]; decide) (hw4 w16_3),
      word_after hm5 hwf4 (o := 24) (by omega) (by rw [p11_mem]; decide) (hw4 w24),
      word_after hm5 hwf4 (o := 32) (by omega) (by rw [p11_mem]; decide) (hw4 w32),
      word_after hm5 hwf4 (o := 152) (by omega) (by rw [p11_mem]; decide) (hw4 w152_3),
      hr14_4 ▸ word_write hm5 (o := 160) (v := .reg .r14) (by omega) (by rw [p11_mem]; decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), ⟨by rw [hl, hL], fun i hi ↦ ?_⟩, hn⟩
  rcases (hhd.2.2 i hi).1 with h | h | h
  · exact Frame.own_fresh hfr1 h
  · exact .inr (isNone_of_kept hfr1.1 h)
  · exact h.elim

/-- **`b5`**: `out` saved; `n = 0`: `b10`, the dangling buffer, to the end; else `b6`. -/
theorem from_b5 (hp : Placed code k) (hdk : DfKept) (hmal : MallocSpec rt S)
    (P : PolyEvalPre rt S σ s m0) {pbuf : BitVec 64} {σ1 : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (I : In rt S σ s m0 pbuf σ1 st.data)
    (hL : LiveP σ m0 pbuf σ1) (hrbx : reg st.data .rbx = reg m0 .rdi)
    (hrsi : reg st.data .rsi = BitVec.ofNat 64 (6144 * nOf m0)) (h6144 : 6144 * nOf m0 < 2 ^ 64)
    (hr14 : reg st.data .r14 = reg m0 .rdx) (w16 : KeccakF.WordAt st.data.dmem (fw m0 16) pbuf)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → R st)
    (hloop : ∀ st σc buf, st.pc = Host.addrOf (k + b12Offset) →
      AtC rt S σ s m0 pbuf σc buf 0 st.data → Eventually (step1 Host.exe) R st)
    (hend : ∀ st σc buf cap, st.pc = Host.addrOf (k + b19Offset) →
      Ed rt S σ s m0 pbuf σc buf cap st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hk5 : b5.IsInfixAt Host.prog (k + b5Offset) := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hwf := fEnv_wf (ret := 0) P I.fr.1
  refine I.run hdk P hpc hk5 p5.run (ret := 0) (fun _ h ↦ by rw [p5_exit] at h; cases h)
    fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [p5_exit] at hpc1
  have hm0 := match_fS (ret := 0) I.rsp (I.fr.got P)
  have hkeep : ∀ r ∈ [Reg64.rsp, .rsi, .r14], reg st1.data r = reg st.data r := fun r hr ↦
    reg_kept hm0 hm1 (p5_regs r hr) (by simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
  have I1 := I.after P hm1 (by rw [p5_mem]; decide)
    (by rw [show rspOf st1.data = rspOf st.data from hkeep .rsp (by simp)]; exact I.rsp) hdf1
  have w152 : KeccakF.WordAt st1.data.dmem (fw m0 152) (reg m0 .rdi) :=
    hrbx ▸ word_write hm1 (o := 152) (v := .reg .rbx) (by omega) (by rw [p5_mem]; decide)
  have w16_1 := word_after hm1 hwf (o := 16) (by omega) (by rw [p5_mem]; decide) w16
  have hr14_1 : reg st1.data .r14 = reg m0 .rdx := (hkeep .r14 (by simp)).trans hr14
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self] at hpc1
  rw [show (fEnv m0 st.data 0).regs .rsi = reg st.data .rsi from rfl, hrsi] at hpc1
  rcases Nat.eq_zero_or_pos (nOf m0) with hn | hn
  · -- `n = 0`: `b10`.
    have hz : BitVec.ofNat 64 (6144 * nOf m0) = 0#64 := by rw [hn]
    rw [hz] at hpc1
    simp only [beq_self_eq_true, ↓reduceIte] at hpc1
    rw [hp.label label_6_at, label_6_eq] at hpc1
    have hk10 : b10.IsInfixAt Host.prog (k + b10Offset) := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
    have hwf1 := fEnv_wf (ret := 0) P I1.fr.1
    refine I1.run hdk P hpc1 hk10 p10.run (ret := 0) (fun _ h ↦ by rw [p10_exit] at h; cases h)
      fun st2 hm2 hpc2 hdf2 ↦ ?_
    rw [p10_exit] at hpc2
    have hm1' := match_fS (ret := 0) I1.rsp (I1.fr.got P)
    have hkeep2 : ∀ r ∈ [Reg64.rsp, .r14], reg st2.data r = reg st1.data r := fun r hr ↦
      reg_kept hm1' hm2 (p10_regs r hr) (by simp at hr; rcases hr with rfl | rfl <;> decide)
    have I2 := I1.after P hm2 (by rw [p10_mem]; decide)
      (by rw [show rspOf st2.data = rspOf st1.data from hkeep2 .rsp (by simp)]; exact I1.rsp) hdf2
    have hr0 : reg m0 .rdx = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      exact hn
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self] at hpc2
    rw [show (fEnv m0 st1.data 0).regs .r14 = reg st1.data .r14 from rfl, hr14_1, hr0] at hpc2
    simp only [beq_self_eq_true, ↓reduceIte] at hpc2
    rw [hp.label label_14_at, label_14_eq] at hpc2
    rcases hL with ⟨-, hl⟩ | ⟨hn', -⟩
    · exact hend st2 σ1 8#64 0#64 hpc2
        ⟨I2, (hkeep2 .r14 (by simp)).trans hr14_1,
          word_write hm2 (o := 24) (v := .lit 8) (by omega) (by rw [p10_mem]; decide),
          word_write hm2 (o := 32) (v := .lit 0) (by omega) (by rw [p10_mem]; decide),
          word_after hm2 hwf1 (o := 152) (by omega) (by rw [p10_mem]; decide) w152,
          fun _ h ↦ absurd h (by omega), .inl ⟨hn, rfl, rfl, hl⟩⟩
    · omega
  · -- `n > 0`: `b6`.
    have hnz : BitVec.ofNat 64 (6144 * nOf m0) ≠ 0#64 := fun h ↦ by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h6144] at this
      simp at this
      omega
    simp only [beq_iff_eq, hnz, ↓reduceIte] at hpc1
    rcases hL with ⟨hn', -⟩ | ⟨-, hl⟩
    · omega
    exact from_b6 hp hdk hmal P (by rw [hpc1, Nat.add_assoc, b5_next]) I1 hl hn
      ((hkeep .rsi (by simp)).trans hrsi) h6144 hr14_1 w16_1 w152 hstop hloop

/-- **From `powers`' return** (`b1`): the size check, then `b5`; `handle_error` past
`isize::MAX`. -/
theorem from_b1 (hp : Placed code k) (hdk : DfKept) (hmal : MallocSpec rt S)
    (P : PolyEvalPre rt S σ s m0) {pbuf : BitVec 64} {σ1 : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (I : In rt S σ s m0 pbuf σ1 st.data)
    (hL : LiveP σ m0 pbuf σ1) (hrbx : reg st.data .rbx = reg m0 .rdi)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → R st)
    (hloop : ∀ st σc buf, st.pc = Host.addrOf (k + b12Offset) →
      AtC rt S σ s m0 pbuf σc buf 0 st.data → Eventually (step1 Host.exe) R st)
    (hend : ∀ st σc buf cap, st.pc = Host.addrOf (k + b19Offset) →
      Ed rt S σ s m0 pbuf σc buf cap st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hn8 : nOf m0 < 2 ^ 61 := P.n
  refine I.run hdk P hpc hk1 p1.run (ret := 0) (fun _ h ↦ by rw [p1_exit] at h; cases h)
    fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [p1_exit] at hpc1
  obtain ⟨hr_sp, hr_bx, hr_14, hr_si⟩ := p1_regs
  have I1 := I.after P hm1 (by rw [p1_mem]; decide) (rsp_fw8 hm1 hr_sp) hdf1
  have hlen : lenS.eval (fEnv m0 st.data 0) = BitVec.ofNat 64 (8 * nOf m0) := word_load I.plen
  have hr14v : (Sym.bin .shr .W64 lenS (.lit 3)).eval (fEnv m0 st.data 0) = reg m0 .rdx := by
    simp only [Sym.eval]
    rw [show (fEnv m0 st.data 0).load 0 392 8 = lenS.eval (fEnv m0 st.data 0) from rfl, hlen,
      shr3_eval (by omega)]
    simp
  have hr14 : reg st1.data .r14 = reg m0 .rdx := (hm1.regs .r14 _ hr_14).trans hr14v
  have w16 : KeccakF.WordAt st1.data.dmem (fw m0 16) pbuf := by
    have := word_write hm1 (o := 16) (v := .load 0 384 8) (by omega) (by rw [p1_mem]; decide)
    rwa [show (Sym.load 0 384 8).eval (fEnv m0 st.data 0) = pbuf from word_load I.pptr] at this
  have hload : (fEnv m0 st.data 0).load 0 392 8 = BitVec.ofNat 64 (8 * nOf m0) := hlen
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hload] at hpc1
  rw [size_check (by omega)] at hpc1
  by_cases hs : 8 * nOf m0 ≤ maxLen
  · simp only [hs, decide_true, ↓reduceIte] at hpc1
    rw [hp.label label_5_at, label_5_eq] at hpc1
    have h6144 : 6144 * nOf m0 < 2 ^ 64 := by unfold maxLen at hs; omega
    refine from_b5 hp hdk hmal P hpc1 I1 hL ((hm1.regs .rbx _ hr_bx).trans hrbx) ?_ h6144 hr14 w16
      hstop hloop hend
    show st1.data.regs.get64 .rsi = _
    rw [hm1.regs .rsi _ hr_si]
    simp only [Sym.eval]
    rw [show (fEnv m0 st.data 0).load 0 392 8 = lenS.eval (fEnv m0 st.data 0) from rfl, hlen,
      shr3_eval (by omega), size_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact stop_b2 hp hdk P I1.fr.1 I1.rsp (I1.fr.got P) (by rw [hpc1, Nat.add_assoc, b1_next]) hstop

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
