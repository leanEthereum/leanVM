module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Copy
public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# `next_level`'s trampoline: the copy's head and its loop (x86-64)

- `copy_call`: a `memcpy` of the copy, `n` bytes from the stage's offset `c` to the chunk's, by
  `memcpy`'s contract on its scratch stack below the frame; memory written there and in `Wc`.
- `copy1` (`wP`): from `products_into`'s return (`PiRet`), the assertion that it returned the
  chunk's scalars (else its panic), then `memcpy` of the `h` bytes to the chunk's next 64-byte
  boundary: `Stage` at `h`, directive `113`.
- `copy_mid` (`wM`): the loop's bound `B`; none (`L19`, directive `20`), or the loop of streaming
  stores (`loop_spec`): `Stage` at `h + B`, RAX `B`, at `L19`.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Witness.X64.Tramp (Copied Copied.joinW Copied.of_memcpy Copied.pre)
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF scratchRet_iff scratch_iff cmp_eq_ofNat ev_bin
  ev_reg ev_lit ev_var ev_ite ev_cmp)

@[expose] public section

/-- The ghosts after `products_into`: `n` (`40`, and the returned length `43`), the chunk (`41`). -/
def pVars (y : ChunksView) (t : Nat) : Nat → BitVec 64 :=
  gv [(40, BitVec.ofNat 64 (nOf y t)), (41, dOf y t), (43, BitVec.ofNat 64 (nOf y t))]

/-- The ghosts after the first `memcpy`: `L - h` (`44`), the chunk (`41`), `h` (`45`), the stage
(`46`). -/
def mVars (m : MachineData) (y : ChunksView) (t : Nat) : Nat → BitVec 64 :=
  gv [(44, BitVec.ofNat 64 (Lof y t - hof y t)), (41, dOf y t), (45, BitVec.ofNat 64 (hof y t)),
    (46, sg m)]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- **A `memcpy` of the copy**: from its call, RSP the frame's base, RDI and RSI the chunk's and the
stage's bytes from offset `c`, RDX `n`: back at directive `i` with the `n` bytes copied, memory
written only there and in `Wc`, the callee-saved registers kept. -/
theorem copy_call (hmc : MemcpySpec Sm)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat} (ht : t < cl.stop)
    {c n : Nat} (hcn : c + n ≤ Lof y t) {env : Env} {i : Nat} {st : MachineState}
    (hpc : Stop.Ok env k st (.call "memcpy" i)) (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = fb m) (hdi : reg st.data .rdi = dOf y t + BitVec.ofNat 64 c)
    (hsi : reg st.data .rsi = sg m + BitVec.ofNat 64 c) (hdx : (reg st.data .rdx).toNat = n)
    (hdf : st.data.df = false) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = fb m + 8#64 →
      Copied st.data.dmem st'.data.dmem (dOf y t + BitVec.ofNat 64 c) (sg m + BitVec.ofNat 64 c) n →
      SameOutside st.data.dmem st'.data.dmem
        (fun q ↦ InRange (dOf y t + BitVec.ofNat 64 c) n q ∨ Wc m S q) →
      Kept st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      st'.data.df = false → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have N := hx.copyNums ht
  have := N.fN; have := N.rN; have := N.rS; have := N.hS; have := N.cf; have := N.L1; have := N.dN
  have := hx.st.1
  have hdc := N.di (i := c) (by omega)
  have hsc := N.si (i := c) (by omega)
  have hDm := hx.chunk_mapped ht hk hcn
  have hSm := hx.stage_mapped hk (c := c) (n := n) (by omega)
  have hst0 : StackOk st.data 0 := by
    refine ⟨Nat.zero_le _, by rw [hsp]; omega, fun j hj ↦ ?_⟩
    rw [hsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    exact (hx.fb_mapped.of_kept hk) j (by omega)
  have hstS : StackOk st.data Sm := by
    refine ⟨by rw [hsp]; omega, by rw [hsp]; omega, fun j hj ↦ hk _ ?_⟩
    have hm := hx.st.2.2 (S - 12368 - Sm + j) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 12368 - Sm + j) =
      rspOf st.data - BitVec.ofNat 64 Sm + BitVec.ofNat 64 j by
        rw [hsp]; unfold fb stackBelow; bv_omega] at hm
  have hpre : MemcpyPre st.data := by
    show StackOk st.data 0 ∧ Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat ∧
      Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat ∧
      NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat ∧
      NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat ∧
      Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi) (reg st.data .rdx).toNat ∧
      Apart (reg st.data .rdi) (reg st.data .rdx).toNat (rspOf st.data) 8
    rw [hdi, hsi, hdx, hsp]
    refine ⟨hst0, hDm, hSm, ?_, ?_, ?_, ?_⟩
    · unfold NoWrap; rw [hdc]; omega
    · unfold NoWrap; rw [hsc]; omega
    · unfold Apart; rw [hdc, hsc]; omega
    · unfold Apart; rw [hdc]; omega
  refine call_leaf hpc hmc ⟨hpre, hstS, hdf⟩ fun st' hpc' hrsp' ⟨hut, hdf'⟩ ↦ ?_
  obtain ⟨c12, s12, k12, sv12⟩ := Copied.of_memcpy hut (by rw [hsi, hdx]; exact hSm)
    fun j hj hs ↦ by
      rw [hdx] at hj
      rw [scratch_iff hstS, hsp, hdi, add_ofNat_add, N.di (by omega)] at hs
      omega
  rw [hdi, hsi, hdx] at c12
  rw [hdi, hdx] at s12
  refine cont st' hpc' (by rw [hrsp', hsp]) c12 (s12.mono fun q hq ↦ hq.imp_right fun hs ↦ ?_) k12
    sv12 hdf'
  rw [scratch_iff hstS, hsp] at hs
  unfold Wc
  omega

/-- **The assertion and the first `memcpy`**: from `products_into`'s return, the `h` bytes up to
the chunk's next 64-byte boundary copied (`Stage` at `h`, directive `113`), or the assertion's
panic. -/
theorem copy1 (hp : Placed code k) (hmc : MemcpySpec Sm)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat} (ht : t < cl.stop)
    {d0 : DataMem} {st5 : MachineState} (hr : PiRet k S m y cur t d0 st5)
    (hk5 : Kept m.dmem st5.data.dmem)
    (hd5 : ∀ q, ¬ scratch m S q → ¬ y.Dst q → st5.data.dmem.get? q = m.dmem.get? q) :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨
      (st.pc = Host.addrOf (k + 113) ∧ Stage m S y t (hof y t) st5.data.dmem st.data)) st5 := by
  have N := hx.copyNums ht
  have := N.fN; have := N.rN; have := N.rS; have := N.hS; have := N.cf; have := N.L1; have := N.dN
  have hLn : Lof y t = 24 * nOf y t := rfl
  obtain ⟨hh1, -, -, -⟩ := N.hofs
  have hgot := hx.got_word hd5
  set env := pT.env st5.data [(fb m, 12376), (gotAddr "memcpy", 8)] (pVars y t)
    (Host.addrOf (k + 113)).toBitVec with henv
  have hwf : env.WFRo := frame_wf (by intro r h0 hr'; simp [pT] at hr' ⊢; omega)
    (hx.fb_mapped.of_kept hk5) hx.fb_nw fun e he ↦ by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨hgot.1, hx.got_nw, hx.got_apart⟩
  have v40 : env.vars 40 = BitVec.ofNat 64 (nOf y t) := rfl
  have v41 : env.vars 41 = dOf y t := rfl
  have hrdx : reg st5.data .rdx = BitVec.ofNat 64 (nOf y t) := by
    rw [← hr.dx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm : Match env pT.S st5.data := by
    refine Tpl.match_of ⟨rfl, rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [pT] at hp)
      (fun p hp ↦ by simp [pT] at hp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
      (fun p hp ↦ by simp [pT] at hp)
    · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact hr.sp.trans (ptr0_eval 8).symm
      · exact hr.ax.trans (ptr0_eval 32).symm
      · exact hrdx
      · exact hr.r12
      · exact hr.r13
    · simp only [pT, List.mem_singleton] at hp
      subst hp
      exact got_alias
    · simp only [pT, List.mem_singleton] at hw
      subst hw
      exact got_known hgot hi
  refine walk_then hp wP_leaves hwf ⟨trivial, rfl, trivial⟩ hr.pc hm
    ⟨fun st' hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- the assertion's panic
    obtain ⟨hm1, -, hpc1⟩ := hl
    have h14 : label_14Offset = 153 := by decide
    have hpc14 : st'.pc = Host.addrOf (k + label_14Offset) := by rw [h14]; exact hpc1
    exact (to_stop hp wS14 stops.2 hpc14 ((hm1.regs .rsp _ wP_S0).trans (ptr0_eval 8))
      ((hx.fb_mapped.of_kept hk5).of_kept (hm1.kept_ro hwf)) hx.fb_nw).mono fun _ h ↦ .inl h
  obtain ⟨hm1, -, hpc1⟩ := hl
  obtain ⟨L1di, L1si, L1dx, L1r15, L1r12, L1r13, L1rbp, L1rsp, L1rbx, L1r14, L1w⟩ := wP_S1
  have r1 : ∀ {r : Reg64} {e : Sym}, wP.S1.reg r = some e → reg st1.data r = e.eval env :=
    fun he ↦ hm1.regs _ _ he
  -- `24 n`, the bytes to the chunk's boundary, `h` their minimum.
  have el : l24S.eval env = BitVec.ofNat 64 (Lof y t) := by
    simp only [l24S, ev_bin, ev_var, ev_lit, v40]
    exact l24_apply _
  have eb : toBS.eval env = BitVec.ofNat 64 (toB (dOf y t)) := by
    simp only [toBS, ev_bin, ev_var, ev_lit, v41]
    exact toB_apply N.d8
  have eh : hS.eval env = BitVec.ofNat 64 (hof y t) := by
    simp only [hS, ev_ite, ev_cmp, el, eb]
    exact min_apply (by omega) (by unfold toB; omega)
  have hdi1 : reg st1.data .rdi = dOf y t + BitVec.ofNat 64 0 :=
    (r1 L1di).trans (BitVec.add_zero (dOf y t)).symm
  have hsi1 : reg st1.data .rsi = sg m + BitVec.ofNat 64 0 :=
    ((r1 L1si).trans (ptr0_eval 32)).trans (BitVec.add_zero (sg m)).symm
  have hdx1 : (reg st1.data .rdx).toNat = hof y t := by
    rw [r1 L1dx, eh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp1 : rspOf st1.data = fb m := (r1 L1rsp).trans ((ptr0_eval 0).trans (BitVec.add_zero _))
  have hk1 : Kept m.dmem st1.data.dmem := hk5.trans (hm1.kept_ro hwf)
  -- The walk writes the return slot and the frame's words at `16` and `24`.
  have s01 : SameOutside st5.data.dmem st1.data.dmem (Wc m S) :=
    (hm1.sameOutside_within hwf L1w).mono fun q hq ↦ by
      obtain ⟨o, ho, h1, h2⟩ := within_fb (env := env) (fbv := fb m) (n := 12376) rfl (by simp) hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      unfold Wc
      rcases ho with rfl | rfl <;> simp only at h1 h2 <;> omega
  refine copy_call hmc hx ht (c := 0) (n := hof y t) (by omega) hpc1 hk1 hsp1 hdi1 hsi1 hdx1
    (hm1.df.trans hr.df) fun st2 hpc2 hrsp2 c12 s12 k12 sv12 hdf2 ↦ .done _ (.inr ⟨hpc2, ?_⟩)
  simp only [BitVec.add_zero] at c12 s12
  have r2 : ∀ {r : Reg64} {e : Sym}, calleeSaved r = true → wP.S1.reg r = some e →
      reg st2.data r = e.eval env := fun hc he ↦ (sv12 _ hc).trans (r1 he)
  refine ⟨hrsp2, (r2 rfl L1r12).trans ?_, r2 rfl L1r13, (r2 rfl L1r15).trans eh,
    (r2 rfl L1rbp).trans (ptr0_eval 32), (r2 rfl L1r14).trans hr.r14, (r2 rfl L1rbx).trans hr.rbx,
    Copied.pre s01 c12 fun i hi ↦ N.wc_s (by omega),
    (s01.trans s12).mono fun q hq ↦ hq.elim .inr id, (hm1.kept_ro hwf).trans k12, hdf2⟩
  show BinOp.apply .sub .W64 (l24S.eval env) (hS.eval env) = _
  rw [el, eh]
  exact sub_apply (by omega) hh1

/-- **The loop's bound and the loop**: from directive `113` with `h` bytes copied, the loop's bound
`B` (RAX); with `B > 0` the loop of streaming stores copies the `B` bytes that follow. At `L19`
with `h + B` bytes copied. -/
theorem copy_mid (hp : Placed code k)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {t : Nat} (ht : t < cl.stop)
    {d5 : DataMem} (hk5 : Kept m.dmem d5) {st : MachineData}
    (hs : Stage m S y t (hof y t) d5 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 20) ∧
      Stage m S y t (hof y t + bof y t) d5 st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (bof y t))
      ⟨st, Host.addrOf (k + 113)⟩ := by
  have N := hx.copyNums ht
  have := N.fN; have := N.rN; have := N.rS; have := N.hS; have := N.cf; have := N.L1; have := N.dN
  obtain ⟨hh1, -, -, hh4⟩ := N.hofs
  have hparts := (copy_parts y t).1
  have hkd : Kept m.dmem st.dmem := hk5.trans hs.kept
  set env := mT.env st [(fb m, 12376)] (mVars m y t) 0 with henv
  have hwf : env.WFRo := frame_wf (by intro r h0 hr; simp at hr; omega) (hx.fb_mapped.of_kept hkd)
    hx.fb_nw (by simp)
  have v44 : env.vars 44 = BitVec.ofNat 64 (Lof y t - hof y t) := rfl
  have v41 : env.vars 41 = dOf y t := rfl
  have v45 : env.vars 45 = BitVec.ofNat 64 (hof y t) := rfl
  have v46 : env.vars 46 = sg m := rfl
  have hm : Match env mT.S st := by
    refine Tpl.match_of ⟨rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [mT] at hp)
      (fun p hp ↦ by simp [mT] at hp) (fun p hp ↦ by simp [mT] at hp) (fun w hw ↦ by simp [mT] at hw)
      (fun p hp ↦ by simp [mT] at hp)
    simp only [mT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hs.sp.trans (ptr0_eval 8).symm
    · exact hs.r12
    · exact hs.r13
    · exact hs.r15
    · exact hs.rbp
  have eB : bS.eval env = BitVec.ofNat 64 (bof y t) := by
    simp only [bS, ev_bin, ev_var, ev_lit, v44]
    exact and_mask_apply (by omega)
  have hcond : (SBool.cmp .eq .W64 bS (.lit 0)).eval env = decide (bof y t = 0) := by
    rw [ev_cmp, eB, ev_lit]
    exact cmp_eq_ofNat (by omega) (by decide)
  refine walk_then hp wM_leaves hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st' hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
  · -- no loop: `B = 0`
    obtain ⟨hm', hc, hpc'⟩ := hl
    obtain ⟨M0ax, M0sp, M0bp, M0r12, M0r13, M0r15, M0bx, M0r14, M0mem⟩ := wM_S0
    have hb0 : bof y t = 0 := by
      have hc1 : (SBool.cmp .eq .W64 bS (.lit 0)).eval env = true := hc.1
      rw [hcond] at hc1
      exact of_decide_eq_true hc1
    have hmem : st'.data.dmem = st.dmem := hm'.dmem_eq_ro hwf M0mem
    refine .done _ ⟨hpc', ?_, (hm'.regs _ _ M0ax).trans eB⟩
    rw [hb0, Nat.add_zero]
    exact ⟨(hm'.regs _ _ M0sp).trans (ptr0_eval 8), hm'.regs _ _ M0r12, hm'.regs _ _ M0r13,
      hm'.regs _ _ M0r15, hm'.regs _ _ M0bp, (hm'.regs _ _ M0r14).trans hs.r14,
      (hm'.regs _ _ M0bx).trans hs.rbx, by rw [hmem]; exact hs.cp, by rw [hmem]; exact hs.so,
      by rw [hmem]; exact hs.kept, hm'.df.trans hs.df⟩
  -- the loop: `B > 0`, so `h` reaches the chunk's 64-byte boundary
  obtain ⟨hm3, hc, hpc3⟩ := hl
  obtain ⟨M1ax, M1sp, M1bp, M1r12, M1r13, M1r15, M1bx, M1r14, M1mem, M1cx, M1dx, M1si, M1di⟩ := wM_S1
  have hb0 : 0 < bof y t := by
    have hc1 : (SBool.cmp .eq .W64 bS (.lit 0)).eval env = false := hc.1
    rw [hcond] at hc1
    have := of_decide_eq_false hc1
    omega
  have hhB := hh4 hb0
  obtain ⟨d3, pc3⟩ := st3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  have hmem3 : d3.dmem = st.dmem := hm3.dmem_eq_ro hwf M1mem
  have hk3 : Kept m.dmem d3.dmem := hkd.trans (hm3.kept_ro hwf)
  have hdh := N.di (i := hof y t) hh1
  have hsh := N.si (i := hof y t) (by omega)
  have hlok : LOk (dOf y t + BitVec.ofNat 64 (hof y t)) (sg m + BitVec.ofNat 64 (hof y t))
      (bof y t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
    · rw [hdh, hhB]; unfold toB; omega
    · unfold bof; omega
    · unfold NoWrap; rw [hdh]; omega
    · unfold NoWrap; rw [hsh]; omega
    · unfold Apart; rw [hdh, hsh]; omega
  have hhead : LHead (dOf y t + BitVec.ofNat 64 (hof y t)) (sg m + BitVec.ofNat 64 (hof y t))
      (bof y t) 0 d3 := by
    refine ⟨(hm3.regs _ _ M1cx).trans ?_, hm3.regs _ _ M1di, (hm3.regs _ _ M1dx).trans ?_,
      (hm3.regs _ _ M1si).trans ?_, (hm3.regs _ _ M1ax).trans eB, rfl,
      hx.chunk_mapped ht hk3 (by omega), hx.stage_mapped hk3 (by omega)⟩
    · show BinOp.apply .add .W64 (env.vars 45) (env.vars 41) = _
      rw [v45, v41]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (BinOp.apply .add .W64 (env.vars 45) (env.vars 46)) = _
      rw [v45, v46]
      simp only [BinOp.apply, low_W64, ext_W64]
      ac_rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (BinOp.apply .add .W64 (env.vars 45) (env.vars 41)) = _
      rw [v45, v41]
      simp only [BinOp.apply, low_W64, ext_W64]
      ac_rfl
  refine (loop_spec hp hlok hb0 hhead).mono fun st4 ⟨hpc4, c34, s34, k34, kp34⟩ ↦ ⟨hpc4, ?_, ?_⟩
  · rw [hmem3] at c34 s34
    obtain ⟨cpj, soj⟩ := N.join (by omega) hs.cp hs.so c34 (s34.mono fun _ h ↦ .inl h)
    have kp : ∀ r, r ≠ .rdi → r ≠ .r8 → reg st4.data r = reg d3 r := kp34.1
    exact ⟨(kp .rsp (by decide) (by decide)).trans ((hm3.regs _ _ M1sp).trans (ptr0_eval 8)),
      (kp .r12 (by decide) (by decide)).trans (hm3.regs _ _ M1r12),
      (kp .r13 (by decide) (by decide)).trans (hm3.regs _ _ M1r13),
      (kp .r15 (by decide) (by decide)).trans (hm3.regs _ _ M1r15),
      (kp .rbp (by decide) (by decide)).trans (hm3.regs _ _ M1bp),
      (kp .r14 (by decide) (by decide)).trans ((hm3.regs _ _ M1r14).trans hs.r14),
      (kp .rbx (by decide) (by decide)).trans ((hm3.regs _ _ M1bx).trans hs.rbx), cpj, soj,
      hs.kept.trans ((hm3.kept_ro hwf).trans k34), kp34.2.trans (hm3.df.trans hs.df)⟩
  · exact (kp34.1 .rax (by decide) (by decide)).trans ((hm3.regs _ _ M1ax).trans eB)

end

end ProverAsm.Bus.X64.Products.NextLevelTramp
