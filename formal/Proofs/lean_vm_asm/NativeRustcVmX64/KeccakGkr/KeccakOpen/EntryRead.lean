module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Entry2
public import NativeRustcVm.Layout.RepLemmas
public import NativeRustcVm.Sumcheck.Size

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen LeanVM.Protocol.Verifier
open NativeRustcVm (Region)

public section

abbrev prefixRun (s : TState) (inst : Array EW) (claim : KeccakClaimW) (m0 : MachineData) : Option OpenData := do
  let ((pt, v), s1) ← scRun s inst claim m0
  let (sl, s2) ← (readScalars 64).run s1
  pure ⟨s.sponge.squeeze.1, pt, sl, v, s2⟩

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

/-- Read the slices after the plain sumcheck succeeds. Either transcript failure returns false. -/
theorem read_open (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hrd : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hI : AfterSc a s inst claim m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦
      (prefixRun s inst claim m0 = none ∧ Returned m0 false u) ∨
      ∃ x, prefixRun s inst claim m0 = some x ∧ u.pc = Host.addrOf (k + b7Offset) ∧ RowsInput a inst x m0 u.data) st := by
  have hwf := frame_only_wf h.stack hI.body.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  have hfail : Labels.label label_9 = Host.addrOf (k + b35Offset) := hp.label label_9_at
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf nofun hpc (mid_match hI.body) fun p hm hp' ↦ ?_
  obtain ⟨hy, hn⟩ := NativeRustcVmX64.Arrays.pc_cond hp'
  have hb : Body m0 p.data := hI.body.frameBlock h.stack hwf hm (by native_decide) (by native_decide)
  have hd : p.data.dmem = st.data.dmem := hm.dmem_eq hwf rfl
  have hreg : ∀ r, r ≠ .rsp → reg p.data r = reg st.data r := by
    intro r hr
    exact hm.regs r (.reg r) (by cases r <;> first | contradiction | native_decide)
  cases hr : scRun s inst claim m0 with
  | none =>
    have ht : NativeRustcVm.WordAt st.data.dmem (valueA m0) 0 := by
      have := hI.out.1
      rw [hr] at this
      exact this
    have hl := load4_of_tag (env := frameEnv m0 st.data F []) (r := 0) (o := 24) (.inl rfl) ht
    have he := hy (by
      change (!CmpOp.apply .eq .W32 ((frameEnv m0 st.data F []).load 0 24 4) 1#64) = true
      rw [hl]
      native_decide)
    exact (fail hp h.stack (he.trans hfail) hb).mono fun u hu ↦ Or.inl ⟨by simp [prefixRun, hr], hu⟩
  | some result =>
    obtain ⟨⟨pt, v⟩, s1⟩ := result
    have hptSize : pt.size = inst.size + qkeccakSlotBits := NativeRustcVm.Sumcheck.sumcheckPlain_size hr
    have hop : NativeRustcVm.WordAt st.data.dmem (valueA m0) 1 ∧
        NativeRustcVm.EWAt st.data.dmem (off (valueA m0) 8) v := by
      have := hI.out.1
      rw [hr] at this
      exact this
    have hpt : NativeRustcVm.EWsAt st.data.dmem (pointA m0) pt.toList := hI.out.2.1 pt v s1 hr
    have hts : TStateAt st.data.dmem (tA m0) a s1 := hI.out.2.2 (pt, v) s1 hr
    have hl := load4_of_tag (env := frameEnv m0 st.data F []) (r := 0) (o := 24) (.inr rfl) hop.1
    have hp8 := hn (by change ¬ (!CmpOp.apply .eq .W32 ((frameEnv m0 st.data F []).load 0 24 4) 1#64) = true; rw [hl]; native_decide)
    have hp8' : p.pc = Host.addrOf (k + b5Offset) := by rwa [Nat.add_assoc, b4_next] at hp8
    let env := frameEnv m0 p.data F [] (fun _ ↦ 0) (Host.addrOf (k + b5Offset + b5.length)).toBitVec
    have hwf8 : env.WF := frame_only_wf h.stack hb.fr.kept
    refine exec_at (infix_of b5_in_code (by simp [b5]) hp) run_b5 hwf8 (fun _ _ ↦ rfl) hp8'
      (mid_match hb) fun m hma hpa ↦ ?_
    have hw8 := after_eq run_b5 ▸ (show FrameOnly (after b5 midS) from by unfold FrameOnly; native_decide)
    have hba : BodyAt m0 0 m.data := hb.frameBlock h.stack hwf8 hma (by native_decide) hw8
    have hso := stack_block h.stack hwf8 hw8 hma
    have hSc : F + readScalarsStack ≤ N := by native_decide
    have ctx := context h
    have hat := hba.at h
    have hta : reg m.data .rdi = tA m0 :=
      (hma.regs .rdi (.reg .r13) (by native_decide)).trans ((hreg .r13 (by native_decide)).trans hI.r13)
    have hra : reg p.data .r15 = oA m0 := (hreg .r15 (by native_decide)).trans hI.r15
    have hsa : reg m.data .rsi = slicesA m0 := by
      rw [show reg m.data .rsi = reg p.data .r15 + 872#64 from
        hma.regs .rsi (.bin .add .W64 (.reg .r15) (.lit 872)) (by native_decide), hra]
    have hda : reg m.data .rdx = 64#64 := hma.regs .rdx (.lit 64) (by native_decide)
    have hptSize' : pt.size ≤ 36 := by have := h.instMax; change pt.size = inst.size + 6 at hptSize; omega
    have hpre : ReadScalarsPre a s1 m.data := by
      unfold ReadScalarsPre
      rw [hta, hsa, hda]
      refine ⟨ctx.stackOk hat hSc, ctx.rcAt hat hSc, ?_, ctx.tstateOk hat hSc,
        out_ok h hba hSc (by native_decide) (by native_decide), protectedGot h hba hSc ?_⟩
      · rw [← hd] at hts
        exact hts.frame (hma.kept hwf8) (fun _ hq ↦ ctx.stack_not_t hq) hso
      · intro l hl x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (h.got.1 l hl).2.2.2 _ (by simp [openWrites])
        · exact (h.got.1 l hl).2.2.2 _ (by simp [reads])
        · exact got_sub (o := 872) (n := 1536) (N₀ := 2408) (by native_decide) (by native_decide)
            ((Areas.ok h.areas (List.mem_append_left _ o_mem)).2 : NativeRustcVm.NoWrap (oA m0) 2408)
            ((h.got.1 l hl).2.2.2 (oA m0, 2408) (List.mem_map.mpr ⟨oRegion m0, List.mem_append_left _ o_mem, rfl⟩))
        · exact (h.got.1 l hl).2.2.2 _ (by simp [reads, rcRegion])
    refine call_then hpa (hrd a s1) hpre fun v1 hpc9 hsp hpost ↦ ?_
    obtain ⟨hal, hsl, hstate, hmem, hsv⟩ := hpost
    rw [hda] at hal
    rw [hsa, hda] at hsl hmem
    rw [hta, hda] at hstate
    rw [hta] at hmem
    change NativeRustcVm.SameOutside m.data.dmem v1.data.dmem
      (fun q ↦ NativeRustcVm.InRange (slicesA m0) 1536 q ∨ NativeRustcVm.InRange (tA m0) tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow m.data readScalarsStack) readScalarsStack q) at hmem
    have hmem' : NativeRustcVm.SameOutside m.data.dmem v1.data.dmem
        (fun q ↦ NativeRustcVm.InRange (stackBelow m.data readScalarsStack) readScalarsStack q ∨
          NativeRustcVm.InRange (slicesA m0) 1536 q ∨ NativeRustcVm.InRange (tA m0) tstateBytes q) :=
      fun q hq ↦ hmem q fun hh ↦ hh.elim (fun h ↦ hq (.inr (.inl h)))
        (fun hh ↦ hh.elim (fun h ↦ hq (.inr (.inr h))) (fun h ↦ hq (.inl h)))
    have hW {q : BitVec 64} (hq : NativeRustcVm.InRange (slicesA m0) 1536 q ∨ NativeRustcVm.InRange (tA m0) tstateBytes q) :
        Out m0 q ∧ ¬NativeRustcVm.InRange (fbA m0) (F + 8) q :=
      hq.elim (external_sub h (by native_decide)) (external_out h t_mem)
    have hb9 := call_external h hba hSc hsv hsp hmem' (fun _ ↦ hW)
    have hp9 : v1.pc = Host.addrOf (k + b6Offset) := by rwa [Nat.add_assoc, b5_next] at hpc9
    have hwf9 := frame_only_wf h.stack hb9.fr.kept (vs := fun _ ↦ 0) (ret := 0)
    refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf9 nofun hp9 (mid_match hb9) fun u hmu hpu ↦ ?_
    obtain ⟨hy, hn⟩ := NativeRustcVmX64.Arrays.pc_cond hpu
    have hbu : Body m0 u.data := hb9.frameBlock h.stack hwf9 hmu (by native_decide) (by native_decide)
    cases hrs : (readScalars 64).run s1 with
    | none =>
      have hbfalse : OkAl v1.data false := by change OkAl v1.data ((readScalars 64).run s1).isSome at hal; rwa [hrs] at hal
      have hpu' := hy (by
        change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg v1.data .rax) (reg v1.data .rax)) 0#64 = true
        rw [testAl hbfalse]; native_decide)
      exact (fail hp h.stack (hpu'.trans hfail) hbu).mono fun u hu ↦ Or.inl ⟨by simp [prefixRun, hr, hrs], hu⟩
    | some res =>
      obtain ⟨sl, s2⟩ := res
      have hp10 := hn (by
        have hbtrue : OkAl v1.data true := by change OkAl v1.data ((readScalars 64).run s1).isSome at hal; rwa [hrs] at hal
        change ¬ CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg v1.data .rax) (reg v1.data .rax)) 0#64 = true
        rw [testAl hbtrue]; native_decide)
      have hdu : u.data.dmem = v1.data.dmem := hmu.dmem_eq hwf9 rfl
      have kept_point : NativeRustcVm.Layout.Same st.data.dmem u.data.dmem (oA m0) 872 := by
        intro j hj
        rw [hdu, ← hd]
        have hno : NativeRustcVm.NoWrap (oA m0) 2408 := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
        have hi : NativeRustcVm.InRange (oA m0) 2408 (off (oA m0) j) := inRange_off_self (by omega) (by native_decide)
        have hstk : ¬ Stk m0 (off (oA m0) j) := fun hq ↦
          not_inRange_of_apart (Areas.apart_stack h.areas o_mem) hno (noWrap_stackBelow h.stack)
            hi (inRange_mono hq (Nat.le_add_right N 8))
        refine (hmem' _ ?_).trans (hso _ hstk)
        rintro (hc | hs | ht)
        · exact hstk (stack_call h.stack hba hSc hc)
        · have hOne : NativeRustcVm.InRange (off (oA m0) j) 1 (off (oA m0) j) := by
            simpa only [off_zero] using
              (inRange_off_self (b := off (oA m0) j) (N := 1) (j := 0) (by native_decide) (by native_decide))
          exact off_disj (o := 872) (n := 1536) (o' := j) (n' := 1) hno (by native_decide) (by native_decide)
            (by native_decide) (by omega) (Or.inr (by omega)) hs hOne
        · exact (out_not_t h hi).1 ht
      have hptBuf : NativeRustcVm.BufEWAt st.data.dmem (oA m0) 36 pt.toList := by
        refine ⟨by simpa using hptSize', ?_, hpt⟩
        rw [Array.length_toList, hptSize]
        exact hI.pointLen
      have hslSize : sl.size = 64 := NativeRustcVm.Sumcheck.readScalars_size hrs
      have hout : NativeRustcVm.KeccakGkr.KeccakOutAt u.data.dmem (oA m0) pt sl := by
        refine ⟨NativeRustcVm.Layout.BufEWAt.of_same hptBuf kept_point (by native_decide), hslSize, ?_⟩
        rw [hdu]
        exact hsl sl s2 hrs
      have keptCall {j : Nat} (hj : j < F + 8) :
          v1.data.dmem.get? (off (fbA m0) j) = m.data.dmem.get? (off (fbA m0) j) := by
        have hJ : NativeRustcVm.InRange (fbA m0) (F + 8) (off (fbA m0) j) := inRange_off_self hj (by native_decide)
        refine hmem' _ ?_
        rintro (hc | he)
        · exact (ctx.inRange_callee hat hSc hc).2 hJ
        · exact (hW he).2 hJ
      have keptB {j : Nat} (hj : j < F + 8) (hlo : 8 ≤ j) (hm : j < 232 ∨ 248 ≤ j) :
          m.data.dmem.get? (off (fbA m0) j) = p.data.dmem.get? (off (fbA m0) j) :=
        hma.get?_mem0 hwf8 (not_written0 hwf8 hma (by native_decide) hj fun w hw hr ↦ by
          have hh : ∀ w ∈ (after b5 midS).mem, w.off + w.n ≤ 8 ∨ (232 ≤ w.off ∧ w.off + w.n ≤ 248) := by native_decide
          have := hh w (by rwa [after_eq run_b5])
          omega)
      have hlocals := hI.locals.keep (fun o ho j hj ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl <;>
          rw [hdu, keptCall (by change _ < 456; omega), keptB (by change _ < 456; omega) (by omega) (by omega), hd])
        (fun j hj ↦ by rw [hdu, keptCall (by change _ < 456; omega),
          keptB (by change _ < 456; omega) (by omega) (by omega), hd])
      have keep {o : Nat} {w : BitVec 64} (ho : o + 16 ≤ F + 8)
          (hw : frameWord m0 m.data o w) : frameWord m0 u.data o w := by
        refine bytesAt_congr hw fun j hj ↦ ?_
        rw [NativeRustcVm.length_wordBytes] at hj
        rw [off_add, hdu, keptCall (by omega)]
      have hptr : frameWord m0 u.data 224 (pointA m0) := by
        have hv := frame_store hma (o := 224) (by native_decide) (.reg .rbx) (by native_decide)
        change frameWord m0 m.data 224 (reg p.data .rbx) at hv
        rw [(hreg .rbx (by native_decide)).trans hI.rbx] at hv
        exact keep (by native_decide) hv
      have hre (r : Reg64) (hc : calleeSaved r = true) (hr : (after b5 midS).reg r = some (.reg r)) :
          reg u.data r = reg st.data r :=
        (hmu.regs r (.reg r) (by cases r <;> first | contradiction | native_decide)).trans
          ((hsv.1 r hc).trans ((hma.regs r (.reg r) (after_eq run_b5 ▸ hr)).trans (hreg r (by
            rintro rfl; contradiction))))
      have hv : NativeRustcVm.WordAt p.data.dmem (off (fbA m0) 32) v.c0 ∧
          NativeRustcVm.WordAt p.data.dmem (off (fbA m0) 40) v.c1 ∧
          NativeRustcVm.WordAt p.data.dmem (off (fbA m0) 48) v.c2 := by
        rw [hd]
        have hval : NativeRustcVm.EWAt st.data.dmem (off (fbA m0) 32) v := by
          simpa only [valueA, mulA, off_off] using hop.2
        obtain ⟨l0,l1,l2⟩ := NativeRustcVm.ewAt_iff.mp hval
        exact ⟨l0, off_add (fbA m0) 32 8 ▸ l1, off_add (fbA m0) 32 16 ▸ l2⟩
      have h0 : frameWord m0 u.data 232 v.c0.toBitVec := by
        have hv0 := frame_store hma (o := 232) (by native_decide) (.load 0 32 8) (by native_decide)
        change frameWord m0 m.data 232 (env.load 0 32 8) at hv0
        rw [load_of_wordAt hv.1] at hv0
        exact keep (by native_decide) hv0
      have h1 : reg u.data .rbp = v.c1.toBitVec :=
        (hmu.regs .rbp (.reg .rbp) (by native_decide)).trans ((hsv.1 .rbp rfl).trans
          ((hma.regs .rbp (.load 0 40 8) (by native_decide)).trans (load_of_wordAt hv.2.1)))
      have h2 : reg u.data .rbx = v.c2.toBitVec :=
        (hmu.regs .rbx (.reg .rbx) (by native_decide)).trans ((hsv.1 .rbx rfl).trans
          ((hma.regs .rbx (.load 0 48 8) (by native_decide)).trans (load_of_wordAt hv.2.2)))
      have hr12 : reg u.data .r12 = slicesA m0 :=
        (hmu.regs .r12 (.reg .r12) (by native_decide)).trans ((hsv.1 .r12 rfl).trans
          ((hma.regs .r12 (.bin .add .W64 (.reg .r15) (.lit 872)) (by native_decide)).trans (by
            change reg p.data .r15 + 872#64 = _; rw [hra])))
      exact .done _ (Or.inr ⟨⟨gamma s, pt, sl, v, s2⟩, by simp [prefixRun, hr, hrs],
        by rwa [Nat.add_assoc, b6_next] at hp10, hbu, by rw [hdu]; exact hstate sl s2 hrs, hout, hptSize,
        (hre .r14 rfl (by native_decide)).trans hI.r14, (hre .r15 rfl (by native_decide)).trans hI.r15,
        hr12, h1, h2, h0, hlocals.firstPtr, hptr, hlocals.gamma, hlocals.claimPtr, hlocals.instSize, hlocals.instPtr⟩)

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
