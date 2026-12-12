module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Entry1
public import NativeRustcVmX64.Bus.BytecodeShare.Model
public import NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVmX64.Code.Vm.TStateReadScalars.Names

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen LeanVM.Protocol.Verifier
open NativeRustcVm (Region)

public section

abbrev scClaim (s : TState) (claim : KeccakClaimW) (m0 : MachineData) :=
  claim.value + s.sponge.squeeze.1 * (openCommitted m0 + s.sponge.squeeze.1 * openInputValue m0)

abbrev scRun (s : TState) (inst : Array EW) (claim : KeccakClaimW) (m0 : MachineData) :=
  (sumcheckPlain (scClaim s claim m0) 3 (inst.size + qkeccakSlotBits)).run {s with sponge := s.sponge.squeeze.2}

abbrev pointA (m0 : MachineData) := off (oA m0) 8
abbrev slicesA (m0 : MachineData) := off (oA m0) 584
abbrev valueA (m0 : MachineData) := off (fbA m0) 200

structure AfterSc (a : Region) (s : TState) (inst : Array EW) (claim : KeccakClaimW)
    (m0 d : MachineData) : Prop where
  body : Body m0 d
  out : SumcheckOut d.dmem (tA m0) a (valueA m0) (pointA m0) (scRun s inst claim m0)
  pointLen : NativeRustcVm.WordAt d.dmem (oA m0) (inst.size + qkeccakSlotBits).toUInt64
  rbx : reg d .rbx = BitVec.ofNat 64 inst.size
  r13 : reg d .r13 = tA m0
  r14 : reg d .r14 = oA m0
  r15 : reg d .r15 = pointA m0
  firstPtr : frameWord m0 d 16 (reg m0 .rcx)
  gamma1 : frameWord m0 d 80 s.sponge.squeeze.1.c1.toBitVec
  gamma0 : frameWord m0 d 88 s.sponge.squeeze.1.c0.toBitVec
  claimPtr : frameWord m0 d 96 (reg m0 .r8)
  instSize : frameWord m0 d 104 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 184 (reg m0 .rsi)

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

private theorem out_wf (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d)
    {ret : BitVec 64} : (frameEnv m0 d F [(oA m0, 1608)] (fun _ ↦ 0) ret).WF := by
  have hw := Areas.ok h.areas (List.mem_append_left _ o_mem)
  have hap := Areas.apart_stack h.areas o_mem
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by decide)) hb.fr.kept, frame_noWrap h.stack (by decide)⟩
    (fun p hp ↦ ?_) (List.pairwise_pair.mpr ?_)
  · cases List.mem_singleton.mp hp
    exact ⟨Mapped.keeps hw.1 hb.fr.kept, hw.2⟩
  · change NativeRustcVm.Apart (fbA m0) (F + 8) (oA m0) 1608
    change NativeRustcVm.Apart (oA m0) 1608 (stackBelow m0 N) (N + 8) at hap
    unfold NativeRustcVm.Apart at hap ⊢
    rw [(context h).fr, (context h).stk] at *
    have := h.stack.1
    have : F ≤ N := by decide
    omega

private theorem out_match {d : MachineData} (hb : Body m0 d) (hr : reg d .r14 = oA m0) {ret : BitVec 64} :
    Match (frameEnv m0 d F [(oA m0, 1608)] (fun _ ↦ 0) ret) outS d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, by
    change reg d .r14 = oA m0 + 0#64; rw [BitVec.add_zero, hr], trivial⟩ trivial trivial trivial

theorem got_sub {l : Label} {b : BitVec 64} {o n N₀ : Nat}
    (hn : 0 < n) (hl : o + n ≤ N₀) (hno : NativeRustcVm.NoWrap b N₀)
    (ha : NativeRustcX64.Apart (gotAddr l) 8 b N₀) : NativeRustcX64.Apart (gotAddr l) 8 (off b o) n := by
  have hn' : b.toNat + N₀ ≤ 2 ^ 64 := hno
  unfold NativeRustcX64.Apart at ha ⊢
  rw [toNat_off (by omega)]
  omega

private theorem got_stack_sub (h : PreOk a s inst first claim iw m0)
    {l : Label} (hl : l ∈ ["memcpy"]) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ F + 8) :
    NativeRustcX64.Apart (gotAddr l) 8 (off (fbA m0) o) n := by
  apply got_sub hn ho (frame_noWrap h.stack (by decide))
  have hap : NativeRustcVm.Apart (gotAddr l) 8 (stackBelow m0 N) (N + 8) := (h.got.1 l hl).2.2.1
  unfold NativeRustcVm.Apart at hap
  unfold NativeRustcX64.Apart
  rw [(context h).fr]
  rw [(context h).stk] at hap
  have := h.stack.1
  have : F ≤ N := by decide
  omega

private theorem outTag_kept (h : PreOk a s inst first claim iw m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (oA m0) 8 q) {o n : Nat}
    (ho : 8 ≤ o) (hn : 0 < n) (hle : o + n ≤ 1608) :
    ¬NativeRustcVm.InRange (off (oA m0) o) n q := by
  have hno : NativeRustcVm.NoWrap (oA m0) 1608 := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
  rw [← off_zero (oA m0)] at hq
  exact off_disj hno (by decide) hn (by decide) hle (Or.inl ho) hq

theorem out_not_t (h : PreOk a s inst first claim iw m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (oA m0) 1608 q) :
    ¬NativeRustcVm.InRange (tA m0) tstateBytes q ∧ ¬NativeRustcVm.InRange a.addr a.size q := by
  have ho := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
  have hap := List.rel_of_pairwise_cons (List.Pairwise.of_cons h.areas.2.1) (List.mem_cons_self (a := oRegion m0))
  exact ⟨not_inRange_of_apart (Apart.symm' hap) ho h.ts.footprint.1.2 hq,
    not_inRange_of_apart (Areas.apart_read h.areas o_mem (.head _)) ho h.ts.footprint.2.1.2 hq⟩

private theorem written_out (h : PreOk a s inst first claim iw m0)
    {d : MachineData} {ret : BitVec 64} {S : SState} {q : BitVec 64}
    (hwf : (frameEnv m0 d F [(oA m0, 1608)] (fun _ ↦ 0) ret).WF)
    (hw : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 16) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8))
    (hq : Written (frameEnv m0 d F [(oA m0, 1608)] (fun _ ↦ 0) ret) S q) :
    Stk m0 q ∨ NativeRustcVm.InRange (oA m0) 8 q := by
  obtain ⟨w, hw₁, b, sz, hh, h1, h2⟩ := hq
  rcases hw w hw₁ with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at hh
    change some (fbA m0, F + 8) = some (b, sz) at hh
    have hb : fbA m0 = b := (Prod.mk.inj (Option.some.inj hh)).1
    rw [← hb] at h1 h2
    have hn := frame_noWrap h.stack (F := F) (by decide)
    have hqf : NativeRustcVm.InRange (fbA m0) F q := by
      rw [inRange_iff' (hn.mono (Nat.le_add_right F 8))]
      change (fbA m0).toNat ≤ q.toNat ∧ q.toNat < (fbA m0).toNat + F
      change (fbA m0).toNat + w.off ≤ q.toNat at h1
      change q.toNat < (fbA m0).toNat + w.off + w.n at h2
      have hF : F = 272 := rfl
      omega
    exact Or.inl (inRange_frame_stack h.stack.2.1 h.stack.1 (by decide) hqf)
  · rw [hr] at hh
    change some (oA m0, 1608) = some (b, sz) at hh
    have hb : oA m0 = b := (Prod.mk.inj (Option.some.inj hh)).1
    rw [← hb] at h1 h2
    apply Or.inr
    have hn : NativeRustcVm.NoWrap (oA m0) 1608 := hwf.noWrap 1 (oA m0) 1608 rfl
    rw [inRange_iff' (hn.mono (by decide : 8 ≤ 1608))]
    omega

/-- The plain sumcheck leaves a point in the output and an `Option<EW>` in the frame. -/
theorem sumcheck_open (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s) (SumcheckPlainPost a s))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset))
    (hI : Batched a s inst claim m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b7Offset) ∧ AfterSc a s inst claim m0 u.data) st := by
  let env := frameEnv m0 st.data F [(oA m0, 1608)] (fun _ ↦ 0) (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  have hwf : env.WF := out_wf h hI.body
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) run_b6 hwf (fun _ _ ↦ rfl) hpc
    (out_match hI.body hI.r14) fun m hm hpc' ↦ ?_
  have hw' : ∀ w ∈ [Write.mk 0 0 8 .retAddr,
      ⟨0, 8, 8, .bin .add .W64 (.reg .rbx) (.lit 6)⟩,
      ⟨1, 0, 8, .bin .add .W64 (.reg .rbx) (.lit 6)⟩],
      (w.r = 0 ∧ w.off + w.n ≤ 16) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8) := by
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide
  have hwn {q : BitVec 64} (hq : Written env (after b6 outS) q) := written_out h hwf hw' hq
  have hb : BodyAt m0 0 m.data := hI.body.block h.stack hwf hm (by decide +kernel) fun _ hh ↦
    (hwn hh).elim (fun hq ↦ ⟨_, .head _, hq⟩) (fun hq ↦
      (external_out h o_mem (inRange_mono hq (by decide : 8 ≤ 1608))).1)
  have ht : reg m.data .rsi = tA m0 :=
    (hm.regs .rsi (.load 0 32 8) (by decide +kernel)).trans (frame_load (o := 24) hI.tPtr)
  have ho : reg m.data .rdi = valueA m0 := (hm.regs .rdi (.ptr 0 200) (by decide +kernel)).trans (eval_ptr0 200)
  have h9 : reg m.data .r9 = pointA m0 := hm.regs .r9 (.ptr 1 8) (by decide +kernel)
  have h8 : reg m.data .r8 = 3#64 := hm.regs .r8 (.lit 3) (by decide +kernel)
  have hC : claimArg m.data = scClaim s claim m0 := by
    have hl : env.load 0 40 8 = claim.value.c0.toBitVec := frame_load (o := 32) hI.claim0
    unfold claimArg
    rw [show reg m.data .rdx = env.load 0 40 8 ^^^ reg st.data .rax from
      hm.regs .rdx (.bin .xor .W64 (.load 0 40 8) (.reg .rax)) (by decide +kernel),
      show reg m.data .rcx = reg st.data .r12 ^^^ reg st.data .rdx from
      hm.regs .rcx (.bin .xor .W64 (.reg .r12) (.reg .rdx)) (by decide +kernel), hl, hI.r12, hI.rax, hI.rdx]
    exact NativeRustcVmX64.Arrays.ewArg_xor _ _ _ _
  let ns := inst.size + qkeccakSlotBits
  have hns : ns ≤ 36 := by have hi := h.instMax; change inst.size + 6 ≤ 36; omega
  have ns_eval : (Sym.bin .add .W64 (.reg .rbx) (.lit 6)).eval env = BitVec.ofNat 64 ns := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, env, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .rbx = reg st.data .rbx from rfl, hI.rbx, ← BitVec.ofNat_add]
    rfl
  have hnum := frame_store hm (o := 0) (by decide) (.bin .add .W64 (.reg .rbx) (.lit 6)) (by decide +kernel)
  rw [ns_eval] at hnum
  have hlen := wordAt_write hm (r := 1) (b := oA m0) (sz := 1608) (o := 0)
    (v := .bin .add .W64 (.reg .rbx) (.lit 6)) rfl (by decide) (by decide +kernel)
  rw [off_zero, ns_eval] at hlen
  have ha0 : stackArg m.data 0 = BitVec.ofNat 64 ns := by
    unfold stackArg
    rw [hb.fr.sp, off_zero]
    exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt hnum)
  have haN : (stackArg m.data 0).toNat = ns := by
    rw [ha0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ctx := context h
  have hat := hb.at h
  have hSc : F + sumcheckPlainStack ≤ N := by decide
  have hts : TStateAt m.data.dmem (tA m0) a {s with sponge := s.sponge.squeeze.2} := by
    refine hI.ts.frame (hm.kept hwf) (R := fun q ↦ Stk m0 q ∨ NativeRustcVm.InRange (oA m0) 8 q) ?_
      (fun q hq ↦ hm.get?_mem0 hwf fun hh ↦ hq (hwn hh))
    intro q hq
    rcases hq with hq | hq
    · exact ctx.stack_not_t hq
    · exact out_not_t h (inRange_mono hq (by decide : 8 ≤ 1608))
  have hpre : SumcheckPlainPre a {s with sponge := s.sponge.squeeze.2} m.data := by
    unfold SumcheckPlainPre SumcheckOk
    rw [ht, ho, h9, h8, haN]
    refine ⟨⟨?_, ?_⟩, ctx.stackOk hat hSc, ctx.rcAt hat hSc, hts, ctx.tstateOk hat hSc,
      by decide, by decide, ctx.outOk_frame hat hSc (by decide) (by decide),
      out_ok h hb hSc (by change 0 < 16 * (inst.size + 6); omega) (by change 8 + 16 * ns ≤ 1608; omega), ?_, ?_⟩
    · rw [hat.sp]
      exact mapped_off (o := 8) (ctx.mapped_frame hat.kept) (by decide)
    · rw [hat.sp, ctx.fr]
      have := ctx.sp8
      have hF : F = 272 := rfl
      omega
    · have hap := ctx.apart_of_stack (Areas.apart_stack h.areas o_mem) (o := 200) (k := 24) (by decide)
      have hn : (oA m0).toNat + 1608 ≤ 2 ^ 64 := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
      change NativeRustcVm.Apart (oA m0) 1608 (valueA m0) 24 at hap
      simp only [NativeRustcVm.Apart, NativeRustcX64.Apart] at hap ⊢
      rw [show (pointA m0).toNat = (oA m0).toNat + 8 from toNat_off (by omega)]
      omega
    · apply protectedGot h hb hSc
      intro l hl x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (h.got.1 l hl).2.2.2 _ (by simp [openWrites])
      · exact (h.got.1 l hl).2.2.2 _ (by simp [reads])
      · exact got_stack_sub h hl (o := 200) (n := 24) (by decide) (by decide)
      · exact got_sub (by change 0 < 16 * (inst.size + 6); omega) (by change 8 + 16 * ns ≤ 1608; omega)
          ((Areas.ok h.areas (List.mem_append_left _ o_mem)).2 : NativeRustcVm.NoWrap (oA m0) 1608)
          ((h.got.1 l hl).2.2.2 (oA m0, 1608) (List.mem_map.mpr ⟨oRegion m0, List.mem_append_left _ o_mem, rfl⟩))
      · exact (h.got.1 l hl).2.2.2 _ (by simp [reads, rcRegion])
  refine call_then hpc' (hsc a _) hpre fun u hpu hsp hpost ↦ .done _ ?_
  obtain ⟨hout, hmem, hsv⟩ := hpost
  rw [ht, ho, h9, h8, haN, hC] at hout
  rw [ht, ho, h9, haN] at hmem
  have hmem' : NativeRustcVm.SameOutside m.data.dmem u.data.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow m.data sumcheckPlainStack) sumcheckPlainStack q ∨
        NativeRustcVm.InRange (valueA m0) 24 q ∨ NativeRustcVm.InRange (pointA m0) (16 * ns) q ∨
        NativeRustcVm.InRange (tA m0) tstateBytes q) := fun q hq ↦ hmem q fun hh ↦
    hh.elim (fun h ↦ hq (.inr (.inl h))) (fun hh ↦ hh.elim (fun h ↦ hq (.inr (.inr (.inl h))))
      (fun hh ↦ hh.elim (fun h ↦ hq (.inr (.inr (.inr h)))) (fun h ↦ hq (.inl h))))
  have qPt {q : BitVec 64} (hq : NativeRustcVm.InRange (pointA m0) (16 * ns) q) :=
    external_sub h (o := 8) (by change 8 + 16 * ns ≤ 1608; omega) hq
  have qT {q : BitVec 64} (hq : NativeRustcVm.InRange (tA m0) tstateBytes q) := external_out h t_mem hq
  have hN := ctx.noWrap_frame
  have hb' := hb.call h.stack hSc hsv hsp hmem' (fun q hq ↦ by
    rcases hq with hl | hp | ht
    · exact ⟨frame_inside h.stack (off_in (hN.mono (Nat.le_add_right F 8)) (by decide) hl),
        off_disj hN (by decide) (by decide) (by decide) (by decide) (.inl (by decide)) hl⟩
    · exact ⟨(qPt hp).1, fun hq ↦ (qPt hp).2 (protected_tail h.stack hq)⟩
    · exact ⟨(qT ht).1, fun hq ↦ (qT ht).2 (protected_tail h.stack hq)⟩)
  have keep {o : Nat} (ho : o + 16 ≤ 200) (hlo : 16 ≤ o + 8) {v : BitVec 64}
      (hw : frameWord m0 st.data o v) : frameWord m0 u.data o v := by
    refine frame_call_keep h.stack hb hSc hmem' (by have hF : F = 272 := rfl; omega) ?_ ?_
    · intro j hj hj' hq
      have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := hN
      have hjr : NativeRustcVm.InRange (fbA m0) (F + 8) (off (fbA m0) j) := by
        have hF : F = 272 := rfl
        exact inRange_off_self (by omega) (by omega)
      rcases hq with hl | hp | ht
      · have hOne : NativeRustcVm.InRange (off (fbA m0) j) 1 (off (fbA m0) j) := by
          simpa only [off_zero] using
            (inRange_off_self (b := off (fbA m0) j) (N := 1) (j := 0) (by decide) (by decide))
        exact off_disj (o := 200) (n := 24) (o' := j) (n' := 1) hN (by decide) (by decide)
          (by decide) (by have hF : F = 272 := rfl; omega) (.inr (by omega)) hl hOne
      · exact (qPt hp).2 hjr
      · exact (qT ht).2 hjr
    · exact frame_block_keep hwf hm (by decide +kernel) (by have hF : F = 272 := rfl; omega) (fun w hp hr ↦ by
        rcases hw' w hp with ⟨_, hh⟩ | ⟨hh, _⟩
        · exact .inl (by omega)
        · omega) hw
  have hlen' : NativeRustcVm.WordAt u.data.dmem (oA m0) ns.toUInt64 := by
    apply bytesAt_congr (show NativeRustcVm.WordAt m.data.dmem (oA m0) ns.toUInt64 from hlen)
    intro i hi
    have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have hiR : NativeRustcVm.InRange (oA m0) 8 (off (oA m0) i) := inRange_off_self hi' (by decide)
    have hmissFrame : ¬ NativeRustcVm.InRange (fbA m0) (F + 8) (off (oA m0) i) :=
      (external_out h o_mem (inRange_mono hiR (by decide : 8 ≤ 1608))).2
    apply hmem' _
    rintro (hc | hl | hp | ht')
    · have hstk := stack_call h.stack hb hSc hc
      exact not_inRange_of_apart (Areas.apart_stack h.areas o_mem)
        (Areas.ok h.areas (List.mem_append_left _ o_mem)).2 (noWrap_stackBelow h.stack)
        (inRange_mono hiR (by decide : 8 ≤ 1608)) (inRange_mono hstk (Nat.le_add_right N 8))
    · exact hmissFrame (off_in hN (by decide) hl)
    · exact outTag_kept h hiR (by decide) (by change 0 < 16 * (inst.size + 6); omega) (by omega) hp
    · exact (out_not_t h (inRange_mono hiR (by decide : 8 ≤ 1608))).1 ht'
  have hr14 : reg m.data .r14 = oA m0 := by
    have he := hm.regs .r14 (.ptr 1 0) (by decide +kernel)
    change reg m.data .r14 = oA m0 + 0#64 at he
    rwa [BitVec.add_zero] at he
  exact ⟨by rwa [Nat.add_assoc, b6_next] at hpu, hb', hout, hlen',
    (hsv.1 .rbx rfl).trans ((hm.regs .rbx (.reg .rbx) (by decide +kernel)).trans hI.rbx),
    (hsv.1 .r13 rfl).trans ((hm.regs .r13 (.load 0 32 8) (by decide +kernel)).trans (frame_load (o := 24) hI.tPtr)),
    (hsv.1 .r14 rfl).trans hr14,
    (hsv.1 .r15 rfl).trans (hm.regs .r15 (.ptr 1 8) (by decide +kernel)),
    keep (by decide) (by decide) hI.firstPtr, keep (by decide) (by decide) hI.gamma1,
    keep (by decide) (by decide) hI.gamma0, keep (by decide) (by decide) hI.claimPtr,
    keep (by decide) (by decide) hI.instSize, keep (by decide) (by decide) hI.instPtr⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
