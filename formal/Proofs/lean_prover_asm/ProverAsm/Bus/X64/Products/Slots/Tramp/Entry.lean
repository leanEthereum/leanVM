module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Frame

/-!
# A slot trampoline's entry and its call of `__tls_get_addr`

`entry_run`: from the entry, `b0`'s pushes and the call of `__tls_get_addr` on `WORKER_ID`'s
`tls_index` (`TlsGetAddrSpec`), back at `b1` with RAX the thread's block, the pushes in place
(`Saves`), memory as at the entry outside the stack, the runtime's memory and what was unmapped
(`MemOk`), and the runtime's state `σ'` after the call.

Also the blocks' placement (`blk_at`) and the writes a block's executor lists (`findWrite_skip`,
`findWrite_hit`).
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus LeanVM.Parameters

public section

theorem infixAt_trans {α : Type} {a b c : List α} {j k : Nat} (h₁ : a.IsInfixAt b j)
    (h₂ : b.IsInfixAt c k) : a.IsInfixAt c (k + j) := by
  by_cases ha : a = []
  · subst ha
    exact List.nil_prefix
  · exact h₁.trans h₂ ha

/-- Block `i` of a placed trampoline is in the program at its place. -/
theorem blk_at [Host] {tc : TrampCode} {k : Nat} (hp : Placed tc.code k) {i : Nat} (hi : i < 13) :
    (tc.b i).IsInfixAt Host.prog (k + tc.o i) :=
  infixAt_trans (tc.in_code i hi) hp.1

theorem findWrite_skip {r i r' o n : Nat} {v : Sym} {ws : List Write}
    (h : ¬ (r' = r ∧ o ≤ i ∧ i < o + n)) : findWrite r i (⟨r', o, n, v⟩ :: ws) = findWrite r i ws := by
  rw [findWrite_cons]
  split
  · exact absurd ‹_› h
  · rfl

theorem findWrite_hit {r i o n j : Nat} {v : Sym} {ws : List Write} (h1 : o ≤ i) (h2 : i < o + n)
    (hj : i - o = j) : findWrite r i (⟨r, o, n, v⟩ :: ws) = some (v, j) := by
  rw [findWrite_cons]
  split
  · rw [hj]
  · rename_i hc
    exact absurd ⟨rfl, h1, h2⟩ hc

/-- A call site of a contract that may stop, as `Spec.apply`. -/
theorem SpecOrStop.apply' [Host] {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrStop entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ AtStop st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

section
variable [Host] {tc : TrampCode} {k : Nat}

/-- **The prologue and the call of `__tls_get_addr`**: from the entry, the six pushes and the
call of `__tls_get_addr` on `WORKER_ID`'s `tls_index`, which returns to `b1` with RAX the thread's
block `tb`, some runtime state `σ'` in memory. -/
theorem entry_run (hp : Placed tc.code k) {rt : Runtime} {S S' : Nat} {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr") {y : SlotView}
    {cell : BitVec 64} {tasks : Nat} {P : DataMem → Prop} {inputs W : BitVec 64 → Prop}
    {σ : RtState} {c : Claim} {m : MachineData}
    (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m) (hrt : RtAt rt σ m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + tc.o 1) ∧
      rspOf st.data = fb (3 * tc.m3) m + 8#64 ∧ reg st.data .rbx = reg m .rdx ∧
      reg st.data .r15 = reg m .rsi ∧ reg st.data .r14 = y.data ∧ reg st.data .r12 = y.v ∧
      reg st.data .rax = tb ∧ MemOk (3 * tc.m3) S σ m st.data.dmem ∧ HoleKept m st.data ∧
      st.data.df = false ∧
      ∃ σ', rt.Inv σ' st.data.dmem ∧ LiveApart σ' st.data.dmem ∧ GotSlots σ' st.data.dmem ∧
        SameThreads σ σ' ∧ σ'.live = σ.live ∧ ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone)
      ⟨m, Host.addrOf (k + tc.o 0)⟩ := by
  have hS := hx.hS
  have hr1 := hx.rsp_ge
  have hr2 := hx.rsp_lt
  have hfrS := hx.fr_le
  have hfr48 : 64 ≤ fr (3 * tc.m3) := by unfold fr; omega
  have hfb := hx.fb_toNat
  have hw0 : WordAt m.dmem y.data 8 y.v.toNat := (hx.inv.1 (y.data, y.v.toNat) (by simp [SlotView.words])).1
  have hw1 : WordAt m.dmem (off y.data 8) 8 y.rc.toNat :=
    (hx.inv.1 (off y.data 8, y.rc.toNat) (by simp [SlotView.words])).1
  have hdNW : NoWrap y.data 16 := hx.inv.2.2.2.2.2.2.1
  -- The environment at the entry: the frame and the environment's two words.
  let ret0 := (Host.addrOf (k + tc.o 0 + (tc.b 0).length)).toBitVec
  let env : Env := { Env.ofMachine m [(fb (3 * tc.m3) m, fr (3 * tc.m3) + 8), (y.data, 16)] (fun _ ↦ 0) ret0 with
    roRegions := [1] }
  have hdJ : ∀ i < 16, JS y cell inputs W (y.data + BitVec.ofNat 64 i) := fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h | h
    · exact word_JS (y := y) (v := y.v.toNat) (by simp [SlotView.words]) h
    · have := word_JS (y := y) (cell := cell) (inputs := inputs) (W := W) (a := off y.data 8)
        (v := y.rc.toNat) (by simp [SlotView.words]) (i := i - 8) (by omega)
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  have hdm : Mapped m.dmem y.data 16 := fun i hi ↦ hx.JS_mapped (hdJ i hi)
  have hap : Apart (fb (3 * tc.m3) m) (fr (3 * tc.m3) + 8) y.data 16 := hx.frame_apart (by decide) hdJ
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hx.frame_mapped, hx.frame_noWrap⟩, ⟨hdm, hdNW⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, List.mem_singleton] at hro
    obtain rfl : r = 0 := by omega
    obtain rfl : r' = 1 := by omega
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hap
  have hm : Match env (entryS (3 * tc.m3)) m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf m = fb (3 * tc.m3) m + BitVec.ofInt 64 (fr (3 * tc.m3) : Int)
      rw [BitVec.ofInt_natCast]
      unfold fb stackBelow
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .rdi = y.data + BitVec.ofInt 64 0
      rw [hx.rdi]
      exact (BitVec.add_zero _).symm
  refine exec_then_ro (blk_at hp (i := 0) (by decide)) tc.r0 hwf (fun _ _ ↦ rfl) hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hrbx, hrdi1, hrsp, hr12, hr14, hr15, -, hmem⟩ := tc.f0
  have hb0 : env.regions[0]? = some (fb (3 * tc.m3) m, fr (3 * tc.m3) + 8) := rfl
  have hrsp1 : rspOf st1.data = fb (3 * tc.m3) m := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp]
    exact BitVec.add_zero _
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
  -- The entry block writes only the frame below the return address.
  have hso1 : ∀ p, ¬ InRange (fb (3 * tc.m3) m) (fr (3 * tc.m3)) p → st1.data.dmem.get? p = m.dmem.get? p := by
    intro p hp
    refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    rw [hmem] at hw
    have hnw := hx.frame_noWrap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;>
      · rw [Sym.inRange_iff (by omega)]
        simp only at h1 h2
        omega
  have hframe : ∀ p, InRange (fb (3 * tc.m3) m) (fr (3 * tc.m3)) p → scratch m S p := fun p h ↦ by
    rw [Sym.inRange_iff (by have := hx.frame_noWrap; omega), hfb] at h
    rw [scratch_iff hx.st]
    omega
  -- The saved registers.
  have hsave : ∀ (o : Nat) (r : Reg64), o + 8 ≤ fr (3 * tc.m3) + 8 →
      (∀ i < 8, findWrite 0 (o + i) (tc.s 0).mem = some (.reg r, i)) →
      WordAt st1.data.dmem (fb (3 * tc.m3) m + BitVec.ofNat 64 o) 8 (reg m r).toNat :=
    fun o r ho hw ↦ wordAt_of_bytesAt (hm1.bytesAt_write hb0 ho hw)
  have hsv1 : Saves (3 * tc.m3) m st1.data.dmem := by
    refine ⟨hsave (fr (3 * tc.m3) - 48) .rbx (by omega) fun i hi ↦ ?_,
      hsave (fr (3 * tc.m3) - 40) .r12 (by omega) fun i hi ↦ ?_,
      hsave (fr (3 * tc.m3) - 32) .r13 (by omega) fun i hi ↦ ?_,
      hsave (fr (3 * tc.m3) - 24) .r14 (by omega) fun i hi ↦ ?_,
      hsave (fr (3 * tc.m3) - 16) .r15 (by omega) fun i hi ↦ ?_,
      hsave (fr (3 * tc.m3) - 8) .rbp (by omega) fun i hi ↦ ?_⟩ <;> rw [hmem, findWrite_skip (by omega)]
    · exact findWrite_hit (by omega) (by omega) (by omega)
    · rw [findWrite_skip (by omega)]
      exact findWrite_hit (by omega) (by omega) (by omega)
    · rw [findWrite_skip (by omega), findWrite_skip (by omega)]
      exact findWrite_hit (by omega) (by omega) (by omega)
    · rw [findWrite_skip (by omega), findWrite_skip (by omega), findWrite_skip (by omega)]
      exact findWrite_hit (by omega) (by omega) (by omega)
    · rw [findWrite_skip (by omega), findWrite_skip (by omega), findWrite_skip (by omega),
        findWrite_skip (by omega)]
      exact findWrite_hit (by omega) (by omega) (by omega)
    · rw [findWrite_skip (by omega), findWrite_skip (by omega), findWrite_skip (by omega),
        findWrite_skip (by omega), findWrite_skip (by omega)]
      exact findWrite_hit (by omega) (by omega) (by omega)
  -- `__tls_get_addr`'s stack is the trampoline's.
  have hstk1 : StackOk st1.data S' := by
    refine ⟨by rw [hrsp1, hfb]; omega, by rw [hrsp1, hfb]; omega, fun i hi ↦ hk1 _ ?_⟩
    have := hx.st.2.2 (S - fr (3 * tc.m3) - S' + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fr (3 * tc.m3) - S' + i) =
      rspOf st1.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 i by
        rw [hrsp1]; unfold fb stackBelow; bv_omega] at this
  have hscr1 : ∀ p, scratchRet st1.data S' p → scratchRet m S p := by
    intro p hp
    rw [scratchRet_iff hstk1, hrsp1, hfb] at hp
    rw [scratchRet_iff hx.st]
    omega
  have hnscr1 : ∀ p, (rspOf m).toNat - fr (3 * tc.m3) ≤ p.toNat → ¬ scratch st1.data S' p := by
    intro p hp h
    rw [scratch_iff hstk1, hrsp1, hfb] at h
    omega
  have hfrRet : ∀ p, InRange (fb (3 * tc.m3) m) (fr (3 * tc.m3)) p → scratchRet m S p := fun p h ↦ by
    have := (scratch_iff hx.st).mp (hframe p h)
    rw [scratchRet_iff hx.st]
    omega
  have hpre : RtPre rt S' σ st1.data :=
    ⟨hstk1, rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hso1 p fun h ↦ (hx.offRt p (.inr (hfrRet p h))).1 hp,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk1,
      fun p hp ↦ (hx.offRt p (.inr (hscr1 p hp))).1,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 (fun p hp ↦ hso1 p hp)
        fun l hl i hi h ↦ (hx.offRt _ (.inr (hfrRet _ h))).2 l hl i hi (by simp [InRange]),
      fun l hl i hi h ↦ (hx.offRt _ (.inr (hscr1 _ h))).2 l hl i hi (by simp [InRange])⟩
  have hrdi1' : reg st1.data .rdi = addrOf tlsIndex := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi1]
    rfl
  have htlsJ : ∀ i < 16, JS y cell inputs W (addrOf tlsIndex + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (.inr (.inl (inRange_self_add hi (by decide)))))
  have htlsFr : ∀ i < 16, ¬ InRange (fb (3 * tc.m3) m) (fr (3 * tc.m3)) (addrOf tlsIndex + BitVec.ofNat 64 i) :=
    fun i hi h ↦ hx.frame_notJS (by
      rw [Sym.inRange_iff hx.frame_noWrap]
      rw [Sym.inRange_iff (by have := hx.frame_noWrap; omega)] at h
      omega) (htlsJ i hi)
  have hdf1 : st1.data.df = false := hm1.df.trans hx.df
  have hspec := ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ
  refine call_then hpc1 hspec ⟨hpre, by rw [hrdi1']; exact fun i hi ↦ hk1 _ (hx.JS_mapped (htlsJ i hi)),
    by rw [hrdi1']; exact hx.inv.2.2.2.2.1.2.1, hdf1⟩
    fun st2 hpc2 hrsp2 ⟨⟨σ', hpost, hkl, hrax, hhole2⟩, hdf2⟩ ↦ ?_
  -- The hole: the entry block writes only its frame, data memory; `__tls_get_addr` leaves it alone.
  have hhole : HoleKept m st2.data :=
    (HoleKept.of_sameOutside (m' := st1.data) (R := InRange (fb (3 * tc.m3) m) (fr (3 * tc.m3))) hso1
      fun p h ↦ ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hx.frame_mapped
        (by unfold InRange at h ⊢; omega)).trans hhole2
  obtain ⟨hsv, hinv', hlive', hso2, hown', hgot', hthr⟩ := hpost
  -- Bytes at or above `fb + 8` that are the trampoline's are kept by the call.
  have hkeep2 : ∀ p, (rspOf m).toNat - fr (3 * tc.m3) ≤ p.toNat → ¬ σ.own p →
      (st1.data.dmem.get? p).isSome → st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp ho hs ↦
    hso2 p fun h ↦ by
      rcases h with h | h | h | h
      · exact ho h
      · exact hnscr1 p hp h
      · exact h
      · rw [Option.isNone_iff_eq_none] at h; rw [h] at hs; exact absurd hs (by decide)
  have hframeKeep : ∀ o, 8 ≤ o → o < fr (3 * tc.m3) + 8 →
      st2.data.dmem.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o) = st1.data.dmem.get? (fb (3 * tc.m3) m + BitVec.ofNat 64 o) :=
    fun o h1 h2 ↦ hkeep2 _ (by rw [hx.fb_add_toNat h2]; omega)
      (hx.offRt _ (.inr (by rw [scratchRet_iff hx.st, hx.fb_add_toNat h2]; omega))).1
      (hk1 _ (hx.frame_mapped o h2))
  have hword2 : ∀ o v, 8 ≤ o → o + 8 ≤ fr (3 * tc.m3) + 8 → WordAt st1.data.dmem (fb (3 * tc.m3) m + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (fb (3 * tc.m3) m + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hframeKeep (o + i) (by omega) (by omega)
  have hrsp2' : rspOf st2.data = fb (3 * tc.m3) m + 8#64 := by rw [hrsp2, hrsp1]
  have hreg : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := fun r hr ↦ hsv.1 r hr
  have htlsW : WordAt st1.data.dmem (addrOf tlsIndex + 8#64) 8 0 :=
    hx.inv.2.2.2.2.1.2.2.of_agree fun i hi ↦ hso1 _ fun h ↦ htlsFr (8 + i) (by omega) (by
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)
  refine .done _ ⟨by rw [hpc2, Nat.add_assoc, tc.next 0 (by simp)], hrsp2', ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, hhole, hdf2, σ', hinv', hlive', hgot', hthr, hkl, fun p hp ↦ ?_⟩
  · rw [hreg .rbx rfl]
    show st1.data.regs.get64 .rbx = _
    rw [hm1.regs _ _ hrbx]
    rfl
  · rw [hreg .r15 rfl]
    show st1.data.regs.get64 .r15 = _
    rw [hm1.regs _ _ hr15]
    rfl
  · rw [hreg .r14 rfl]
    show st1.data.regs.get64 .r14 = _
    rw [hm1.regs _ _ hr14]
    exact BitVec.add_zero _
  · rw [hreg .r12 rfl]
    show st1.data.regs.get64 .r12 = _
    rw [hm1.regs _ _ hr12]
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf (by
      rw [show env.base 1 + BitVec.ofNat 64 0 = y.data from BitVec.add_zero _]
      exact hw0)
  · rw [hrax, hrdi1', htlsW.2]
    exact BitVec.add_zero _
  · intro p hns ho hs
    have hnf : ¬ InRange (fb (3 * tc.m3) m) (fr (3 * tc.m3)) p := fun h ↦ hns (hframe p h)
    rw [hso2 p fun h ↦ ?_, hso1 p hnf]
    rcases h with h | h | h | h
    · exact ho h
    · refine hns ?_
      rw [scratch_iff hstk1, hrsp1, hfb] at h
      rw [scratch_iff hx.st]
      omega
    · exact h
    · rw [Option.isNone_iff_eq_none, hso1 p hnf] at h
      rw [h] at hs
      exact absurd hs (by decide)
  · exact fun p hno hp ↦ hsv.2 _ (fun h ↦ h.elim hno False.elim) (hk1 p hp)
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsv1
    exact ⟨hword2 _ _ (by omega) (by omega) s1, hword2 _ _ (by omega) (by omega) s2,
      hword2 _ _ (by omega) (by omega) s3, hword2 _ _ (by omega) (by omega) s4,
      hword2 _ _ (by omega) (by omega) s5, hword2 _ _ (by omega) (by omega) s6⟩
  · intro j hj
    have e : rspOf m + BitVec.ofNat 64 j = fb (3 * tc.m3) m + BitVec.ofNat 64 (fr (3 * tc.m3) + j) := by
      unfold fb stackBelow; bv_omega
    rw [e, hframeKeep _ (by omega) (by omega), hso1 _ fun h ↦ by
      rw [Sym.inRange_iff (by have := hx.frame_noWrap; omega), hx.fb_add_toNat (by omega)] at h
      omega]
  · rcases hown' p hp with h | h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [Option.isNone_iff_eq_none] at h ⊢
      by_contra hc
      have := hk1 p (by rw [Option.isSome_iff_ne_none]; exact hc)
      rw [h] at this
      exact absurd this (by decide)
    · exact h.elim

end

end

end ProverAsm.Bus.X64.Products.Tramp
