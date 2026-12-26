module

public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Runtime.LibcWitness.OnceBlocks
public import ProverAsm.Runtime.LibcWitness.Steps
public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverAsm.Runtime.Hole

/-!
# `Once::call` meets its contract

`onceCall_run`, `onceCall_spec`: the witness's `Once::call` returns at once on the word `0` (`once_done`); on the word `3` it
stores `1` (RUNNING), keeps the word's address in its frame and calls the closure (`once_begin`); when the closure returns it
stores `0` (COMPLETE) and returns (`once_end`). The three parts are also what the pool's machine takes apart
(`OnceBeginIn`, `OnceEndIn`, `OnceDoneIn`). `Opened` is what the closure's entry has of the open call.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- A 4-byte load of a word `v`. -/
theorem load4_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 4 v) :
    env.load r off 4 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- The runtime's precondition at a smaller stack, `j` bytes below, after writes to bytes `W` it does not own, none a GOT
slot's. -/
theorem RtPre.down_off [Kraken.Labels] {rt : Runtime} {S S' j : Nat} {σ : RtState}
    {m m' : MachineData} {W : BitVec 64 → Prop} (h : RtPre rt S' σ m) (hle : S + j ≤ S')
    (hr : rspOf m' = rspOf m - BitVec.ofNat 64 j) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtPre rt S σ m' := by
  obtain ⟨⟨h1, h2, h3⟩, hinv, hla, hsc, hg, hgo⟩ := h
  have hlt := (rspOf m).isLt
  have hsr : ∀ p, scratchRet m' S p → scratchRet m S' p := fun p hp => by
    unfold scratchRet InRange at *
    rw [hr] at hp
    bv_omega
  exact ⟨⟨by rw [hr]; bv_omega, by rw [hr]; bv_omega, fun i hi => hk _ (mapped_of_scratchRet ⟨h1, h2, h3⟩ (hsr _ (inRange_ofNat hi (by omega))))⟩,
    rt.inv_frame σ _ _ hinv fun p hp => hw p fun hW => hown p hW hp, LiveApart.kept hla hk,
    fun p hp => hsc p (hsr p hp), GotSlots.frame hg fun l hl i hi => hw _ (hgot l hl i hi),
    fun l hl i hi hs' => hgo l hl i hi (hsr _ hs')⟩

theorem instrAt {b p : List Directive} {k i : Nat} (h : b.IsInfixAt p k) (hi : i < b.length) : p[k + i]? = b[i]? := by
  obtain ⟨t, ht⟩ := h
  rw [← List.getElem?_drop, ← ht, List.getElem?_append_left hi]

section
variable [Host] {k : Nat}

/-- **What the closure's entry `m1` has of the call opened at `m`**: the frame of 16 bytes with the word's address and the
return address, the caller's own return address above it, and the word off these. -/
structure Opened (k : Nat) (m m1 : MachineData) : Prop where
  rsp : rspOf m1 = rspOf m - 16#64
  ret : retOf m1 = Host.addrOf (k + off 60 + 1)
  saved : ∀ g, calleeSaved g = true → m1.regs.get64 g = m.regs.get64 g
  slot : WordAt m1.dmem (rspOf m - 8#64) 8 (reg m .rdi).toNat
  back : ∀ q, InRange (rspOf m) 8 q → m1.dmem.get? q = m.dmem.get? q
  map : ∀ q, InRange (rspOf m - 16#64) 24 q → (m1.dmem.get? q).isSome
  top : 16 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64
  nowrap : NoWrap (reg m .rdi) 4
  off : ∀ q, InRange (reg m .rdi) 4 q → ¬ InRange (rspOf m - 16#64) 24 q

/-- A step of the witness's code. -/
theorem stepAny {P : MachineState → Prop} {s : MachineState} (h : step1In Host.exe (fun _ ↦ True) (fun _ ↦ True) s P) :
    step1 Host.exe s P := allIn_all h

/-- **`Once::call` on the word `3`**: the word set to `1`, then the closure's entry. -/
theorem once_begin (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {rt : Runtime} {S : Nat} (σ : RtState) (f : Int64) (m : MachineData)
    (hpm : OncePre rt S σ f m) (hw : WordAt m.dmem (reg m .rdi) 4 3) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ m1, st = ⟨m1, f⟩ ∧ OnceCallback rt S σ m m1 ∧ WordAt m1.dmem (reg m .rdi) 4 1 ∧
      Opened k m m1) ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hpre, hdf0, ha16, -, hnw, hown, hga, hf, hnwf, -⟩ := hpm
  have hwm : Mapped m.dmem (reg m .rdi) 4 := hw.1
  rw [show Kraken.label! onceCallLabel = Host.addrOf (k + off 57) from lbl hp rfl]
  -- `oc0`: the test of the word.
  let env0 := Env.ofMachine m [(reg m .rdi, 4)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hwm, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env0.base 0 + BitVec.ofNat 64 0 = reg m .rdi := by
    rw [Env.base_ofMachine _ _ _ _ rfl]; exact BitVec.add_zero _
  have hm0 : Match env0 sOc0 m := match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial
  have hlw : env0.load 0 0 4 = BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi) 4) :=
    load4_of_wordAt (by rw [Env.ofMachine_mem0, hb0]; exact ⟨hwm, rfl⟩)
  suffices h : Eventually (step1 Host.exe) (fun st ↦ ∃ m1, st = ⟨m1, f⟩ ∧ rspOf m1 = rspOf m - 16#64 ∧ reg m1 .rdi = reg m .rsi ∧
      (∀ g, calleeSaved g = true → m1.regs.get64 g = m.regs.get64 g) ∧
      m1.dmem = put (put (put4 m.dmem (reg m .rdi) 1) (rspOf m - 8#64) (reg m .rdi)) (rspOf m - 8#64 - 8#64)
        (Host.addrOf (k + off 60 + 1)).toBitVec) ⟨m, Host.addrOf (k + off 57)⟩ by
    refine Eventually.mono (h.dfKept hdf) ?_
    rintro _ ⟨⟨m1, rfl, h1, h2, h3, h4⟩, hd⟩
    have hdf1 : m1.df = false := hd.trans hdf0
    obtain ⟨t1, t2, t3⟩ := hpre.1
    unfold onceFrame at t1 t3
    have hlt := (rspOf m).isLt
    have hfr : ∀ q, InRange (rspOf m - 16#64) 24 q → scratchRet m (S + onceFrame) q := fun q hq ↦ by
      unfold scratchRet InRange onceFrame at *; bv_omega
    have hoff : ∀ q, InRange (reg m .rdi) 4 q → ¬ InRange (rspOf m - 16#64) 24 q := fun q hq h ↦ (hown q hq).2 (hfr q h)
    have ha : ∀ q, InRange (rspOf m - 8#64) 8 q → InRange (rspOf m - 16#64) 16 q := fun q hq ↦ by
      unfold InRange at *; bv_omega
    have hb : ∀ q, InRange (rspOf m - 8#64 - 8#64) 8 q → InRange (rspOf m - 16#64) 16 q := fun q hq ↦ by
      unfold InRange at *; bv_omega
    have h24 : ∀ q, InRange (rspOf m - 16#64) 16 q → InRange (rspOf m - 16#64) 24 q := fun q hq ↦ Nat.lt_trans hq (by decide)
    have hk : Kept m.dmem m1.dmem := fun q hq ↦ by
      rw [h4]; exact put_kept _ _ _ q (put_kept _ _ _ q (put4_kept _ _ _ q hq))
    have hst : ∀ q, ¬ InRange (rspOf m - 16#64) 16 q → m1.dmem.get? q = (put4 m.dmem (reg m .rdi) 1).get? q := fun q hq ↦ by
      rw [h4]; exact (put_out fun h ↦ hq (hb q h)).trans (put_out fun h ↦ hq (ha q h))
    have hso : SameOutside m.dmem m1.dmem fun q ↦ InRange (rspOf m - 16#64) 16 q ∨ InRange (reg m .rdi) 4 q := fun q hq ↦
      (hst q fun h ↦ hq (.inl h)).trans (put4_out fun h ↦ hq (.inr h))
    have hw1 : WordAt m1.dmem (reg m .rdi) 4 1 :=
      (put4_word m.dmem (reg m .rdi) (v := 1#64) (by decide)).of_agree fun i hi ↦ hst _ fun h ↦ hoff _ (inRange_ofNat hi (by decide)) (h24 _ h)
    refine ⟨m1, rfl, ⟨⟨16, by decide, h1⟩, by rw [h1]; bv_omega, h2, hdf1, hk, fun q hq ↦ hso q fun h ↦ hq (h.imp_left fun h ↦ ?_), ?_⟩, hw1,
      h1, ?_, h3, ?_, fun q hq ↦ hso q fun h ↦ ?_, fun q hq ↦ hk q (mapped_of_scratchRet hpre.1 (hfr q hq)), ⟨by omega, t2⟩, hnw, hoff⟩
    · unfold onceFrameAt InRange onceFrame at *; bv_omega
    · refine RtPre.down_off hpre (j := 16) (by unfold onceFrame; omega) h1 hk hso (fun p hp ↦ ?_) fun l hl i hi hr ↦ ?_
      · exact hp.elim (fun h ↦ hpre.2.2.2.1 p (hfr p (h24 p h))) fun h ↦ (hown p h).1
      · exact hr.elim (fun h ↦ hpre.2.2.2.2.2 l hl i hi (hfr _ (h24 _ h))) (hga l hl i hi)
    · refine (retOf_word (x := (Host.addrOf (k + off 60 + 1)).toBitVec) ?_).trans (Int64.ofBitVec_toBitVec _)
      rw [h1, h4, show rspOf m - 16#64 = rspOf m - 8#64 - 8#64 by bv_omega]
      exact put_word _ _ _
    · rw [h4]
      refine (put_word (put4 m.dmem (reg m .rdi) 1) (rspOf m - 8#64) (reg m .rdi)).of_agree fun i hi ↦ put_out fun h ↦ ?_
      unfold InRange at h; bv_omega
    · rcases h with h | h
      · unfold InRange at *; bv_omega
      · exact hoff q h (by unfold InRange at *; bv_omega)
  refine exec_then (blk hp rfl (by simp [oc0])) e_oc0 hwf0 (fun _ h => nomatch h) hm0
    fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf0 rfl
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hpc1 := pc_cond (P := wordOf m.dmem (reg m .rdi) 4 = 0) hpc1 (by
    have hlt : wordOf m.dmem (reg m .rdi) 4 < 2 ^ 32 := by
      rw [hw.2]; decide
    simp only [SBool.eval, Sym.eval, CmpOp.apply, hlw, low]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega)
  rw [ite_eq_right (by rw [hw.2]; decide), nxt (i := 57) rfl] at hpc1
  -- `oc1`: the closure's `call_mut` word.
  let env1 := Env.ofMachine st1.data [(reg m .rdx + 32#64, 8)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd1]; exact hf.1, hnwf⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hdx1 : reg st1.data .rdx = reg m .rdx := Match.reg_eq hm0 hm1 rfl rfl
  have hm1' : Match env1 sOc1 st1.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by
      simp [Sym.eval, Env.base_ofMachine_eq]
      rw [show st1.data.regs.get64 .rdx = reg m .rdx from hdx1]
      bv_omega, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [oc1])) e_oc1 hwf1 (fun _ h => nomatch h) hpc1 hm1'
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 58) rfl] at hpc2
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq hwf1 rfl).trans hd1
  have hs2 : Saved m st2.data := hs1.trans (Match.saved hm1' hm2 hwf1 rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq hm1' hm2 rfl rfl).trans hsp1
  have hdi2 : reg st2.data .rdi = reg m .rdi :=
    (Match.reg_eq hm1' hm2 rfl rfl).trans (Match.reg_eq hm0 hm1 rfl rfl)
  have hsi2 : reg st2.data .rsi = reg m .rsi :=
    (Match.reg_eq hm1' hm2 rfl rfl).trans (Match.reg_eq hm0 hm1 rfl rfl)
  have hax2 : reg st2.data .rax = f.toBitVec := by
    show st2.data.regs.get64 .rax = _
    rw [hm2.regs .rax _ rfl]
    show env1.load 0 0 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd1]
      exact hf), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The word RUNNING, the frame, and the call.
  obtain ⟨t1, t2, t3⟩ := hpre.1
  unfold onceFrame at t1 t3
  have hlt := (rspOf m).isLt
  have hma : ∀ q, InRange (rspOf m - 16#64) 16 q → (m.dmem.get? q).isSome := fun q hq ↦ mapped_of_scratchRet hpre.1 (by
    unfold scratchRet InRange onceFrame at *; bv_omega)
  obtain ⟨d2, pc2⟩ := st2
  dsimp only at hpc2 hd2 hs2 hsp2 hdi2 hsi2 hax2
  subst hpc2
  have hc := blk hp (i := 59) (b := oc2) rfl (by simp [oc2])
  have hc' := blk hp (i := 60) (b := oc3) rfl (by simp [oc3])
  refine .step _ _ (stepAny (store32_step (instrAt hc (i := 0) (by decide)) (a := reg m .rdi) (fun p ↦ (base_addr _ _ _ p).trans ?_)
    (by rw [hd2]; exact hwm) hnw (fun _ _ ↦ trivial) rfl)) ?_
  · rw [show (0 : Int64).toBitVec = 0#64 by decide, BitVec.add_zero]; exact hdi2
  rintro _ rfl
  refine .step _ _ (stepAny (store_step (instrAt hc (i := 1) (by decide)) (a := rspOf m - 8#64) (fun p ↦ (base_addr _ _ _ p).trans ?_)
    (fun i hi ↦ put4_kept _ _ _ _ ?_) ?_ (fun _ _ ↦ trivial) rfl)) ?_
  · show reg d2 .rsp + (-8 : Int64).toBitVec = _
    rw [show (-8 : Int64).toBitVec = -8#64 by decide, hsp2, BitVec.sub_eq_add_neg]
  · show (d2.dmem.get? _).isSome
    rw [hd2]
    refine hma _ ?_
    unfold InRange; bv_omega
  · unfold NoWrap; bv_omega
  rintro _ rfl
  refine .step _ _ (stepAny (movr_step (instrAt hc (i := 2) (by decide)) rfl)) ?_
  rintro _ rfl
  refine .step _ _ (stepAny (lea_step (instrAt hc (i := 3) (by decide)) (v := rspOf m - 8#64) (fun p ↦ (base_addr _ _ _ p).trans ?_) rfl)) ?_
  · show reg d2 .rsp + (-8 : Int64).toBitVec = _
    rw [show (-8 : Int64).toBitVec = -8#64 by decide, hsp2, BitVec.sub_eq_add_neg]
  rintro _ rfl
  rw [show Host.addrOf (k + off 59 + 3 + 1) = Host.addrOf (k + off 60 + 0) from nxt (i := 59) (b := oc2) rfl]
  refine .step _ _ (stepAny (callr_step (instrAt hc' (i := 0) (by decide)) (fun i hi ↦ put_kept _ _ _ _ (put4_kept _ _ _ _ ?_)) ?_
    (fun _ _ ↦ trivial) rfl)) ?_
  · show (d2.dmem.get? (rspOf m - 8#64 - 8#64 + BitVec.ofNat 64 i)).isSome
    rw [hd2]
    refine hma _ ?_
    unfold InRange; bv_omega
  · show (rspOf m - 8#64 - 8#64).toNat + 8 ≤ 2 ^ 64
    bv_omega
  rintro _ rfl
  refine .done _ ⟨_, congrArg (Kraken.MachineState.mk _) ((congrArg Int64.ofBitVec hax2).trans (Int64.ofBitVec_toBitVec _)), ?_, hsi2, fun g hg ↦ ?_, ?_⟩
  · show rspOf m - 8#64 - 8#64 = _
    bv_omega
  · refine Eq.trans ?_ (hs2.1 g hg)
    cases g <;> first | rfl | (exact absurd hg (by decide))
  · show put (put (put4 d2.dmem (reg m .rdi) 1) (rspOf m - 8#64) (d2.regs.get64 .rdi)) (rspOf m - 8#64 - 8#64) _ = _
    rw [hd2, show d2.regs.get64 .rdi = reg m .rdi from hdi2]

/-- **The closure's return in the open call**: the word set to `0`, then `Once::call`'s return. -/
theorem once_end (hp : NativeRustcX64.Placed libc k) {m m1 m2 : MachineData} (o : Opened k m m1) (hr : rspOf m2 = rspOf m1 + 8#64)
    (hs : ∀ g, calleeSaved g = true → m2.regs.get64 g = m1.regs.get64 g)
    (hf : ∀ p, InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) p → m2.dmem.get? p = m1.dmem.get? p)
    (hw : Mapped m2.dmem (reg m .rdi) 4) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ st.data.df = m2.df ∧
      st.data.dmem = put4 m2.dmem (reg m .rdi) 0) ⟨m2, retOf m1⟩ := by
  obtain ⟨h1, h2⟩ := o.top
  have hlt := (rspOf m).isLt
  have hc := blk hp (i := 60) (b := oc3) rfl (by simp [oc3])
  have hsp : rspOf m2 = rspOf m - 8#64 := by rw [hr, o.rsp]; bv_omega
  have hfr : ∀ p, InRange (rspOf m - 16#64) 24 p → m2.dmem.get? p = m1.dmem.get? p := fun p hp' ↦ hf p (by
    rw [o.rsp]
    rw [show (rspOf m - (rspOf m - 16#64)).toNat = 16 by bv_omega]
    exact hp')
  have h8 : ∀ i < 8, InRange (rspOf m - 16#64) 24 (rspOf m - 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold InRange; bv_omega
  have h0 : ∀ q, InRange (rspOf m) 8 q → InRange (rspOf m - 16#64) 24 q := fun q hq ↦ by
    unfold InRange at *; bv_omega
  rw [o.ret]
  refine .step _ _ (stepAny (load_step (instrAt hc (i := 1) (by decide)) (a := rspOf m - 8#64) (v := reg m .rdi)
    (fun p ↦ (base_addr _ _ _ p).trans ?_) (o.slot.of_agree fun i hi ↦ hfr _ (h8 i hi)) ?_ (fun _ _ ↦ trivial) rfl)) ?_
  · rw [show (0 : Int64).toBitVec = 0#64 by decide, BitVec.add_zero]; exact hsp
  · unfold NoWrap; bv_omega
  rintro _ rfl
  refine .step _ _ (stepAny (store32_step (instrAt hc (i := 2) (by decide)) (a := reg m .rdi) (fun p ↦ (base_addr _ _ _ p).trans ?_)
    hw o.nowrap (fun _ _ ↦ trivial) rfl)) ?_
  · show reg m .rdi + (0 : Int64).toBitVec = _
    rw [show (0 : Int64).toBitVec = 0#64 by decide, BitVec.add_zero]
  rintro _ rfl
  refine .step _ _ (stepAny (lea_step (instrAt hc (i := 3) (by decide)) (v := rspOf m) (fun p ↦ (base_addr _ _ _ p).trans ?_) rfl)) ?_
  · show rspOf m2 + (8 : Int64).toBitVec = _
    rw [show (8 : Int64).toBitVec = 8#64 by decide, hsp]; bv_omega
  rintro _ rfl
  refine .step _ _ (stepAny (retq_step (instrAt hc (i := 4) (by decide)) (fun i hi ↦ put4_kept _ _ _ _ ?_) h2 (fun _ _ ↦ trivial) rfl)) ?_
  · have hq : InRange (rspOf m) 8 (rspOf m + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
    show (m2.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome
    rw [hfr _ (h0 _ hq)]
    exact o.map _ (h0 _ hq)
  rintro _ rfl
  refine .done _ ⟨retOf_congr (m := m) rfl fun q hq ↦ (put4_out fun h ↦ o.off q h (h0 q hq)).trans
    ((hfr q (h0 q hq)).trans (o.back q hq)), rfl, fun g hg ↦ ?_, rfl, rfl⟩
  refine Eq.trans ?_ ((hs g hg).trans (o.saved g hg))
  cases g <;> first | rfl | (exact absurd hg (by decide))

/-- **`Once::call` on the word `0`**: it returns at once. -/
theorem once_done (hp : NativeRustcX64.Placed libc k) {rt : Runtime} {S : Nat} (σ : RtState) (f : Int64) (m : MachineData)
    (hpm : OncePre rt S σ f m) (h0 : WordAt m.dmem (reg m .rdi) 4 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ st.data.dmem = m.dmem ∧
      Saved m st.data) ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨hpre, hdf0, ha16, hw, hnw, hown, hga, hf, hnwf, -⟩ := hpm
  have hstk0 := stackOk_zero hpre.1
  have hwm : Mapped m.dmem (reg m .rdi) 4 := by
    rcases hw with hw | hw <;> exact hw.1
  rw [show Kraken.label! onceCallLabel = Host.addrOf (k + off 57) from lbl hp rfl]
  -- `oc0`: the test of the word.
  let env0 := Env.ofMachine m [(reg m .rdi, 4)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hwm, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env0.base 0 + BitVec.ofNat 64 0 = reg m .rdi := by
    rw [Env.base_ofMachine _ _ _ _ rfl]; exact BitVec.add_zero _
  have hm0 : Match env0 sOc0 m := match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial
  have hlw : env0.load 0 0 4 = BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi) 4) :=
    load4_of_wordAt (by rw [Env.ofMachine_mem0, hb0]; exact ⟨hwm, rfl⟩)
  refine exec_then (blk hp rfl (by simp [oc0])) e_oc0 hwf0 (fun _ h => nomatch h) hm0
    fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf0 rfl
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hpc1 := pc_cond (P := wordOf m.dmem (reg m .rdi) 4 = 0) hpc1 (by
    have hlt : wordOf m.dmem (reg m .rdi) 4 < 2 ^ 32 := by
      rcases hw with hw | hw <;> rw [hw.2] <;> decide
    simp only [SBool.eval, Sym.eval, CmpOp.apply, hlw, low]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega)
  rw [ite_eq_left h0.2, lbl hp (i := 61) rfl] at hpc1
  exact Eventually.mono (ret0 hp rfl (by simp [oc4]) e_oc4 rfl rfl rfl (by decide) hpc1 hstk0 hsp1 hd1)
    fun st' ⟨g1, g2, g3, _, g5⟩ => ⟨g1, g2, g3, hs1.trans g5⟩

/-- **`Once::call`'s run**, for every runtime, given the closure's run from the word `3`. -/
theorem onceCall_run (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {rt : Runtime} {S : Nat} (Stp : MachineState → Prop) (σ : RtState) (f : Int64)
    (Q : MachineData → MachineData → MachineData → Prop) (m : MachineData) (hpm : OncePre rt S σ f m)
    (hcl : WordAt m.dmem (reg m .rdi) 4 3 → ∀ m1, OnceCallback rt S σ m m1 → Eventually (step1 Host.exe)
      (fun st ↦ RetOf (fun m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2) m1 st ∨ (AtStop st ∧ Stp st)) ⟨m1, f⟩) :
    Eventually (step1 Host.exe) (fun st ↦ RetOf (OncePost rt S σ Q) m st ∨ (AtStop st ∧ Stp st)) ⟨m, Kraken.label! onceCallLabel⟩ := by
  rcases id hpm.2.2.2.1 with h3 | h0
  · refine (once_begin hp hdf σ f m hpm h3).bind ?_
    rintro _ ⟨m1, rfl, hcb, h1, o⟩
    refine (hcl h3 m1 hcb).bind fun st h ↦ ?_
    rcases h with ⟨g1, g2, ⟨hs, hdf2, hun, hhk⟩, hq⟩ | h
    rotate_left
    · exact .done _ (.inr h)
    obtain ⟨m2, pc⟩ := st
    dsimp only at g1 g2 hs hdf2 hun hhk hq
    subst g1
    have hw2 : Mapped m2.dmem (reg m .rdi) 4 := (h1.of_agree fun i hi ↦ hun _ (.inr (inRange_ofNat hi (by decide)))).1
    refine (once_end hp o g2 hs.1 (fun p hp' ↦ hun p (.inl hp')) hw2).mono fun st ⟨e1, e2, e3, e4, e5⟩ ↦ .inl ⟨e1, e2,
      ⟨e3, fun p hp' h ↦ ?_⟩, e4.trans hdf2, fun _ ↦ ⟨m1, m2, hcb, ⟨hs, hdf2, hun, hhk⟩, hq, fun p h ↦ by rw [e5]; exact put4_kept _ _ _ p h,
        by rw [e5]; exact put4_word _ _ (by decide), fun p h ↦ by rw [e5]; exact put4_out fun h' ↦ h (.inl h')⟩,
      fun h0 ↦ absurd (h3.2.symm.trans h0.2) (by decide), ?_⟩
    · rw [e5]; exact put4_kept _ _ _ p (hs.2 p hp' (hcb.2.2.2.2.1 p h))
    · refine (HoleKept.of_sameOutside hcb.2.2.2.2.2.1 fun p hp' ↦ ?_).trans (hhk.trans (HoleKept.of_sameOutside (R := InRange (reg m .rdi) 4)
        (fun p h ↦ by rw [e5]; exact put4_out h) fun p h ↦ hw2.isSome_of_inRange h))
      rcases hp' with h | h
      · exact mapped_of_scratchRet hpm.1.1 (scratch_scratchRet (scratch_mono' hpm.1.1 (Nat.le_add_left _ _) h))
      · exact h3.1.isSome_of_inRange h
  · refine ((once_done hp σ f m hpm h0).dfKept hdf).mono fun st ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ?_
    have hdm : st.data.df = false := h5.trans hpm.2.1
    exact .inl ⟨h1, h2, savedOff_of_saved h4, hdm, fun h3 ↦ absurd (h3.2.symm.trans h0.2) (by decide),
      fun _ ↦ ⟨fun p hp ↦ by rw [h3]; exact hp, fun p _ ↦ by rw [h3]⟩, fun _ _ hn ↦ by rwa [h3]⟩

/-- **`Once::call` meets its contract**, for every runtime. -/
theorem onceCall_spec (hp : NativeRustcX64.Placed libc k) (hdf : DfKept) {rt : Runtime} {S : Nat} : OnceCallSpec rt S :=
  fun Stp σ f _ Q hcl m hm => onceCall_run hp hdf Stp σ f Q m hm.2 fun _ => hcl m hm.1

end

end

end ProverAsm.Runtime.LibcWitness
