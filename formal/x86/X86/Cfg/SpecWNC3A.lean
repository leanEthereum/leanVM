module

public import X86.Cfg.SpecWNC3Kit

/-!
# `product::polynomial`'s pool task, every step's writes confined: the prologue, the exit, the sums' block

The pilot's `entry`, `exit`, `istep` over `wstepX Alloc.Reg (Wt m)`: the walks write the pushes (`covSA`) or the frame
(`covF`); `posix_memalign` its stack and the result word (`hWp`).
-/

namespace X86.Pilot.NC3Entry

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The prologue**: the first item's head, or the exit. -/
theorem entryW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st => H36 k c m (sOf m) st ∨ X403 k c m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmS, hnS⟩ := mapSA hpre (Kept.refl m.dmem)
  pre_facts hpre
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := by env_auto
  have hm0 : Match E0 SE m := by match_auto using [SE] [sa48]
  ok_split wE_ok with hsp1 hbp1 hkp1 hsv1 hww1 hrg1
  walk_leavesWX hp wE hwf0
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm0 [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hcf1 := cf_entry (fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho) hmS hm1.df hk1
  have hrsp1 : rspOf st1.data = F m + BitVec.ofNat 64 35552 := by
    rw [show rspOf st1.data = _ from reg_of hm1 hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 32) = _
    rw [ptr0 rfl]
    exact rsp_prologue m
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := by reg_auto []
  have hst1 : SameOutside m.dmem st1.data.dmem
      (fun p => (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43856) := by frame_auto [hf1]
  have kC := hpre.cK
  have kL := hpre.lK
  have lC := hpre.lC
  unfold KN at kC kL hpre_kNw
  rw [Apart] at kC kL lC
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clo m + BitVec.ofNat 64 o) = cw m o := fun o ho => by
    keep_auto [hst1]
  have hon1 : word st1.data.dmem ONES = onesV := by
    rw [← hpre.lV]
    refine hst1.word fun j hj h => ?_
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega
  obtain ⟨hmF, hnF⟩ := mapF hpre hk1
  rw [NoWrap] at hnF
  have hmC := hpre.cMap.of_kept hk1
  have hmL := hpre.lMap.of_kept hk1
  have hmS1 := hmS.of_kept hk1
  let EP := Env.ofMachine st1.data [(F m, 35584), (SA m, 56), (clo m, 40), (ONES, 8)] (fun _ => 0) 0
  have hwfP : EP.WF := by env_auto
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 2 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 2) rfl hmC ho).trans (hcl1 o ho)
  have hl3 : (Sym.load 3 0 8).eval EP = onesV := by
    show EP.load 3 0 8 = _
    rw [load_eq (r := 3) rfl hmL (by decide), BitVec.add_zero]
    exact hon1
  have hrdi : st1.data.regs.get64 .rdi = clo m := reg_all hm1 hkp1 (by simp)
  have hrsi : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := reg_all hm1 hkp1 (by simp)
  have hrdx : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := reg_all hm1 hkp1 (by simp)
  have h0 : Match EP (init [35584, 56, 40, 8] [(.rsp, .ptr 0 35552), (.rbp, .ptr 1 40), (.rdi, .ptr 2 0)]
      [(onesL, 3)]) st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 35552).symm,
      hrbp1.trans (eval_ptr rfl 40).symm, hrdi.trans (ptr0 rfl).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hmP : Match EP SP st1.data := h0.withAlign (by rw [Env.base_eq (b := F m) (n := 35584) rfl]; omega)
  ok_split wP_ok with f0 ww0 rg0 f1 it1 s72 s88 s112 s120 s128 s136 s448 ww1 rg1
  have hcf : ∀ (st' : MachineState) {S : SState}, Match EP S st'.data → ∀ {lim : List (Nat × Nat × Nat)},
      writesWithin S lim = true → limIn lim 0 35584 = true →
      SameOutside st1.data.dmem st'.data.dmem (limF m lim) ∧ CallFrame m (SA m) (ws m) st'.data := by
    intro st' S hm' lim hw hin
    have hf := frW hm' hwfP hw rfl hin
    exact ⟨hf, hcf1.keep hf (fun p hp i hi h => by
      have := limF_lo g1 hin _ h
      unfold Lo at this
      have hp8 : p.1 + 8 ≤ 56 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at this
      omega) hm'.df (hm'.kept hwfP)⟩
  have hdn : ∀ {d : DataMem} {lim : List (Nat × Nat × Nat)}, limIn lim 0 35584 = true →
      SameOutside st1.data.dmem d (limF m lim) → SameOutside m.dmem d (Wr m (sOf m)) := fun hin hf =>
    (hst1.trans hf).mono fun p h => .inr (.inl (inT0 hpre (h.elim id fun h => by
      have := limF_lo g1 hin _ h
      unfold Lo at this
      omega)))
  walk_leavesWX hp wP hwfP
    (allWithin_box wP wP_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hpc1 hmP []
  · -- An empty range.
    have hes : eOf m ≤ sOf m := by unfold sOf eOf; leaf_nat hc [hrsi, hrdx]
    obtain ⟨hf2, hcf2⟩ := hcf st' hm' ww0 (by decide)
    unfold frOk at f0
    ok_split f0 with hsp0 hbp0
    refine .done _ (.inr ⟨hpc', by reg_auto [], by reg_auto [], hcf2,
      ⟨fun i h1 h2 => absurd h2 (by omega), ?_⟩⟩)
    rw [show Wr m (eOf m) = Wr m (sOf m) by unfold Wr; rw [Nat.sub_eq_zero_of_le hes, Nat.sub_self]]
    exact hdn (by decide) hf2
  · -- The first item's head.
    have hlt : sOf m < eOf m := by unfold sOf eOf; leaf_nat hc [hrsi, hrdx]
    obtain ⟨hf2, hcf2⟩ := hcf st' hm' ww1 (by decide)
    unfold frOk at f1
    ok_split f1 with hsp2 hbp2
    unfold itOk at it1
    ok_split it1 with hbx2 h132 h142
    have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 35584) (by rw [rg1]; rfl) rfl ho
    have hk2 : Kept m.dmem st'.data.dmem := hk1.trans (hm'.kept hwfP)
    refine .done _ (.inl ⟨hpc', Nat.le_refl _, hlt, by reg_auto [],
      ⟨by reg_auto [], by reg_auto [], by reg_auto [], by reg_auto [], hcf2, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      ⟨fun i h1 h2 => absurd h2 (by omega), hdn (by decide) hf2⟩, hk2, Kept.refl _, SameOutside.refl _ _⟩)
    · rw [hW 88 (by decide), s88]; exact hl1 24 (by decide)
    · rw [hW 112 (by decide), s112]; exact hl1 32 (by decide)
    · rw [hW 120 (by decide), s120]; exact hl1 16 (by decide)
    · rw [hW 128 (by decide), s128]; exact hl1 8 (by decide)
    · rw [hW 136 (by decide), s136]; exact hrdx
    · intro t ht
      rw [hW (448 + 8 * t) (by omega), beq_iff_eq.mp (List.all_eq_true.mp s448 t (by simp; omega))]
      exact hl3
    · rw [hW 72 (by decide), s72, show (Sym.reg .rsi).eval EP = _ from hrsi]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)

/-! ## The exitW -/

/-- **The exit**: the pops and the return, every item done. -/
theorem exitW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X403 k c m st) : Eventually (wstepX Alloc.Reg (Wt m)) (Ret c m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hX.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SX st.data := by match_auto using [SX, fr] [hX.rsp, hX.rbp]
  ok_split wX_ok with ex ww0 rg0
  unfold exitOk at ex
  ok_split ex with hsp hpop
  walk_leavesWX hp wX hwf
    (allWithin_cov wX wX_w nofun) hX.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hcf := hX.cf.keep hf1 (fun _ _ _ _ ⟨q, hq, _⟩ => by simp at hq) hm'.df (hm'.kept hwf)
  refine .done _ ⟨exit_ret (r := 1) rfl hmS (o := 48) (by decide) (hX.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun i h1 h2 => ?_, hX.dn.frame.trans hf1 |>.mono fun p h => h.elim id fun ⟨q, hq, _⟩ => by simp at hq,
    exit_saved hm' rfl hmS hpop (fun p hp => ?_) (fun q hq hn => ?_), hcf.kept, hcf.df⟩
  · refine oo_keep (hX.dn.done i h1 h2) ?_ hf1 (hm'.kept hwf) fun _ ⟨q, hq, _⟩ => by simp at hq
    have o0 := hpre.oNw
    unfold NoWrap oN outS slotA at o0
    unfold NoWrap slotA
    have : 48 * (i - sOf m) + 48 ≤ 48 * (eOf m - sOf m) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hlt : (outB m + BitVec.ofNat 64 (48 * sOf m)).toNat + 48 * (i - sOf m) < 2 ^ 64 := by omega
    have e : outB m + BitVec.ofNat 64 (48 * i) =
        outB m + BitVec.ofNat 64 (48 * sOf m) + BitVec.ofNat 64 (48 * (i - sOf m)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 48 * sOf m + 48 * (i - sOf m) = 48 * i by omega]
    rw [e, toNat_add_ofNat _ _ hlt]
    omega
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hX.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.NC3Entry

namespace X86.Pilot.NC3Item

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **An item's head**: `posix_memalign` of the sums. -/
theorem istepW {k : Nat} (hp : Placed code k)
    (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin
      RustAllocNN.PmOk) {c : Cf} {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H36 k c m i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ sp, A43 k c m i st.data.dmem sp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SI st.data := by match_auto using [SI, fr] [hI.rsp, hI.fx.rbp]
  ok_split wI_ok with hc hdi hsi hdx hkp hs0 hww hrg
  unfold kp at hkp
  walk_leavesWX hp wI hwf
    (allWithin_box wI wI_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hH.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 10984, 10992)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 10984 := by reg_auto []
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 32 := reg_of hm1 hsi
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 49152 := reg_of hm1 hdx
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hF24 : (F m + BitVec.ofNat 64 24).toNat = (F m).toNat + 24 := f_add hpre (by decide)
  have h109 := f10984 hpre
  have hwin : (win st1.data).toNat + stack = (F m).toNat + 24 := by
    have hFl := (F m).isLt
    have hs : stack % 2 ^ 64 = stack := Nat.mod_eq_of_lt (by omega)
    unfold win; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hs, hsp1, hF24]
    omega
  have gK := hpre.gK
  have k0 := hpre.kNw
  unfold Apart KN at gK
  unfold NoWrap KN at k0
  have bw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bw
  have hk01 := hk.trans hk1
  have hmw : Mapped st1.data.dmem (win st1.data) (stack + 8) :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by unfold KN; omega)).of_kept hk01
  have e8 : (F m + BitVec.ofNat 64 10984).toNat + 8 = (F m).toNat + 10992 := by rw [h109]
  have hmp : Mapped st1.data.dmem (F m + BitVec.ofNat 64 10984) 8 :=
    (mapped_sub hmF (by unfold NoWrap; exact hnF) (Nat.le_trans (Nat.le_add_right _ 10984) (Nat.le_of_eq h109.symm))
      (by rw [e8]; omega_only [])).of_kept hk1
  have hnw109 : (F m + BitVec.ofNat 64 10984).toNat + 8 ≤ 2 ^ 64 :=
    by rw [e8]; omega_only [hnF]
  have hPre : PosixMemalignPre st1.data :=
    ⟨⟨by rw [hsp1, hF24]; omega, hmw, by unfold NoWrap; omega, by unfold Apart; omega, hdf1⟩,
      by show Mapped _ (st1.data.regs.get64 .rdi) 8; rw [hdi1]; exact hmp,
      by show NoWrap (st1.data.regs.get64 .rdi) 8; rw [hdi1]; exact hnw109,
      by show Apart (st1.data.regs.get64 .rdi) 8 _ _; rw [hdi1]; unfold Apart; rw [h109]; omega,
      by show Apart (st1.data.regs.get64 .rdi) 8 _ _; rw [hdi1]; unfold Apart; rw [h109]; omega⟩
  -- The callee's bytes: the slot, the new block (not data memory before), the registry, its stack.
  let X : BitVec 64 → Prop := fun q => InRange (F m + BitVec.ofNat 64 10984) 8 q ∨ st1.data.dmem.get? q = none ∨
    InRange base size q ∨ InRange (win st1.data) stack q
  have hQ : ∀ d', RustAllocNN.PmOk st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := by
    rintro d' ⟨⟨h1, -, hsv⟩, hax⟩
    obtain ⟨-, hFr, -, -, hAF⟩ := h1 hax
    refine ⟨hAF.mono fun q h => ?_, hsv⟩
    rcases h with (h | h) | h | h
    · exact .inl (by rw [← hdi1]; exact h)
    · obtain ⟨j, hj, rfl⟩ := in_off h
      exact .inr (.inl (hFr.2.1 j hj))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hkd1 : Kept st.data.dmem st1.data.dmem := hk1
  have hXZ : ∀ q, X q → Z m st.data.dmem q ∧ (Lo m q → q.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ q.toNat) := by
    intro q h
    rcases h with h | h | h | h
    · rw [inRange_iff hnw109, h109] at h
      exact ⟨.inl ⟨⟨by omega, by omega⟩, by unfold Cs; omega⟩, fun _ => by omega⟩
    · refine ⟨.inr (.inr ?_), fun ⟨a, b⟩ => absurd h (stk_out hpre hk01 ⟨a, by omega⟩).2⟩
      cases hq : st.data.dmem.get? q with
      | none => rfl
      | some v => have := hkd1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
    · refine ⟨.inr (.inl h), fun ⟨a, b⟩ => absurd h (stk_out hpre hk01 ⟨a, by omega⟩).1⟩
    · rw [inRange_iff (by omega)] at h
      exact ⟨.inl ⟨⟨by omega, by omega⟩, by unfold Cs; omega⟩, fun _ => by omega⟩
  have hWp : ∀ p, Alloc.PmWin st1.data p → Wt m p := by
    rintro p (h | h)
    · unfold Alloc.Win at h
      rw [inRange_iff (by omega_only [hwin, g2, g3, g4, g5])] at h
      exact .inr (.inl (inRange_of_nat (by unfold KN; omega_only [g5]) (by omega_only [h, hwin, g1])
        (by unfold KN; omega_only [h, hwin, g1, g2, g3, g4])))
    · rw [show reg st1.data .rdi = _ from hdi1, inRange_iff hnw109, h109] at h
      exact covF hpre p (by omega_only [h]) (by omega_only [h])
  refine CallFrame.stepWX (env := E) hF1.cf hpc1 hpm hPre hWp (X := X) hQ
    (ws_avoidZ hpre hk fun q h => (hXZ q h).1)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨word st2.data.dmem (F m + BitVec.ofNat 64 10984), ?_⟩
  have hS2 := (hQ _ hq).1
  obtain ⟨⟨h1, -, hsv⟩, hax⟩ := hq
  obtain ⟨hne, hFr, hal, -, -⟩ := h1 hax
  simp -failIfUnchanged only [reg] at hne hFr hal hax
  rw [hdi1] at hne hFr hal
  rw [hdx1] at hFr
  rw [hsi1] at hal
  refine ⟨hpc2, it_keep hpre hI (hf1.trans hS2) (fun q h => h.elim (fun h => .inl (hX1 q h))
      fun h => (hXZ q h).1) (fun q h hl => h.elim (fun h => limF_av (lo := 72) (hi := 80) (by decide) q h)
      fun h => (hXZ q h).2 hl) (by rw [rsp_back hsp1 hsp2]) ?_ ?_ ?_ ?_
      (hcf2.df.trans hI.fx.cf.df.symm) (hk1.trans hsv.2.1), hax, rfl,
    ⟨hne, hFr.1, hFr.2.2.1, hFr.2.2.2, fun b hb => ?_⟩, hal (by decide) (by decide)⟩
  · rw [hcs2 .rbp rfl]; exact hrbp1
  · rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp)
  · rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)
  · rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp)
  · have h0 := hFr.2.1 b hb
    cases hq : st.data.dmem.get? (word st2.data.dmem (F m + BitVec.ofNat 64 10984) + BitVec.ofNat 64 b) with
    | none => rfl
    | some v => have := hkd1 _ (by rw [hq]; rfl); rw [h0] at this; exact absurd this (by decide)

end

end

end X86.Pilot.NC3Item
