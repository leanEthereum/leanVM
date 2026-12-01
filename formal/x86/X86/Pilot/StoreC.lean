module

public import X86.Pilot.StoreB

/-!
# `Mem::store`: the conflict through `fault`

`w13`'s third leaf has laid `Fault::Conflict { cell, had, new, hint: None }` in the frame at 8 and calls `fault`;
`C33` is the point after it returns: the box at RAX holding the fault's first 48 bytes.
-/

namespace X86.Pilot.Store

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Store_57b0a0e0

@[expose] public section

variable [AllocModel] [XHostV]

/-- The box's first 48 bytes: the fault. -/
structure BoxAt (m : MachineData) (d0 d : DataMem) (b : BitVec 64) : Prop where
  w0 : wordN d b 4 = 0
  w4 : wordN d (b + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 (cOf m)
  w8 : word d (b + BitVec.ofNat 64 8) = word d0 (cA m d0)
  w16 : word d (b + BitVec.ofNat 64 16) = word d0 (cA m d0 + BitVec.ofNat 64 8)
  w24 : word d (b + BitVec.ofNat 64 24) = vlo m
  w32 : word d (b + BitVec.ofNat 64 32) = vhi m
  w40 : word d (b + BitVec.ofNat 64 40) = 0

/-- Back from `fault`. -/
structure C33 (k : Nat) (m : MachineData) (st st3 : MachineState) : Prop where
  pc : st3.pc = Host.addrOf (k + 33)
  rsp : rspOf st3.data = F m + BitVec.ofNat 64 8
  cs : ∀ r, calleeSaved r = true → reg st3.data r = reg st.data r
  cf : CallFrame st.data (F m) (ws m) st3.data
  nz : reg st3.data .rax ≠ 0
  al : (reg st3.data .rax).toNat % 16 = 0
  fr : Fresh st.data.dmem st3.data.dmem (reg st3.data .rax) 56
  adds : Adds st.data.dmem st3.data.dmem (reg st3.data .rax) 56
  box : BoxAt m st.data.dmem st3.data.dmem (reg st3.data .rax)
  frame : SameOutside st.data.dmem st3.data.dmem (fun q => InRange (reg st3.data .rax) 56 q ∨
    InRange base size q ∨ InRange (W 424 m) (stack + 424) q)

omit [AllocModel] [XHostV] in
theorem apart_sub {a b c : BitVec 64} {n N n' : Nat} (h : Apart a n b N) (h1 : b.toNat ≤ c.toNat)
    (h2 : c.toNat + n' ≤ b.toNat + N) : Apart a n c n' := by
  unfold Apart at h ⊢
  omega

theorem errCall {k : Nat} {m : MachineData} (hfault : Spec (Labels.label faultL) ExecFault.Pre ExecFault.Post)
    (hpre : Pre m) {st : MachineState} (hA : A13 k m st) (hwf : (E13 k m st).WF) {st2 : MachineState}
    (hm2 : Match (E13 k m st) w13.S2 st2.data) (hpc2 : Stop.Ok (E13 k m st) k st2 (.call faultL 33)) :
    Eventually (stepX) (C33 k m st) st2 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have e1 := w13_leaves
  simp only [Bool.and_eq_true] at e1
  obtain ⟨⟨⟨-, -⟩, hE⟩, -⟩ := e1
  unfold errOk at hE
  ok_split hE with hcs hdi hsp h8 h12 h16 h24 h32 h40 h48 hww hrg
  obtain ⟨hcm, -, -, -⟩ := cellOk hpre hA
  have hFd : Mapped st.data.dmem (F m) 104 := hwf.mapped 0 _ _ rfl
  have hFn : NoWrap (F m) 104 := hwf.noWrap 0 _ _ rfl
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (F m) 56) :=
    (frR hm2 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff (hFn.mono (by decide))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only at h1 h2; omega
  have hsp2 : rspOf st2.data = F m := by reg_fast [E13] []
  have hdi2 : st2.data.regs.get64 .rdi = F m + BitVec.ofNat 64 8 := by reg_fast [E13] []
  have hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := hm2.calleeSaved hcs
  have hWf : (F m - BitVec.ofNat 64 (stack + 16)).toNat = (F m).toNat - (stack + 16) :=
    toNat_below (by omega_only [g2, g3])
  have hW16 : W 16 st2.data = F m - BitVec.ofNat 64 (stack + 16) := by unfold W; rw [hsp2]
  have hWn : NoWrap (F m - BitVec.ofNat 64 (stack + 16)) (stack + 24) := by
    unfold NoWrap; omega_only [hWf, g2, g3, g4]
  have hF8 : (F m + BitVec.ofNat 64 8).toNat = (F m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [g2, g3, g4])
  have hG := hpre.stk.wG
  unfold Apart at hG
  have hPf : ExecFault.Pre st2.data := by
    have hf : ExecFault.fOf st2.data = F m + BitVec.ofNat 64 8 := hdi2
    have h0 := mapped_sub hpre.stk.wMap hpre.stk.wNw (b := F m - BitVec.ofNat 64 (stack + 16)) (n' := stack + 24)
      (by omega_only [hWf, g1, g2, g3]) (by omega_only [hWf, g1, g2, g3])
    have hWm := (hA.cf.kept_of h0 fun i hi => notArr_of hpre.pg hWn
      (fun hc => apart_sub (hpre.aW hc) (by omega_only [hWf, g1, g2, g3]) (by omega_only [hWf, g1, g2, g3])) hi).of_kept
      hk2
    refine ⟨⟨by rw [hsp2]; omega_only [g2, g3], by rw [hW16]; exact hWm, by rw [hW16]; exact hWn,
      by rw [hW16]; unfold Apart; omega_only [hWf, g1, g2, g3, hG], hm2.df.trans (hA.cf.df.trans hpre.stk.df)⟩,
      by rw [hf]; exact (mapped_sub hFd hFn (by omega_only [hF8]) (by omega_only [hF8])).of_kept hk2,
      by rw [hf]; unfold NoWrap; omega_only [hF8, g2, g3, g4],
      by rw [hf, hW16]; unfold Apart; omega_only [hF8, hWf, g2, g3],
      by rw [hf]; unfold Apart; omega_only [hF8, g1, g2, g3, hG]⟩
  have hcf2 : CallFrame st.data (F m) (ws m) st2.data :=
    CallFrame.walk1 (CallFrame.rebase hA.cf hA.cf.df fun _ h => h) hm2 hwf hww (r := 0) rfl rfl (by decide)
  refine CallFrame.step hcf2 hpc2 hfault hPf (X := fun q => st2.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (W 16 st2.data) (stack + 16) q) (fun d' hq => ⟨hq.2.2.2.2.2.1.mono fun q hq' => ?_, hq.2.2.2.2.2.2⟩)
    (fun p hp j hj hx => ?_) fun st3 hpc3 hsp3 hq hcf3 hcs3 => .done _ ?_
  · rcases hq' with h | h | h
    · obtain ⟨hi, hqq⟩ := inRange_eq h
      left; rw [← hqq]; exact hq.2.2.1.2.1 _ hi
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hq : (F m + BitVec.ofNat 64 (p.1 + j)).toNat = (F m).toNat + (p.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, hp1, hj])
    rcases hx with hx | hx | hx
    · have := (hFd.of_kept hk2) (p.1 + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
    · have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      revert hx
      rw [inRange_iff b0]
      omega_only [hq, g1, g2, g3, hG, hp1, hj]
    · revert hx
      rw [hW16, inRange_iff (hWn.mono (by omega_only []))]
      omega_only [hq, hWf, g2, g3, hp1, hj]
  obtain ⟨hnz, hal, hF, hadd, hcp, hfr, hsv⟩ := hq
  have hf : ExecFault.fOf st2.data = F m + BitVec.ofNat 64 8 := hdi2
  rw [hf] at hcp
  have hl2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf2 fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    revert h
    rw [inRange_iff (hFn.mono (by decide)), toNat_add_ofNat _ _ (by omega_only [b0, hi])]
    omega_only [g1, g2, g3, hG, hi]
  have mvN : ∀ o n, o + n ≤ 48 → wordN st3.data.dmem (reg st3.data .rax + BitVec.ofNat 64 o) n =
      wordN st2.data.dmem (F m + BitVec.ofNat 64 (8 + o)) n := fun o n h =>
    (wordN_move hcp (by omega)).trans (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])
  have mv : ∀ o, o + 8 ≤ 48 → word st3.data.dmem (reg st3.data .rax + BitVec.ofNat 64 o) =
      word st2.data.dmem (F m + BitVec.ofNat 64 (8 + o)) := fun o h =>
    (word_move hcp (by omega)).trans (by rw [BitVec.add_assoc, ← BitVec.ofNat_add])
  have fw : ∀ o, o + 8 ≤ 104 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w13.S2.mem 0 o 8).eval (E13 k m st) :=
    fun o ho => hm2.word hwf (r := 0) (sz := 104) (by rw [hrg]; rfl) rfl ho
  have fwN : ∀ o, o + 4 ≤ 104 → wordN st2.data.dmem (F m + BitVec.ofNat 64 o) 4 =
      (loadSym w13.S2.mem 0 o 4).eval (E13 k m st) :=
    fun o ho => match_wordN hm2 hwf (r := 0) (sz := 104) (by rw [hrg]; rfl) rfl ho (by decide)
  have hc32 : cOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine ⟨hpc3, by rw [hsp3, hsp2], fun r hr => (hcs3 r hr).trans (hcs2 r hr), hcf3, hnz, hal,
    ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, ⟨by rw [hadd.1], fun q hq => (hadd.2 q hq).trans (hl2 q),
        (hl2 _).symm.trans hadd.3⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (hf2.trans hfr).mono fun q hq => ?_⟩
  · by_cases hin : InRange (F m) 56 (reg st3.data .rax + BitVec.ofNat 64 i)
    · exfalso
      obtain ⟨hi', hq⟩ := inRange_eq hin
      have := (hFd.of_kept hk2) _ (by omega : (reg st3.data .rax + BitVec.ofNat 64 i - F m).toNat < 104)
      rw [hq, hF.2.1 i hi] at this
      exact absurd this (by decide)
    · rw [← hf2 _ hin]; exact hF.2.1 i hi
  · have h := mvN 0 4 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, fwN 8 (by decide), h8]; rfl
  · rw [mvN 4 4 (by decide), fwN 12 (by decide), h12]
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp) = _
    rw [show st.data.regs.get64 .rbp = _ from hA.rbp, trunc32, BitVec.toNat_ofNat]
    congr 1
    omega
  · rw [mv 8 (by decide), fw 16 (by decide), h16]
    show (E13 k m st).load 1 0 8 = _
    unfold E13
    rw [load_eq (r := 1) rfl hcm (by decide), BitVec.add_zero]
  · rw [mv 16 (by decide), fw 24 (by decide), h24]
    show (E13 k m st).load 1 8 8 = _
    unfold E13
    rw [load_eq (r := 1) rfl hcm (by decide)]
  · rw [mv 24 (by decide), fw 32 (by decide), h32]; exact hA.r15
  · rw [mv 32 (by decide), fw 40 (by decide), h40]; exact hA.r14
  · rw [mv 40 (by decide), fw 48 (by decide), h48]; rfl
  · have hWw : NoWrap (W 424 m) (stack + 424) := by unfold NoWrap; omega_only [g4]
    rcases hq with hq | hq | hq | hq
    · right; right
      revert hq
      rw [inRange_iff (hFn.mono (by decide)), inRange_iff hWw]
      omega_only [g1, g2, g3]
    · exact .inl hq
    · exact .inr (.inl hq)
    · right; right
      revert hq
      rw [hW16, inRange_iff (hWn.mono (by omega_only [])), inRange_iff hWw]
      omega_only [hWf, g1, g2, g3]

end

end X86.Pilot.Store
