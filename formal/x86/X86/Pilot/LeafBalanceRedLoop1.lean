module

public import X86.Pilot.LeafBalanceRedMc

/-!
# `prove_balance`: the reduce loop's copies (1108 to 1118)

From `LB` at block `b`: the walk `wB` and `memcpy(frame 672, frame 160, 192)` (the accumulator copied, `C1114`), the
walk `wC` and `memcpy(frame 864, partial b, 192)` (`C1118`). Each cut keeps `LB`'s registers, writes only `XR` since
`sq`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

section
variable [XHost] [AllocModel]

variable (k K : Nat)

/-- What the loop's points share (RSP at the base), relative to `sq`. -/
structure LR (m : MachineData) (sq : MachineState) (p : BitVec 64) (nb b : Nat) (st : MachineState) : Prop where
  lt : b < nb
  rsp : rspOf st.data = B m
  r13 : reg st.data .r13 = fa m 864
  r14 : reg st.data .r14 = fa m 160
  r15 : reg st.data .r15 = fa m 672
  rbx : reg st.data .rbx = p + BitVec.ofNat 64 (192 * nb)
  rbp : reg st.data .rbp = reg sq.data .rbp
  fr : SameOutside sq.data.dmem st.data.dmem (XR K m)
  kept : Kept sq.data.dmem st.data.dmem
  df : st.data.df = sq.data.df

/-- **The accumulator copied** (1114) to 672. -/
structure C1114 (m : MachineData) (sq : MachineState) (p : BitVec 64) (nb b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1114)
  lr : LR K m sq p nb b st
  r12 : reg st.data .r12 = p + BitVec.ofNat 64 (192 * b)
  cp : ∀ i < 24, word st.data.dmem (fa m (672 + 8 * i)) = parW sq.data.dmem p b (8 * i)

/-- **The partial copied** (1118) to 864. -/
structure C1118 (m : MachineData) (sq : MachineState) (p : BitVec 64) (nb b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1118)
  lr : LR K m sq p nb b st
  r12 : reg st.data .r12 = p + BitVec.ofNat 64 (192 * b)
  cp : ∀ i < 24, word st.data.dmem (fa m (672 + 8 * i)) = parW sq.data.dmem p b (8 * i)
  pt : ∀ i < 24, word st.data.dmem (fa m (864 + 8 * i)) = word sq.data.dmem (p + BitVec.ofNat 64 (192 * b + 8 * i))

variable {k K} {C : LeafBalanceModel.Callees} {I : In} {m : MachineData}

theorem LB.lr {sq : MachineState} {p : BitVec 64} {nb b : Nat} {st : MachineState} (h : LB k K m sq p nb b st) :
    LR K m sq p nb b st := ⟨h.lt, h.rsp, h.r13, h.r14, h.r15, h.rbx, h.rbp, h.fr, h.kept, h.df⟩

omit [XHost] in
/-- `XR` writes compose. -/
theorem xr_trans {d1 d2 d3 : DataMem} (h1 : SameOutside d1 d2 (XR K m)) {X : BitVec 64 → Prop}
    (h2 : SameOutside d2 d3 X) (hX : ∀ q, X q → XR K m q) : SameOutside d1 d3 (XR K m) :=
  (h1.trans h2).mono fun q h => h.elim id (hX q)

/-- **`LR` through a walk writing the return slot and a `memcpy` into frame `a`**: the registers the walk keeps and
`memcpy` saves. -/
theorem LR.mc (hpre : Pre C I K m) (hK : 64 ≤ K) {sq : MachineState} {p : BitVec 64} {nb b : Nat}
    {st st1 st2 : MachineState} (h : LR K m sq p nb b st) {lim : List (Nat × Nat × Nat)} (hl : limXR lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m lim)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df)
    (hr1 : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st1.data q = reg st.data q) {a : Nat}
    (ha : a = 160 ∨ a = 672 ∨ a = 864 ∨ a = 1216) (hf2 : SameOutside st1.data.dmem st2.data.dmem (MW K m a))
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r)
    (hdf2 : st2.data.df = st1.data.df) (hrsp : rspOf st2.data = B m) : LR K m sq p nb b st2 := by
  have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st2.data q = reg st.data q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact (hcs _ rfl).trans (hr1 _ (by simp))
  exact ⟨h.lt, hrsp, (hr .r13 (by simp)).trans h.r13, (hr .r14 (by simp)).trans h.r14,
    (hr .r15 (by simp)).trans h.r15, (hr .rbx (by simp)).trans h.rbx, (hr .rbp (by simp)).trans h.rbp,
    xr_trans (xr_trans h.fr hf1 fun q => xr_fw hpre hK hl) hf2 fun q => mw_xr ha hpre,
    h.kept.trans (hk1.trans hk2), hdf2.trans (hdf1.trans h.df)⟩

/-- **The accumulator's copy** (1108 to 1114). -/
theorem cp1108 (hK : 64 ≤ K) {Kc Kg D : Nat} (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m)
    {sq : MachineState} (hbd0 : Body K m sq) {p : BitVec 64} {nb b : Nat} {st : MachineState}
    (h : LB k K m sq p nb b st) : Eventually stepX (C1114 k K m sq p nb b) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM0, fN⟩ := frame_ok hpre (by omega) hbd0
  have fM := fM0.of_kept h.kept
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1114)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := h.rsp.trans (b0_add m).symm
  have hm : Match E LeafBalanceRedW.S0 st.data := by match_with using [LeafBalanceRedW.S0] [hrsp] [hal]
  ok_split LeafBalanceRedW.wB_ok with kp dx si di sp l24 ww rg
  walk_open hp LeafBalanceRedW.wB hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hr1 : ∀ q ∈ LeafBalanceRedW.csR, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 kp hq
  have hdst : Memcpy.dst st1.data = fa m 672 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact h.r15
  have hsrc : Memcpy.src st1.data = fa m 160 := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]
    exact h.r14
  have hlen : Memcpy.len st1.data = 192 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 dx]; rfl
  have f160 := fa_toNat hpre (m := m) (o := 160) (by decide)
  have f672 := fa_toNat hpre (m := m) (o := 672) (by decide)
  obtain ⟨sM, sN⟩ := part_ok fM0 fN (h.kept.trans hk1) (b := fa m 160) (n := 192) (by omega) (by omega)
  obtain ⟨dM, -⟩ := part_ok fM0 fN (h.kept.trans hk1) (b := fa m 672) (n := 192) (by omega) (by omega)
  have hP := mcPre hpre hK hbd0 (h.kept.trans hk1) hs1 (a := 672) (by decide) hdst hsrc hlen sM sN
    (by omega) (by omega) (hm1.df.trans (h.df.trans (hbd0.df.trans hpre.stk.df)))
  refine call_leaf hpc1 hc.mc hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hf2, hk2, hcs2, hdf2, hw2⟩ := mcPost hpre hK hs1 hdst hsrc hlen sM dM hq
  have hrsp2 : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, b0_add]
  have hA : Ag st.data.dmem st1.data.dmem (fa m 160) 192 := fwAg (by omega) hpre hf1 (by decide) (by decide)
  refine ⟨hpc2, h.lr.mc hpre hK (by decide) hf1 hk1 hm1.df (fun q hq => hr1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [LeafBalanceRedW.csR])) (by decide) hf2 hk2 hcs2 hdf2
      hrsp2, (hcs2 .r12 rfl).trans ((hr1 .r12 (by simp [LeafBalanceRedW.csR])).trans h.r12), fun i hi => ?_⟩
  rw [hw2 _ (by omega_only [hi])]
  exact (hA.word (o := 8 * i) (by omega_only [hi])).trans (by rw [at_fa]; exact h.acc i hi)

/-- **The partial's copy** (1114 to 1118). -/
theorem cp1114 (hK : 64 ≤ K) {Kc Kg D : Nat} (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m)
    {sq : MachineState} (hbd0 : Body K m sq) {p : BitVec 64} {nb b : Nat}
    (hpM : Mapped sq.data.dmem p (192 * nb)) (hpN : NoWrap p (192 * nb))
    (hpA : Apart p (192 * nb) (Stack K m).1 (Stack K m).2) {st : MachineState}
    (h : C1114 k K m sq p nb b st) : Eventually stepX (C1118 k K m sq p nb b) st := by
  have hlr := h.lr
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM0, fN⟩ := frame_ok hpre (by omega) hbd0
  have fM := fM0.of_kept hlr.kept
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1118)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hlr.rsp.trans (b0_add m).symm
  have hm : Match E LeafBalanceRedW.S0 st.data := by match_with using [LeafBalanceRedW.S0] [hrsp] [hal]
  ok_split LeafBalanceRedW.wC_ok with kp dx si di sp l24 ww rg
  walk_open hp LeafBalanceRedW.wC hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hr1 : ∀ q ∈ LeafBalanceRedW.csR, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 kp hq
  have hdst : Memcpy.dst st1.data = fa m 864 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact hlr.r13
  have hsrc : Memcpy.src st1.data = p + BitVec.ofNat 64 (192 * b) := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si]
    exact h.r12
  have hlen : Memcpy.len st1.data = 192 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 dx]; rfl
  have hlt := hlr.lt
  have f864 := fa_toNat hpre (m := m) (o := 864) (by decide)
  unfold NoWrap at hpN
  have hpb : (p + BitVec.ofNat 64 (192 * b)).toNat = p.toNat + 192 * b :=
    X86.Sym.toNat_add_ofNat _ _ (by omega_only [hpN, hlt])
  have hk0 : Kept sq.data.dmem st1.data.dmem := hlr.kept.trans hk1
  obtain ⟨sM, sN⟩ := part_ok hpM hpN hk0 (b := p + BitVec.ofNat 64 (192 * b)) (n := 192)
    (by omega_only [hpb]) (by omega_only [hpb, hpN, hlt])
  obtain ⟨dM, -⟩ := part_ok fM0 fN hk0 (b := fa m 864) (n := 192) (by omega) (by omega)
  have hS1 : (B m).toNat - 48 ≥ (Stack K m).1.toNat ∧ (B m).toNat + 2400 ≤ (Stack K m).1.toNat + (Stack K m).2 := by
    rw [g4, g5]; omega
  unfold Apart at hpA
  have hP := mcPre hpre hK hbd0 hk0 hs1 (a := 864) (by decide) hdst hsrc hlen sM sN
    (by rw [hpb]; omega_only [hpA, hS1, hlt]) (by rw [hpb]; omega_only [hpA, hS1, hlt])
    (hm1.df.trans (hlr.df.trans (hbd0.df.trans hpre.stk.df)))
  refine call_leaf hpc1 hc.mc hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hf2, hk2, hcs2, hdf2, hw2⟩ := mcPost hpre hK hs1 hdst hsrc hlen sM dM hq
  have hrsp2 : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, b0_add]
  have hlr2 := hlr.mc hpre hK (by decide) hf1 hk1 hm1.df (fun q hq => hr1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [LeafBalanceRedW.csR])) (by decide) hf2 hk2 hcs2 hdf2
      hrsp2
  have hA : Ag st.data.dmem st1.data.dmem (fa m 672) 192 := fwAg (by omega) hpre hf1 (by decide) (by decide)
  refine ⟨hpc2, hlr2, (hcs2 .r12 rfl).trans ((hr1 .r12 (by simp [LeafBalanceRedW.csR])).trans h.r12),
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [mw_word hpre (by decide) hf2 (by omega_only [hi]) (by omega_only [hi]), ← at_fa]
    exact (hA.word (o := 8 * i) (by omega_only [hi])).trans (by rw [at_fa]; exact h.cp i hi)
  · rw [hw2 _ (by omega_only [hi]), BitVec.add_assoc, ← BitVec.ofNat_add]
    -- the partial's bytes are not in the stack, so `XR` and the walk missed them
    refine (xr_trans hlr.fr hf1 fun q => xr_fw hpre hK (by decide)).word fun j hj hx => ?_
    have hq := (xr_num hpre hx).1
    rw [inStack_iff hpre] at hq
    have e : (p + BitVec.ofNat 64 (192 * b + 8 * i) + BitVec.ofNat 64 j).toNat = p.toNat + 192 * b + 8 * i + j := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        X86.Sym.toNat_add_ofNat p (192 * b + 8 * i + j) (by omega_only [hpN, hlt, hi, hj])]
      omega_only [hi]
    rw [e] at hq
    omega_only [hq, hpA, hlt, hi, hj]

end

end

end X86.Pilot.LeafBalanceRound
