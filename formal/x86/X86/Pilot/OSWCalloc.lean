module

public import X86.Pilot.OSWAlloc
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: `calloc`

`step28`: walk `w28` (the shift, the checks, the empty allocation's branch refuted) to `calloc(1, 16 L)`, its
contract, then `A54`: `Mem` with the output all zero (`valB m 0`).
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Back from `calloc`** (54). -/
structure A54 (k D : Nat) (m : MachineData) (blk p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 54)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rax : st.data.regs.get64 .rax = p
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (L m)
  r13 : st.data.regs.get64 .r13 = outOf m
  rbp : st.data.regs.get64 .rbp = clOf m
  r15 : st.data.regs.get64 .r15 = reg m .r8
  mem : Mem D m blk p 0 st.data

omit [XHostV] in
/-- A frame word at offset `8 ≤ o < 152` is outside `calloc`'s frame. -/
theorem notXc {D : Nat} {m d : MachineData} (hs : Stk (fr D) m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m)
    {o j : Nat} (ho : 8 ≤ o ∧ o + 8 ≤ 152) (hj : j < 8) :
    ¬(d.dmem.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none ∨
      InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (win d) stack (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hq : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B m).toNat + o + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hwn : (win d).toNat = (B m).toNat - stack := by
    unfold win
    rw [hsp]
    exact toNat_below (by omega)
  have gw := hs.wG
  unfold Apart at gw
  have hBm := (win_part hs hk (b := B m) (n := 152) (by omega) (by omega)).1
  rintro (h | h | h)
  · have := hBm (o + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, h] at this
    exact absurd this (by decide)
  · have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    rw [inRange_iff hb, hq] at h
    omega
  · rw [inRange_iff (by omega), hwn, hq] at h
    omega

omit [XHostV] in
/-- `calloc`'s precondition at the call. -/
theorem callocPre {D : Nat} {m d : MachineData} (hs : Stk (fr D) m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m)
    (hdf : d.df = false) : CallocPre d := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hwn : (win d).toNat = (B m).toNat - stack := by
    unfold win
    rw [hsp]
    exact toNat_below (by omega)
  have gw := hs.wG
  unfold Apart at gw
  obtain ⟨wM, wN⟩ := win_part hs hk (b := win d) (n := stack + 8) (by omega) (by omega)
  exact ⟨by rw [hsp]; omega, wM, wN, by unfold Apart; rw [hwn]; omega, hdf⟩

omit [XHostV] [AllocModel] in
theorem wsl_all (m : MachineData) (blk : BitVec 64) :
    (ws m ++ lwA m blk).all (fun p => decide (8 ≤ p.1) && decide (p.1 + 8 ≤ 152)) = true := rfl

omit [XHostV] [AllocModel] in
theorem wsl_off {m : MachineData} {blk : BitVec 64} {p : Nat × BitVec 64} (hp : p ∈ ws m ++ lwA m blk) :
    8 ≤ p.1 ∧ p.1 + 8 ≤ 152 := by
  have := List.all_eq_true.mp (wsl_all m blk) p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

omit [XHostV] in
/-- A byte of a block not data memory at the entry is outside the window. -/
theorem notWin {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {q : BitVec 64} (hq : m.dmem.get? q = none) :
    ¬InRange (W (fr D) m) (stack + fr D + 8) q := fun h => by
  have e : q = W (fr D) m + BitVec.ofNat 64 (q - W (fr D) m).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hs.wMap _ h
  rw [← e, hq] at this
  exact absurd this (by decide)

/-- **To `calloc` and back**: walk `w28`, `calloc(1, 16 L)`, `A54`. -/
theorem step28 {k D : Nat} (hp : Placed code k) (hcal : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost))
    {m : MachineData} (hpre : Pre D m) {blk : BitVec 64} {st : MachineState} (hA : A28 k D m blk st) :
    Eventually stepX (fun st' => ∃ p, A54 k D m blk p st') st := by
  have hs := hpre.stk
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have hA1 := hA.a
  have hk0 : Kept m.dmem st.data.dmem := hA1.cf.kept
  have hBm := win_part hs hk0 (b := B m) (n := 152) (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])
  have oM : Mapped st.data.dmem (outOf m) 24 := hpre.oM.of_kept hk0
  have cM : Mapped st.data.dmem (clOf m) 48 := hpre.cM.of_kept hk0
  have oW := hpre.oW
  have cW := hpre.cW
  have oC := hpre.oC
  have oN := hpre.oN
  have cN := hpre.cN
  unfold Apart at oW cW oC
  unfold NoWrap at oN cN
  let E := Env.ofMachine st.data [(B m, 152), (outOf m, 24), (clOf m, 48)] (fun _ => 0)
    (Host.addrOf (k + 54)).toBitVec
  have hwf : E.WF := by env_with [hBm, ⟨oM, hpre.oN⟩, ⟨cM, hpre.cN⟩] [hB, hW, hsp0, hr8, oW, cW, oC, oN, cN, e]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 8 := hA1.rsp
  have hm : Match E T28 st.data := by
    match_with using [T28] [hrsp] []
    all_goals first
      | (show st.data.regs.get64 .r13 = (Sym.ptr 1 0).eval E; rw [hA1.r13]; exact (ptr0 rfl).symm)
      | (show st.data.regs.get64 .rbp = (Sym.ptr 2 0).eval E; rw [hA1.rbp]; exact (ptr0 rfl).symm)
  ok_split w28_call with hdi hsi hbx hsp hkp hret hww hrg
  have hs40 := hpre.s40
  have hrax : E.regs .rax = BitVec.ofNat 64 (25 * segs m - 1) := hA.rax
  walk_open hp w28 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hkm1 : Kept m.dmem st1.data.dmem := fun q h => hk1 q (hk0 q h)
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 hsp).trans (ptr0 rfl)
    have hcf0 : CallFrame m (B m) (ws m ++ lwA m blk) st.data :=
      ⟨WordsAt.append hA1.cf.words hA1.lw, hA1.cf.df, hk0⟩
    have hcf1 := CallFrame.walk1 hcf0 hm1 hwf hww (r := 0) (sz := 152) rfl rfl rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (W (fr D) m) (stack + fr D)) :=
      fr0 hs (frR hm1 hwf hww (r := 0) rfl (by decide)) (by decide)
    have hdf1 : st1.data.df = false := hm1.df.trans (hA1.cf.df.trans hs.df)
    have hP := callocPre hs hkm1 hsp1 hdf1
    have hdi1 : reg st1.data .rdi = 1#64 := reg_of hm1 hdi
    have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (16 * L m) :=
      (reg_of hm1 hsi).trans ((byt_eval E hrax hs40).trans (by unfold L slotLog; congr 1; omega))
    have hbx1 : reg st1.data .rbx = BitVec.ofNat 64 (L m) := (reg_of hm1 hbx).trans (cap_eval E hrax hs40)
    refine CallFrame.step hcf1 hpc1 hcal hP (X := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (win st1.data) stack q) (fun d' hq => ?_) (fun p hp j hj => notXc hs hkm1 hsp1 (wsl_off hp) hj)
      fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
    · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
      obtain ⟨-, hF, -, -, -, hfr⟩ := hok h0
      exact ⟨hfr.mono fun q h => h.elim (fun h => .inl (inRange_none hF.2.1 h)) .inr, hsv⟩
    · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq2
      have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 16 * L m := by
        rw [hdi1, hsi1]
        have : L m ≤ 2 ^ 46 := by
          have := log_le hs40
          have : 2 ^ slotLog m ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) this
          unfold L
          omega
        simp only [BitVec.toNat_ofNat]
        omega
      obtain ⟨-, hF, hz, h16, hadd, hfr⟩ := hok h0
      rw [hn] at hF hz hadd hfr
      have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
      have hkm2 : Kept m.dmem st2.data.dmem := fun q h => hk2 q (hkm1 q h)
      have gw := hs.wG
      unfold Apart at gw
      have hbn := base_nw (self := ‹AllocModel›)
      unfold NoWrap at hbn
      have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi h => by
        rw [inRange_iff (hs.wNw.mono (by omega_only [])), toNat_add_ofNat _ _ (by omega_only [hi, hbn])] at h
        omega_only [h, gw, hi]
      have hL0 : 0 < 16 * L m := by unfold L; have := Nat.one_le_two_pow (n := slotLog m); omega
      have hE0 : 0 < 16 * 2 ^ nE m := by have := Nat.one_le_two_pow (n := nE m); omega
      have hbF := hA1.fresh
      have hbM1 : Mapped st1.data.dmem blk (16 * 2 ^ nE m) := hbF.2.2.1.of_kept hk1
      have hpb : Apart (reg st2.data .rax) (16 * L m) blk (16 * 2 ^ nE m) :=
        AllocZeroed.fresh_apart hF hL0 hbM1 hE0 hbF.1
      have hpne : blk ≠ reg st2.data .rax := fun h => by
        have := hF.2.1 0 hL0
        rw [BitVec.add_zero, ← h] at this
        have h' := hbM1 0 hE0
        rw [BitVec.add_zero, this] at h'
        exact absurd h' (by decide)
      -- a byte none at the entry is outside `calloc`'s frame but the new block
      have hX : ∀ q, m.dmem.get? q = none → ¬InRange (reg st2.data .rax) (16 * L m) q → ¬InRange base size q →
          st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq hp hg => by
        have h1 : st2.data.dmem.get? q = st1.data.dmem.get? q := hfr q fun h => by
          rcases h with h | h | h
          · exact hp h
          · exact hg h
          · exact notWin hs hq (by
              unfold win at h
              rw [hsp1, inRange_iff (by rw [toNat_below (by omega_only [hB, hsp0, e])]; omega_only [hB, hsp0, e, hr8]),
                toNat_below (by omega_only [hB, hsp0, e])] at h
              rw [inRange_iff hs.wNw]
              omega_only [h, hB, hW, hsp0, e])
        rw [h1]
        exact hf1 q fun h => notWin hs hq (by
          rw [inRange_iff (hs.wNw.mono (by omega_only []))] at h
          rw [inRange_iff hs.wNw]
          omega_only [h])
      have hbw : ∀ o, o + 8 ≤ 16 * 2 ^ nE m →
          word st2.data.dmem (blk + BitVec.ofNat 64 o) = word st.data.dmem (blk + BitVec.ofNat 64 o) := by
        intro o ho
        have hpb' := hpb
        have hbg := hbF.2.2.2
        have hbN := hbF.1
        unfold Apart at hpb' hbg
        unfold NoWrap at hbN
        refine word_congr fun i hi => hX _ (by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hbF.2.1 _ (by omega)) (by
          rw [inRange_iff hF.1, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)]
          omega) (by
          rw [inRange_iff hbn, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)]
          omega)
      refine .done _ ⟨reg st2.data .rax, hpc2, by rw [hsp2, hsp1], rfl, (hcs2 .rbx rfl).trans hbx1,
        (hcs2 .r13 rfl).trans ((reg_all hm1 hkp (q := .r13) (by simp)).trans hA1.r13),
        (hcs2 .rbp rfl).trans ((reg_all hm1 hkp (q := .rbp) (by simp)).trans hA1.rbp),
        (hcs2 .r15 rfl).trans ((reg_all hm1 hkp (q := .r15) (by simp)).trans hA1.r15), ⟨hcf2,
        ⟨hbF.1, hbF.2.1, hbF.2.2.1.of_kept (fun q h => hk2 q (hk1 q h)), hbF.2.2.2⟩, ?_, ?_, h0, h16,
        ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, hadd.1, ?_, hpb, ?_, ?_⟩⟩
      · rw [hadd.2 blk hpne, hlv1]
        exact hA1.lv
      · intro j hj
        have e8 : blk + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = blk + BitVec.ofNat 64 (16 * j + 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [e8, hbw _ (by omega), hbw _ (by omega), ← e8]
        exact hA1.tbl j hj
      · cases h : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with
        | none => rfl
        | some v =>
          have h' := hkm1 _ (by rw [h]; rfl)
          rw [hF.2.1 i hi] at h'
          exact absurd h' (by decide)
      · intro j hj
        have hv : valB m 0 j = (0#64, 0#64) := ite_eq_right_iff.mpr fun h => absurd h (by omega)
        rw [hv]
        have e8 : ∀ o, reg st2.data .rax + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o =
            reg st2.data .rax + BitVec.ofNat 64 (16 * j + o) := fun o => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        refine ⟨word_zero fun i hi => ?_, word_zero fun i hi => ?_⟩
        · rw [e8]; exact hz _ (by omega)
        · rw [e8, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hz _ (by omega)
      · intro q hqb hqp hqs
        rw [hadd.2 q hqp, hlv1]
        exact hA1.lvo q hqb hqs
      · refine ((hA1.fr.trans hf1).trans hfr).mono fun q hq => ?_
        rcases hq with ((h | h | h) | h) | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (by
            cases h' : m.dmem.get? q with
            | none => rfl
            | some v =>
              have := hkm1 q (by rw [h']; rfl)
              rw [inRange_none hF.2.1 h] at this
              exact absurd this (by decide))))
        · exact .inr (.inr (.inl h))
        · refine .inr (.inl ?_)
          unfold win at h
          rw [hsp1, inRange_iff (by rw [toNat_below (by omega_only [hB, hsp0, e])]; omega_only [hB, hsp0, e, hr8]),
            toNat_below (by omega_only [hB, hsp0, e])] at h
          rw [inRange_iff (hs.wNw.mono (by omega_only []))]
          omega_only [h, hB, hW, hsp0, e]
  · exfalso
    have hc := hc1.2.2.1
    change (SBool.cmp .eq .W64 (.bin .shr .W64 (.reg .rax) (.lit 53)) (.lit 0)).eval E = false at hc
    rw [x53 E hrax hs40] at hc
    exact absurd hc (by decide)
  · exfalso
    have hc := hc1.2.2.1
    change (SBool.cmp .eq .W64 (.bin .shr .W64 (.reg .rax) (.lit 53)) (.lit 0)).eval E = false at hc
    rw [x53 E hrax hs40] at hc
    exact absurd hc (by decide)
  · exfalso
    have hc := hc1.2.1
    change (SBool.cmp .eq .W64 (.bin .shr .W64 (.reg .rax) (.lit 53)) (.lit 0)).eval E = false at hc
    rw [x53 E hrax hs40] at hc
    exact absurd hc (by decide)
  · exfalso
    have hc := hc1.1
    change c4S.eval E = false at hc
    rw [c4_eval E hrax hs40] at hc
    exact absurd hc (by decide)

end

end

end X86.Pilot.OSW
