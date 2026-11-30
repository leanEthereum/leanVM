module

public import X86.Pilot.ExecScalarsSetupS142
public import X86.Pilot.ExecScalarsSetupBuilt
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `Advice`'s fields, `__rust_alloc(16 B, 8)` (`S153Ok`)

`w142` writes `next_free = main_frame`, the witness slice at 936 and 944, reads `B` (its `B = 0` leaf refuted by
`0 < B`) and calls `__rust_alloc(16 B, 8)` for the hints table. `built_keep` keeps the structures, `own_add` adds the
table's block.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall

@[expose] public section

theorem shl4S (a : Nat) (h : a < 2 ^ 59) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  show a * 2 ^ 4 % 2 ^ 64 = 16 * a % 2 ^ 64
  rw [Nat.mul_comm]

theorem trunc32 (a : Nat) (h : a < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat_ne {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := fun he => by
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  simp at this
  omega

variable [AllocModel]

/-- A byte of the frame or the window, away from the three headers. -/
theorem fw2 {m : MachineData} (hs : Stk (1736 + cStk) m) {q : BitVec 64} (h1 : (Wn m).toNat ≤ q.toNat)
    (h2 : q.toNat < (F8 m).toNat + 1752)
    (h3 : (q.toNat < (F8 m).toNat + 280 ∨ (F8 m).toNat + 424 ≤ q.toNat) ∧
      (q.toNat < (F8 m).toNat + 648 ∨ (F8 m).toNat + 744 ≤ q.toNat) ∧
      (q.toNat < (F8 m).toNat + 920 ∨ (F8 m).toNat + 944 ≤ q.toNat)) :
    ((m.dmem.get? q).isSome ∧ ¬InRange (mM m) 144 q ∧ ¬InRange (gG m) 96 q ∧ ¬InRange (aA m) 24 q) ∧
      InRange (Wn m) nWn q := by
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hnF := (f8_ok hs).2
  unfold NoWrap at hnF
  obtain ⟨hWn, -⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  have eo : ∀ o, o < 1752 → (F8 m + BitVec.ofNat 64 o).toNat = (F8 m).toNat + o := fun o ho => f8o hs ho
  have hx : ∀ o n, o + n ≤ 1736 → InRange (at' (Fr m) o) n q → (F8 m).toNat + 8 + o ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + 8 + o + n := fun o n hon h => by
    rw [fr_f8 hs, X86.Sym.inRange_iff (by rw [eo _ (by omega)]; omega), eo _ (by omega)] at h
    omega
  have hw : InRange (Wn m) nWn q := by
    rw [X86.Sym.inRange_iff (by unfold nWn; omega_only [hWn])]; unfold nWn; omega_only [h1, h2, e1, e3, hsp, hc]
  refine ⟨⟨win_some hs hw, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩, hw⟩
  · have := hx 272 144 (by decide) hq; omega
  · have := hx 640 96 (by decide) hq; omega
  · have := hx 912 24 (by decide) hq; omega

variable [XHost]

/-- `B` as the `Program` has it. -/
theorem nB_word {m : MachineData} {st : MachineState} {L : List (BitVec 64 × Nat)} (hbp : SetBP m) (sc : SC m st L) :
    word st.data.dmem (progP m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nB m) := by
  have e : word st.data.dmem (progP m + BitVec.ofNat 64 16) = word m.dmem (progP m + BitVec.ofNat 64 16) :=
    word_congr fun i hi => by rw [add2]; exact prog_byte hbp sc (by omega)
  rw [e]
  show _ = BitVec.ofNat 64 (word m.dmem (at' (progP m) 16)).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- **The `Advice`'s fields, `__rust_alloc(16 B, 8)`** (`S153Ok`). -/
theorem s153Ok {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre
      (NonNull RustAlloc.Post)) : S153Ok GR k := by
  intro m s0 st hbp hB c
  have he := hbp.ep
  have hs := he.stk
  have sc := c.sc
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hnF' := hnF
  unfold NoWrap at hnF'
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have hfo : ∀ o, o < 1752 → (F8 m + BitVec.ofNat 64 o).toNat = (F8 m).toNat + o := fun o ho => f8o hs ho
  have hA0 : aA m = F8 m + BitVec.ofNat 64 920 := by
    have h := fr_f8 hs 912
    simp only [Nat.reduceAdd] at h
    exact h
  have hsm : nB m + 2 < 2 ^ 30 := hbp.prog.small
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have hpW := he.pW
  unfold Apart nWn at hpW
  have hpN := he.pNw
  unfold NoWrap at hpN
  have aFP : Apart (F8 m) 1752 (progP m) 100 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(F8 m, 1752), (progP m, 100)] (fun _ => 0) (Host.addrOf (k + 153)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept hkm, hnF⟩, ⟨he.pMap.of_kept hkm, he.pNw⟩, trivial⟩
    (List.pairwise_pair.mpr aFP)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := sc.rsp.trans (f8_add hs).symm
  have hr15 : st.data.regs.get64 .r15 = F8 m + BitVec.ofNat 64 920 := c.r15.trans hA0
  have hr12 : st.data.regs.get64 .r12 = progP m := c.r12
  have hm : Match E S142 st.data := by
    match_with using [S142] [hrsp8, hr15, hr12] []
  have hlB : E.load 1 16 8 = BitVec.ofNat 64 (nB m) := by
    rw [load_eq (r := 1) rfl (he.pMap.of_kept hkm) (by decide)]
    exact nB_word hbp sc
  walk_open hp w142 hwf c.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval] at h1
    rw [hlB, andz0 (ofNat_ne hB (by omega))] at h1
    exact absurd h1 (by decide)
  have f := w142_f
  simp only [nS, Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩ := f
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g0).trans (ptr0 rfl)
  have hdf1 : st1.data.df = st.data.df := hm1.df
  have h16 : (Sym.bin .shl .W64 (.load 1 16 8) (.lit 4)).eval E = BitVec.ofNat 64 (16 * nB m) := by
    simp only [Sym.eval]
    rw [hlB]
    exact shl4S _ (by omega)
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (16 * nB m) := by rw [reg, reg_of hm1 g3]; exact h16
  have hrbx : reg st1.data .rbx = BitVec.ofNat 64 (16 * nB m) := by rw [reg, reg_of hm1 g5]; exact h16
  have hr14 : reg st1.data .r14 = BitVec.ofNat 64 (nB m) := by rw [reg, reg_of hm1 g6]; exact hlB
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 8 := by rw [reg, reg_of hm1 g4]; rfl
  have hkp : ∀ q ∈ [Reg64.r12, .r13, .rbp], reg st1.data q = reg st.data q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q => InRange (F8 m) 8 q ∨
      InRange (F8 m + BitVec.ofNat 64 944) 20 q := by
    refine (frR hm1 hwf g2 (r := 0) rfl (by decide)).mono fun q hq => ?_
    obtain ⟨p, hp, h1, h2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only at h1 h2
    · exact .inl (by rw [X86.Sym.inRange_iff (by omega)]; omega)
    · refine .inr ?_
      rw [X86.Sym.inRange_iff (by rw [hfo 944 (by decide)]; omega_only [hnF']), hfo 944 (by decide)]
      omega_only [h1, h2]
  have hw0 : ∀ o, o + 8 ≤ 1752 →
      word st1.data.dmem (F8 m + BitVec.ofNat 64 o) = (loadSym w142.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl ho
  have hmf : mfOf m < 2 ^ 28 := he.mf
  have hrbp : reg st.data .rbp = BitVec.ofNat 64 (mfOf m) := by
    apply BitVec.eq_of_toNat_eq; rw [c.rbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have a24 : at' (aA m) 24 = F8 m + BitVec.ofNat 64 944 := by rw [hA0]; unfold at'; rw [add2]
  have a32 : at' (aA m) 32 = F8 m + BitVec.ofNat 64 952 := by rw [hA0]; unfold at'; rw [add2]
  have a40 : at' (aA m) 40 = F8 m + BitVec.ofNat 64 960 := by rw [hA0]; unfold at'; rw [add2]
  have hv24 : word st1.data.dmem (at' (aA m) 24) = wit m := by rw [a24, hw0 944 (by decide), g9]; exact c.r14
  have hv32 : word st1.data.dmem (at' (aA m) 32) = reg m .rcx := by rw [a32, hw0 952 (by decide), g10]; exact c.rbx
  have hv40 : u32 st1.data.dmem (at' (aA m) 40) = mfOf m := by
    unfold u32
    rw [a40, match_wordN hm1 hwf (r := 0) (by rw [g1]; rfl) rfl (by decide) (by decide), g11]
    show (UnOp.apply .trunc .W32 (reg st.data .rbp)).toNat = _
    rw [hrbp, trunc32 _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- `__rust_alloc(16 B, 8)`
  have eW : (RustAlloc.W st1.data).toNat = (F8 m).toNat - (stack + 32) := by
    unfold RustAlloc.W; rw [hr1, toNat_below (by omega_only [e1, hsp, hc])]
  obtain ⟨w1, w2, w3⟩ := win_part hs (a := RustAlloc.W st1.data) (n := stack + 40)
    (by rw [eW]; omega_only [e1, e3, hsp, hc]) (by rw [eW]; omega_only [e1, hsp, hc])
  have hPre : RustAlloc.Pre st1.data := by
    refine ⟨by unfold RustAlloc.alignOf; rw [hrsi]; rfl, by rw [hr1]; omega_only [e1, hsp, hc], w1.of_kept hkm1, w2,
      w3, hdf1.trans (sc.cf.df.trans hs.df)⟩
  have hsz : RustAlloc.sizeOf st1.data = 16 * nB m := by
    unfold RustAlloc.sizeOf; rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine call_leaf hpc1 hra hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨⟨-, hpost, hsv⟩, hnz⟩ := hq
  obtain ⟨hfr, -, hadd, hso⟩ := hpost hnz
  rw [hsz] at hfr hadd hso
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hsv.1
  have hF8r : ∀ q, InRange (F8 m) 8 q → (F8 m).toNat ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 8 := fun q h => by
    rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at h; exact h
  have h944r : ∀ q, InRange (F8 m + BitVec.ofNat 64 944) 20 q →
      (F8 m).toNat + 944 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 964 := fun q h => by
    rw [X86.Sym.inRange_iff (by rw [hfo 944 (by decide)]; omega_only [hnF']), hfo 944 (by decide)] at h
    omega_only [h]
  have hWr : ∀ q, InRange (RustAlloc.W st1.data) (stack + 32) q →
      (F8 m).toNat - (stack + 32) ≤ q.toNat ∧ q.toNat < (F8 m).toNat := fun q h => by
    rw [X86.Sym.inRange_iff (by rw [eW]; omega_only [e1, hsp, hc, hnF']), eW] at h; omega_only [h, e1, hsp, hc]
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    MallocKit.live_eq hf1 fun i hi hx => by
      have hb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := X86.Sym.toNat_add_ofNat _ _ (by omega)
      rcases hx with hx | hx
      · have := hF8r _ hx; rw [hb] at this; omega_only [this, hWg, e1, e3, hsp, hc, hi]
      · have := h944r _ hx; rw [hb] at this; omega_only [this, hWg, e1, e3, hsp, hc, hi]
  have hPn : ∀ q, InRange (reg st2.data .rax) (16 * nB m) q → st.data.dmem.get? q = none := fun q h =>
    nk hk1 (inF hfr.2.1 h)
  have hlive : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    rw [← hlv1 q]
    refine hadd.keep q fun hq' => ?_
    have := hfr.2.1 0 (by omega)
    rw [BitVec.add_zero, ← hq'] at this
    have h1 := hk1 q hq
    rw [this] at h1
    exact absurd h1 (by decide)
  have hfX : SameOutside st.data.dmem st2.data.dmem fun q =>
      (InRange (F8 m) 8 q ∨ InRange (F8 m + BitVec.ofNat 64 944) 20 q) ∨ (InRange (reg st2.data .rax) (16 * nB m) q ∨
        InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q) :=
    fun q hq => (hso q fun h => hq (.inr h)).trans (hf1 q fun h => hq (.inl h))
  have own0 : Own m st.data.dmem (aBlk GR st.data.dmem m ++ []) := by rw [List.append_nil]; exact sc.own
  obtain ⟨bt2, hab⟩ := built_keep hs hkm c.bt own0 hfX (fun q hx => by
      rcases hx with (hx | hx) | hx | hx | hx
      · have := hF8r q hx; exact .inl (fw2 hs (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).1
      · have := h944r q hx; exact .inl (fw2 hs (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).1
      · exact .inr (.inr (.inl (hPn q hx)))
      · exact .inr (.inl hx)
      · have := hWr q hx; exact .inl (fw2 hs (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).1)
    hlive
  have hown : Own m st2.data.dmem (tBlk GR st2.data.dmem m (reg st2.data .rax)) := by
    unfold tBlk
    rw [hab]
    exact own_add sc.own (hk1.trans hk2) hkm fun _ => ⟨fun i hi => nk hk1 (hfr.2.1 i hi), hfr.2.2.1, hfr.1, hfr.2.2.2⟩
  have hfc : ∀ o, 8 ≤ o → o < 1752 →
      st2.data.dmem.get? (F8 m + BitVec.ofNat 64 o) = st1.data.dmem.get? (F8 m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hso _ fun hx => by
      have hin : InRange (F8 m) 1752 (F8 m + BitVec.ofNat 64 o) := X86.inRange_add hnF h2
      rcases hx with hx | hx | hx
      · have := hkm1 _ (mapped_in hmF hin)
        rw [inF hfr.2.1 hx] at this
        exact absurd this (by decide)
      · exact win_notBase hs (f8_win hs hin) hx
      · have := hWr _ hx; rw [hfo o h2] at this; omega_only [this]
  have hwc : ∀ o, 8 ≤ o → o + 8 ≤ 1752 →
      word st2.data.dmem (F8 m + BitVec.ofNat 64 o) = word st1.data.dmem (F8 m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => word_congr fun i hi => by rw [add2]; exact hfc _ (by omega) (by omega)
  have hu60 : wordN st2.data.dmem (F8 m + BitVec.ofNat 64 960) 4 = wordN st1.data.dmem (F8 m + BitVec.ofNat 64 960) 4 :=
    wordN_congr fun i hi => by rw [add2]; exact hfc _ (by omega) (by omega)
  refine ⟨hpc2, SC.chg sc hfX (fun q hx => ?_) (fun o ho hx => ?_) (hkm.trans (hk1.trans hk2))
    (hsv.2.2.trans hdf1) (hsp2.trans (by rw [hr1]; exact f8_add hs)) hown, bt2,
    ⟨by unfold u32; rw [a40, hu60, ← a40]; exact hv40, by rw [a24, hwc 944 (by decide) (by decide), ← a24]; exact hv24,
      by rw [a32, hwc 952 (by decide) (by decide), ← a32]; exact hv32⟩,
    hnz, hadd.new, (hcs .rbx rfl).trans hrbx, (hcs .r14 rfl).trans hr14,
    (hcs .r12 rfl).trans ((hkp .r12 (by simp)).trans c.r12), (hcs .r13 rfl).trans ((hkp .r13 (by simp)).trans c.r13)⟩
  · rcases hx with (hx | hx) | hx | hx | hx
    · have := hF8r q hx; exact .inl (fw2 hs (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).2
    · have := h944r q hx; exact .inl (fw2 hs (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).2
    · exact .inr (.inr (nk hkm (hPn q hx)))
    · exact .inr (.inl hx)
    · have := hWr q hx; exact .inl (fw2 hs (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).2
  · have e := hfo (8 + o) (by omega)
    rw [← fr_f8 hs] at e
    have hb := fb_ok hs (o := o) (i := 0) (by omega)
    rw [BitVec.add_zero] at hb
    rcases hx with (hx | hx) | hx | hx | hx
    · have := hF8r _ hx; rw [e] at this; omega_only [this, ho]
    · have := h944r _ hx; rw [e] at this; omega_only [this, ho]
    · have := hkm _ hb.1; rw [hPn _ hx] at this; exact absurd this (by decide)
    · exact hb.2 hx
    · have := hWr _ hx; rw [e] at this; omega_only [this, ho]

end

end X86.Pilot.ExecScalarsSetup
