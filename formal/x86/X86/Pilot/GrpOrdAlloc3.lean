module

public import X86.Pilot.GrpOrdAlloc2

/-!
# `child::group_order`: `runs`' block

`aCall2`: `__rust_alloc(16 groups, 8)`, its nonnull result `runs`' block, then the runs' head at `i = 0`.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`__rust_alloc(16 groups, 8)`**, then the runs' head. -/
theorem aCall2 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre m)
    {ob : BitVec 64} {st : MachineState} (hA : At103 k m ob st) {st1 : MachineState}
    (hm1 : Match (EF m st.data (Host.addrOf (k + 123)).toBitVec) w103.S2 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 123)) (hg : gN m ≠ 0) :
    Eventually (stepX) (fun st' => ∃ rb, At146 k m ob rb 0 st') st1 := by
  have hgl := gN_le h
  have hn24 := h.n24
  have hn : nOf m ≠ 0 := by omega
  have hk := hA.mem.cf.kept
  let EA := EF m st.data (Host.addrOf (k + 123)).toBitVec
  have hwf : EA.WF := wf_F h hk _
  have wb := W_B h
  have fn := h.frame.2.1
  have hwn := h.wNw
  unfold NoWrap at fn hwn
  ok_split w103_ok with x0 x1 x2 x3 x4 di2 si2 sp2 r142 m162 ww2 rr2
  have hreg1 : ∀ q s, w103.S2.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
  obtain ⟨hf1r, -⟩ := fr_frame h hk hm1 ww2 (lo := 8) (hi := 24) (by decide) (by decide) (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = R 144 m := (hm1.regs _ _ sp2).trans ((eval_ptr rfl 8).trans (r144 h).symm)
  have h16 : 16 * gN m < 2 ^ 64 := by omega_only [hgl, hn24]
  have hdi : (reg st1.data .rdi).toNat = 16 * gN m := by
    rw [hreg1 _ _ di2]
    show (BinOp.apply .shl .W64 (reg st.data .r8) (BitVec.ofNat 64 4)).toNat = _
    rw [hA.r8, shl4 h16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [hreg1 _ _ si2]; rfl
  have hpre1 := rustAllocPre h.stk hsp1 hk1 (hm1.df.trans hA.mem.cf.df) (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA) (k := k) (i := 123) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  unfold RustAlloc.sizeOf at hF hadd hfr
  rw [hdi] at hF hadd hfr
  rw [h.stk.atCall hsp1] at hfr
  have hWR := h.stk.nat.1
  -- frame words through the call
  have kRA : ∀ o, 8 ≤ o → o + 8 ≤ 160 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st1.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h8 ho => hfr.word fun j hj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hk1 _ (h.frame.1 (o + j) (by omega))) hx
      · exact not_inRange_of_apart h.frame.2.2.1 h.frame.2.1 base_nw (by omega) hx
      · rw [inRange_iff (h.stk.wNw.mono (by omega_only [])), hWR, toNat_add_ofNat _ _ (by omega_only [fn, ho, hj]),
          h.geo.b] at hx
        omega_only [hx, h.geo.lo, h8]
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 16 := hsp2.trans (by rw [hsp1, r144 h, BitVec.add_assoc]; rfl)
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  let EB := EF m st2.data 0
  have hwfB : EB.WF := wf_F h hk2 0
  have hmB0 : Match EB (init [160] [(.rsp, .ptr 0 16)]) st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hmB : Match EB SB st2.data := hmB0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)
  ok_split w123_ok with bx3 cx3 si3 sp3 r83 r123 r143 r153 s24 s32 s40 s48 ww3 rr3
  have h14 : reg st2.data .r14 = BitVec.ofNat 64 (nOf m) := (hcs .r14 rfl).trans ((hreg1 _ _ r142).trans hA.r9)
  have hw0 : ∀ o, o + 8 ≤ 160 → EB.load 0 o 8 = word st2.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hwfB.mapped 0 _ _ rfl) ho
  have hwA : ∀ o, o + 8 ≤ 160 → EA.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  -- words of the frame at the call's return
  have w16 : word st2.data.dmem (B m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (gN m) := by
    rw [kRA 16 (by decide) (by decide), hm1.word hwf (r := 0) (sz := 160) (by rw [rr2]; rfl) rfl (by decide), m162]
    exact hA.r8
  have kw1 : ∀ o, 24 ≤ o → o + 8 ≤ 160 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf1r.word fun j hj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, fr_in h (by decide) (by decide) (by omega)] at hx
      omega
  have w56 : word st2.data.dmem (B m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (nOf m) :=
    (kRA 56 (by decide) (by decide)).trans ((kw1 56 (by decide) (by decide)).trans (hA.mem.vec (56, BitVec.ofNat 64
        (nOf m)) (by simp)))
  have w64 : word st2.data.dmem (B m + BitVec.ofNat 64 64) = ob :=
    (kRA 64 (by decide) (by decide)).trans ((kw1 64 (by decide) (by decide)).trans (hA.mem.vec (64, ob) (by simp)))
  refine walk_then hp w123 hwfB (by walk_ret) hpc2 hmB ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · exfalso
    have e := (test0 EB (y := .reg .r14) (v := nOf m) h14 (by omega_only [hn24]) hc.1).mp rfl
    exact hn e
  · have hk3 := hm3.kept hwfB
    obtain ⟨hf3r, -⟩ := fr_frame h hk2 hm3 ww3 (lo := 24) (hi := 56) (by decide) (by decide) (by decide)
    have hlv3 := live_W h hf3r fun q hq => inW h (by decide) (by decide) hq
    have hlv1 := live_W h hf1r fun q hq => inW h (by decide) (by decide) hq
    have hw3 : ∀ o, o + 8 ≤ 160 → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w123.S1.mem 0 o 8).eval EB := fun o ho => hm3.word hwfB (r := 0) (sz := 160) (by rw [rr3]; rfl) rfl ho
    have hv : WordsAt st3.data.dmem (B m) [(16, BitVec.ofNat 64 (gN m)), (24, BitVec.ofNat 64 (nOf m)),
        (32, BitVec.ofNat 64 (gN m)), (40, reg st2.data .rax)] := by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (hf3r.word fun j hj hx => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, fr_in h (by decide) (by decide) (by omega)] at hx; omega).trans w16
      · exact (hw3 24 (by decide)).trans (by rw [s24]; exact (hw0 56 (by decide)).trans w56)
      · exact (hw3 32 (by decide)).trans (by rw [s32]; exact (hw0 16 (by decide)).trans w16)
      · exact (hw3 40 (by decide)).trans (by rw [s40]; rfl)
    obtain ⟨-, hFo, -, -⟩ := hA.mem.blk.nz hn
    have hnone : ∀ i < 16 * gN m, m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none := fun i hi => by
      rcases hm : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | x
      · rfl
      · have := hk1 _ (by rw [hm]; rfl)
        rw [hF.2.1 i hi] at this
        exact absurd this (by decide)
    have hX : SameOutside st.data.dmem st3.data.dmem (fun q => (InRange (B m + BitVec.ofNat 64 8) (24 - 8) q ∨
        (InRange (reg st2.data .rax) (16 * gN m) q ∨ InRange base size q ∨ InRange (WR 144 m) (stack + 32) q)) ∨
        InRange (B m + BitVec.ofNat 64 24) (56 - 24) q) := (hf1r.trans hfr).trans hf3r
    obtain ⟨hR, hO⟩ := memR_of h hA.mem hX (fun q hq => by
        rcases hq with (hq | hq | hq | hq) | hq
        · refine .inl ((inRange_iff ((h.frame.2.1.shift (o := 8) (n' := 48) (by decide) (by decide)))).mpr ?_)
          rw [inRange_iff ((h.frame.2.1.shift (o := 8) (n' := 16) (by decide) (by decide))),
            toNat_add_ofNat _ _ (by omega_only [fn])] at hq
          rw [toNat_add_ofNat _ _ (by omega_only [fn])]
          omega_only [hq]
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inr hq))
        · refine .inr (.inr (.inl ((inRange_iff (by omega_only [hwn])).mpr ?_)))
          rw [inRange_iff (h.stk.wNw.mono (by omega_only [])), hWR] at hq
          have := h.geo.w
          omega_only [hq, this, h.geo.lo]
        · refine .inl ((inRange_iff ((h.frame.2.1.shift (o := 8) (n' := 48) (by decide) (by decide)))).mpr ?_)
          rw [inRange_iff ((h.frame.2.1.shift (o := 24) (n' := 32) (by decide) (by decide))),
            toNat_add_ofNat _ _ (by omega_only [fn])] at hq
          rw [toNat_add_ofNat _ _ (by omega_only [fn])]
          omega_only [hq])
      (hm3.df.trans (hsv.2.2.trans hm1.df)) (hm1.kept hwf |>.trans hsv.2.1 |>.trans hk3) (fun e => absurd e hg)
      (fun _ => ⟨h0, ⟨hF.1, hnone, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, by rw [hlv3]; exact hadd.1,
        fun _ => AllocZeroed.fresh_apart hF (by omega) ((hFo.2.2.1.of_kept (hm1.kept hwf))) (by omega) hFo.1⟩)
      (fun q hq => by
        rw [hlv3, hadd.2 q (hq.resolve_left hg), hlv1])
      hv
    exact ⟨hpc3, Nat.pos_of_ne_zero hn, (hm3.regs _ _ sp3).trans (eval_ptr rfl 16),
        (hm3.regs _ _ bx3).trans ((hw0 64 (by decide)).trans w64), hm3.regs _ _ si3,
        (hm3.regs _ _ r83).trans ((hw0 16 (by decide)).trans w16), hm3.regs _ _ r123,
        (hm3.regs _ _ r143).trans (n24R_eval EB .r14 h14 hn24), hm3.regs _ _ r153,
        (congrArg (low .W8) (hm3.regs _ _ cx3)).trans (by show low .W8 (BitVec.ofNat 64 0) = _; decide),
        fun e => absurd rfl e, (hw3 48 (by decide)).trans (by rw [s48]; rfl), hR,
        hO _ _ (Nat.le_refl _) hA.srtd, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  · exfalso
    have e := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self,
      Bool.not_eq_false', beq_iff_eq] at e
    exact h0 e

end

end

end X86.Pilot.GrpOrd
