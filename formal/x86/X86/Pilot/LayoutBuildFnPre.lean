module

public import X86.Pilot.LayoutBuildFnTail

/-!
# `cpu::layout::build`: `n_log`, the checks and the slots' buffer (`FinPreOk`)

`wF0` from `At127`: the three checks refuted (`n_log ≤ 57`, `1 << n_log ≥ nrows`, `q_keccak`'s window `50 << n_log`
long), `held ≥ 1` (so the `held = 0` leaf too), `malloc(24 held)` (`BodyF.malloc`), `At761`, then `fnTail`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildFnWalks X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem trT : ∀ v : Fin 49, (!CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 v.val))
    (BitVec.ofNat 64 64)) = false := by decide +kernel

theorem mulFn (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (a * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

section
variable [AllocModel] [XHost]

/-- **`n_log`, the checks, the slots' buffer** (722 to 780). -/
theorem finPreOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hlibc : Alloc.Libc)
    (hlab7 : (Labels.label X86.Code.F.New_call_7.sym).toBitVec.toNat < 2 ^ 32) : FinPreOk D TP V k := by
  intro m B st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hb := hA.bd
  have hk0 := hb.cf.kept
  have nc := h.ck.nc
  have wO : Own m st.data.dmem B.Wp (16 * ncol m) := hb.own (B.Wp, 16 * ncol m) (by simp [Bufs.listF])
  have n16 : 16 * ncol m ≠ 0 := by rw [nc]; decide
  obtain ⟨-, -, wm, wnw, -, wf⟩ := wO.2 n16
  have wAp : Apart B.Wp (16 * ncol m) (B0 m) 760 := fApart wf wnw b0m (by omega) (by decide)
  have w80 : 80 ≤ 16 * ncol m := by rw [nc]; decide
  let E := Env.ofMachine st.data [(B0 m, 760), (B.Wp, 80)] (fun _ => 0) (Host.addrOf (k + 761)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, ⟨wm.mono w80, wnw.mono w80⟩, trivial⟩
    (show List.Pairwise (fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2) [(B0 m, 760), (B.Wp, 80)] by
      simp [(wAp.mono w80 (Nat.le_refl _)).symm])
  have ld0 : ∀ o w, (o, w) ∈ fws m B → o ≤ 744 → E.load 0 (o + 8) 8 = w := fun o w hw ho => by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hA.fw (o, w) hw
  have l40 : E.load 0 40 8 = BitVec.ofNat 64 (nrows m) := ld0 32 _ (by simp [fws]) (by decide)
  have l96 : E.load 0 96 8 = B.I := ld0 88 _ (by simp [fws]) (by decide)
  have l64 : E.load 1 64 8 = word st.data.dmem (B.Wp + BitVec.ofNat 64 64) :=
    load_eq (r := 1) rfl (wm.mono w80) (by decide)
  have l72 : E.load 1 72 8 = BitVec.ofNat 64 (slots * steps m) := by
    rw [load_eq (r := 1) rfl (wm.mono w80) (by decide), ← wl4]
    exact (hb.wins 4 (by rw [nc]; decide)).1
  have hn57 : max (nrows m) 512 - 1 < 2 ^ 57 := h.ck.nlog
  obtain ⟨nb1, nb2, nb3⟩ := nLog_bounds hn57
  have hp57 : 2 ^ nLog (nrows m) ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) nb2
  have hst : steps m = 2 ^ nLog (nrows m) := by unfold steps height; rw [h.ck.st]
  have hin := h.ck.inSz
  have hhl : nHeld m < 2 ^ 50 := by
    unfold nHeld held
    simp only
    split <;> omega
  have hh1 := held_pos hn57
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 8).symm, hA.r12, hA.r15.trans (ptr0 rfl).symm,
      trivial⟩ trivial trivial trivial
  ok_split wF0_ok with a0r a1r a2r a_sp a_di a_bx a_bp a_12 a_13 a_15 a_ret a248 a440 a448 a456 a400 a408 a416 a_ww
    a_rg
  walk_open hp wF0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `n_log` above 57.
    exfalso
    have c : (!CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (lzS.eval E)
      (BitVec.ofNat 64 18446744073709551609))) (BitVec.ofNat 64 64)) = true := hc1.1
    have ha : BinOp.apply .add .W64 (BitVec.ofNat 64 (64 - nLog (nrows m))) (BitVec.ofNat 64 18446744073709551609) =
        BitVec.ofNat 64 (57 - nLog (nrows m)) := by
      rw [addFn]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    have t := trT ⟨57 - nLog (nrows m), by omega⟩
    simp only at t
    rw [lz_eval l40 hn57, ha, t] at c
    exact absurd c (by decide)
  · -- `1 << n_log` below `nrows`.
    exfalso
    have c : CmpOp.apply .ult .W64 (p2S.eval E) (E.load 0 40 8) = true := hc1.1
    rw [p2_eval l40 hn57, l40] at c
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, Width.bits,
      Nat.reducePow] at c
    omega
  · -- `q_keccak`'s window not `50 << n_log` long.
    exfalso
    have c : (!CmpOp.apply .eq .W64 (E.load 1 72 8) (BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (nlS.eval E))) =
      true := hc1.1
    have hs := sh64 ⟨nLog (nrows m), by omega⟩
    simp only at hs
    have hsh : BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (BitVec.ofNat 64 (nLog (nrows m))) =
        BitVec.ofNat 64 (slots * steps m) := by
      simp only [BinOp.apply, low_W64, ext_W64, hs]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hst, slots, Width.bits,
        Nat.reducePow]
    rw [l72, nl_eval l40 hn57, hsh] at c
    simp [CmpOp.apply] at c
  · -- `held = 0`.
    exfalso
    have c : CmpOp.apply .eq .W64 (hS.eval E) (BitVec.ofNat 64 0) = true := hc1.1
    rw [hS_eval l40 hn57] at c
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at c
    have := congrArg BitVec.toNat c
    simp only [BitVec.toNat_ofNat] at this
    unfold nHeld at hhl
    omega
  -- `malloc(24 held)`.
  have hrg : wF0.S4.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ fws m B) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hb.cf.words p) (hA.fw p), hb.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws]) (by decide)
  have wd : ∀ o, o + 16 ≤ 760 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wF0.S4.mem 0 (o + 8) 8).eval E := fun o ho => fword hm1 hwf rfl hrg ho
  have gO := hb.own (B.G, 8 * gpn m) (by simp [Bufs.listF])
  obtain ⟨-, kp1, hl1⟩ := memStep h gO hb.gV hb.kp hf1 fun a ha => b0X h ha
  have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have bd1 := BodyF.keep h hb ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hX
    (fun b _ _ => hl1 _) kp1
  have qO : Own m st.data.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO : Own m st.data.dmem B.P (8 * B.Pc) := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have hpcB := hb.pc
  have cols1 := ColsP.keep h hA.cols (fun j hj => qO.word hf1 hX (by omega)) (fun x hx => pO.word hf1 hX (by omega))
  have fw1 : WordsAt st1.data.dmem (F m) (fws m B ++ LW m B) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ hp)
    simp only [LW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wd 392 (by decide), a400]; exact nl_eval l40 hn57
    · rw [wd 400 (by decide), a408]; rfl
    · rw [wd 408 (by decide), a416]; rfl
    · rw [wd 432 (by decide), a440]; rfl
    · rw [wd 440 (by decide), a448]; exact l96
    · rw [wd 448 (by decide), a456]; exact l40
  have kb1 : st1.data.dmem.get? (F m + BitVec.ofNat 64 240) = some 0 := by
    have e1 := hm1.mem 0 (B0 m) 760 rfl 248 (by decide)
    rw [memByte_eq hwf rfl (by decide)] at e1
    have e2 := hm1.byteOf_loadSym hwf (r := 0) (o := 248) (n := 1) rfl (by decide) (by decide) (t := 0) (by decide)
    rw [a248, Nat.add_zero] at e2
    rw [f_b0]
    show st1.data.dmem.get? (B0 m + BitVec.ofNat 64 248) = some 0
    rw [e1, ← e2]
    show some (byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide
  have hdi : (reg st1.data .rdi).toNat = 24 * nHeld m := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
    simp only [Sym.eval, hS_eval l40 hn57, mulFn, addFn, BitVec.toNat_ofNat, Nat.reducePow]
    unfold nHeld at hhl ⊢
    omega
  have offs : ∀ p ∈ fws m B ++ LW m B, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact fwsLT_off (t := 0) (Pd := 0) (pcap := 0) p (List.mem_append_left _ hp)
    · simp only [LW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine call_leaf hpc1 hlibc.mallocOk (freeBase h hk1 (hm1.df.trans hb.cf.df) hsp1).1
    fun st2 hpc2 hsp2 hq => ?_
  have h0 := hq.2
  obtain ⟨bd2, fw2, cols2, t7o, t7d, hcs2, hby2⟩ :=
    BodyF.malloc h bd1 fw1 offs cols1 hsp1 hdi (by unfold nHeld; omega) hq
  refine fnTail hp hlab7 h ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN), h0, ?_, ?_, ?_, ?_, ?_, fw2, ?_, cols2,
    bd2, t7o, t7d⟩
  · exact (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ a_bx).trans (hS_eval l40 hn57))
  · exact (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ a_bp).trans l72)
  · exact (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ a_12).trans (p2_eval l40 hn57))
  · refine (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ a_13).trans (l64.trans ?_))
    exact (hb.wins 4 (by rw [nc]; decide)).2 (by
      rw [wl4]
      have := Nat.two_pow_pos (nLog (nrows m))
      rw [hst]
      unfold slots
      omega)
  · exact (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ a_15).trans (nl_eval l40 hn57))
  · have := hby2 240 0 (by decide) (by decide) (by decide)
    rw [BitVec.add_zero] at this
    exact this.trans kb1

end

end

end X86.Pilot.LayoutBuild
