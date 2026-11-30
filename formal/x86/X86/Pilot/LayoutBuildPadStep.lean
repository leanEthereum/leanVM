module

public import X86.Pilot.LayoutBuildPadHead

/-!
# `cpu::layout::build`: a turn's head proved (`padHead`)

`wP` from `AtL` to `Table::padding`'s entry (`AtPd`): the slice's two checks refuted (`tab_fin`), the values the walk
writes evaluated (the table from its order byte, its base and width from `TT`, the height from `taus[t]`'s byte,
`skip`), `Body`, the outputs and the columns through a frame-only walk.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildPWalks X86.Cfg
open X86.Pilot.KeccakF (tbl)
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A turn's head**: `wP` from `AtL` to the call of `Table::padding`. -/
theorem padHead {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {st : MachineState} (h : Pre D TP m) (htt : TT D m) (hA : AtL D V k m B t st) :
    Eventually stepX (AtPd D V k m B t) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have hk0 := hA.bd.cf.kept
  have kp := hA.bd.kp
  have t6 := hA.t6
  have nc := h.ck.nc
  obtain ⟨tsum, etb, etw, wpos, sk5, sk0⟩ := tab_facts t t6
  have tf := tab_fin ⟨t, t6⟩
  dsimp only at tf
  obtain ⟨fAdd, fCmp, fShl, fByte, fS, fE⟩ := tf
  let E := EP m st.data (Host.addrOf (k + 347)).toBitVec
  have hwf : E.WF := ep_wf h htt hk0 _
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 t := hA.rax
  have hr13 : st.data.regs.get64 .r13 = layP m := hA.r13
  have hraxE : (Sym.reg .rax).eval E = BitVec.ofNat 64 t := hrax
  have hm : Match E S314 st.data := by
    refine match_ofMachine ?_ ⟨hrsp.trans (eval_ptr rfl 8).symm, trivial⟩ ⟨Env.base_eq rfl, Env.base_eq rfl, trivial⟩
      ⟨?_, trivial⟩ ⟨?_, trivial⟩
    · repeat (first | exact trivial | refine ⟨rfl, ?_⟩)
    · show ((Sym.reg .rax).eval E).toNat < 6
      rw [hraxE, BitVec.toNat_ofNat]
      omega
    · show st.data.regs.get64 .r13 = _
      rw [Env.base_eq (r := 3) rfl, hr13]
      simp
  -- The loads.
  have i8 : (Sym.bin .mul .W64 (.reg .rax) (.lit 8)).eval E = BitVec.ofNat 64 (8 * t) := by
    show BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 8) = _
    rw [hrax]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  have hbS : bS.eval E = BitVec.ofNat 64 (bases.getD t 0) := by
    show E.load 1 (0 + ((Sym.bin .mul .W64 (.reg .rax) (.lit 8)).eval E).toNat) 8 = _
    rw [i8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | omega | (simp only [Width.bits]; omega)), Nat.zero_add]
    refine (load_eq (r := 1) rfl ((htt.map (tbl bL, 48) (by simp [ttabs])).of_kept hk0) (by omega)).trans ?_
    rw [tabWord h htt kp (x := (tbl bL, 48)) (by simp [ttabs]) (o := 8 * t) (by omega)]
    exact htt.bAt t t6
  have hnS : nS.eval E = BitVec.ofNat 64 (widths.getD t 0) := by
    show E.load 2 (0 + ((Sym.bin .mul .W64 (.reg .rax) (.lit 8)).eval E).toNat) 8 = _
    rw [i8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | omega | (simp only [Width.bits]; omega)), Nat.zero_add]
    refine (load_eq (r := 2) rfl ((htt.map (tbl Padding.nL, 48) (by simp [ttabs])).of_kept hk0) (by omega)).trans ?_
    rw [tabWord h htt kp (x := (tbl Padding.nL, 48)) (by simp [ttabs]) (o := 8 * t) (by omega)]
    exact htt.nAt t t6
  have hob : (Sym.loadx 0 160 (.reg .rax) 1).eval E = BitVec.ofNat 64 t := by
    show E.load 0 (160 + (st.data.regs.get64 .rax).toNat) 1 = _
    rw [hrax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | omega | (simp only [Width.bits]; omega))]
    refine (load_eqN (r := 0) rfl (b0m.of_kept hk0) (by omega)).trans ?_
    rw [show 160 + t = 152 + t + 8 by omega, ← f_b0 m (152 + t), wordN1_get (hA.order.1 t t6)]
    have u : (UInt8.ofNat t).toNat = t % 256 := by simp
    rw [u, Nat.mod_eq_of_lt (by omega)]
  have htS : tS.eval E = BitVec.ofNat 64 t := by
    show UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (st.data.regs.get64 .rcx)
      (UnOp.apply .trunc .W8 ((Sym.loadx 0 160 (.reg .rax) 1).eval E))) = _
    rw [hob]
    exact zext_byte _ ⟨t, by omega⟩
  have lmd : Mapped st.data.dmem (layP m) 208 := fun i hi => by
    rw [layByte h kp hi]
    exact h.hMap (layP m, 208) (by simp [hdrs]) i hi
  have hhS : hS.eval E = BitVec.ofNat 64 (ht m t) := by
    show BinOp.apply .shl .W64 (st.data.regs.get64 .rdi) (BinOp.apply .merge .W8 (st.data.regs.get64 .rax)
      (UnOp.apply .trunc .W8 (E.load 3 (112 + ((Sym.bin .mul .W64 (.reg .rax) (.lit 8)).eval E).toNat) 1))) = _
    rw [i8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | omega | (simp only [Width.bits]; omega))]
    rw [show E.load 3 (112 + 8 * t) 1 = wordN st.data.dmem (layP m + BitVec.ofNat 64 (112 + 8 * t)) 1 from
      load_eqN (r := 3) rfl lmd (by omega), lay_word h kp (o := 112 + 8 * t) (n := 1) (by omega),
      wordN1_word ((h.hMap (layP m, 208) (by simp [hdrs])).shift (o := 112 + 8 * t) (n' := 8) (by omega))]
    have e := shl_byte (st.data.regs.get64 .rax) ⟨(word m.dmem (layP m + BitVec.ofNat 64 (112 + 8 * t))).toNat % 256,
      Nat.mod_lt _ (by decide)⟩
    dsimp only at e
    rw [show st.data.regs.get64 .rdi = 1#64 from hA.rdi, e]
    unfold ht height tau lw
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  have hsS : sS.eval E = BitVec.ofNat 64 (skipS t) := by
    show (if CmpOp.apply .eq .W8 (tS.eval E) (BitVec.ofNat 64 5) = true then st.data.regs.get64 .r8
      else BitVec.ofNat 64 0) = _
    rw [htS, show st.data.regs.get64 .r8 = 15#64 from hA.r8]
    exact fS
  have heS : eS.eval E = BitVec.ofNat 64 (skipE t) := by
    show (if CmpOp.apply .eq .W8 (tS.eval E) (BitVec.ofNat 64 5) = true then st.data.regs.get64 .r9
      else BitVec.ofNat 64 0) = _
    rw [htS, show st.data.regs.get64 .r9 = 40#64 from hA.r9]
    exact fE
  have fwA := hA.fw
  have w56 : E.load 0 64 8 = B.Wp := by
    refine (load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide)).trans ?_
    rw [← f_b0 m 56]
    exact fwA (56, B.Wp) (by simp [fws])
  have w32 : E.load 0 32 8 = BitVec.ofNat 64 158 := by
    refine (load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide)).trans ?_
    rw [← f_b0 m 24, fwA (24, BitVec.ofNat 64 (ncol m)) (by simp [fws]), nc]
    rfl
  have hwS : wS.eval E = B.Wp + BitVec.ofNat 64 (16 * tbase t) := by
    show BinOp.apply .add .W64 (E.load 0 64 8) (BinOp.apply .shl .W64 (bS.eval E) (BitVec.ofNat 64 4)) = _
    rw [w56, hbS, fShl, etb]
    simp only [BinOp.apply, low_W64, ext_W64]
  ok_split wP_ok with a13 aax abx asi adi abp a12 a14 asp m0 m256 m248 m128 m56 m104 m80 m168 m552 aww afw arg
  walk_open hp wP hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c : (SBool.cmp .addC .W64 bS nS).eval E = true := hc1.1
    change CmpOp.apply .addC .W64 (bS.eval E) (nS.eval E) = true at c
    rw [hbS, hnS, fAdd] at c
    exact absurd c (by decide)
  · exfalso
    have c : (SBool.and (.not (.cmp .ult .W64 (.bin .add .W64 bS nS) (.load 0 32 8)))
      (.not (.cmp .eq .W64 (.bin .add .W64 bS nS) (.load 0 32 8)))).eval E = true := hc1.1
    change (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (bS.eval E) (nS.eval E)) (E.load 0 32 8)) &&
      !(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (bS.eval E) (nS.eval E)) (E.load 0 32 8))) = true at c
    rw [hbS, hnS, w32, fCmp] at c
    exact absurd c (by decide)
  · -- The call of `Table::padding`.
    have hrg : wP.S2.regions[0]? = some 760 := by rw [arg]; rfl
    have hk01 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf aww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hfw := X86.Match.sameOutside_lim hm1 hwf aww (r := 0) (b := B0 m) (sz := 760) rfl b0n (by decide)
    have hoff : ∀ o, o < 760 → (o < 8 ∨ 8 ≤ o) → (56 ≤ o → 64 ≤ o) → ¬(80 ≤ o ∧ o < 88) → ¬(104 ≤ o ∧ o < 112) →
        ¬(o = 128) → ¬(144 ≤ o ∧ o < 152) → ¬(168 ≤ o ∧ o < 176) → ¬(248 ≤ o ∧ o < 264) →
        ¬(552 ≤ o ∧ o < 560) → 8 ≤ o → ¬(56 ≤ o ∧ o < 64) →
        st1.data.dmem.get? (B0 m + BitVec.ofNat 64 o) = st.data.dmem.get? (B0 m + BitVec.ofNat 64 o) := by
      intro o ho _ _ h80 h104 h128 h144 h168 h248 h552 h8 h56
      refine hfw _ fun ⟨p, hp, hin⟩ => ?_
      have b0nw := b0n
      unfold NoWrap at b0nw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only at hin
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at hin
        omega
    have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ [(144, 6#64)])) st.data :=
      ⟨fun p hp => (List.mem_append.mp hp).elim (hA.bd.cf.words p) fun hp' => fwA p (by
        rcases List.mem_append.mp hp' with h1 | h1
        · exact List.mem_append_left _ h1
        · simp only [List.mem_singleton] at h1
          subst h1
          simp), hA.bd.cf.df, hk0⟩
    have cf1 := cfW cfx hm1 hwf aww rfl (by simp [wordsAvoid, sh, ws, fws]) (by decide)
    have fw1 : ∀ o v, o + 16 ≤ 760 → loadSym wP.S2.mem 0 (o + 8) 8 = v →
        word st1.data.dmem (F m + BitVec.ofNat 64 o) = v.eval E := fun o v ho e => by
      rw [fword hm1 hwf rfl hrg ho, e]
      rfl
    have w160 := fw1 160 _ (by decide) m168
    have w544 := fw1 544 _ (by decide) m552
    have w96 := fw1 96 _ (by decide) m104
    have w240 := fw1 240 _ (by decide) m248
    have w248 := fw1 248 _ (by decide) m256
    have w48 := fw1 48 _ (by decide) m56
    have w72 := fw1 72 _ (by decide) m80
    have e1 : (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval E = BitVec.ofNat 64 (t + 1) := by
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hrax]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    rw [e1] at w160 w544
    rw [hhS] at w96
    rw [hsS] at w240
    rw [heS] at w248
    rw [hwS] at w48
    rw [hnS] at w72
    -- `Body`, the outputs and the columns through the walk.
    have hX : BodyX m st.data.dmem (InRange (B0 m) 752) := fun a ha =>
      .inl (mapAt (b0m.mono (by decide)) ha)
    have hl : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
      not_inRange_of_apart (b0g.symm.mono (Nat.le_refl _) (by decide)) base_nw (b0n.mono (by decide)) hi hx
    have kp1 : Keep D m st1.data.dmem :=
      ⟨(kp.fr.trans hf1).mono fun a ha => ha.elim id fun hx => .inl (b0W h hx), fun q hq => (hl q).trans (kp.lv q hq)⟩
    have bd1 := Body.keep h hA.bd ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hX
      (fun b _ _ => hl b.1) kp1
    have oO := hA.bd.own' (p := B.O) (n := 200 * nrows m) (by simp [Bufs.list])
    have qO := hA.bd.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
    have pO := hA.bd.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
    have hpc := hA.bd.pc
    have out1 := OutAt.keep hA.out fun i hi => oO.word hf1 hX (i := i) hi
    have cols1 := ColsP.keep h hA.cols (fun j hj => qO.word hf1 hX (i := j) (by omega))
      (fun x hx => pO.word hf1 hX (i := x) (by omega))
    -- The table's byte at 120.
    have hb120 := hm1.bytesAt_write (r := 0) rfl (o := 128) (n := 1) (by decide) (v := .un .trunc .W8 tS)
      fun i hi => by
        obtain rfl : i = 0 := by omega
        exact afw
    have tb1 : st1.data.dmem.get? (F m + BitVec.ofNat 64 120) = some (UInt8.ofNat t) := by
      have := hb120 0 (by simp)
      rw [BitVec.add_zero] at this
      rw [f_b0, this]
      simp only [List.map_cons, List.map_nil, List.range_one, List.getElem_cons_zero]
      show some (byteOf (UnOp.apply .trunc .W8 (tS.eval E)) 0) = _
      rw [htS, fByte]
    have ord1 : (∀ i < 6, st1.data.dmem.get? (F m + BitVec.ofNat 64 (152 + i)) = some (UInt8.ofNat i)) ∧
        ∀ i < 4, st1.data.dmem.get? (F m + BitVec.ofNat 64 (132 + i)) = some (UInt8.ofNat i) := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [f_b0, hoff _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), ← f_b0]
        exact hA.order.1 i hi
      · rw [f_b0, hoff _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega), ← f_b0]
        exact hA.order.2 i hi
    refine .done _ ⟨hpc1.1, hpc1.2, t6, (hm1.regs .rsp _ asp).trans (ptr0 rfl),
      (hm1.regs .rdi _ adi).trans ((eval_ptr rfl 400).trans (f_b0 m 392).symm),
      (hm1.regs .rsi _ asi).trans htS, (hm1.regs .rbx _ abx).trans htS, (hm1.regs .rbp _ abp).trans hsS,
      (hm1.regs .r12 _ a12).trans heS, (hm1.regs .r13 _ a13).trans hr13, hm1.regs .r14 _ a14,
      fun p hp => ?_, ord1, tb1, out1, cols1, bd1⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ (List.mem_append_left _ hp))
    · simp only [LH, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cf1.words _ (by simp)
      · exact w160
      · exact w544
      · exact w96
      · exact w240
      · exact w248
      · exact w48
      · rw [w72, etw]
end

end

end X86.Pilot.LayoutBuild
