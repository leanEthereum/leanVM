module

public import X86.Pilot.ToBytesS86
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `AggregateProof::to_bytes`: past the point

`s38`: from `A38`, `w38b` checks the phases' count (at most eight) and converts the stream's length to a `u32`
(both traps excluded by `Pre`), saves `self` and the count, and calls `spec_extend` (`verifier`'s copy) on the
length's four bytes; `w60b` enters the stream loop (`A70 0`) or, with an empty stream, goes past it (`A86`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA

@[expose] public section

theorem sc32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
theorem sc4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide

theorem w64 : Width.W64.bits = 64 := rfl

theorem shr32_zero {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := by
  simp only [BinOp.apply, low_W64, ext_W64, sc32, BitVec.ushiftRight_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.zero_mod]
  simp only [Nat.reducePow]
  omega

theorem shl_shr32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    BinOp.apply .shr .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32) = x := by
  simp only [BinOp.apply, low_W64, ext_W64, sc32, BitVec.ushiftRight_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show x.toNat * 2 ^ 32 < 2 ^ Width.W64.bits from by show _ < 2 ^ 64; omega)]
  simp only [Nat.reducePow]
  omega

theorem low8_shl32 (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 1) = false := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, sc32]
  rw [Bool.eq_false_iff]
  intro h
  have := congrArg BitVec.toNat (beq_iff_eq.mp h)
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Width.bits, Nat.reducePow] at this
  omega

/-- The conversion of a value below `2 ^ 32`: shifted up, its low byte zero, shifted back the value. -/
theorem cvt_ok [Labels] {E : Env} {s : Sym} (hx : (s.eval E).toNat < 2 ^ 32) :
    CmpOp.apply .eq .W8 ((cvt s).eval E) (BitVec.ofNat 64 1) = false ∧
      BinOp.apply .shr .W64 ((cvt s).eval E) (BitVec.ofNat 64 32) = s.eval E := by
  have h0 : BinOp.apply .and .W64 (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32))
      (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32)) = BitVec.ofNat 64 0 := by
    rw [shr32_zero hx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  have hc : (cvt s).eval E = BinOp.apply .shl .W64 (s.eval E) (BitVec.ofNat 64 32) := by
    show (if CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32))
      (BinOp.apply .shr .W64 (s.eval E) (BitVec.ofNat 64 32))) (BitVec.ofNat 64 0) then _ else _) = _
    rw [h0]
    simp only [CmpOp.apply, low_W64, beq_self_eq_true, ↓reduceIte]
    rfl
  rw [hc]
  exact ⟨low8_shl32 _, shl_shr32 hx⟩

section
variable [AllocModel] [XHost]

/-- **Past the point.** -/
theorem s38 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (st : MachineState) (hA : A38 k m st) :
    Eventually (stepX) (fun st' => A70 k m 0 st' ∨ A86 k m st') st := by
  have hwin := hpre.win
  obtain ⟨hB, hW, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hS := hpre.self
  obtain ⟨sF, -, -⟩ := hS.frame hwin (by decide)
  have sF' := sF
  unfold Apart at sF'
  have sM := hS.map.of_kept hk
  let E := Env.ofMachine st.data [(B G m, 288), (selfOf m, 72)] (fun _ => 0) (Host.addrOf (k + 60)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨sM, hS.nw⟩] [sF']
  have hm : Match E S38b st.data := by match_with using [S38b] [hA.rsp, hA.rbp] [hal]
  have hx : (Sym.load 1 40 8).eval E = sw m 40 := by
    show E.load 1 40 8 = _
    rw [load_eq (r := 1) rfl sM (by decide), hS.word hwin hM (by decide)]
    rfl
  have hy : (Sym.load 1 64 8).eval E = sw m 64 := by
    show E.load 1 64 8 = _
    rw [load_eq (r := 1) rfl sM (by decide), hS.word hwin hM (by decide)]
    rfl
  have hy' : E.load 1 64 8 = sw m 64 := hy
  have hsN : (sw m 40).toNat < 2 ^ 32 := hpre.sLt
  have hpN : (sw m 64).toNat ≤ 8 := hpre.pLe
  have hcv := cvt_ok (E := E) (s := .load 1 40 8) (by rw [hx]; exact hsN)
  ok_split w38b_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ww rg
  walk_open hp w38b hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.load 1 64 8) (.lit 9))).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      Sym.eval, BitVec.toNat_ofNat] at h
    rw [hy', Nat.mod_eq_of_lt (show 9 < 2 ^ Width.W64.bits by decide)] at h
    omega
  · exfalso
    have h : (SBool.cmp .eq .W8 (cvt (.load 1 40 8)) (.lit 1)).eval E = true := hc1.1
    have h' := hcv.1
    simp only [SBool.eval, Sym.eval] at h
    rw [h'] at h
    exact absurd h (by decide)
  · have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
    have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w38b.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [rg]; rfl) rfl ho
    have w24 : word st1.data.dmem (fa m 24) = selfOf m := by rw [hW1 24 (by decide), a8]; exact hA.rbp
    have w72 : word st1.data.dmem (fa m 72) = sw m 64 := by rw [hW1 72 (by decide), a9, hy]
    have hM1' : Mid G (ws70 m) m (ptB m (pointN m)) st1.data :=
      Mid.sub (Mid.add (Mid.add hM1 w24) w72) fun p hp => by
        simp only [ws70, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with hp | hp | hp
        · exact .inl (.inl hp)
        · exact .inl (.inr hp)
        · exact .inr hp
    obtain ⟨tM, tN, tW, tV, tG⟩ := fsrc hwin (o := 32) (l := 4) (by decide) (by decide) (by decide)
    have hb : bytesOf st1.data.dmem (fa m 32) 4 = u32le (streamN m) := by
      have hr0 : E.regions[0]? = some (B G m, 288) := rfl
      rw [hm1.bytesOf hwf (r := 0) (o := 32) (n := 4) hr0 (by decide)]
      have hbt : ∀ t < 4, memByteD E w38b.S2.mem 0 (B G m) (32 + t) =
          byteOf ((loadSym w38b.S2.mem 0 32 4).eval E) t := fun t ht =>
        (hm1.byteOf_loadSym hwf (r := 0) (o := 32) (n := 4) hr0 (by decide) (by decide) ht).symm
      rw [List.map_congr_left fun t htm => hbt t (List.mem_range.mp htm), a10]
      show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 ((cvt (.load 1 40 8)).eval E)
        (BitVec.ofNat 64 32)))) = _
      rw [hcv.2, hx, u32le_bytes hsN]
      rfl
    have hlen : (ptB m (pointN m)).length + 4 < 2 ^ 62 := by
      have h1 := stB_le m
      have h2 := hpre.lenOk
      rw [stB_length m _ (Nat.le_refl _)] at h1
      rw [ptB_length]
      omega_only [h1, h2]
    refine Sd.extCallLv (src := fa m 32) (n := 4) hwin (ws70_ok m) hse hpc1 hM1'
      ((reg_of hm1 a5).trans (eval_ptr rfl 8)) ((reg_of hm1 a4).trans (eval_ptr rfl 120))
      ((reg_of hm1 a3).trans (eval_ptr rfl 32)) ((reg_of hm1 a2).trans ((eval_ptr rfl 36).trans (add_ofNat_add _ 32 4)))
      (by decide) tM tN tW tV tG hlen fun st2 hpc2 hsp2 hM2 hcs2 _ => ?_
    have hst0 : ptB m (pointN m) ++ u32le (streamN m) = stB m 0 := by simp [stB, streamBytes]
    rw [hb, hst0] at hM2
    have hk2 := hM2.cf.kept
    obtain ⟨gM, gN, -⟩ := frameT hwin hk2
    have rbx : st2.data.regs.get64 .rbx = sw m 40 := (hcs2 .rbx rfl).trans ((reg_of hm1 a1).trans hx)
    have s24 : word st2.data.dmem (B G m + BitVec.ofNat 64 24) = selfOf m :=
      hM2.cf.word_at (o := 24) (v := selfOf m) (by simp [ws70])
    have sF40 : (selfOf m).toNat + 40 ≤ (B G m).toNat ∨ (B G m).toNat + 288 ≤ (selfOf m).toNat := by
      omega_only [sF']
    let E2 := Env.ofMachine st2.data [(B G m, 288), (selfOf m, 40)] (fun _ => 0) 0
    have hwf2 : E2.WF := by
      env_with [⟨gM, gN⟩, ⟨(hS.map.of_kept hk2).mono (by decide), hS.nw.mono (by decide)⟩] [sF40]
    have hm2 : Match E2 S60b st2.data := by
      match_with using [S60b] [hsp2] [hal]
      show (Sym.load 0 24 8).eval E2 = selfOf m + BitVec.ofNat 64 0
      rw [show (Sym.load 0 24 8).eval E2 = E2.load 0 24 8 from rfl, load_eq (r := 0) rfl gM (by decide), s24,
        BitVec.add_zero]
    ok_split w60b_ok with b1 b2 b3 c1 c2 c3 c4 c5 c6 c7 c8 c9
    have hz : ∀ v, CondsOk E2 [(SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0), v)] →
        (streamN m = 0 ↔ v = true) := fun v hc => by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval E2 = v := hc.1
      rw [← h]
      show streamN m = 0 ↔ CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rbx)
        (st2.data.regs.get64 .rbx)) (BitVec.ofNat 64 0) = true
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, rbx]
      constructor
      · intro h0
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        exact h0
      · intro h0
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat] at this
        exact this
    have p32 : (Sym.load 1 32 8).eval E2 = streamP m := by
      show E2.load 1 32 8 = _
      rw [load_eq (r := 1) rfl ((hS.map.of_kept hk2).mono (by decide)) (by decide), hS.word hwin hM2 (by decide)]
      rfl
    walk_open hp w60b hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    · have h0 : streamN m = 0 := (hz true hc3).mpr rfl
      have hww : writesWithin w60b.S0 [] = true := by simp only [writesWithin, b2, List.all_nil]
      have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl
      rw [show stB m 0 = stB m (streamN m) by rw [h0]] at hM3
      exact .done _ (.inr ⟨hpc3, (reg_of hm3 b1).trans (eval_ptr rfl 16), hM3⟩)
    · have h0 : streamN m ≠ 0 := fun e => absurd ((hz false hc3).mp e) (by decide)
      have hww : writesWithin w60b.S1 [] = true := by simp only [writesWithin, c8, List.all_nil]
      have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl
      refine .done _ (.inl ⟨hpc3, by omega, (reg_of hm3 c3).trans (eval_ptr rfl 16), ?_, ?_,
        (reg_of hm3 c4).trans (eval_ptr rfl 120), (reg_of hm3 c5).trans (eval_ptr rfl 32),
        (reg_of hm3 c6).trans (eval_ptr rfl 40), (reg_of hm3 c7).trans (eval_ptr rfl 40), hM3⟩)
      · rw [reg_of hm3 c1, p32]
        simp
      · rw [reg_of hm3 c2]
        show BinOp.apply .add .W64 ((Sym.load 1 32 8).eval E2) (BinOp.apply .shl .W64 (st2.data.regs.get64 .rbx)
          (BitVec.ofNat 64 4)) = _
        rw [p32, rbx]
        simp only [BinOp.apply, low_W64, ext_W64, sc4]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, streamN]
        show (sw m 40).toNat * 2 ^ 4 % 2 ^ 64 = 16 * (sw m 40).toNat % 2 ^ 64
        omega

end

end

end X86.Pilot.ToBytes
