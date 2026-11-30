module

public import X86.Pilot.ConstraintsProveShrinkKit
public import X86.Pilot.ConstraintsProveRoundHead
import all X86.Pilot.ConstraintsProveWalksE
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a row of `shrink_eq_high` (`ShrinkOk`)

Walk `w512`: the `eq` table's row `i` (region 2, 16 bytes at `ptr + 16 i`) XORed with row `half + i` (region 1), R8
moved on by 16; to 512 while R8 misses `16 half`, else to 520. The rows are the mix `shrink(t)[..i] ++ t[i..]`
(`shrink_step`); everything else the rounds keep is apart from the `eq` table's block (`inRounds_eqw`).
-/

namespace X86.Pilot.ConstraintsProveShrink

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveWalksE X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveInit (addB addNN)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.EqTableSerial (toV toV_xor)

@[expose] public section

theorem xorB (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem w128_toV (d : DataMem) (a : BitVec 64) : word128 d a = toV (word d a, word d (a + BitVec.ofNat 64 8)) := rfl

/-- Two words XORed in place: their 16 bytes. -/
theorem w128_xor {d d1 : DataMem} {a b : BitVec 64} (h0 : word d1 a = word d a ^^^ word d b)
    (h8 : word d1 (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8) ^^^ word d (b + BitVec.ofNat 64 8)) :
    word128 d1 a = word128 d a ^^^ word128 d b := by
  rw [w128_toV, w128_toV d, w128_toV d b, h0, h8]
  exact toV_xor (word d a, word d (a + BitVec.ofNat 64 8)) (word d b, word d (b + BitVec.ofNat 64 8))

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **A row of `shrink_eq_high`** (512 to 512 or 520). -/
theorem shrinkOk {k : Nat} : ShrinkOk k K Kc D := by
  intro hp _ m hpre tp j s i st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨hws, hR⟩ := h.em
  have hil := h.il
  have hE : blkR st.data.dmem (fa m 472) 16 ∈ blks m st.data.dmem tp := by simp [blks]
  have hV := hR.eqV.1
  have hval := hR.eqV.2
  have hlen : lenAt st.data.dmem (fa m 472) = s.eqr.length := by
    have := congrArg List.length hval
    rw [vecV, elV, List.length_map, List.length_range, mix_len _ (by omega)] at this
    exact this
  have hle := hV.le
  have hcap := hV.capOk
  have hc0 : capAt st.data.dmem (fa m 472) ≠ 0 := by omega
  have hbE : (blkR st.data.dmem (fa m 472) 16).2 = capAt st.data.dmem (fa m 472) * 16 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  have hmE : Mapped st.data.dmem (ptrAt st.data.dmem (fa m 472)) (capAt st.data.dmem (fa m 472) * 16) ∧
      NoWrap (ptrAt st.data.dmem (fa m 472)) (capAt st.data.dmem (fa m 472) * 16) := by
    have := hR.hp.map _ hE
    rw [hbE] at this
    exact this
  have hPn := hmE.2
  unfold NoWrap at hPn
  have eI : (at' (ptrAt st.data.dmem (fa m 472)) (16 * i)).toNat = (ptrAt st.data.dmem (fa m 472)).toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega)
  have eH : (at' (ptrAt st.data.dmem (fa m 472)) (16 * (i + s.eqr.length / 2))).toNat =
      (ptrAt st.data.dmem (fa m 472)).toNat + 16 * (i + s.eqr.length / 2) := toNat_add_ofNat _ _ (by omega)
  obtain ⟨mI, nI⟩ := part_ok (b := at' (ptrAt st.data.dmem (fa m 472)) (16 * i)) (n := 16) hmE.1 hmE.2
    (Kept.refl _) (by omega) (by omega)
  obtain ⟨mH, nH⟩ := part_ok (b := at' (ptrAt st.data.dmem (fa m 472)) (16 * (i + s.eqr.length / 2))) (n := 16)
    hmE.1 hmE.2 (Kept.refl _) (by omega) (by omega)
  have hS : Apart (blkR st.data.dmem (fa m 472) 16).1 (blkR st.data.dmem (fa m 472) 16).2 (W K m) (stack + K + 8) :=
    blk_wr hR.hp hE (w := Stack K m) (by simp [wrL]) (by rw [hbE]; omega) (by show stack + K + 8 ≠ 0; omega)
  rw [hbE] at hS
  simp only [blkR] at hS
  have aH : Apart (R0 m) 832 (at' (ptrAt st.data.dmem (fa m 472)) (16 * (i + s.eqr.length / 2))) 16 := by
    unfold Apart at hS ⊢; rw [eH]; omega
  have aI : Apart (R0 m) 832 (at' (ptrAt st.data.dmem (fa m 472)) (16 * i)) 16 := by
    unfold Apart at hS ⊢; rw [eI]; omega
  have aHI : Apart (at' (ptrAt st.data.dmem (fa m 472)) (16 * (i + s.eqr.length / 2))) 16
      (at' (ptrAt st.data.dmem (fa m 472)) (16 * i)) 16 := by
    unfold Apart; rw [eH, eI]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (at' (ptrAt st.data.dmem (fa m 472)) (16 * (i + s.eqr.length / 2)), 16),
    (at' (ptrAt st.data.dmem (fa m 472)) (16 * i), 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨mH, nH⟩, ⟨mI, nI⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact aH
        · exact aI)
      (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact aHI)
        (List.pairwise_singleton _ _)))
  have hm : Match E S512 st.data := by
    have h0 : Match E (init [832, 16, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := at' (ptrAt st.data.dmem (fa m 472)) (16 * (i + s.eqr.length / 2))) (n := 16) rfl]
      show BinOp.apply .add .W64 (reg st.data .rdi) (reg st.data .r8) = _
      rw [h.rdi, h.r8, addB, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (_ + BitVec.ofNat 64 ·) (by omega)
    · rw [Env.base_eq (b := at' (ptrAt st.data.dmem (fa m 472)) (16 * i)) (n := 16) rfl]
      show BinOp.apply .add .W64 (reg st.data .rsi) (reg st.data .r8) = _
      rw [h.rsi, h.r8, addB, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (_ + BitVec.ofNat 64 ·) (by omega)
  have ldI : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 =
      word st.data.dmem (at' (ptrAt st.data.dmem (fa m 472)) (16 * i) + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (m := st.data) (r := 2) (off := o) (vars := fun _ => 0) (ret := 0) rfl mI ho
  have ldH : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 =
      word st.data.dmem (at' (ptrAt st.data.dmem (fa m 472)) (16 * (i + s.eqr.length / 2)) + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := 0) rfl mH ho
  ok_split w512_ok with cs kp sp r8f _r9 _r10 m8 m0' ww rg
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], ∀ d1, Match E w512.S0 d1 →
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq d1 hm1 =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp cs q hq))
  have hkp : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .r11], ∀ d1, Match E w512.S0 d1 →
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq d1 hm1 =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hX : ∀ q, InRange (at' (ptrAt st.data.dmem (fa m 472)) (16 * i)) 16 q →
      InRange (blkR st.data.dmem (fa m 472) 16).1 (blkR st.data.dmem (fa m 472) 16).2 q := fun q hq => by
    rw [inRange_iff (by omega), eI] at hq
    rw [hbE]
    show InRange (ptrAt st.data.dmem (fa m 472)) _ q
    rw [inRange_iff hPn]
    omega
  -- What both leaves share.
  have common : ∀ d1 : MachineData, Match E w512.S0 d1 →
      (∀ pc, Body K m ⟨d1, pc⟩) ∧
      EndMsgs K m tp j s d1.dmem ((shrink s.eqr).take (i + 1) ++ s.eqr.drop (i + 1)) ∧
      ptrAt d1.dmem (fa m 472) = ptrAt st.data.dmem (fa m 472) ∧
      psAt m d1.dmem = psAt m st.data.dmem := by
    intro d1 hm1
    have hf1 : SameOutside st.data.dmem d1.dmem (InRange (at' (ptrAt st.data.dmem (fa m 472)) (16 * i)) 16) :=
      (frR hm1 hwf ww (r := 2) rfl (by decide)).mono fun q ⟨p, hp, a, b⟩ => by
        rw [List.mem_singleton] at hp
        subst hp
        rw [inRange_iff (by omega)]
        exact ⟨by simp only at a; omega, by simp only at b; omega⟩
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hptr : ptrAt d1.dmem (fa m 472) = ptrAt st.data.dmem (fa m 472) := by
      unfold ptrAt; rw [fa_add]; exact fw_blk hpre hR.hp hE hf1 hX (by decide)
    have hl1 : lenAt d1.dmem (fa m 472) = lenAt st.data.dmem (fa m 472) := by
      unfold lenAt; rw [fa_add, fw_blk hpre hR.hp hE hf1 hX (by decide)]
    have hwd : ∀ o, o + 8 ≤ 16 → word d1.dmem (at' (ptrAt st.data.dmem (fa m 472)) (16 * i) + BitVec.ofNat 64 o) =
        (loadSym w512.S0.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 16) (by rw [rg]; rfl) rfl ho
    have hv : vecV d1.dmem (fa m 472) = (shrink s.eqr).take (i + 1) ++ s.eqr.drop (i + 1) := by
      unfold vecV elV
      rw [hptr, hl1, hlen]
      refine shrink_step hil (f := fun x => word128 st.data.dmem (ptrAt st.data.dmem (fa m 472) +
        BitVec.ofNat 64 (16 * x))) ?_ (fun x hx hxi => ?_) ?_
      · rw [← hlen]; exact hval
      · refine word128_congr fun c hc => hf1 _ fun hin => hxi ?_
        rw [inRange_iff (by omega), eI, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hin
        omega
      · show word128 d1.dmem (at' (ptrAt st.data.dmem (fa m 472)) (16 * i)) = _
        have w0 := hwd 0 (by decide)
        have w8 := hwd 8 (by decide)
        rw [m0', show (Sym.bin .xor .W64 (.load 2 0 8) (.load 1 0 8)).eval E = E.load 2 0 8 ^^^ E.load 1 0 8 from
          xorB _ _, ldI 0 (by decide), ldH 0 (by decide)] at w0
        simp only [add_ofNat_zero] at w0
        rw [m8, show (Sym.bin .xor .W64 (.load 2 8 8) (.load 1 8 8)).eval E = E.load 2 8 8 ^^^ E.load 1 8 8 from
          xorB _ _, ldI 8 (by decide), ldH 8 (by decide)] at w8
        exact w128_xor w0 w8
    refine ⟨fun pc => body_blk hpre hB hR.hp hE hf1 hX hk1 hm1.df hsp1
      ((hcs .rbp (by simp) d1 hm1).trans hB.rbp),
      ⟨ConstraintsProveInit.ws_blk hpre hR.hp hE hws (by simp [wsN, wsR, eW]) hf1 hX,
        inRounds_eqw hpre hR (fun _ hr => pow_dvd8 hr) hf1 hX hk1 hv⟩, hptr, ?_⟩
    exact StackOpenPs.psOf_congr fun q hq => hf1 q fun hx => hR.hp.ps _ hE q hq (hX q hx)
  have h16 : 16 * (s.eqr.length / 2) < 2 ^ 64 := by omega
  have hr8 : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r8) = BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [h.r8, addNN]; congr 1; omega
  refine walk_then hp w512 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, em1, hptr, hps⟩ := common d1 hm1
    have hc : (!(CmpOp.apply .eq .W64 (reg st.data .rdx) (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
        (reg st.data .r8)))) = true := hc1.1
    rw [hr8, h.rdx, ConstraintsProveMax.eqN (by omega) (by omega)] at hc
    have h2 : i + 1 < s.eqr.length / 2 := by simp at hc; omega
    refine .done _ (.inl ⟨hpc1, b1 pc1, h.lt, h2, ?_, ?_, (hm1.regs .r8 _ r8f).trans hr8,
      (hkp .rdx (by simp) d1 hm1).trans h.rdx, (hkp .rcx (by simp) d1 hm1).trans h.rcx,
      (hkp .rax (by simp) d1 hm1).trans h.rax, (hkp .r11 (by simp) d1 hm1).trans h.r11,
      (hcs .r15 (by simp) d1 hm1).trans h.r15, em1, by rw [hps]; exact h.cont⟩)
    · rw [show reg d1 .rsi = d1.regs.get64 .rsi from rfl, hkp .rsi (by simp) d1 hm1, hptr]; exact h.rsi
    · rw [show reg d1 .rdi = d1.regs.get64 .rdi from rfl, hkp .rdi (by simp) d1 hm1, hptr]; exact h.rdi
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, em1, -, hps⟩ := common d1 hm1
    have hc : (!(CmpOp.apply .eq .W64 (reg st.data .rdx) (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
        (reg st.data .r8)))) = false := hc1.1
    rw [hr8, h.rdx, ConstraintsProveMax.eqN (by omega) (by omega)] at hc
    have h2 : i + 1 = s.eqr.length / 2 := by simp at hc; omega
    have e : (shrink s.eqr).take (i + 1) ++ s.eqr.drop (i + 1) = shrink s.eqr ++ s.eqr.drop (s.eqr.length / 2) := by
      rw [List.take_of_length_le (by rw [shrink_len]; omega), h2]
    rw [e] at em1
    exact .done _ (.inr ⟨hpc1, b1 pc1, h.lt, (hkp .rcx (by simp) d1 hm1).trans h.rcx,
      (hkp .rax (by simp) d1 hm1).trans h.rax, (hkp .r11 (by simp) d1 hm1).trans h.r11,
      (hcs .r15 (by simp) d1 hm1).trans h.r15, em1, by rw [hps]; exact h.cont⟩)

end

end

end X86.Pilot.ConstraintsProveShrink
