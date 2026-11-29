module

public import X86.Pilot.LiftSteps2c
public import X86.Spec.Bytes

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): `fold_row`'s byte loop

Byte `b` of the product (`bStep`: `wB`): the product's byte at frame `1760 + b` (`frame_byte`, `ldByte`, its value
the model's byte by `ext2`), the table entry at it a region of its own (`tbS`, RSI bounded by 16), its words XORed
into RCX:RAX (`foldP_succ`); the next byte, or the `out` update.
-/

namespace X86.Pilot.LiftSteps2d

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2 X86.Pilot.LiftSteps2b

@[expose] public section

/-- A byte of a word of a 128-bit value. -/
theorem ext2 (x : BitVec 128) {s t : Nat} (ht : t + 8 ≤ 64) :
    (x.extractLsb' s 64).extractLsb' t 8 = x.extractLsb' (s + t) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show t + i < 64 by omega,
    Nat.add_assoc]

/-- Byte `t` of a word, as `byteOf_word` gives it. -/
theorem byte_of (p : BitVec 64) (t : Nat) :
    UInt8.ofNat (p.toNat / 256 ^ t) = UInt8.ofNat (p.extractLsb' (8 * t) 8).toNat := by
  apply UInt8.toNat_inj.mp
  have e : (256 : Nat) ^ t = 2 ^ (8 * t) := by rw [Nat.pow_mul]
  simp only [UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, e]
  omega

/-- `fold_row`'s index: sixteen times the zero-extended byte, at 32 bits. -/
theorem byS_eval [Labels] {E : Env} {v : Nat} (hv : v < 256)
    (h : (Sym.loadx 0 1760 (.reg .rsi) 1).eval E = BitVec.ofNat 64 v) : byS.eval E = BitVec.ofNat 64 (16 * v) := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 ((Sym.loadx 0 1760 (.reg .rsi) 1).eval E))
    (BitVec.ofNat 64 4) = _
  rw [h]
  have hs : shiftCount .W32 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [BinOp.apply, UnOp.apply, hs, low, ext]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits, Nat.shiftLeft_eq]
  omega

/-- The byte at frame `1760 + b` read by `loadx`. -/
theorem ldByte [Labels] {E : Env} {d : DataMem} {B : BitVec 64} {b y : Nat} (hb0 : E.base 0 = B)
    (hmem : E.mem0 = d) (hsi : E.regs .rsi = BitVec.ofNat 64 b) (hb : b < 16)
    (hbyte : (d.get? (B + BitVec.ofNat 64 (1760 + b))).getD 0 = UInt8.ofNat y) (hy : y < 256) :
    (Sym.loadx 0 1760 (.reg .rsi) 1).eval E = BitVec.ofNat 64 y := by
  show E.load 0 (1760 + (E.regs .rsi).toNat) 1 = _
  rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Env.load
  simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Int.ofBytes_cons, Nat.add_zero, hb0,
    hmem, hbyte, show Int.ofBytes [] = 0 from rfl, Int.zero_mul, Int.zero_add, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt hy]
  rfl

section
variable [Host]

/-- The product's byte `b` at frame `1760 + b`. -/
theorem frame_byte {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {v : V}
    (h0 : fwd m d 1760 = v.extractLsb' 0 64) (h1 : fwd m d 1768 = v.extractLsb' 64 64) {b : Nat} (hb : b < 16) :
    (d.get? (G m + BitVec.ofNat 64 (1760 + b))).getD 0 = UInt8.ofNat (v.extractLsb' (8 * b) 8).toNat := by
  rcases Nat.lt_or_ge b 8 with hb8 | hb8
  · rw [← offA, byteOf_word (mapG hpre hk (o := 1760) (n := 8) (by decide)).1 h0 hb8, byte_of _ _,
      ext2 v (by omega), Nat.zero_add]
  · rw [show 1760 + b = 1768 + (b - 8) by omega, ← offA,
      byteOf_word (mapG hpre hk (o := 1768) (n := 8) (by decide)).1 h1 (show b - 8 < 8 by omega),
      byte_of _ _, ext2 v (by omega), show 64 + 8 * (b - 8) = 8 * b by omega]

/-- **`fold_row`'s byte `b`**: table `b`'s entry at the product's byte added; the next byte, or the update. -/
theorem bStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done j b : Nat}
    (st : MachineState) (hA : AtB k m h i done j b st) :
    Eventually (step1 Host.exe) (fun st' => AtB k m h i done j (b + 1) st' ∨ AtO k m h i done j st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hb := hA.blk
  have hk := hB.cf.kept
  have hrf := hA.rf
  have hi := hrf.lt
  have hbl := hA.bl
  have hhE : h ≤ eOf m := Nat.le_of_lt hb.lt
  have hr16 : rowsN m i ≤ 16 := Nat.min_le_right _ _
  let y := ((prodJ m h i done j).extractLsb' (8 * b) 8).toNat
  have hy : y < 256 := ((prodJ m h i done j).extractLsb' (8 * b) 8).isLt
  have hmem : (tabP m i, 4096 * rowsN m i) ∈ varObjs m := vRing hi (by simp)
  have hO := hpre.var _ hmem
  have hT : Apart (tabP m i) (4096 * rowsN m i) (T m) 2920 := vSep hpre hmem (by simp [fixedObjs])
  have hOO : Apart (tabP m i) (4096 * rowsN m i) (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
    vSep hpre hmem (by simp [fixedObjs])
  have o1 : 4096 * b + 16 * y + 16 ≤ 4096 * rowsN m i := by omega
  let E := Env.ofMachine st.data [(G m, 2816), (tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y), 16)] (fun _ => 0) 0
  have m1 := part_ok hO.1 hO.2 hk (b := tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y)) (n := 16)
    (by rw [part_nat hO.2 o1 (by decide)]; omega) (by rw [part_nat hO.2 o1 (by decide)]; omega)
  have a1 := Apart.part (g_apart hpre hT) (mapG0 hpre hk).2 hO.2 o1 (by decide) (by decide)
  have hwf : E.WF := Env.wf_of ⟨mapG0 hpre hk, m1, trivial⟩ (by simp [E, a1])
  have hL1 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E =
      word m.dmem (tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y + o)) :=
    fun o ho => ldPart hpre hhE hb.frame hk (r := 1) rfl hO.1 hO.2 hT hOO (by omega) ho
  have hsi : E.regs .rsi = BitVec.ofNat 64 b := hA.rsi
  have hby : (Sym.loadx 0 1760 (.reg .rsi) 1).eval E = BitVec.ofNat 64 y :=
    ldByte (Env.base_eq rfl) rfl hsi (by omega) (frame_byte hpre hk hA.p0 hA.p1 (by omega)) hy
  have hm : Match E SB st.data := by
    have h0 : Match E (init [2816, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withBound (x := .reg .rsi) (B := 16) ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    · show (E.regs .rsi).toNat < 16
      rw [hsi, BitVec.toNat_ofNat]
      omega
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (byS.eval E) = _
      rw [hA.rdx, byS_eval hy hby, Env.base_eq (b := tabP m i + BitVec.ofNat 64 (4096 * b + 16 * y)) (n := 16) rfl,
        ofInt0]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [offA]
  have e12 : E.regs .r12 = BitVec.ofNat 64 (rowsN m i) := hrf.r12
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.reg .rsi) (.lit 1)))).eval E
      = c → (c = true ↔ b + 1 < rowsN m i) := by
    intro c hc
    rw [← hc]
    show (!CmpOp.apply .eq .W64 (E.regs .r12) (BinOp.apply .add .W64 (E.regs .rsi) (BitVec.ofNat 64 1))) = true ↔ _
    rw [e12, hsi, addN, eqN (show rowsN m i < 2 ^ 64 by omega) (show b + 1 < 2 ^ 64 by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  have hax : ∀ st' : MachineState, Match E wB.S0 st'.data →
      st'.data.regs.get64 .rax = foldP m i (prodJ m h i done j) (b + 1) 0 := fun st' hm' => by
    ok_split wB_ok with s0ax s0cx s0dx s0si s0mem
    rw [hm'.regs .rax _ s0ax, foldP_succ]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rax) ((Sym.load 1 0 8).eval E) = _
    rw [xorW, hA.rax, hL1 0 (by decide)]
  have hcx : ∀ st' : MachineState, Match E wB.S0 st'.data →
      st'.data.regs.get64 .rcx = foldP m i (prodJ m h i done j) (b + 1) 1 := fun st' hm' => by
    ok_split wB_ok with s0ax s0cx s0dx s0si s0mem
    rw [hm'.regs .rcx _ s0cx, foldP_succ]
    show BinOp.apply .xor .W64 (st.data.regs.get64 .rcx) ((Sym.load 1 8 8).eval E) = _
    rw [xorW, hA.rcx, hL1 8 (by decide)]
  ok_split wB_ok with s0ax s0cx s0dx s0si s0mem
  ok_split wB_kp with s0sp s0kp s0rg
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- The next byte.
    have hn := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', hn, ?_, ?_, hax st' hm', hcx st' hm', (fwd_dmem hd 1760).trans hA.p0,
      (fwd_dmem hd 1768).trans hA.p1, (kp_reg hm' s0kp .r15 (by simp)).trans hA.r15,
      jw_keep hA.jw (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .rbx (by simp)) (kp_reg hm' s0kp .r13 (by simp))
        (kp_reg hm' s0kp .r14 (by simp)),
      rf_keep hrf (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .r12 (by simp)), outw_dmem hd hA.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hm'.regs .rsi _ s0si]
      show BinOp.apply .add .W64 (E.regs .rsi) (BitVec.ofNat 64 1) = _
      rw [hsi, addN]
    · rw [hm'.regs .rdx _ s0dx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4096) (st.data.regs.get64 .rdx) = _
      rw [hA.rdx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, offA, show 4096 * b + 4096 = 4096 * (b + 1) by omega]
  · -- The update.
    have hn : rowsN m i = b + 1 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', ?_, ?_, (kp_reg hm' s0kp .r15 (by simp)).trans hA.r15,
      jw_keep hA.jw (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .rbx (by simp)) (kp_reg hm' s0kp .r13 (by simp))
        (kp_reg hm' s0kp .r14 (by simp)),
      rf_keep hrf (fun o _ => fwd_dmem hd o) (kp_reg hm' s0kp .r12 (by simp)), outw_dmem hd hA.out, blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    · rw [hax st' hm', ← hn]
      rfl
    · rw [hcx st' hm', ← hn]
      rfl

end

end

end X86.Pilot.LiftSteps2d
