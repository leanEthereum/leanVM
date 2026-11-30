module

public import X86.Pilot.WhirCommitPDTXDKit
public import X86.Pilot.WhirCommitPDTXWalks
public import X86.Pilot.WhirCommitPDTB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the blocks' fill loop

`xD` (`XDOk`): from `H474 i`, `x474` (region 1 pair `i` of the blocks' `Vec`): pair `i` written (block `i` of the
codeword, `out` `i` of the leaves), then the next pair (`H474 (i + 1)`) or, the `2^split` pairs written, `E490`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- Pair `i` written after pairs `< i`. -/
theorem elAt_step {a : Args} {p lp q : BitVec 64} {i : Nat} {d d' : DataMem} (h : ElAt a p lp q i d)
    (hkeep : ∀ e < i, ∀ o, o + 8 ≤ 32 → word d' (q + BitVec.ofNat 64 (32 * e + o)) =
      word d (q + BitVec.ofNat 64 (32 * e + o)))
    (h0 : word d' (q + BitVec.ofNat 64 (32 * i)) = p + BitVec.ofNat 64 (8 * (a.slab * i)))
    (h8 : word d' (q + BitVec.ofNat 64 (32 * i + 8)) = BitVec.ofNat 64 a.slab)
    (h16 : word d' (q + BitVec.ofNat 64 (32 * i + 16)) = lp + BitVec.ofNat 64 (32 * (i * 2 ^ a.bR)))
    (h24 : word d' (q + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 (2 ^ a.bR)) :
    ElAt a p lp q (i + 1) d' := by
  intro e he
  rcases Nat.lt_or_ge e i with hei | hei
  · obtain ⟨e0, e8, e16, e24⟩ := h e hei
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hkeep e hei 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this, e0]
    · rw [hkeep e hei 8 (by omega), e8]
    · rw [hkeep e hei 16 (by omega), e16]
    · rw [hkeep e hei 24 (by omega), e24]
  · obtain rfl : e = i := by omega
    exact ⟨h0, h8, h16, h24⟩

section
variable [XHost] [AllocModel]

/-- **A turn of the fill loop**: `x474`. -/
theorem tXD {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {i : Nat} {st : MachineState} (hH : H474 SX k m p q i st) :
    Eventually stepX (fun st' => H474 SX k m p q (i + 1) st' ∨ E490 SX k m p q st') st := by
  have g := geo hpre (by omega)
  have hb := hH.xb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hH.rsp.trans (G_B0 m)
  have hi := hH.lt
  have hld := (cwN hpre).ld
  have hsp : (argsOf m).split ≤ (argsOf m).ld := by
    have := hpre.lirl; unfold Args.split; split <;> omega
  have hnb : (argsOf m).nbk ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have hbR : (argsOf m).bR ≤ 56 := by unfold Args.bR; omega
  have hiR : i * 2 ^ (argsOf m).bR < 2 ^ 56 := by
    have h1 : (i + 1) * 2 ^ (argsOf m).bR ≤ (argsOf m).nbk * 2 ^ (argsOf m).bR := Nat.mul_le_mul_right _ hi
    have h2 : (argsOf m).nbk * 2 ^ (argsOf m).bR = 2 ^ (argsOf m).ld := by
      unfold Args.nbk Args.bR; rw [← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (argsOf m).ld ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hld
    rw [Nat.succ_mul] at h1
    have := Nat.two_pow_pos (argsOf m).bR
    omega
  have hqn := hb.qb.nw
  unfold NoWrap at hqn
  have hsf := blk_out hpre hb.qb (by omega)
  have e1 : (q + BitVec.ofNat 64 (32 * i)).toNat = q.toNat + 32 * i := toNat_add_ofNat _ _ (by omega)
  have map1 := part_ok hb.qb.map hb.qb.nw (Kept.refl _) (b := q + BitVec.ofNat 64 (32 * i)) (n := 32)
    (by rw [e1]; omega) (by rw [e1]; omega)
  let E := Env.ofMachine st.data [(B0 m, 1168), (q + BitVec.ofNat 64 (32 * i), 32)] (fun _ => 0)
    (Host.addrOf (k + 490)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, map1] [hBn', e1, hqn, hsf, g.hB, g.hW, g.sp, hSX, hi, hnb]
  have hm : Match E V1 st.data := by
    match_with using [V1] [hrsp] [hz0]
    · show st.data.regs.get64 .rax = E.base 1 + BitVec.ofInt 64 24
      rw [hH.rax, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
  have rdiE : E.regs .rdi = BitVec.ofNat 64 i := hH.rdi
  have r15E : E.regs .r15 = BitVec.ofNat 64 (argsOf m).nbk := hH.r15
  ok_split w474_ok with cs0 k0 rax0 rdx0 rsi0 rdi0 rsp0 n24 n16 n8 n0 ww0 rg0
  have post : ∀ s1 : MachineState, Match E x474.S0 s1.data →
      XB SX m p q s1.data ∧ fw m s1.data.dmem 8 = BitVec.ofNat 64 (argsOf m).nbk ∧
      ElAt (argsOf m) p (fw m s1.data.dmem 176) q (i + 1) s1.data.dmem ∧ rspOf s1.data = G m ∧
      s1.data.regs.get64 .rax = q + BitVec.ofNat 64 (32 * (i + 1) + 24) ∧
      s1.data.regs.get64 .rdi = BitVec.ofNat 64 (i + 1) ∧
      s1.data.regs.get64 .rdx = p + BitVec.ofNat 64 (8 * ((argsOf m).slab * (i + 1))) ∧
      s1.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * (argsOf m).slab) ∧
      s1.data.regs.get64 .r8 = BitVec.ofNat 64 (argsOf m).slab ∧
      s1.data.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).bR ∧
      s1.data.regs.get64 .r13 = fw m s1.data.dmem 176 ∧
      s1.data.regs.get64 .r14 = BitVec.ofNat 64 (2 ^ (argsOf m).bR) ∧
      s1.data.regs.get64 .r15 = BitVec.ofNat 64 (argsOf m).nbk ∧ s1.data.regs.get64 .rbx = q ∧
      s1.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen := fun s1 hm1 => by
    obtain ⟨hxb, hf1, fK, -⟩ := XB.walk1 hpre (by omega) hb (a := q + BitVec.ofNat 64 (32 * i)) (n := 32)
      (by rw [e1]; omega) hm1 hwf ww0 rfl rfl
    have hW1 : ∀ o, o + 8 ≤ 32 → word s1.data.dmem (q + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 o) =
        (loadSym x474.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 32) (by rw [rg0]; rfl) rfl ho
    have hcs : ∀ r, calleeSaved r = true → s1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_cs hm1 cs0 hr
    have hkp : ∀ r, r ∈ [Reg64.rcx, .r8, .r9, .r10, .r11] → s1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 k0 hr
    have e176 : fw m s1.data.dmem 176 = fw m st.data.dmem 176 := fK 176 (.inl (by simp [xbW, tq0W]))
    have r13E : E.regs .r13 = fw m st.data.dmem 176 := hH.r13
    have r12E : E.regs .r12 = BitVec.ofNat 64 (argsOf m).bR := hH.r12
    have hsh : BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 (argsOf m).bR))
        (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * (i * 2 ^ (argsOf m).bR)) := by
      rw [shl_eval _ _ (by rw [tnl (by omega)]; omega) (by rw [tnl (by omega)]; omega), tnl (by omega),
        shl_eval _ _ (by rw [tnl (by omega)]; omega) (by rw [tnl (by omega)]; omega), tnl (by omega), Nat.mul_comm]
    refine ⟨hxb, ?_, elAt_step (lp := fw m s1.data.dmem 176) (by rw [e176]; exact hH.el)
      (fun e he o ho => hf1.word fun j hj hx => ?_) ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fK 8 (.inl (by simp [xbW]))]; exact hH.w8
    · rw [inRange_iff (by rw [e1]; omega), e1, ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · have := hW1 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, n0] at this
      rw [this]; exact hH.rdx
    · rw [add_ofNat_add, hW1 8 (by omega), n8]; exact hH.r8
    · rw [add_ofNat_add, hW1 16 (by omega), n16, e176]
      show BinOp.apply .add .W64 (E.regs .r13) (BinOp.apply .shl .W64 (BinOp.apply .shl .W64 (E.regs .rdi)
        (E.regs .r12)) (BitVec.ofNat 64 5)) = _
      rw [r13E, rdiE, r12E, hsh]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [add_ofNat_add, hW1 24 (by omega), n24]; exact hH.r14
    · exact (reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [reg_of hm1 rax0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (E.regs .rax) = _
      rw [show E.regs .rax = _ from hH.rax]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 32 * (i + 1) + 24 = 32 * i + 24 + 32 by omega, add_ofNat_add _ (32 * i + 24) 32]
      exact BitVec.add_comm _ _
    · rw [reg_of hm1 rdi0]
      show BinOp.apply .add .W64 (E.regs .rdi) (BitVec.ofNat 64 1) = _
      rw [rdiE]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
    · rw [reg_of hm1 rdx0]
      show BinOp.apply .add .W64 (E.regs .rcx) (E.regs .rdx) = _
      rw [show E.regs .rcx = _ from hH.rcx, show E.regs .rdx = _ from hH.rdx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 8 * ((argsOf m).slab * (i + 1)) = 8 * ((argsOf m).slab * i) + 8 * (argsOf m).slab by
        rw [Nat.mul_succ]; omega, add_ofNat_add _ (8 * ((argsOf m).slab * i))]
      exact BitVec.add_comm _ _
    · rw [hkp .rcx (by simp)]; exact hH.rcx
    · rw [hkp .r8 (by simp)]; exact hH.r8
    · rw [hcs .r12 rfl]; exact hH.r12
    · rw [hcs .r13 rfl, e176]; exact hH.r13
    · rw [hcs .r14 rfl]; exact hH.r14
    · rw [hcs .r15 rfl]; exact hH.r15
    · rw [hcs .rbx rfl]; exact hH.rbx
    · rw [hcs .rbp rfl]; exact hH.rbp
  wc_open hp x474 hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  · -- the next pair
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, rdiE, r15E] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64] at h
    have hne : BitVec.ofNat 64 (argsOf m).nbk ≠ BitVec.ofNat 64 i + 1#64 := fun he => by
      rw [he, beq_self_eq_true] at h; exact absurd h (by decide)
    have hlt : i + 1 < (argsOf m).nbk :=
      Nat.lt_of_le_of_ne hi fun he => hne (by rw [← he, BitVec.ofNat_add])
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := post _ hm1
    exact .done _ (.inl ⟨hpc1, a1, a2, a3, hlt, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩)
  · -- every pair written
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, rdiE, r15E] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64] at h
    have heq : BitVec.ofNat 64 (argsOf m).nbk = BitVec.ofNat 64 i + 1#64 := by
      cases hb' : (BitVec.ofNat 64 (argsOf m).nbk == BitVec.ofNat 64 i + 1#64) with
      | false => rw [hb'] at h; exact absurd h (by decide)
      | true => exact beq_iff_eq.mp hb'
    have he : i + 1 = (argsOf m).nbk := by
      have := congrArg BitVec.toNat heq
      rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, tnl (by omega), tnl (by omega)] at this
      omega
    obtain ⟨a1, a2, a3, a4, -, a6, -, -, -, -, a11, -, -, a14, a15⟩ := post _ hm1
    rw [he] at a3 a6
    exact .done _ (.inr ⟨hpc1, a1, a2, a3, a4, a6, a14, a15, a11⟩)

/-- **`XDOk`**: `tXD`. -/
theorem xD {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : XDOk SX k :=
  fun _ hpre _ _ _ _ hH => tXD hp hSX hpre hH

end

end

end X86.Pilot.WhirCommit
