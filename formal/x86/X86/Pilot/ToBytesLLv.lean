module

public import X86.Pilot.ToBytesLBytes
public import X86.Pilot.ToBytesLAllocKit
public import X86.Pilot.ToBytesWalksL2
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: a level's head

`lv`: from `A351 l`, `w351` (the capacity's overflow trap and the empty buffer's branch refuted: `0 < dN ≤ 256`) calls
`__rust_alloc(40 dN, 8)`, nonnull (`lalloc`); `w362` stores `nodes`' header and enters the collection (`A382 nb 0`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A level's head.** -/
theorem lv {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc.sym) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (l : Nat) (st : MachineState)
    (hA : A351 k m p c q l st) : Eventually (stepX) (fun st' => ∃ nb, A382 k m p c q l nb 0 st') st := by
  have hwin := hpre.win
  obtain ⟨hB, hWc, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hdN : 0 < dN m p := ldN_pos hph.pos
  have hdNle := ldN_le m p
  have hN := hph.le
  have hht : heightOf m p ≤ 32 := hph.height
  have hl := hA.hl
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 362)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S351 st.data := by match_with using [S351] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
  ok_split w351_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9
  walk_open hp w351 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  · -- the capacity's overflow
    exfalso
    have h0 : (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 230584300921369395) &&
      !CmpOp.apply .eq .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 230584300921369395)) = true := hc1.1
    rw [ugt, hA.r10, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h0
    omega
  · -- the empty buffer
    exfalso
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .rbp))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [tst0, hA.rbp] at h0
    have h1 : BitVec.ofNat 64 (40 * dN m p) = BitVec.ofNat 64 0 := h0
    rw [lofNat_eq (by omega) (by decide)] at h1
    omega
  -- `__rust_alloc(40 dN, 8)`
  have hM1 := Mid.walk0 hwin hM hm1 hwf a8 rfl rfl rfl
  have hc1' := lfr hwin hm1 hwf a8 rfl rfl
  have hdv1 := hA.dv.lkeep hwin hc1'
  have hk1 := hM1.cf.kept
  have hsp1 : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 a4).trans (eval_ptr rfl 8)
  have hs1 : (rspOf st1.data).toNat = (B G m).toNat + 8 := by
    rw [hsp1]; exact toNat_add_ofNat _ _ (by omega)
  have gc : G.c = 264 := rfl
  have wM := hwin.wMap
  have wN := hwin.wNw
  have wG := hwin.wG
  rw [gc] at wM wN wG
  unfold NoWrap at wN
  unfold Apart at wG
  have hwn : (RustAlloc.W st1.data).toNat = (B G m).toNat + 8 - (stack + 32) := by
    unfold RustAlloc.W
    rw [toNat_below (by omega), hs1]
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (40 * dN m p) := (reg_of hm1 a3).trans hA.rbp
  have hsz : RustAlloc.sizeOf st1.data = 40 * dN m p := by
    unfold RustAlloc.sizeOf
    rw [show reg st1.data .rdi = _ from hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hP : RustAlloc.Pre st1.data := by
    refine ⟨by unfold RustAlloc.alignOf; rw [show reg st1.data .rsi = BitVec.ofNat 64 8 from reg_of hm1 a2]; decide,
      by omega, ?_, ?_, ?_, hM1.cf.df.trans hwin.df⟩
    · exact (part_ok wM hwin.wNw hk1 (by omega_only [hwn, hB, hWc]) (by omega_only [hwn, hB, hWc])).1
    · unfold NoWrap; omega_only [hwn, hB, hE, hWc]
    · unfold Apart; omega_only [wG, hwn, hB, hWc]
  refine call_leaf hpc1 hra hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨-, hok, hsv⟩, hP0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok hP0
  rw [hsz] at hF hadd hfr
  obtain ⟨hM2, hbuf2, hdv2, hap⟩ := lalloc hwin hM1 (WsOk.of_check rfl) (by omega) hP0 hF hadd hfr
    (by omega_only [hwn, hB, hWc]) hsv hdv1
  -- `w362`: `nodes`' header
  generalize hnb : reg st2.data .rax = nb at hP0 hbuf2 hap
  obtain ⟨gM, -, -⟩ := frameT hwin hM2.cf.kept
  have hsp2' : rspOf st2.data = B G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have h13 : st2.data.regs.get64 .r13 = fa m 64 := (hsv.1 .r13 rfl).trans ((reg_of hm1 a5).trans (eval_ptr rfl 64))
  have h14 : st2.data.regs.get64 .r14 = fa m 120 := (hsv.1 .r14 rfl).trans ((reg_of hm1 a6).trans (eval_ptr rfl 120))
  have h15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 l :=
    (hsv.1 .r15 rfl).trans ((keepR hm1 a1 (by simp)).trans hA.r15)
  have hbp : st2.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * dN m p) :=
    (hsv.1 .rbp rfl).trans ((keepR hm1 a1 (by simp)).trans hA.rbp)
  have hrax : st2.data.regs.get64 .rax = nb := hnb
  let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM, fN⟩] []
  have hm2 : Match E2 S362 st2.data := by match_with using [S362] [hsp2', h13, h14] [hal]
  have l80 : E2.load 0 80 8 = q := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hM2.cf.word_at (o := 80) (v := q) (by simp [ws351])
  have l88 : E2.load 0 88 8 = BitVec.ofNat 64 (dN m p) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hM2.cf.word_at (o := 88) (v := BitVec.ofNat 64 (dN m p)) (by simp [ws351])
  ok_split w362_ok with d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18
  walk_open hp w362 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · -- null: excluded
    exfalso
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc3.1
    rw [tst0, hrax] at h0
    exact hP0 h0
  have hc3' := lfr hwin hm3 hwf2 d17 rfl rfl
  have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 d17 rfl rfl rfl
  have hW3 : ∀ o, o + 8 ≤ 288 → word st3.data.dmem (fa m o) = (loadSym w362.S1.mem 0 o 8).eval E2 :=
    fun o ho => hm3.word hwf2 (r := 0) (sz := 288) (by rw [d18]; rfl) rfl ho
  have hM4 : Mid G (ws382 m p c q nb) m (b351 m p l) st3.data := by
    refine Mid.sub (Mid.add (Mid.add (Mid.add hM3 (o := 208) (v := BitVec.ofNat 64 (dN m p)) ?_)
      (o := 216) (v := nb) ?_) (o := 224) (v := 0) ?_) ?_
    · rw [hW3 208 (by decide), d16]; exact l88
    · rw [hW3 216 (by decide), d15]; exact hrax
    · rw [hW3 224 (by decide), d14]; rfl
    · intro x hx
      simp only [ws382, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with hx | hx | hx | hx
      · exact .inl (.inl (.inl hx))
      · exact .inl (.inl (.inr hx))
      · exact .inl (.inr hx)
      · exact .inr hx
  refine .done _ ⟨nb, hpc3, hA.lt, hl, hdN, (reg_of hm3 d7).trans (eval_ptr rfl 16),
    (reg_of hm3 d11).trans hrax, (reg_of hm3 d10).trans l80, (reg_of hm3 d9).trans l88,
    (reg_of hm3 d5).trans rfl, ?_,
    (reg_of hm3 d8).trans (show BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 0 - 1 by decide), ?_,
    (keepR hm3 d1 (by simp)).trans h15, ?_, (keepR hm3 d1 (by simp)).trans hbp,
    ⟨(reg_of hm3 d12).trans (eval_ptr rfl 64), (reg_of hm3 d13).trans (eval_ptr rfl 120)⟩, hM4,
    hdv2.lkeep hwin hc3', ⟨hbuf2.lkeep hwin hc3', by simp, Nat.le_refl _, fun t ht => absurd ht (by simp),
      fun t h1 h2 => absurd h2 (by omega)⟩, hap⟩
  · rw [reg_of hm3 d6]
    show BinOp.apply .add .W64 (st2.data.regs.get64 .rax) (BitVec.ofNat 64 8) = _
    rw [hrax]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm3 d4]
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (st2.data.regs.get64 .r15)) (BitVec.ofNat 64 63) = _
    rw [h15, ltrunc32 (by omega), land63 (by omega)]
  · rw [reg_of hm3 d3]
    show BinOp.apply .add .W64 (st2.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
    rw [h15, addN]

end

end

end X86.Pilot.ToBytes
