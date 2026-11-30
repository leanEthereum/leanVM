module

public import X86.Pilot.ToBytesStream
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `AggregateProof::to_bytes`: past the stream

`s86`: from `A86`, `w86` writes the phases' count as a `u32` at `16(%rsp)` and calls `spec_extend` (`verifier`'s
copy); `w93` returns to `A513` when there is no phase (the vector holds the whole encoding), and otherwise reads the
phases' pointer, stores their end at `152(%rsp)` and enters the phases' loop (`A102 0`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA

@[expose] public section

/-- A count below `2 ^ 32` as its `u32`'s bytes. -/
theorem u32le_bytes {v : BitVec 64} (hv : v.toNat < 2 ^ 32) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 v)) = u32le v.toNat := by
  unfold u32le
  refine List.map_congr_left fun t ht => ?_
  have e : (UnOp.apply .trunc .W32 v).toNat = v.toNat := by
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  unfold byteOf
  rw [e, Nat.pow_mul]

theorem preBytes_eq (m : MachineData) : preBytes m = stB m (streamN m) ++ u32le (phasesN m) := by
  have e : (streamOf m).take (streamN m) = streamOf m :=
    List.take_of_length_le (by rw [streamOf_length]; exact Nat.le_refl _)
  unfold preBytes stB ptB
  rw [e]

theorem mul24 (N : Nat) :
    (BitVec.ofNat 64 N + BitVec.ofNat 64 N * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (24 * N) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem enc_nil {m : MachineData} (h : phasesN m = 0) : enc m = preBytes m := by
  rw [enc_eq]
  have : phasesOf m = [] := by simp [phasesOf, h]
  rw [this, List.flatMap_nil, List.append_nil]

section
variable [AllocModel]

/-- **A word added to the frame's words.** -/
theorem Mid.add {m d : MachineData} {ws : List (Nat × BitVec 64)} {bs : List UInt8} (hM : Mid G ws m bs d) {o : Nat}
    {v : BitVec 64} (hw : word d.dmem (B G m + BitVec.ofNat 64 o) = v) : Mid G (ws ++ [(o, v)]) m bs d := by
  refine ⟨⟨⟨fun p hp => ?_, hM.cf.df, hM.cf.kept⟩, hM.vec, hM.fr⟩, hM.lv⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact hM.cf.words p hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact hw

variable [XHost]

/-- **Past the stream.** -/
theorem s86 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (st : MachineState) (hA : A86 k m st) :
    Eventually (stepX) (fun st' => A102 k m 0 st' ∨ A513 k m st') st := by
  have hwin := hpre.win
  obtain ⟨hB, hW, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hN8 := hpre.pLe
  have hNw : sw m 64 = BitVec.ofNat 64 (phasesN m) := by
    unfold phasesN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have w72 : word st.data.dmem (B G m + BitVec.ofNat 64 72) = sw m 64 :=
    hM.cf.word_at (o := 72) (v := sw m 64) (by simp [ws70])
  have w24 : word st.data.dmem (B G m + BitVec.ofNat 64 24) = selfOf m :=
    hM.cf.word_at (o := 24) (v := selfOf m) (by simp [ws70])
  let E := Env.ofMachine st.data [(B G m, 288)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hm : Match E S86 st.data := by match_with using [S86] [hA.rsp] [hal]
  ok_split w86_ok with a1 a2 a3 a4 a5 a6 a7 a8 ww rg
  walk_open hp w86 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  obtain ⟨sM, sN, sW, sV, sG⟩ := fsrc hwin (o := 32) (l := 4) (by decide) (by decide) (by decide)
  have hb : bytesOf st1.data.dmem (fa m 32) 4 = u32le (phasesN m) := by
    rw [hm1.bytesOf hwf (r := 0) (o := 32) (n := 4) (by rw [show E.regions = [(B G m, 288)] from rfl]; rfl)
      (by decide)]
    have hbt : ∀ t < 4, memByteD E w86.S0.mem 0 (B G m) (32 + t) = byteOf ((loadSym w86.S0.mem 0 32 4).eval E) t :=
      fun t ht => (hm1.byteOf_loadSym hwf (r := 0) (o := 32) (n := 4)
        (by rw [show E.regions = [(B G m, 288)] from rfl]; rfl) (by decide) (by decide) ht).symm
    rw [List.map_congr_left fun t htm => hbt t (List.mem_range.mp htm), a8]
    show (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (E.load 0 72 8))) = _
    rw [load_eq (r := 0) rfl fM (by decide), w72, hNw]
    have := u32le_bytes (v := BitVec.ofNat 64 (phasesN m)) (by rw [BitVec.toNat_ofNat]; omega)
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen : (stB m (streamN m)).length + 4 < 2 ^ 62 := by
    have h1 := stB_le m
    have h2 := hpre.lenOk
    rw [enc_eq, preBytes_eq] at h2
    simp only [List.length_append, u32le, List.length_map, List.length_range] at h2
    omega
  refine extCallT (src := fa m 32) (n := 4) hwin (ws70_ok m) hse hpc1 hM1
    ((reg_of hm1 a6).trans (eval_ptr rfl 8)) ((reg_of hm1 a5).trans (eval_ptr rfl 120))
    ((reg_of hm1 a4).trans (eval_ptr rfl 32)) ((reg_of hm1 a3).trans ((eval_ptr rfl 36).trans (add_ofNat_add _ 32 4)))
    (by decide) sM sN sW sV sG hlen fun st2 hpc2 hsp2 hM2 hcs2 _ => ?_
  rw [hb, ← preBytes_eq] at hM2
  have hk2 := hM2.cf.kept
  obtain ⟨gM, gN, -⟩ := frameT hwin hk2
  have rbx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (phasesN m) := (hcs2 .rbx rfl).trans
    ((reg_of hm1 a2).trans (by
      show E.load 0 72 8 = _
      rw [load_eq (r := 0) rfl fM (by decide), w72, hNw]))
  have hS := hpre.self
  have s24 : word st2.data.dmem (B G m + BitVec.ofNat 64 24) = selfOf m :=
    hM2.cf.word_at (o := 24) (v := selfOf m) (by simp [ws70])
  obtain ⟨sF, -, -⟩ := hS.frame hwin (by decide)
  have sF' := sF
  unfold Apart at sF'
  have sF64 : (selfOf m).toNat + 64 ≤ (B G m).toNat ∨ (B G m).toNat + 288 ≤ (selfOf m).toNat := by
    omega_only [sF']
  let E2 := Env.ofMachine st2.data [(B G m, 288), (selfOf m, 64)] (fun _ => 0) 0
  have hwf2 : E2.WF := by
    env_with [⟨gM, gN⟩, ⟨(hS.map.of_kept hk2).mono (by decide), hS.nw.mono (by decide)⟩] [sF64]
  have hm2 : Match E2 S93 st2.data := by
    match_with using [S93] [hsp2] [hal]
    show (Sym.load 0 24 8).eval E2 = selfOf m + BitVec.ofNat 64 0
    rw [show (Sym.load 0 24 8).eval E2 = E2.load 0 24 8 from rfl, load_eq (r := 0) rfl gM (by decide), s24,
      BitVec.add_zero]
  ok_split w93_ok with b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 ww2 c8
  have hz : ∀ v, CondsOk E2 [(SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0), v)] →
      (phasesN m = 0 ↔ v = true) := fun v hc => by
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval E2 = v := hc.1
    rw [← h]
    show phasesN m = 0 ↔ CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rbx)
      (st2.data.regs.get64 .rbx)) (BitVec.ofNat 64 0) = true
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, rbx]
    constructor
    · intro h0
      rw [h0]
    · intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
  walk_open hp w93 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · have h0 : phasesN m = 0 := (hz true hc3).mpr rfl
    have hww : writesWithin w93.S0 [] = true := by simp only [writesWithin, b4, List.all_nil]
    have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl
    rw [← enc_nil h0] at hM3
    exact .done _ (.inr ⟨hpc3, (reg_of hm3 b3).trans (eval_ptr rfl 16),
      Mid.sub hM3 fun p hp => List.mem_append_left _ hp⟩)
  · have h0 : phasesN m ≠ 0 := fun e => absurd ((hz false hc3).mp e) (by decide)
    have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 ww2 rfl rfl rfl
    have p56 : word st2.data.dmem (selfOf m + BitVec.ofNat 64 56) = phasesP m := hS.word hwin hM2 (by decide)
    have hl56 : (Sym.load 1 56 8).eval E2 = phasesP m := by
      show E2.load 1 56 8 = _
      rw [load_eq (r := 1) rfl ((hS.map.of_kept hk2).mono (by decide)) (by decide), p56]
    have hend : word st3.data.dmem (B G m + BitVec.ofNat 64 168) = phA m (phasesN m) := by
      rw [hm3.word hwf2 (r := 0) (sz := 288) (by rw [c8]; rfl) rfl (o := 168) (by decide), c6]
      show BinOp.apply .add .W64 ((Sym.load 1 56 8).eval E2) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st2.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st2.data.regs.get64 .rbx) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [hl56, rbx]
      simp only [BinOp.apply, low_W64, ext_W64, phA]
      rw [mul24]
    have hM4 := Mid.add (Mid.sub (ws' := wsB m) hM3 fun p hp => List.mem_append_left _ hp) hend
    refine .done _ (.inl ⟨hpc3, by omega, (reg_of hm3 c4).trans (eval_ptr rfl 16), (reg_of hm3 c3).trans ?_,
      (reg_of hm3 c5).trans (eval_ptr rfl 36), (reg_of hm3 c2).trans rfl, ?_⟩)
    · rw [hl56]
      simp [phA]
    · simp only [donePh, List.take_zero, List.flatMap_nil, List.append_nil]
      exact hM4

end

end

end X86.Pilot.ToBytes
