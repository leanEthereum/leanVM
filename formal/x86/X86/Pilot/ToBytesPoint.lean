module

public import X86.Pilot.ToBytesKit
public import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `AggregateProof::to_bytes`: a point turn

`pturn`: from `A28 i`, `w28` copies element `i`'s sixteen bytes to `16(%rsp)` and calls `spec_extend` (`lean_xmss`'s
copy, `extCallLv`); `w35` steps to the next element: `A28 (i + 1)`, or `A38` past the last.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA

@[expose] public section

theorem ptB_length (m : MachineData) (i : Nat) : (ptB m i).length = 8 + 16 * i := by
  simp [ptB, le8, bytesOf_length]

theorem ptB_succ (m : MachineData) (i : Nat) :
    ptB m (i + 1) = ptB m i ++ bytesOf m.dmem (pointP m + BitVec.ofNat 64 (16 * i)) 16 := by
  unfold ptB
  rw [show 16 * (i + 1) = 16 * i + 16 by omega, bytesOf_append, List.append_assoc]

theorem ptB_le (m : MachineData) : (ptB m (pointN m)).length ≤ (enc m).length := by
  rw [enc_eq]
  simp only [preBytes, List.length_append, ptB]
  omega

section
variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem wsB_ok (m : MachineData) : WsOk G (wsB m) := WsOk.of_check rfl

/-- **A point turn.** -/
theorem pturn {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (i : Nat) (st : MachineState) (hA : A28 k m i st) :
    Eventually (stepX) (fun st' => A28 k m (i + 1) st' ∨ A38 k m st') st := by
  have hwin := hpre.win
  obtain ⟨hB, hW, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hi := hA.lt
  have hP := hpre.point
  have pN := hP.nw
  unfold NoWrap at pN
  have hel : Src m (pointP m + BitVec.ofNat 64 (16 * i)) 16 := hP.part (by omega) (by decide)
  obtain ⟨eF, -, -⟩ := hel.frame hwin (by decide)
  have eM := hel.map.of_kept hk
  have eF' := eF
  unfold Apart at eF'
  let E := Env.ofMachine st.data [(B G m, 288), (pointP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0)
    (Host.addrOf (k + 35)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨eM, hel.nw⟩] [eF']
  have hm : Match E S28 st.data := by match_with using [S28] [hA.rsp, hA.rbx, hA.r12, hA.r14, hA.r15] [hal]
  ok_split w28_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ww rg
  walk_open hp w28 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  have hk1 := hm1.kept hwf
  obtain ⟨sM, sN, sW, sV, sG⟩ := fsrc hwin (o := 32) (l := 16) (by decide) (by decide) (by decide)
  have hsp1 : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 a5).trans (eval_ptr rfl 8)
  have hdi1 : st1.data.regs.get64 .rdi = V G m := (reg_of hm1 a4).trans (eval_ptr rfl 120)
  have hsi1 : st1.data.regs.get64 .rsi = fa m 32 := (reg_of hm1 a3).trans (eval_ptr rfl 32)
  have hdx1 : st1.data.regs.get64 .rdx = fa m 32 + BitVec.ofNat 64 16 :=
    (reg_of hm1 a2).trans ((eval_ptr rfl 48).trans (add_ofNat_add _ 32 16))
  have hW1 : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w28.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [rg]; rfl) rfl ho
  have hb : bytesOf st1.data.dmem (fa m 32) 16 = bytesOf m.dmem (pointP m + BitVec.ofNat 64 (16 * i)) 16 := by
    obtain ⟨f1, -, -⟩ := fpart hwin (hk.trans hk1) (o := 32) (l := 16) (by decide) (by decide)
    have e40 : fa m 32 + BitVec.ofNat 64 8 = fa m 40 := (add_ofNat_add _ 32 8).symm
    rw [bytes16 f1, e40, hW1 32 (by decide), hW1 40 (by decide), a11, a10]
    show le8 (E.load 1 0 8) ++ le8 (E.load 1 8 8) = _
    rw [load_eq (r := 1) rfl eM (by decide), load_eq (r := 1) rfl eM (by decide), BitVec.add_zero, ← bytes16 eM]
    exact hel.bytes hwin hM
  have hlen : (ptB m i).length + 16 < 2 ^ 62 := by
    have h1 := ptB_le m
    have h2 := hpre.lenOk
    rw [ptB_length] at h1 ⊢
    omega
  refine Sd.extCallLv (src := fa m 32) (n := 16) hwin (wsB_ok m) hse hpc1 hM1 hsp1 hdi1 hsi1 hdx1 (by decide) sM sN sW
    sV sG hlen fun st2 hpc2 hsp2 hM2 hcs2 _ => ?_
  rw [hb, ← ptB_succ] at hM2
  have hk2 := hM2.cf.kept
  obtain ⟨gM, gN, -⟩ := frameT hwin hk2
  have r12 : st2.data.regs.get64 .r12 = fa m 32 := (hcs2 .r12 rfl).trans ((reg_of hm1 a6).trans (eval_ptr rfl 32))
  have r14 : st2.data.regs.get64 .r14 = fa m 48 := (hcs2 .r14 rfl).trans ((reg_of hm1 a7).trans (eval_ptr rfl 48))
  have r15 : st2.data.regs.get64 .r15 = fa m 120 := (hcs2 .r15 rfl).trans ((reg_of hm1 a8).trans (eval_ptr rfl 120))
  have rbx : st2.data.regs.get64 .rbx = pointP m + BitVec.ofNat 64 (16 * i) :=
    (hcs2 .rbx rfl).trans ((reg_all hm1 a1 (q := .rbx) (by simp)).trans hA.rbx)
  have r13 : st2.data.regs.get64 .r13 = pointP m + BitVec.ofNat 64 (16 * pointN m) :=
    (hcs2 .r13 rfl).trans ((reg_all hm1 a1 (q := .r13) (by simp)).trans hA.r13)
  have rbp : st2.data.regs.get64 .rbp = selfOf m :=
    (hcs2 .rbp rfl).trans ((reg_all hm1 a1 (q := .rbp) (by simp)).trans hA.rbp)
  let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM, gN⟩] []
  have hm2 : Match E2 S35 st2.data := by match_with using [S35] [hsp2, r12, r14, r15] [hal]
  ok_split w35_ok with b1 b2 b3 b4 b5 b6 b7 b8
  have hww : writesWithin w35.S0 [] = true := by simp only [writesWithin, b7, List.all_nil]
  have hrbx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 ((pointP m).toNat + 16 * i) := by
    rw [rbx]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e1 : (Sym.bin .add .W64 (.lit 16) (.reg .rbx)).eval E2 = pointP m + BitVec.ofNat 64 (16 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st2.data.regs.get64 .rbx) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [rbx, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have e2 : (Sym.reg .r13).eval E2 = pointP m + BitVec.ofNat 64 (16 * pointN m) := r13
  have hst : ∀ v, CondsOk E2 [((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rbx)) (.reg .r13)).not, v)] →
      (i + 1 = pointN m ↔ v = false) := fun v hc => by
    rw [← cmp_not hc.1, e1, e2, ptr_step_eq (by omega) (by omega) (by omega)]
    omega
  walk_open hp w35 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl
    have rsp3 : rspOf st3.data = fa m 16 := (reg_of hm3 b3).trans (eval_ptr rfl 16)
    have rbp3 : st3.data.regs.get64 .rbp = selfOf m := (reg_all hm3 b1 (q := .rbp) (by simp)).trans rbp
    have hlt : i + 1 < pointN m := by
      have h := hst true hc3
      have hne : i + 1 ≠ pointN m := fun e => absurd (h.mp e) (by decide)
      omega
    refine .done _ (.inl ⟨hpc3, hlt, rsp3, (reg_of hm3 b2).trans e1, (reg_all hm3 b1 (q := .r13) (by simp)).trans r13,
      (reg_of hm3 b4).trans (eval_ptr rfl 32), (reg_of hm3 b5).trans (eval_ptr rfl 48),
      (reg_of hm3 b6).trans (eval_ptr rfl 120), rbp3, hM3⟩)
  · have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl
    have rsp3 : rspOf st3.data = fa m 16 := (reg_of hm3 b3).trans (eval_ptr rfl 16)
    have rbp3 : st3.data.regs.get64 .rbp = selfOf m := (reg_all hm3 b1 (q := .rbp) (by simp)).trans rbp
    have he : i + 1 = pointN m := (hst false hc3).mpr rfl
    rw [he] at hM3
    exact .done _ (.inr ⟨hpc3, rsp3, rbp3, hM3⟩)

end

end

end X86.Pilot.ToBytes
