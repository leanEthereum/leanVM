module

public import X86.Pilot.ToBytesPoint
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `AggregateProof::to_bytes`: a stream turn

`sturn`: from `A70 j`, `w70` copies element `j`'s first word to `16(%rsp)` and calls `spec_extend` (`verifier`'s
copy), `w77` its second word, and `w83` steps to the next element: `A70 (j + 1)`, or `A86` past the last.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA

@[expose] public section

theorem streamBytes_length (l : List (BitVec 64 × BitVec 64)) : (streamBytes l).length = 16 * l.length := by
  unfold streamBytes
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [le8, List.length_append, List.length_map, List.length_range, List.length_cons]
    omega

theorem stB_length (m : MachineData) (j : Nat) (hj : j ≤ streamN m) :
    (stB m j).length = 12 + 16 * pointN m + 16 * j := by
  simp only [stB, List.length_append, ptB_length, streamBytes_length, List.length_take, streamOf_length, u32le,
    List.length_map, List.length_range]
  omega

theorem stB_le (m : MachineData) : (stB m (streamN m)).length ≤ (enc m).length := by
  have e : (streamOf m).take (streamN m) = streamOf m :=
    List.take_of_length_le (by rw [streamOf_length]; exact Nat.le_refl _)
  rw [enc_eq]
  unfold stB preBytes ptB
  rw [e]
  simp only [List.length_append]
  omega

theorem stB_succ (m : MachineData) {j : Nat} (hj : j < streamN m) :
    stB m (j + 1) = stB m j ++ (le8 (word m.dmem (streamP m + BitVec.ofNat 64 (16 * j))) ++
      le8 (word m.dmem (streamP m + BitVec.ofNat 64 (16 * j + 8)))) := by
  unfold stB streamBytes
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [streamOf_length]; exact hj)]
  simp [streamOf, List.append_assoc]

section
variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem ws70_ok (m : MachineData) : WsOk G (ws70 m) := WsOk.of_check rfl

/-- **A stream turn.** -/
theorem sturn {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (j : Nat) (st : MachineState) (hA : A70 k m j st) :
    Eventually (stepX) (fun st' => A70 k m (j + 1) st' ∨ A86 k m st') st := by
  have hwin := hpre.win
  obtain ⟨hB, hW, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hj := hA.lt
  have hS := hpre.stream
  have sN0 := hS.nw
  unfold NoWrap at sN0
  have hel : Src m (streamP m + BitVec.ofNat 64 (16 * j)) 16 := hS.part (by omega) (by decide)
  obtain ⟨eF, -, -⟩ := hel.frame hwin (by decide)
  have eF' := eF
  unfold Apart at eF'
  have eF8 : (streamP m + BitVec.ofNat 64 (16 * j)).toNat + 8 ≤ (B G m).toNat ∨
      (B G m).toNat + 288 ≤ (streamP m + BitVec.ofNat 64 (16 * j)).toNat := by omega_only [eF']
  have hlen0 := stB_le m
  have hL := hpre.lenOk
  -- the first word
  let E := Env.ofMachine st.data [(B G m, 288), (streamP m + BitVec.ofNat 64 (16 * j), 8)] (fun _ => 0)
    (Host.addrOf (k + 77)).toBitVec
  have hwf : E.WF := by
    env_with [⟨fM, fN⟩, ⟨(hel.map.of_kept hk).mono (by decide), hel.nw.mono (by decide)⟩] [eF8]
  have hm : Match E S70 st.data := by
    match_with using [S70] [hA.rsp, hA.rbp, hA.r12, hA.r13, hA.r14, hA.r15] [hal]
  ok_split w70_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ww rg
  walk_open hp w70 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  have hk1 := hm1.kept hwf
  obtain ⟨sM, sN, sW, sV, sG⟩ := fsrc hwin (o := 32) (l := 8) (by decide) (by decide) (by decide)
  have hb1 : bytesOf st1.data.dmem (fa m 32) 8 = le8 (word m.dmem (streamP m + BitVec.ofNat 64 (16 * j))) := by
    obtain ⟨f1, -, -⟩ := fpart hwin (hk.trans hk1) (o := 32) (l := 8) (by decide) (by decide)
    rw [bytes8 f1, hm1.word hwf (r := 0) (sz := 288) (by rw [rg]; rfl) rfl (o := 32) (by decide), a12]
    show le8 (E.load 1 0 8) = _
    rw [load_eq (r := 1) rfl ((hel.map.of_kept hk).mono (by decide)) (by decide), BitVec.add_zero]
    have := hel.word (o := 0) hwin hM (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
  have hlen1 : (stB m j).length + 8 < 2 ^ 62 := by
    rw [stB_length m j (by omega)] at ⊢
    rw [stB_length m _ (Nat.le_refl _)] at hlen0
    omega
  refine Sd.extCallLv (src := fa m 32) (n := 8) hwin (ws70_ok m) hse hpc1 hM1
    ((reg_of hm1 a6).trans (eval_ptr rfl 8)) ((reg_of hm1 a5).trans (eval_ptr rfl 120))
    ((reg_of hm1 a4).trans (eval_ptr rfl 32)) ((reg_of hm1 a3).trans ((eval_ptr rfl 40).trans (add_ofNat_add _ 32 8)))
    (by decide) sM sN sW sV sG hlen1 fun st2 hpc2 hsp2 hM2 hcs2 _ => ?_
  rw [hb1] at hM2
  -- the second word
  have hk2 := hM2.cf.kept
  obtain ⟨gM, gN, -⟩ := frameT hwin hk2
  have r12 : st2.data.regs.get64 .r12 = fa m 120 := (hcs2 .r12 rfl).trans ((reg_of hm1 a7).trans (eval_ptr rfl 120))
  have r13 : st2.data.regs.get64 .r13 = fa m 32 := (hcs2 .r13 rfl).trans ((reg_of hm1 a8).trans (eval_ptr rfl 32))
  have r14 : st2.data.regs.get64 .r14 = fa m 40 := (hcs2 .r14 rfl).trans ((reg_of hm1 a9).trans (eval_ptr rfl 40))
  have r15 : st2.data.regs.get64 .r15 = fa m 40 := (hcs2 .r15 rfl).trans ((reg_of hm1 a10).trans (eval_ptr rfl 40))
  have rbp : st2.data.regs.get64 .rbp = streamP m + BitVec.ofNat 64 (16 * j) :=
    (hcs2 .rbp rfl).trans ((reg_all hm1 a1 (q := .rbp) (by simp)).trans hA.rbp)
  have rbx : st2.data.regs.get64 .rbx = streamP m + BitVec.ofNat 64 (16 * streamN m) :=
    (hcs2 .rbx rfl).trans ((reg_all hm1 a1 (q := .rbx) (by simp)).trans hA.rbx)
  let E2 := Env.ofMachine st2.data [(B G m, 288), (streamP m + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0)
    (Host.addrOf (k + 83)).toBitVec
  have hwf2 : E2.WF := by env_with [⟨gM, gN⟩, ⟨hel.map.of_kept hk2, hel.nw⟩] [eF']
  have hm2 : Match E2 S77 st2.data := by match_with using [S77] [hsp2, rbp, r12, r13, r14, r15] [hal]
  ok_split w77_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ww2 rg2
  walk_open hp w77 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hM3 := Mid.walk0 hwin hM2 hm3 hwf2 ww2 rfl rfl rfl
  have hk3 := hm3.kept hwf2
  have hb2 : bytesOf st3.data.dmem (fa m 32) 8 = le8 (word m.dmem (streamP m + BitVec.ofNat 64 (16 * j + 8))) := by
    obtain ⟨f1, -, -⟩ := fpart hwin ((hk2.trans hk3)) (o := 32) (l := 8) (by decide) (by decide)
    rw [bytes8 f1, hm3.word hwf2 (r := 0) (sz := 288) (by rw [rg2]; rfl) rfl (o := 32) (by decide), b12]
    show le8 (E2.load 1 8 8) = _
    rw [load_eq (r := 1) rfl (hel.map.of_kept hk2) (by decide), hel.word (o := 8) hwin hM2 (by decide),
      ← add_ofNat_add]
  have hlen2 : (stB m j ++ le8 (word m.dmem (streamP m + BitVec.ofNat 64 (16 * j)))).length + 8 < 2 ^ 62 := by
    rw [List.length_append, stB_length m j (by omega)]
    rw [stB_length m _ (Nat.le_refl _)] at hlen0
    simp only [le8, List.length_map, List.length_range]
    omega
  refine Sd.extCallLv (src := fa m 32) (n := 8) hwin (ws70_ok m) hse hpc3 hM3
    ((reg_of hm3 b6).trans (eval_ptr rfl 8)) ((reg_of hm3 b5).trans (eval_ptr rfl 120))
    ((reg_of hm3 b4).trans (eval_ptr rfl 32)) ((reg_of hm3 b3).trans ((eval_ptr rfl 40).trans (add_ofNat_add _ 32 8)))
    (by decide) sM sN sW sV sG hlen2 fun st4 hpc4 hsp4 hM4 hcs4 _ => ?_
  rw [hb2, List.append_assoc, ← stB_succ m hj] at hM4
  -- the next element
  have hk4 := hM4.cf.kept
  obtain ⟨hM', hN', -⟩ := frameT hwin hk4
  have r12' : st4.data.regs.get64 .r12 = fa m 120 := (hcs4 .r12 rfl).trans ((reg_of hm3 b7).trans (eval_ptr rfl 120))
  have r13' : st4.data.regs.get64 .r13 = fa m 32 := (hcs4 .r13 rfl).trans ((reg_of hm3 b8).trans (eval_ptr rfl 32))
  have r14' : st4.data.regs.get64 .r14 = fa m 40 := (hcs4 .r14 rfl).trans ((reg_of hm3 b9).trans (eval_ptr rfl 40))
  have r15' : st4.data.regs.get64 .r15 = fa m 40 := (hcs4 .r15 rfl).trans ((reg_of hm3 b10).trans (eval_ptr rfl 40))
  have rbp' : st4.data.regs.get64 .rbp = streamP m + BitVec.ofNat 64 (16 * j) :=
    (hcs4 .rbp rfl).trans ((reg_all hm3 b1 (q := .rbp) (by simp)).trans rbp)
  have rbx' : st4.data.regs.get64 .rbx = streamP m + BitVec.ofNat 64 (16 * streamN m) :=
    (hcs4 .rbx rfl).trans ((reg_all hm3 b1 (q := .rbx) (by simp)).trans rbx)
  let E4 := Env.ofMachine st4.data [(B G m, 288)] (fun _ => 0) 0
  have hwf4 : E4.WF := by env_with [⟨hM', hN'⟩] []
  have hm4 : Match E4 S83 st4.data := by match_with using [S83] [hsp4, r12', r13', r14', r15'] [hal]
  ok_split w83_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9
  have hww : writesWithin w83.S0 [] = true := by simp only [writesWithin, c8, List.all_nil]
  have e1 : (Sym.bin .add .W64 (.lit 16) (.reg .rbp)).eval E4 = streamP m + BitVec.ofNat 64 (16 * (j + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st4.data.regs.get64 .rbp) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [rbp', BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have e2 : (Sym.reg .rbx).eval E4 = streamP m + BitVec.ofNat 64 (16 * streamN m) := rbx'
  have hst : ∀ v, CondsOk E4 [((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rbp)) (.reg .rbx)).not, v)] →
      (j + 1 = streamN m ↔ v = false) := fun v hc => by
    rw [← cmp_not hc.1, e1, e2, ptr_step_eq (by omega) (by omega) (by omega)]
    omega
  walk_open hp w83 hwf4 hpc4 hm4 [] [] as st5 hm5 hc5 hpc5
  · have hM5 := Mid.walk0 hwin hM4 hm5 hwf4 hww rfl rfl rfl
    have hlt : j + 1 < streamN m := by
      have h := hst true hc5
      have hne : j + 1 ≠ streamN m := fun e => absurd (h.mp e) (by decide)
      omega
    refine .done _ (.inl ⟨hpc5, hlt, (reg_of hm5 c3).trans (eval_ptr rfl 16), (reg_of hm5 c2).trans e1,
      (reg_all hm5 c1 (q := .rbx) (by simp)).trans rbx', (reg_of hm5 c4).trans (eval_ptr rfl 120),
      (reg_of hm5 c5).trans (eval_ptr rfl 32), (reg_of hm5 c6).trans (eval_ptr rfl 40),
      (reg_of hm5 c7).trans (eval_ptr rfl 40), hM5⟩)
  · have hM5 := Mid.walk0 hwin hM4 hm5 hwf4 hww rfl rfl rfl
    have he : j + 1 = streamN m := (hst false hc5).mpr rfl
    rw [he] at hM5
    exact .done _ (.inr ⟨hpc5, (reg_of hm5 c3).trans (eval_ptr rfl 16), hM5⟩)

end

end

end X86.Pilot.ToBytes
