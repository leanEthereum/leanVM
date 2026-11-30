module

public import X86.Pilot.ToBytesQLeaf
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: a distinct leaf's word

`li`: from `A328 j w`, `w328` stores leaf word `w` at `fa m 32` and appends its eight bytes (`spec_extend`, `distinct`
kept by `qdv_ext`, `qb328_succ`); `w335` moves to the next word (`A328 j (w + 1)`) or, past the leaf's last
(`qb328_full`), to the next distinct path (`A314 (j + 1)`) or past the last (`A343`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A distinct leaf's word.** -/
theorem li {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv) {m : MachineData}
    (hpre : Pre m) (p : Nat) (c q : BitVec 64) (j w : Nat) (st : MachineState) (hA : A328 k m p c q j w st) :
    Eventually (stepX)
    (fun st' => A328 k m p c q j (w + 1) st' ∨ A314 k m p c q (j + 1) st' ∨ A343 k m p c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hj := hA.hj
  have hz := hA.zw
  have hw := hA.hw
  have hdl : dN m p < 2 ^ 60 := hdv.lenLt
  have hcl : dN m p ≤ c.toNat := hdv.le
  have hc0 : c.toNat ≠ 0 := by omega
  have hqn := (hdv.buf hc0).nw
  unfold NoWrap at hqn
  have hP := hph.paths _ (qdAt_lt hj)
  have hL : Src m (leafP m p (dAt m p j)) (8 * (path m p (dAt m p j)).leaf.length) := hP.leaf
  have hlb := qsrc_lt hL
  have h1 := hL.part (o := 8 * w) (l := 8) (by omega_only [hw]) (by decide)
  obtain ⟨a1, -, -⟩ := h1.frame hwin (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (leafP m p (dAt m p j) + BitVec.ofNat 64 (8 * w), 8)]
    (fun _ => 0) (Host.addrOf (k + 335)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨h1.map.of_kept hk, h1.nw⟩] [a1]
  have hm : Match E S328 st.data := by
    match_with using [S328] [hA.rsp, hA.r12, hA.r13, hA.rbp] [hal]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rbx) = _
    rw [hA.r14, hA.rbx, Env.base_eq (b := leafP m p (dAt m p j) + BitVec.ofNat 64 (8 * w)) (n := 8) rfl,
      BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  have lw : E.load 1 0 8 = (path m p (dAt m p j)).leaf.getD w 0 := by
    rw [load_eq (r := 1) rfl (h1.map.of_kept hk) (by decide), BitVec.add_zero, hL.word hwin hM (by omega_only [hw]),
      qleaf_get hw]
  ok_split w328_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ww rg
  walk_open hp w328 hwf hA.ip hm [] [] as st1 hm1 hc1 hpc1
  have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
  have hdv1 := qdv_walk0 hwin hM hm1 hwf ww rfl rfl hdv
  have hb : bytesOf st1.data.dmem (fa m 32) 8 = le8 ((path m p (dAt m p j)).leaf.getD w 0) := by
    obtain ⟨f1, -, -⟩ := fpart hwin hM1.cf.kept (o := 32) (l := 8) (by decide) (by decide)
    rw [bytes8 f1, hm1.word hwf (r := 0) (sz := 288) (by rw [rg]; rfl) rfl (o := 32) (by decide), a11]
    show le8 (E.load 1 0 8) = _
    rw [lw]
  obtain ⟨tM, tN, tW, tV, tG⟩ := fsrc hwin (o := 32) (l := 8) (by decide) (by decide) (by decide)
  have hlen : (b328 m p j w).length + 8 < 2 ^ 62 := by
    have e1 := qb328_len hz (Nat.le_of_lt hw)
    have e2 := qb314_len m p j
    have e3 := qleafBytes_succ hj
    have e4 := qleaf_take m p (j + 1)
    have e5 := qtot hpre hA.lt
    rw [e3, List.length_append, qleafB_len] at e4
    omega_only [e1, e2, e4, e5, hw, hz]
  have hsp : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 a7).trans (eval_ptr rfl 8)
  have hdi : reg st1.data .rdi = V G m := (reg_of hm1 a5).trans (eval_ptr rfl 120)
  refine Sd.extCallLv (src := fa m 32) (n := 8) hwin (WsOk.of_check rfl) hse hpc1 hM1 hsp hdi
    ((reg_of hm1 a4).trans (eval_ptr rfl 32)) ((reg_of hm1 a3).trans ((eval_ptr rfl 40).trans (add_ofNat_add _ 32 8)))
    (by decide) tM tN tW tV tG hlen fun st2 hpc2 hsp2 hM2 hcs2 hP2 => ?_
  rw [hb, ← qb328_succ hz hw] at hM2
  have hdv2 := qdv_ext hwin hM1 hsp hdi hP2 hM2.vec (by rw [qb328_len (by omega) hw]; omega) hdv1
  have rbx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * w) :=
    (hcs2 .rbx rfl).trans ((keepR hm1 a1 (by simp)).trans hA.rbx)
  have r15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (8 * (path m p (dAt m p j)).leaf.length) :=
    (hcs2 .r15 rfl).trans ((keepR hm1 a1 (by simp)).trans hA.r15)
  have r14 : st2.data.regs.get64 .r14 = leafP m p (dAt m p j) :=
    (hcs2 .r14 rfl).trans ((keepR hm1 a1 (by simp)).trans hA.r14)
  have r13 : st2.data.regs.get64 .r13 = fa m 120 := (hcs2 .r13 rfl).trans ((reg_of hm1 a9).trans (eval_ptr rfl 120))
  have r12 : st2.data.regs.get64 .r12 = fa m 32 := (hcs2 .r12 rfl).trans ((reg_of hm1 a8).trans (eval_ptr rfl 32))
  have rbp : st2.data.regs.get64 .rbp = fa m 40 := (hcs2 .rbp rfl).trans ((reg_of hm1 a6).trans (eval_ptr rfl 40))
  obtain ⟨gM, gN, -⟩ := frameT hwin hM2.cf.kept
  let E2 := Env.ofMachine st2.data [(B G m, 288)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨gM, gN⟩] []
  have hm2 : Match E2 S335 st2.data := by match_with using [S335] [hsp2, r12, r13, rbp] [hal]
  have l24 : E2.load 0 24 8 = q + BitVec.ofNat 64 (8 * (j + 1)) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hM2.cf.word_at (o := 24) (v := q + BitVec.ofNat 64 (8 * (j + 1))) (by simp)
  have l72 : E2.load 0 72 8 = BitVec.ofNat 64 (zerosOf m p) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hM2.cf.word_at (o := 72) (v := BitVec.ofNat 64 (zerosOf m p)) (by simp [ws314])
  have l112 : E2.load 0 112 8 = q + BitVec.ofNat 64 (8 * dN m p) := by
    rw [load_eq (r := 0) rfl gM (by decide)]
    exact hM2.cf.word_at (o := 112) (v := q + BitVec.ofNat 64 (8 * dN m p)) (by simp [ws314])
  have hcmp : CmpOp.apply .eq .W64 (E2.load 0 24 8) (E2.load 0 112 8) = decide (8 * (j + 1) = 8 * dN m p) := by
    rw [l24, l112, qcmp_ptr (by omega) (by omega_only [hj]) (by omega_only [hqn, hcl])]
  ok_split w335_ok with b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  walk_open hp w335 hwf2 hpc2 hm2 [r15, rbx, hcmp] [hw, hlb, hj, hdl] as st3 hm3 hc3 hpc3
  · -- the next word
    have hw1 : w + 1 < (path m p (dAt m p j)).leaf.length := by leaf_only hc3 [r15, rbx, hcmp] [hw, hlb, hj, hdl]
    have hww : writesWithin w335.S0 [] = true := by simp only [writesWithin, b7, List.all_nil]
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 b7
    refine .done _ (.inl ⟨hpc3, hA.lt, hj, by omega, hw1, (reg_of hm3 b4).trans (eval_ptr rfl 16),
      (keepR hm3 b1 (by simp)).trans r14, ?_, (keepR hm3 b1 (by simp)).trans r15,
      (reg_of hm3 b6).trans (eval_ptr rfl 120), (reg_of hm3 b5).trans (eval_ptr rfl 32),
      (reg_of hm3 b3).trans (eval_ptr rfl 40), Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl, hd ▸ hdv2⟩)
    rw [reg_of hm3 b2]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st2.data.regs.get64 .rbx) = _
    rw [rbx, addN]
    congr 1
    omega
  · -- past the leaf, more distinct paths
    have hw1 : w + 1 = (path m p (dAt m p j)).leaf.length := by
      leaf_only hc3.2.1 [r15, rbx] [hw, hlb]
    have hne : j + 1 ≠ dN m p := by leaf_only hc3.1 [hcmp] [hj]
    have hww : writesWithin w335.S1 [] = true := by simp only [writesWithin, c9, List.all_nil]
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 c9
    refine .done _ (.inr (.inl ⟨hpc3, hA.lt, by omega, (reg_of hm3 c6).trans (eval_ptr rfl 16),
      (reg_of hm3 c4).trans l24, (reg_of hm3 c3).trans l72, ?_, hd ▸ hdv2⟩))
    rw [← qb328_full hj, ← hw1]
    exact Mid.sub (Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl) fun x hx => List.mem_append.mpr (.inl hx)
  · -- past the leaf, the last distinct path
    have hw1 : w + 1 = (path m p (dAt m p j)).leaf.length := by
      leaf_only hc3.2.1 [r15, rbx] [hw, hlb]
    have hlast : j + 1 = dN m p := by leaf_only hc3.1 [hcmp] [hj]
    have hww : writesWithin w335.S1 [] = true := by simp only [writesWithin, c9, List.all_nil]
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 c9
    refine .done _ (.inr (.inr ⟨hpc3, hA.lt, (reg_of hm3 c6).trans (eval_ptr rfl 16), ?_, hd ▸ hdv2⟩))
    rw [← hlast, ← qb328_full hj, ← hw1]
    exact Mid.sub (Mid.walk0 hwin hM2 hm3 hwf2 hww rfl rfl rfl) fun x hx => List.mem_append.mpr (.inl hx)

end

end

end X86.Pilot.ToBytes
