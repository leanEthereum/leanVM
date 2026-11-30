module

public import X86.Pilot.ToBytesPhKit
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: a turn of the insertion's binary search

`bs1`: from `A145 b s`, `w145` probes distinct path `b + s / 2` (`bsLoop_step`): the search's head again with the
smaller size, or its last probe.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A turn of the insertion's search.** -/
theorem bs1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p i : Nat) (c q : BitVec 64)
    (b s : Nat) (st : MachineState) (hA : A145 k m p i c q b s st) : Eventually (stepX)
    (fun st' => (∃ b' s', s' < s ∧ A145 k m p i c q b' s' st') ∨ A156 k m p i c q st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hph := hpre.phase p hA.lt
  have hdv := hA.dv
  have hlen := hdv.lenLt
  have hs2 := hA.s2
  have hbs := hA.bs
  have hmid : b + s / 2 < (dlI m p i).length := by omega
  have hc0 : c.toNat ≠ 0 := by have := hdv.le; omega
  have hbuf := hdv.buf hc0
  have hcl := hdv.le
  obtain ⟨jM, jN, -⟩ := hbuf.slot (o := 8 * (b + s / 2)) (l := 8) (by omega) (by decide)
  have hjm := getD_mem hmid
  have hjlt : (dlI m p i).getD (b + s / 2) 0 < phN m p := Nat.lt_trans (dl_lt hjm) hA.hi
  have h2 := (hph.paths _ hjlt).src
  obtain ⟨a2, -, -⟩ := h2.frame hwin (by decide)
  have a1 := hbuf.apart (o := 8 * (b + s / 2)) (l := 8) (by omega) (by decide) fM0 (by decide)
  have a12 := hbuf.apart (o := 8 * (b + s / 2)) (l := 8) (by omega) (by decide) h2.map (by decide)
  unfold Apart at a1 a2 a12
  let E := Env.ofMachine st.data [(B G m, 288), (q + BitVec.ofNat 64 (8 * (b + s / 2)), 8),
    (pA m p ((dlI m p i).getD (b + s / 2) 0), 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩, ⟨h2.map.of_kept hk, h2.nw⟩] [a1, a2, a12]
  have hsl : s < 2 ^ 64 := by omega
  have q0 : E.load 1 0 8 = pA m p ((dlI m p i).getD (b + s / 2) 0) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact hdv.el _ hmid
  have hm : Match E S145 st.data := by
    match_with using [S145] [hA.rsp, hA.r14] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 8)) = _
      rw [hA.r10, hA.rcx, hA.r15, shr1 hsl, addN, mulN, Env.base_eq (b := q + BitVec.ofNat 64 (8 * (b + s / 2)))
        (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      omega
  have q48 : E.load 2 48 8 = idxW m p ((dlI m p i).getD (b + s / 2) 0) := by
    rw [load_eq (r := 2) rfl (h2.map.of_kept hk) (by decide), h2.word hwin hM (by decide)]
    rfl
  have hrcx := hA.rcx
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 (s / 2)) = BitVec.ofNat 64 (s - s / 2) :=
    subN (by omega)
  -- the probe's comparison: the key searched below the probed one
  have hcmp : ∀ st1 : MachineState, Match E w145.S0 st1.data → (w145.S0.reg .r15 = some (.ite (.and (.not (.cmp .ult
      .W64 (.load 2 48 8) (.reg .rax))) (.not (.cmp .eq .W64 (.load 2 48 8) (.reg .rax)))) (.reg .r15) (.bin .add .W64
      (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .r15)))) →
      st1.data.regs.get64 .r15 = BitVec.ofNat 64 (if pkey m p i < kAt m p (dlI m p i) (b + s / 2) then b
        else b + s / 2) := by
    intro st1 hm1 h15
    rw [reg_of hm1 h15]
    show (if (!CmpOp.apply .ult .W64 (E.load 2 48 8) (st.data.regs.get64 .rax) &&
      !CmpOp.apply .eq .W64 (E.load 2 48 8) (st.data.regs.get64 .rax)) = true then st.data.regs.get64 .r15
      else BinOp.apply .add .W64 (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1))
        (st.data.regs.get64 .r15)) = _
    rw [ugt, q48, hA.rax, hA.r15, hrcx, shr1 hsl, addN]
    by_cases hlt : pkey m p i < kAt m p (dlI m p i) (b + s / 2)
    · have : (idxW m p i).toNat < (idxW m p ((dlI m p i).getD (b + s / 2) 0)).toNat := hlt
      simp only [this, decide_true, ↓reduceIte, hlt]
    · have : ¬(idxW m p i).toNat < (idxW m p ((dlI m p i).getD (b + s / 2) 0)).toNat := hlt
      simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, hlt]
      congr 1
      omega
  ok_split w145_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  walk_open hp w145 hwf hA.ip hm [hrcx, shr1 hsl, hsub] [hlen, hsl, hbs] as st1 hm1 hc1 hpc1
  · -- the search goes on
    have hgt : 2 ≤ s - s / 2 := by leaf_only hc1 [hrcx, shr1 hsl, hsub] [hlen, hsl, hbs]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a9
    have hww : writesWithin w145.S0 [] = true := by simp only [writesWithin, a9, List.all_nil]
    have h15 := hcmp st1 hm1 a8
    have hrun := hA.run
    rw [bsLoop_step (by omega)] at hrun
    refine .done _ (.inl ⟨_, s - s / 2, by omega, hpc1, hA.lt, hA.hi, hgt, ?_, ?_,
      (reg_of hm1 a6).trans (eval_ptr rfl 16), (keepR hm1 a1 (by simp)).trans hA.rax, h15, ?_,
      (keepR hm1 a1 (by simp)).trans hA.rbp, (keepR hm1 a1 (by simp)).trans hA.r9,
      (keepR hm1 a1 (by simp)).trans hA.r10, (keepR hm1 a1 (by simp)).trans hA.r12,
      (keepR hm1 a1 (by simp)).trans hA.rbx, (reg_of hm1 a7).trans (eval_ptr rfl 36),
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv⟩)
    · split <;> omega
    · exact hrun
    · rw [reg_of hm1 a2]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 1)) = _
      rw [hrcx, shr1 hsl, hsub]
  · -- the last probe
    have hle : s - s / 2 ≤ 1 := by
      have h0 : (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BinOp.apply .shr .W64
        (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1) && !CmpOp.apply .eq .W64
        (BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BinOp.apply .shr .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) = false := hc1.1
      rw [ugt, hrcx, shr1 hsl, hsub, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at h0
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a9
    have hww : writesWithin w145.S0 [] = true := by simp only [writesWithin, a9, List.all_nil]
    have h15 := hcmp st1 hm1 a8
    have hrun := hA.run
    rw [bsLoop_step (by omega), bsLoop_one hle] at hrun
    refine .done _ (.inr ⟨hpc1, hA.lt, hA.hi, by omega, (reg_of hm1 a6).trans (eval_ptr rfl 16),
      (keepR hm1 a1 (by simp)).trans hA.rax, h15.trans (by rw [hrun]), (keepR hm1 a1 (by simp)).trans hA.rbp,
      (keepR hm1 a1 (by simp)).trans hA.r9, (keepR hm1 a1 (by simp)).trans hA.r10,
      (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (reg_of hm1 a7).trans (eval_ptr rfl 36), Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv⟩)

end

end

end X86.Pilot.ToBytes
