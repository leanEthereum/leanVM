module

public import X86.Pilot.ToBytesPh0
public import X86.Pilot.ToBytesEntry
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the insertion's head

`ins`: from `A131 i`, `w131` reads path `i`'s position and dispatches on `distinct`'s length: none (`A161 0`), one
(the last probe, `A156`) or more (the binary search's head, `A145 0 len`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHost]

omit [XHost] in
/-- `distinct`'s length below `2 ^ 60`. -/
theorem DV.lenLt {m : MachineData} {p : Nat} {c q : BitVec 64} {dl : List Nat} {d : DataMem} (h : DV m p c q dl d) :
    dl.length < 2 ^ 60 := by
  have := h.le
  have := h.cap
  omega

/-- **The insertion's head.** -/
theorem ins {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p i : Nat) (c q : BitVec 64)
    (st : MachineState) (hA : A131 k m p i c q st) : Eventually (stepX)
    (fun st' => (∃ b s, A145 k m p i c q b s st') ∨ A156 k m p i c q st' ∨ A161 k m p i c q 0 st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  have hph := hpre.phase p hA.lt
  have h1 := (hph.paths i hA.hi).src
  obtain ⟨a1, -, -⟩ := h1.frame hwin (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (pA m p i, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨h1.map.of_kept hk, h1.nw⟩] [a1]
  have hm : Match E S131 st.data := by match_with using [S131] [hA.rsp, hA.r14, hA.rbp] [hal]
  have q48 : (Sym.load 1 48 8).eval E = idxW m p i := by
    show E.load 1 48 8 = _
    rw [load_eq (r := 1) rfl (h1.map.of_kept hk) (by decide), h1.word hwin hM (by decide)]
    rfl
  have hlen := hA.dv.lenLt
  have r9 := hA.r9
  ok_split w131_ok with a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7
  walk_open hp w131 hwf hA.ip hm [r9] [hlen] as st1 hm1 hc1 hpc1
  · -- no distinct path yet
    have h0 : (dlI m p i).length = 0 := by leaf_only hc1 [r9] [hlen]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    have hww : writesWithin w131.S0 [] = true := by simp only [writesWithin, a5, List.all_nil]
    have hnil : dlI m p i = [] := List.eq_nil_of_length_eq_zero h0
    refine .done _ (.inr (.inr ⟨hpc1, hA.lt, hA.hi, by simp [hnil], by simp [hnil],
      (reg_of hm1 a2).trans (eval_ptr rfl 16), reg_of hm1 a4, (keepR hm1 a1 (by simp)).trans hA.rbp,
      (keepR hm1 a1 (by simp)).trans hA.r9, (keepR hm1 a1 (by simp)).trans hA.r10,
      (keepR hm1 a1 (by simp)).trans hA.r12, (keepR hm1 a1 (by simp)).trans hA.rbx,
      (reg_of hm1 a3).trans (eval_ptr rfl 36), Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv⟩))
  · -- two or more: the binary search
    have h2 : 2 ≤ (dlI m p i).length := by
      have : (dlI m p i).length ≠ 0 := by leaf_only hc1 [r9] [hlen]
      have : (dlI m p i).length ≠ 1 := by leaf_only hc1 [r9] [hlen]
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b7
    have hww : writesWithin w131.S1 [] = true := by simp only [writesWithin, b7, List.all_nil]
    refine .done _ (.inl ⟨0, (dlI m p i).length, hpc1, hA.lt, hA.hi, h2, by omega, rfl,
      (reg_of hm1 b4).trans (eval_ptr rfl 16), (reg_of hm1 b2).trans q48, reg_of hm1 b6,
      (reg_of hm1 b3).trans hA.r9, (keepR hm1 b1 (by simp)).trans hA.rbp,
      (keepR hm1 b1 (by simp)).trans hA.r9, (keepR hm1 b1 (by simp)).trans hA.r10,
      (keepR hm1 b1 (by simp)).trans hA.r12, (keepR hm1 b1 (by simp)).trans hA.rbx,
      (reg_of hm1 b5).trans (eval_ptr rfl 36), Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv⟩)
  · -- one: the last probe
    have h1' : (dlI m p i).length = 1 := by leaf_only hc1 [r9] [hlen]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf c6
    have hww : writesWithin w131.S2 [] = true := by simp only [writesWithin, c6, List.all_nil]
    refine .done _ (.inr (.inl ⟨hpc1, hA.lt, hA.hi, by omega, (reg_of hm1 c3).trans (eval_ptr rfl 16),
      (reg_of hm1 c2).trans q48, ?_, (keepR hm1 c1 (by simp)).trans hA.rbp,
      (keepR hm1 c1 (by simp)).trans hA.r9, (keepR hm1 c1 (by simp)).trans hA.r10,
      (keepR hm1 c1 (by simp)).trans hA.r12, (keepR hm1 c1 (by simp)).trans hA.rbx,
      (reg_of hm1 c4).trans (eval_ptr rfl 36), Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv⟩))
    rw [reg_of hm1 c5, h1', bsLoop_one (Nat.le_refl _)]
    rfl

end

end

end X86.Pilot.ToBytes
