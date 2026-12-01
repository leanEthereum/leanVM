module

public import X86.Pilot.PoolInlineKit
public import X86.Sym.String
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path: from the entry to directive 14

`w0` (the pushes), `cmpb $0, %fs:IN_TASK` and `jne` not taken (`IN_TASK` clear), `w10` (the arguments saved),
`movb $1, %fs:IN_TASK`.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.Pilot.DispatchKit X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

theorem code8 : code.drop 8 = cmpbFsD inTaskLabel :: code.drop 9 := by rfl
theorem code9 : code.drop 9 = jccD .nz ".LStable_parallel_dispatch_b14088d6_22" :: code.drop 10 := by rfl
theorem code13 : code.drop 13 = movbFsD inTaskLabel 1 :: code.drop 14 := by rfl

/-- The byte a `movb` stores and the bytes it keeps. -/
theorem get?_store1 (d : DataMem) (a q : BitVec 64) (v : Int64) :
    (Mem.storeInt d a 1 (v.toBitVec.truncate 8).toInt).get? q =
      if q = a then some (Int.toBytes 1 (v.toBitVec.truncate 8).toInt)[0]! else d.get? q := by
  rw [get?_storeInt _ _ _ _ _ (by decide)]
  by_cases hq : q = a
  · subst hq
    simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.lt_one_iff, ↓reduceIte]
    rfl
  · have : ¬(q - a).toNat < 1 := fun h => hq (sub_toNat_lt_one.mp h)
    simp only [this, hq, ↓reduceIte]

/-- A `movb` to `a` changes no other byte. -/
theorem store1_frame (d : DataMem) (a : BitVec 64) (v : Int64) :
    SameOutside d (Mem.storeInt d a 1 (v.toBitVec.truncate 8).toInt) (· = a) := fun q hq => by
  rw [get?_store1, ite_eq_right_iff.mpr fun h => absurd h hq]

/-- A `movb` to a byte of data memory keeps data memory. -/
theorem store1_kept (d : DataMem) (a : BitVec 64) (v : Int64) :
    Kept d (Mem.storeInt d a 1 (v.toBitVec.truncate 8).toInt) := fun q hq => by
  rw [get?_store1]
  split
  · rfl
  · exact hq

variable [XHostV]

/-- **From the entry to directive 14.** -/
theorem start [TrapHost] {k : Nat} (hp : Placed code k) (hx : ExtFs) {m : MachineData} (hg : Geo m)
    (hin : m.dmem.get? (inTaskAddr m) = some 0) (hinB : ¬ InRange (B m) 152 (inTaskAddr m)) :
    Eventually stepX (At14 k m) ⟨m, Host.addrOf k⟩ := by
  have hBn := hg.nw
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hrsp := hg.rsp
  let E := Env.ofMachine m [(B m, 152)]
  have hwf : E.WF := by env_with [⟨hg.map, hBn⟩] [hBn']
  have hm : Match E S0 m := by match_with using [S0] [hrsp] []
  ok_split w0_ok with h0k h0sp h96 h104 h112 h120 h128 h136 h144 h0ww h0rg
  refine walk_then_fs hx hp w0 hwf (by walk_ret) rfl hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ hfs1 => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  dsimp only at hfs1 hm1
  have hk1 : Kept m.dmem d1.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem d1.dmem (fun q => ∃ p ∈ [(0, 96, 144)],
      (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2) := frR hm1 hwf h0ww (r := 0) rfl (by decide)
  have hin1 : d1.dmem.get? (inTaskAddr m) = some 0 := by
    rw [hf1 _ ?_, hin]
    rintro ⟨p, hp, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    dsimp only at h1 h2
    exact hinB ((inRange_iff hBn').mpr ⟨by omega, by omega⟩)
  have hfa1 : fsAddr d1 inTaskLabel = inTaskAddr m := by
    simp only [fsAddr, inTaskAddr, hfs1]
  refine Eventually.bind (cmpbFs0_ok (at_ hp code8) (by rw [hfa1]; exact hin1))
    fun ⟨d2, pc2⟩ ⟨hpc2, f, hzf, hd2⟩ => ?_
  dsimp only at hpc2 hd2
  subst hpc2 hd2
  refine Eventually.bind (jcc_fall (at_ hp code9) (by simp [CondCode.interp, hzf]))
    fun ⟨d3, pc3⟩ ⟨hpc3, hd3⟩ => ?_
  dsimp only at hpc3 hd3
  subst hpc3 hd3
  have hrsp1 : (d1.regs.get64 .rsp) = B m + BitVec.ofNat 64 8 := (reg_of hm1 h0sp).trans (eval_ptr (env := E) rfl 8)
  let E1 := Env.ofMachine { d1 with status := f } [(B m, 152)]
  have hmap1 : Mapped d1.dmem (B m) 152 := Mapped.kept hg.map hk1
  have hwf1 : E1.WF := by env_with [⟨hmap1, hBn⟩] [hBn']
  have hm3 : Match E1 S8 { d1 with status := f } := by match_with using [S8] [hrsp1] []
  ok_split w10_ok with h10k h10r13 h10rbx h10r14 h10sp h10mem h10rg
  refine walk_then_fs hx hp w10 hwf1 (by walk_ret) rfl hm3
    ⟨fun ⟨d4, pc4⟩ ⟨hm4, _, hpc4⟩ hfs4 => ?_, trivial⟩
  simp only [Stop.Ok] at hpc4
  subst hpc4
  dsimp only at hfs4 hm4
  have hd4 : d4.dmem = d1.dmem := Match.dmem_eq hm4 hwf1 h10mem
  have hfa4 : fsAddr d4 inTaskLabel = inTaskAddr m := by
    simp only [fsAddr, inTaskAddr, hfs4, hfs1]
  refine Eventually.bind (movbFs_ok (at_ hp code13) (by rw [hfa4, hd4, hin1]; rfl))
    fun ⟨d5, pc5⟩ ⟨hpc5, hd5⟩ => ?_
  dsimp only at hpc5 hd5
  subst hpc5 hd5
  rw [hfa4, hd4]
  have hf5 := store1_frame d1.dmem (inTaskAddr m) 1
  have hW1 : ∀ o, o + 8 ≤ 152 → word d1.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 152) (by rw [h0rg]; rfl) rfl ho
  have hW5 : ∀ o, o + 8 ≤ 152 → word (Mem.storeInt d1.dmem (inTaskAddr m) 1
      ((1 : Int64).toBitVec.truncate 8).toInt) (B m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => (hf5.word fun i hi => ne_of_notIn hBn hinB ho hi).trans (hW1 o ho)
  refine .done _ ⟨rfl, (reg_of hm4 h10sp).trans (eval_ptr (env := E1) rfl 8),
    ⟨fun p hp => ?_, hm4.df.trans hm1.df, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW5 96 (by decide)).trans (by rw [h96]; rfl)
    · exact (hW5 104 (by decide)).trans (by rw [h104]; rfl)
    · exact (hW5 112 (by decide)).trans (by rw [h112]; rfl)
    · exact (hW5 120 (by decide)).trans (by rw [h120]; rfl)
    · exact (hW5 128 (by decide)).trans (by rw [h128]; rfl)
    · exact (hW5 136 (by decide)).trans (by rw [h136]; rfl)
    · refine (hW5 144 (by decide)).trans ?_
      rw [h144]
      show E.load 0 144 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hg.map (by decide), ← hrsp]
  · exact hk1.trans (store1_kept _ _ _)
  · exact hfs4.trans hfs1
  · exact (reg_of hm4 h10r13).trans (reg_all hm1 h0k (q := .rdx) (by simp))
  · exact (reg_of hm4 h10rbx).trans (reg_all hm1 h0k (q := .rsi) (by simp))
  · exact (reg_of hm4 h10r14).trans (reg_all hm1 h0k (q := .rdi) (by simp))
  · exact (reg_all hm4 h10k (q := .rdi) (by simp)).trans (reg_all hm1 h0k (q := .rdi) (by simp))
  · refine (hf1.trans hf5).mono fun q hq => ?_
    rcases hq with ⟨p, hp, h1, h2⟩ | hq
    · left
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
    · exact .inr hq

end

end X86.Pilot.PoolInline
