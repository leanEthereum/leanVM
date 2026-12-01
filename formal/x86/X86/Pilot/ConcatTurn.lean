module

public import X86.Pilot.ConcatCopyLeaf

/-!
# `concat`: a turn of the copy loop, to the length update

From the copy loop's head (`AtL`): `reserve`'s branch never taken (the capacity left covers every slice, `subN`), then
`memcpy` of a nonempty slice (`leafCopy`, `fromC`) or nothing for an empty one, to the length update (`AtT`).
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- The block's bytes miss every range the caller had. -/
theorem blk_apart {m : MachineData} {b : BitVec 64} {d : DataMem} (hb : Blk m b d) {a : BitVec 64} {n : Nat}
    (ha : Mapped m.dmem a n) (hn : NoWrap a n) : ∀ i < 16 * T m, ¬InRange a n (b + BitVec.ofNat 64 i) := by
  intro i hi h
  have hT : T m ≠ 0 := by omega
  obtain ⟨-, -, hF, -⟩ := hb.nz hT
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · unfold InRange at h
    omega
  · exact not_inRange_of_apart (AllocZeroed.fresh_apart hF (by omega) ha hn0 hn) hF.1 hn hi h

variable [XHostV]

/-- **A turn of the copy loop**, to the length update. -/
theorem mainTurn {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {b : BitVec 64} {j : Nat} {st : MachineState} (hL : AtL k m b j st) :
    Eventually (stepX) (AtT k m b j) st := by
  obtain ⟨hR, hW, hsp, hWn, ha, htot⟩ := hpre.nums
  have hj := hL.jl
  have hk := hL.cf.kept
  have hs := hpre.stk
  have hRm : Mapped st.data.dmem (R 96 m) 104 := hs.frame.1.of_kept hk
  have hRn := hs.frame.2
  have hAj := refAt hpre hj
  have hAm : Mapped st.data.dmem (srcOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    (hpre.aMap.shift (by omega)).of_kept hk
  have aW := hpre.aW
  unfold Apart at aW
  unfold NoWrap at hRn
  have hwf : (EL k m j st.data).WF := by env_auto
  have hm : Match (EL k m j st.data) SL st.data := by match_auto using [SL] [hL.r15, hL.rsp]
  have hlen : (EL k m j st.data).load 1 8 8 = lenWord m.dmem (srcOf m) j := by
    rw [load_eq (r := 1) rfl hAm (by decide), ref_word hpre hL.blk hj hL.fr (o := 8) (by decide)]
    rfl
  have hpj : pre m.dmem (srcOf m) j + (lenWord m.dmem (srcOf m) j).toNat ≤ T m :=
    pre_mono m.dmem (srcOf m) (show j + 1 ≤ nOf m by omega)
  have hsub := subN (a := T m) (c := pre m.dmem (srcOf m) j) (by omega) (by omega)
  have hr12 := hL.r12
  have hrbp := hL.rbp
  ok_split wL_ok with kl bx dx si di sp r13 ww kl2 sp2 r132 ww2
  refine walk_then hp wL hwf (by walk_ret) hL.pc hm ⟨?_, ?_, ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exfalso
    leaf_nat hc.1 [hlen, hr12, hrbp, hsub]
  · intro st1 ⟨hm1, hc, hpc⟩
    dsimp only at hm1 hc
    have hl : lenAt m.dmem (srcOf m) j ≠ 0 := by
      show (lenWord m.dmem (srcOf m) j).toNat ≠ 0
      leaf_nat hc.1 [hlen]
    exact Eventually.bind (leafCopy hmc hpre hL hwf hm1 hpc hl) fun _ hC => fromC hp hpre hC
  · intro st1 ⟨hm1, hc, hpc⟩
    dsimp only at hm1 hc hpc
    simp only [Stop.Ok] at hpc
    have hl : lenAt m.dmem (srcOf m) j = 0 := by
      show (lenWord m.dmem (srcOf m) j).toNat = 0
      leaf_nat hc.1 [hlen]
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww2).mono fun q ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
    have hW : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
    refine .done _ ⟨hpc, hj, by reg_auto [], (reg_all hm1 kl2 (q := .rax) (by simp)).trans hL.rax,
      (reg_all hm1 kl2 (q := .rbp) (by simp)).trans hL.rbp, (reg_of hm1 r132).trans hlen,
      (reg_all hm1 kl2 (q := .r12) (by simp)).trans hL.r12, (reg_all hm1 kl2 (q := .r14) (by simp)).trans hL.r14,
      (reg_all hm1 kl2 (q := .r15) (by simp)).trans hL.r15, (hW _).trans hL.w16, (hW _).trans hL.w24,
      (hW _).trans hL.w40, CallFrame.walk1 hL.cf hm1 hwf ww2 (r := 0) rfl rfl rfl,
      hL.blk.keep hf (fun _ _ h => h) (hm1.kept hwf), ?_, (hL.fr.trans hf).mono fun q hq => hq.elim id False.elim⟩
    have e : pre m.dmem (srcOf m) (j + 1) = pre m.dmem (srcOf m) j := by
      simp only [pre]
      rw [hl, Nat.add_zero]
    rw [e, concat_succ, sliceBytes, hl, Nat.mul_zero, (hf.bytesOf fun _ _ h => h), hL.cp]
    simp only [bytesOf, List.range_zero, List.map_nil, List.append_nil]

end

end

end X86.Pilot.Concat
