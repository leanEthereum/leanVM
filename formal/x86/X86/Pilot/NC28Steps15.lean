module

public import X86.Pilot.NC28Steps14
public import X86.Pilot.Memcpy

/-!
# `Dense::table`'s pool task (`New_call_28`): the accumulators' copy

The item's chunks done: `memcpy` of the four accumulators (1024 bytes from 2656) to 1632 (`fstep`).
-/

namespace X86.Pilot.NC28Steps15

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps9

@[expose] public section

section
variable [Host]

/-- **The accumulators copied** to 1632. -/
theorem fstep {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hF : F279 k m b t st) :
    Eventually (step1 Host.exe) (G288 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hF.iv
  have hB := hV.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 288)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  ok_split wF_ok with hc hdi hsi hdx hbx h14 hww hrg
  refine walk_then hp wF hwf (by walk_ret) hF.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hV (by decide) (by decide)
  have hAc1 := ac_keep hpre hF.ac hf1 (by decide)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.it.bk.fx.cf.kept
  have hdi1 : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1632 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1632)
  have hsi1 : Memcpy.src st1.data = G m + BitVec.ofNat 64 2656 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 2656)
  have hz1 : Memcpy.zone st1.data = G m + BitVec.ofNat 64 80 := by
    unfold Memcpy.zone
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, g_add hpre (by decide), g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hlen : Memcpy.len st1.data = 1024 := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  obtain ⟨hmG1, hnG1⟩ := mapG hpre hk1
  have hd := frame_part hmG1 hnG1 (Kept.refl _) (o := 1632) (n := 1024) (by decide) (by decide)
  have hs := frame_part hmG1 hnG1 (Kept.refl _) (o := 2656) (n := 1024) (by decide) (by decide)
  have hzz := frame_part hmG1 hnG1 (Kept.refl _) (o := 80) (n := 48) (by decide) (by decide)
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hdi1]; exact hd.1
    · rw [hlen, hdi1]; exact hd.2
    · rw [hlen, hsi1]; exact hs.1
    · rw [hlen, hsi1]; exact hs.2
    · rw [hlen, hdi1, hsi1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hz1]; exact hzz.1
    · rw [hz1]; exact hzz.2
    · rw [hlen, hdi1, hz1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hlen, hsi1, hz1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsp1, g_add hpre (by decide)]; omega
    · exact hm1.df.trans (hB.fx.cf.df.trans hpre.df)
  have hX : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      limF m [(0, 1632, 2656), (0, 80, 120)] p := by
    intro p h
    rw [hlen, hdi1, hz1] at h
    exact inR2 hpre (by decide) (by decide) h
  refine CallFrame.step hV1.it.bk.fx.cf hpc1 hmc hP (X := limF m [(0, 1632, 2656), (0, 80, 120)])
    (fun d' hq => ⟨hq.2.2.1.mono hX, hq.2.2.2⟩) (ws_notF hpre (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hbytes, -, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  rw [hlen, hdi1, hsi1] at hbytes
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, ?_,
    iv_keep hpre hf2 (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 hV1 (by decide) (by decide), ?_⟩
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx]; exact eval_ptr rfl 1632
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ h14]
    show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BitVec.ofNat 64 1) = _
    have hld : (Sym.load 0 232 8).eval E = fw m st.data.dmem 232 := load_eq (r := 0) rfl hmG (by decide)
    rw [hld, hV.w232, addB]
  · intro i hi e he cc hcc h hh
    have ho : 256 * i + accOff e cc h + 8 ≤ 1024 := by unfold accOff; omega
    have hc1 := hAc1 i hi e he cc hcc h hh
    simp only [Nat.not_lt_zero, ↓reduceIte] at hc1
    rw [← hc1]
    unfold fw
    rw [show G m + BitVec.ofNat 64 (1632 + 256 * i + accOff e cc h) =
        G m + BitVec.ofNat 64 1632 + BitVec.ofNat 64 (256 * i + accOff e cc h) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc],
      show G m + BitVec.ofNat 64 (2656 + 256 * i + accOff e cc h) =
        G m + BitVec.ofNat 64 2656 + BitVec.ofNat 64 (256 * i + accOff e cc h) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
    exact word_of_bytesOf hbytes hs.1 (hd.1.of_kept hsv2.2.1) ho

end

end

end X86.Pilot.NC28Steps15
