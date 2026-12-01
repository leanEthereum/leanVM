module

public import X86.Pilot.SdKit
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the first claim list's digest

From `A17`: `w17` then `hash_from_state(&[0; 25], lists[0]'s bytes)` into `Z + 72` (`hfsStep`), `w25` then
`hash_to_scalars(&header[2], Z + 72)` (`htsStep`): the list's digest at `Z + 136` (`A28`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Model.Keccak
open X86.Pilot.HasherModel (keccak256L)
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Back from the first list's digest at directive 28. -/
structure A28 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 28)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  cf : CallFrame m (Z m) (ws m) st.data
  sv : WordsAt st.data.dmem (Z m) (sv m)
  rbp : st.data.regs.get64 .rbp = lsOf m
  rbx : st.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 136
  r12 : st.data.regs.get64 .r12 = Z m + BitVec.ofNat 64 72
  r13 : st.data.regs.get64 .r13 = daOf m
  r14 : st.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 104
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 128
  seed : ∀ t < 4, word st.data.dmem (Z m + BitVec.ofNat 64 (104 + 8 * t)) =
    word m.dmem (gOf m + BitVec.ofNat 64 (128 + 8 * t))
  d0 : ∀ t < 4, word st.data.dmem (Z m + BitVec.ofNat 64 (136 + 8 * t)) =
    (lane (keccak256L (lB m.dmem (lsOf m) 0)) t).toBitVec
  fr : SameOutside m.dmem st.data.dmem (InRange (K m) (stack + 2424))

/-- The tables `hash_from_state` reads, kept. -/
theorem hfsTables {m : MachineData} (hpre : Pre m) (g : Geo m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (K m) (stack + 2424))) :
    BytesAt d (tbl zL) (List.replicate 200 0) ∧ BytesAt d (tbl rcL) rcBytes := by
  refine ⟨bytesAtK g hf hpre.zAt (by rw [List.length_replicate]; exact hpre.zNw)
    (by rw [List.length_replicate]; exact hpre.zK), bytesAtK g hf (ImageFacts.keccakF_tables hpre.img).1
    (by rw [rcBytes_length]; exact hpre.rcNw) (by rw [rcBytes_length]; exact hpre.rcK)⟩

omit [XHostV] in
/-- A range apart from the stack is apart from `hash_from_state`'s window. -/
theorem apartHfs {m : MachineData} (g : Geo m) {a : BitVec 64} {n : Nat} (h : Apart a n (K m) (stack + 2432)) :
    Apart a n (Z m - BitVec.ofNat 64 824) 840 := by
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0
  have z := zSub g (a := 824) (by omega_only [])
  unfold Apart at h ⊢
  rw [z]
  omega_only [h, hZ, hK, h0]

/-- **The first list's digest.** -/
theorem s17 {k : Nat} (hp : Placed code k)
    (hfs : Spec (Labels.label X86.Code.F.Keccak256_hash_from_state_5df1209d.sym) HashFromState.Pre HashFromState.Post)
    (hts : Spec (Labels.label X86.Code.F.Merkle_hash_to_scalars_729d8cd6.sym) HashScalars.Pre HashScalars.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : A17 k m st) : Eventually stepX (A28 k m) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  have hk := hA.cf.kept
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap hk (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  have lN := hpre.lNw; have lK := hpre.lK
  unfold NoWrap at lN
  unfold Apart at lK
  have lM : Mapped st.data.dmem (lsOf m) 24 := (hpre.lMap.mono (by decide)).of_kept hk
  let E := Env.ofMachine st.data [(Z m, 288), (lsOf m, 24)] (fun _ => 0) (Host.addrOf (k + 25)).toBitVec
  have hwf : E.WF := by env_with [⟨zM, zNw⟩, ⟨lM, by unfold NoWrap; omega⟩] [hZ, hK, h0, k0, lK, lN]
  have hm : Match E S17 st.data := by match_with using [S17] [hA.r14, hA.rsp, hA.rbp] [hZ, hal, h0]
  ok_split w17_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  walk_open hp w17 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hf1 := frR hm1 hwf a11 (r := 0) rfl rfl
  have iv1 := ivWalk (m := m) (lo := 8) (hi := 16) (lim := [(0, 8, 16)]) (by decide)
  have hfr1 := frIv g hA.fr hf1 iv1 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only [])
  have cf1 : CallFrame m (Z m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf a11 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have hsp1 : rspOf st1.data = Z m + BitVec.ofNat 64 8 := (reg_of hm1 a7).trans (eval_ptr rfl 8)
  have hdi1 : st1.data.regs.get64 .rdi = Z m + BitVec.ofNat 64 72 := (reg_of hm1 a6).trans (eval_ptr rfl 72)
  have hsi1 : st1.data.regs.get64 .rsi = lp m.dmem (lsOf m) 0 := by
    rw [reg_of hm1 a5]
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl lM (by decide)]
    exact wordK g hA.fr hpre.lNw hpre.lK (o := 8) (by decide)
  have c0 := hpre.cLt 0 (by decide)
  have hdx1 : (st1.data.regs.get64 .rdx).toNat = 64 * ln m.dmem (lsOf m) 0 := by
    rw [reg_of hm1 a4]
    show (BinOp.apply .shl .W64 (E.load 1 16 8) (BitVec.ofNat 64 6)).toNat = _
    rw [load_eq (r := 1) rfl lM (by decide), wordK g hA.fr hpre.lNw hpre.lK (o := 16) (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have e : (word m.dmem (lsOf m + BitVec.ofNat 64 16)).toNat = ln m.dmem (lsOf m) 0 := rfl
    rw [e]
    omega_only [c0]
  have hcx1 : st1.data.regs.get64 .rcx = tbl zL := by
    rw [reg_of hm1 a3]
    exact DaDigest.trunc_lab _ hpre.zLo
  have hdf1 : st1.data.df = false := (hm1.df.trans hA.cf.df).trans hpre.df
  obtain ⟨hz1, hrc1⟩ := hfsTables hpre g hfr1
  refine hfsStep g hpre.kMap hal hpc1 hfs cf1 hsp1 hdf1 hdi1 hsi1 hdx1 hcx1 ((hpre.cMap 0 (by decide)).of_kept hk1)
    c0 (apartHfs g (hpre.cK 0 (by decide))) hz1 hpre.zNw (apartHfs g hpre.zK) hrc1 hpre.rcNw (apartHfs g hpre.rcK)
    fun st2 hpc2 hsp2 hout2 hf2 cf2 hcs2 => ?_
  have hfr2 := frIv g hfr1 hf2 (ivHfs g) (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only [])
  have r12_2 : st2.data.regs.get64 .r12 = Z m + BitVec.ofNat 64 72 :=
    (hcs2 .r12 rfl).trans ((reg_of hm1 a8).trans (eval_ptr rfl 72))
  have r14_2 : st2.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 104 :=
    (hcs2 .r14 rfl).trans ((reg_of hm1 a9).trans (eval_ptr rfl 104))
  have rbx_2 : st2.data.regs.get64 .rbx = Z m + BitVec.ofNat 64 136 :=
    (hcs2 .rbx rfl).trans ((reg_of hm1 a2).trans (eval_ptr rfl 136))
  obtain ⟨zM2, -⟩ := kPart g hpre.kMap cf2.kept (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E2 := Env.ofMachine st2.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 28)).toBitVec
  have hwf2 : E2.WF := by env_with [⟨zM2, zNw⟩] []
  have hm2 : Match E2 S25 st2.data := by match_with using [S25] [r12_2, r14_2, rbx_2, hsp2] [hZ, hal, h0]
  ok_split w25_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  walk_open hp w25 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hf3 := frR hm3 hwf2 b9 (r := 0) rfl rfl
  have hfr3 := frIv g hfr2 hf3 iv1 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
    (by omega_only [])
  have cf3 : CallFrame m (Z m) (ws m) st3.data :=
    cf2.walk hm3 hwf2 b9 (r := 0) rfl (by simp [wordsAvoid, ws]) (by simp)
  have z72 := zN g (a := 72) (by omega_only [])
  have z136 := zN g (a := 136) (by omega_only [])
  have z56 := zSub g (a := 56) (by omega_only [])
  obtain ⟨hM3, hN3⟩ := kPart g hpre.kMap cf3.kept (b := Z m + BitVec.ofNat 64 72) (n := 32)
    (by omega_only [z72, hZ, hK, h0]) (by omega_only [z72, hZ, hK, h0, k0])
  refine htsStep g hpre.kMap hpc3 hts cf3 ((reg_of hm3 b5).trans (eval_ptr rfl 8)) (o := 136) (by decide)
    (by decide) ((reg_of hm3 b4).trans (eval_ptr rfl 136)) ((reg_of hm3 b3).trans (eval_ptr rfl 72)) hM3 hN3
    (by unfold Apart; omega_only [z72, z136]) (by unfold Apart; rw [z72, z56]; omega_only [hZ, h0])
    fun st4 hpc4 hsp4 hw4 hf4 cf4 hcs4 => .done _ ?_
  have iv4 := ivHts g (o := 136) (by decide)
  refine ⟨hpc4, hsp4, cf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · refine wordsIv g hf4 iv4 (wordsIv g hf3 iv1 (wordsIv g hf2 (ivHfs g) (wordsIv g hf1 iv1 hA.sv ?_) ?_) ?_) ?_ <;>
    · intro p hp
      simp only [sv, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega_only [hZ, h0]
  · exact (hcs4 .rbp rfl).trans ((reg_all hm3 b1 (q := .rbp) (by simp)).trans
      ((hcs2 .rbp rfl).trans ((reg_all hm1 a1 (q := .rbp) (by simp)).trans hA.rbp)))
  · exact (hcs4 .rbx rfl).trans ((reg_of hm3 b2).trans (eval_ptr rfl 136))
  · exact (hcs4 .r12 rfl).trans ((reg_of hm3 b6).trans (eval_ptr rfl 72))
  · exact (hcs4 .r13 rfl).trans ((reg_all hm3 b1 (q := .r13) (by simp)).trans
      ((hcs2 .r13 rfl).trans ((reg_all hm1 a1 (q := .r13) (by simp)).trans hA.r13)))
  · exact (hcs4 .r14 rfl).trans ((reg_of hm3 b7).trans (eval_ptr rfl 104))
  · exact (hcs4 .r15 rfl).trans ((reg_all hm3 b1 (q := .r15) (by simp)).trans
      ((hcs2 .r15 rfl).trans ((reg_all hm1 a1 (q := .r15) (by simp)).trans hA.r15)))
  · rw [keepIv g hf4 iv4 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf3 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf2 (ivHfs g) (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      keepIv g hf1 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0])]
    exact hA.seed t ht
  · rw [hw4 t ht, ← add_ofNat_add,
      keepIv g hf3 iv1 (by omega_only [ht]) (by omega_only [ht, hZ, h0]) (by omega_only [ht, hZ, h0]),
      hout2 t ht, bytesK g hfr1 (hpre.cLt 0 (by decide) |> fun h => by unfold NoWrap; omega) (hpre.cK 0 (by decide))]
    rfl
  · exact frIv g hfr3 hf4 iv4 (by omega_only [hZ, h0]) (by omega_only []) (by omega_only [hZ, h0])
      (by omega_only [])

end

end

end X86.Pilot.Sd
