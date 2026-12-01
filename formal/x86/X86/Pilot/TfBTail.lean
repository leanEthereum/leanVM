module

public import X86.Pilot.TfBPathA

/-!
# `transform_block`: path A's tail

From 33, after `transform_in_cache` (`At33`): the walk to the tail jump (`w33`) and `done`'s contract give the
postcondition (`tail33`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHash X86.Code.F.Transform_block_d4d1c2fa

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The callee-saved registers' pushes. -/
def pops : List (Reg64 × Nat) := [(.rbx, 128), (.r12, 136), (.r13, 144), (.r14, 152), (.r15, 160), (.rbp, 168)]

/-- At 33, back from `transform_in_cache`: the block final. -/
structure At33 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 33)
  rsp : rspOf st.data = Bm m + 40#64
  r12 : st.data.regs.get64 .r12 = cloOf m
  r14 : st.data.regs.get64 .r14 = blkOf m
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .rdx
  rbx : st.data.regs.get64 .rbx = outOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .r8
  w104 : X86.word st.data.dmem (Bm m + BitVec.ofNat 64 104) = vtOf m
  wpop : ∀ p ∈ pops, X86.word st.data.dmem (Bm m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  ret : X86.word st.data.dmem (Bm m + BitVec.ofNat 64 176) = X86.word m.dmem (rspOf m)
  f : SameOutside m.dmem st.data.dmem (Fr m)
  k : Kept m.dmem st.data.dmem
  df : st.data.df = m.df
  reg : ∀ i < size, st.data.dmem.get? (base + BitVec.ofNat 64 i) = m.dmem.get? (base + BitVec.ofNat 64 i)
  blk : ∀ i < lenOf m, X86.word st.data.dmem (blkAt m i) = T m i

/-- **Path A's tail**: the jump into `done`, and `done`'s contract. -/
theorem tail33 {k : Nat} (hp : Placed code k) (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafHashShim.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : At33 k m st) : Eventually (stepX) (Ret m) st := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, rG, rB, rO⟩ := hpre.win (b := Bm m) (k := 216) (by omega) (by unfold wN; omega)
  have hvB : Apart (Bm m) 216 (vtOf m) 48 :=
    SpecExtend.apart_in hpre.vt.w.symm (by omega) (by unfold wN; omega)
  have hwf : (E2 m st.data).WF := Env.wf_of ⟨⟨rM.of_kept hA.k, rN⟩, ⟨hpre.vt.map.of_kept hA.k, hpre.vt.nw⟩, trivial⟩
    (List.Pairwise.cons (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact hvB)
      (List.pairwise_singleton _ _))
  have hbytes : ∀ i < 8, st.data.dmem.get? (vtOf m + BitVec.ofNat 64 (40 + i)) =
      some (byteOf (Labels.label clL).toBitVec i) := by
    intro i hi
    have hmv : Mapped m.dmem (vtOf m + 40#64) 8 := fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpre.vt.map _ (by omega)
    have hb := byteOf_word hmv hpre.vcl hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hb
    rw [hpre.vt.bytes hpre hA.f (40 + i) (by omega)]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hpre.vt.map (40 + i) (by omega))
    rw [hx] at hb ⊢
    simp only [Option.getD_some] at hb
    rw [hb]
    unfold byteOf
    rw [Nat.pow_mul]
  have hm0 : Match (E2 m st.data) (init [216, 48] [(.rsp, .ptr 0 40)] [] [] [(.load 0 104 8, 1, 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial
      ⟨(load_eq rfl (rM.of_kept hA.k) (by omega)).trans (hA.w104.trans (by
        rw [Env.base_eq (b := vtOf m) (n := 48) rfl]; exact (BitVec.add_zero _).symm)), trivial⟩
  have hm : Match (E2 m st.data) S33 st.data := hm0.withKnownBytes (fun i hi => by
    rw [Env.base_eq (b := vtOf m) (n := 48) rfl]; exact hbytes i hi)
  ok_split w33_c with e1 e2 e3 e4 e5 e6 epop emem
  refine walk_then hp w33 hwf (by walk_ret) hA.pc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hd3 : st3.data.dmem = st.data.dmem := Match.dmem_eq hm3 hwf emem
  have hsp3 : rspOf st3.data = rspOf m :=
    (hm3.regs .rsp _ e6).trans ((eval_ptr rfl 176).trans (bm_add m 0 176 rfl |>.trans (BitVec.add_zero _)))
  have hdf3 : st3.data.df = m.df := hm3.df.trans hA.df
  have hf3 : SameOutside m.dmem st3.data.dmem (Fr m) := hd3 ▸ hA.f
  have hk3 : Kept m.dmem st3.data.dmem := hd3 ▸ hA.k
  have hdi : st3.data.regs.get64 .rdi = cloOf m := (hm3.regs _ _ e1).trans hA.r12
  have hsi : st3.data.regs.get64 .rsi = blkOf m := (hm3.regs _ _ e2).trans hA.r14
  have hdx : st3.data.regs.get64 .rdx = m.regs.get64 .rdx := (hm3.regs _ _ e3).trans hA.r13
  have hcx : st3.data.regs.get64 .rcx = outOf m := (hm3.regs _ _ e4).trans hA.rbx
  have h8 : st3.data.regs.get64 .r8 = m.regs.get64 .r8 := (hm3.regs _ _ e5).trans hA.rbp
  have hpreD := donePre hpre hf3 hk3 hdf3 hdi hsi hdx hcx h8 hsp3
  have hcs : ∀ q, calleeSaved q = true → st3.data.regs.get64 q = m.regs.get64 q :=
    exit_saved hm3 rfl (rM.of_kept hA.k) epop (fun p hp => ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide, hA.wpop p hp⟩) fun q hq hn => by
      exfalso
      apply hn
      have h := calleeSaved_mem hq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hret : retOf st3.data = retOf m := by
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt st3.data.dmem (rspOf st3.data) 8).getD 0)) =
      Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m) 8).getD 0))
    have h := hA.ret
    rw [bm_add m 0 176 rfl, BitVec.add_zero] at h
    unfold X86.word at h
    rw [hsp3, hd3, h]
  refine Eventually.mono (Spec.apply hdn hpc3 hpreD) fun st4 ⟨hpc4, hsp4, hpost, hsv⟩ => ?_
  have hs3 : X86.word st3.data.dmem (st3.data.regs.get64 .rdi) = hsOf m := by
    rw [hdi, hd3]; exact hpre.clo.word0 hpre hA.f (by omega)
  unfold PostV rwOf otOf nOf at hpost
  rw [hs3, hsi, hcx, h8, hsp3, hd3] at hpost
  obtain ⟨hdig, hfr, p, hpf, hplv⟩ := hpost
  have hn : (m.regs.get64 .r8).toNat = 2 ^ rOf m := hpre.ol
  have hoN : 32 * (m.regs.get64 .r8).toNat = oN m := by rw [hn]; rfl
  rw [hoN] at hfr
  have hK : (KOf (rspOf m)).toNat = (rspOf m).toNat - (stack + 3152) := by
    unfold KOf; exact toNat_below (by omega)
  have hKn : NoWrap (KOf (rspOf m)) (stack + 3152) := by unfold NoWrap; omega
  have hKW : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W m) (wN m) → Apart a n (KOf (rspOf m)) (stack + 3152) :=
    fun h => (SpecExtend.apart_in h.symm (by omega) (by unfold wN; omega)).symm
  have notX : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (outOf m) (oN m) → Apart a n (W m) (wN m) →
      Apart a n base size → ∀ i < n, ¬(InRange (outOf m) (oN m) (a + BitVec.ofNat 64 i) ∨
        InRange (KOf (rspOf m)) (stack + 3152) (a + BitVec.ofNat 64 i) ∨ InRange base size (a + BitVec.ofNat 64 i)) :=
    fun ha h1 h2 h3 i hi h => by
      rcases h with h | h | h
      · exact not_inRange_of_apart h1 ha hpre.oNw hi h
      · exact not_inRange_of_apart (hKW h2) ha hKn hi h
      · exact not_inRange_of_apart h3 ha base_nw hi h
  have nB := notX hpre.bNw hpre.bo hpre.bW hpre.bG
  have nH := notX hpre.hs.nw hpre.hs.o hpre.hs.w hpre.hs.g
  have hrb : rbOf st.data.dmem (hsOf m) = 8 * nnOf m := by
    unfold rbOf; rw [hpre.hs.word hpre hA.f (o := 200) (by omega)]; exact hpre.rb
  have him : imOf st.data.dmem (hsOf m) = imOf m.dmem (hsOf m) := by
    unfold imOf; rw [hpre.hs.word hpre hA.f (o := 208) (by omega)]
  have hsh := hpre.shape
  have hnn := hpre.nn1
  have hrbI := hpre.rbI
  have hrb0 := hpre.rb
  refine ⟨hpc4.trans hret, hsp4.trans (by rw [hsp3]), fun i hi => ?_, fun i hi j hj => ?_, ?_, fun q hq => ?_,
    fun q hq => (hsv.1 q hq).trans (hcs q hq), hk3.trans hsv.2.1, hsv.2.2.trans hdf3⟩
  · rw [hfr.word fun j hj => by unfold blkAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact nB _ (by omega)]
    exact hA.blk i hi
  · rw [hdig i (by rw [hn]; exact hi) j hj]
    refine congrArg (fun h => (X86.Model.Keccak.lane h j).toBitVec) (leafH_congr hfr (fun o ho => nH o ho)
      fun o ho => ?_).symm
    rw [hrb] at ho ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h1 : nnOf m * (i + 1) ≤ nnOf m * 2 ^ rOf m := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at h1
    rw [Nat.mul_assoc]
    exact nB _ (by omega)
  · refine (hA.f.trans hfr).mono fun q h => h.elim id fun h => ?_
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (inR_sub (hpre.wNw.mono (by unfold wN; omega)) hKn (by omega) (by omega) h)))
    · exact .inr (.inr (.inr (.inl h)))
  · have hlv : live st.data.dmem = live m.dmem := AllocModel.live_congr hA.reg
    have hne : q ≠ p := by
      rintro rfl
      have h0 := hpf 0 (by rw [him, hn]; have := Nat.two_pow_pos (rOf m); exact Nat.mul_pos (by omega) this)
      rw [BitVec.add_zero] at h0
      have := hA.k q hq
      rw [h0] at this
      exact absurd this (by decide)
    exact .inl ((hplv q hne).trans (by rw [hlv]))

end

end

end X86.Pilot.TfB
