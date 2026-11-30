module

public import X86.Pilot.NC3BodyIface
public import X86.Pilot.NC3BodyKit
public import X86.Pilot.NC3BodyWalks1
public import X86.Pilot.NC3Zero

/-!
# `product::polynomial`'s pool task (`New_call_3`): the body's `memset`s into the frame

`memset` of `block` (frame 10984, 24576 bytes) from 87 (`s87`). `mset`: what a `memset` of frame bytes from offset
`o ≥ 480` keeps, given the walk to it wrote below 32 only.
-/

namespace X86.Pilot.NC3BodySteps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyCuts
open X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface

@[expose] public section

variable [AllocModel] [XHost]

/-- The frame bytes a `memset` of `n` bytes from frame offset `o` writes (with its red zone): in `Z`, missing the
item's index, `Bk`'s words and the sums. -/
theorem msetX {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    {st : MachineState} (hB : Bk c m i j d0 sp bp st) {o n : Nat} (ho : 480 ≤ o) (hn : o + n ≤ 35584) {p : BitVec 64}
    (h : InRange (F m + BitVec.ofNat 64 o) n p ∨ InRange (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 40 p) :
    Z m d0 p ∧ (Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat) ∧ (Lo m p → Av m p) ∧
      ¬InRange sp 49152 p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hz := zoneP hpre
  have hfo := f_add hpre (o := o) (by omega)
  have hr : (F m).toNat + o ≤ p.toNat ∧ p.toNat < (F m).toNat + o + n ∨
      (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := by
    rcases h with h | h
    · rw [inRange_iff (by rw [hfo]; omega_only [hn, g2, g3, g5]), hfo] at h
      exact .inl h
    · rw [inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
      exact .inr ⟨by omega_only [h], by omega_only [h, g1]⟩
  have hlo : Lo m p := by unfold Lo; omega_only [hr, hn, g1]
  refine ⟨.inl ⟨hlo, by unfold Cs; omega_only [hr, ho]⟩, fun _ => by omega_only [hr, ho],
    fun _ => by unfold Av; omega_only [hr, ho], fun hs => ?_⟩
  obtain ⟨b, hb, rfl⟩ := in_off hs
  exact stk_some hpre hB.it.k0 hlo (hB.snb.fresh b hb)

/-- **`memset` of `block`**. -/
theorem s87 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {BP : MachineData → Prop} : S87 k BP := by
  intro m hpre _ i j d0 sp bp st hB
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hB.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E NC3BodyWalks1.SB st.data := by match_auto using [NC3BodyWalks1.SB, fr] [hI.rsp, hI.fx.rbp]
  ok_split NC3BodyWalks1.wB_ok with hc hdi hsi hdx hkp hww hrg
  unfold kp at hkp
  walk_leaves hp NC3BodyWalks1.wB hwf hB.pc hm [] as st1 hm1 hc1 hpc1
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32)]) (by decide) (by decide) (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 10984 := by
    unfold Memset.dst reg; reg_auto []
  have hlen : Memset.len st1.data = 24576 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hz := zoneP hpre
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have h109 := f10984 hpre
  have hnd : NoWrap (F m + BitVec.ofNat 64 10984) 24576 := by unfold NoWrap; rw [h109]; omega_only [hnF]
  have hmd : Mapped st1.data.dmem (F m + BitVec.ofNat 64 10984) 24576 :=
    (mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [h109]; omega_only []) (by rw [h109]; omega_only [])).of_kept
      hk1
  have hnz : NoWrap (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 := by
    unfold NoWrap; rw [hz]; omega_only [g1, g2, g3, g4, g5]
  have k0 := hpre.kNw
  unfold NoWrap KN at k0
  have hmz : Mapped st1.data.dmem (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.kMap hpre.kNw (by rw [hz]; omega_only [g1]) (by rw [hz]; unfold KN; omega_only [g1, g2, g3, g4]))
      |>.of_kept (hk.trans hk1)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdf1⟩
    · rw [hdst, hlen]; exact hmd
    · rw [hdst, hlen]; exact hnd
    · rw [hzone]; exact hmz
    · rw [hzone]; exact hnz
    · rw [hdst, hlen, hzone]; unfold Apart; rw [h109, hz]; omega_only [g1]
    · rw [hsp1, f_add hpre (by decide)]; omega_only [g0]
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Z m d0 p ∧ (Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat) ∧ (Lo m p → Av m p) ∧
        ¬InRange sp 49152 p := fun p h => by
    rw [hdst, hlen, hzone] at h
    exact msetX hpre hB.bk (by decide) (by decide) h
  refine CallFrame.step (env := E) hF1.cf hpc1 hms hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hf2 := hf1.trans hq.2.2.1
  refine ⟨hpc2, bk_keep hpre hB.bk hf2 (fun q h => h.elim (fun h => .inl (hX1 q h)) fun h => (hX q h).1)
      (fun q h hl => h.elim (fun h => hA1 q h) fun h => (hX q h).2.2.1 hl) (by rw [rsp_back hsp1 hsp2])
      (by rw [hcs2 .rbp rfl]; exact hrbp1) (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp))
      (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)) (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp))
      (hcf2.df.trans hI.fx.cf.df.symm) hk2,
    by rw [hcs2 .r15 rfl, hkp' .r15 (by simp)]; exact hB.r15,
    acc_keep hB.acc hB.bk.snb.nw hf2 fun q h => h.elim (fun h => ?_) fun h => (hX q h).2.2.2⟩
  intro hs
  obtain ⟨b, hb, rfl⟩ := in_off hs
  exact stk_some hpre hI.k0 (hX1 _ h).1 (hB.bk.snb.fresh b hb)

end

end X86.Pilot.NC3BodySteps1
