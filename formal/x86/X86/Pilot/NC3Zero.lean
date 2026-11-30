module

public import X86.Pilot.NC3Item

/-!
# `product::polynomial`'s pool task (`New_call_3`): the sums zeroed

Back from `posix_memalign` (43): the traps on failure or null refuted, `memset` of the sums (to 52).
-/

namespace X86.Pilot.NC3Zero

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The callees' red zone, 40 bytes below their return address at frame offset 24. -/
theorem zoneP {m : MachineData} (hpre : Pre m) :
    (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40).toNat = (F m).toNat - 16 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  rw [BitVec.toNat_sub, f_add hpre (by decide), BitVec.toNat_ofNat]; omega

/-- A byte of the stack region is data memory in a memory keeping the entry's. -/
theorem stk_some {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {p : BitVec 64}
    (hp : Lo m p) : d.get? p ≠ none := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  exact (stk_out hpre hk ⟨hp.1, by unfold Lo at hp; omega⟩).2

/-- **Back from `posix_memalign`**: the sums zeroed by `memset`. -/
theorem astep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {sp : BitVec 64} (st : MachineState)
    (hA : A43 k c m i d0 sp st) : Eventually (stepX) (A52 k c m i d0 sp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 52)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SQ st.data := by match_auto using [SQ, fr] [hI.rsp, hI.fx.rbp]
  have hl : E.load 0 10984 8 = BitVec.ofNat 64 sp.toNat := by
    rw [load_eq (r := 0) rfl hmF (by decide)]
    exact hA.slot.trans (toN sp)
  have hsp0 : sp.toNat ≠ 0 := fun h => hA.nb.ne (BitVec.eq_of_toNat_eq h)
  have hspl := sp.isLt
  walk_open hp wA hwf hA.pc hm [hl, andZ] [hsp0, hspl] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      0)) = true at h
    rw [eax0 hA.rax] at h
    exact absurd h (by simp)
  ok_split wA_ok with hc hdi hsi hdx hkp hs80 hww hrg
  unfold kp at hkp
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 80, 88)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = sp := by
    unfold Memset.dst reg; rw [reg_of hm1 hdi]; exact hl.trans (toN sp).symm
  have hlen : Memset.len st1.data = 49152 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hz := zoneP hpre
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have k0 := hpre.kNw
  unfold NoWrap KN at k0
  have hmz0 : Mapped d0 (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.kMap hpre.kNw (by rw [hz]; omega_only [g1]) (by rw [hz]; unfold KN; omega_only [g1, g2, g3, g4]))
      |>.of_kept hI.k0
  have hnz : NoWrap (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 := by
    unfold NoWrap; rw [hz]; omega_only [g1, g2, g3, g4, g5]
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdf1⟩
    · rw [hdst, hlen]; exact hA.nb.map.of_kept hk1
    · rw [hdst, hlen]; exact hA.nb.nw
    · rw [hzone]; exact hmz0.of_kept (hI.kd.trans hk1)
    · rw [hzone]; exact hnz
    · rw [hdst, hlen, hzone]
      exact fresh_apart hA.nb.fresh hA.nb.nw hmz0 (by decide) (by decide)
    · rw [hsp1, f_add hpre (by decide)]; omega_only [g0]
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Z m d0 p ∧ (Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat) := by
    intro p h
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := in_off h
      have h0 := hA.nb.fresh j hj
      exact ⟨.inr (.inr h0), fun hl => absurd h0 (stk_some hpre hI.k0 hl)⟩
    · rw [inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
      exact ⟨.inl ⟨⟨by omega_only [h, g1], by omega_only [h, g1]⟩, by unfold Cs; omega_only [h, g1]⟩,
        fun _ => by omega_only [h, g1]⟩
  refine CallFrame.step (env := E) hF1.cf hpc1 hms hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hw80 : fw m st1.data.dmem 80 = sp := by
    rw [show fw m st1.data.dmem 80 = _ from hm1.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl
      (show 80 + 8 ≤ 35584 by decide), hs80]
    exact hl.trans (toN sp).symm
  refine ⟨hpc2, it_keep hpre hI (hf1.trans hq.2.2.1) (fun q h => h.elim (fun h => .inl (hX1 q h))
      fun h => (hX q h).1) (fun q h hl => h.elim (fun h => limF_av (lo := 72) (hi := 80) (by decide) q h)
      fun h => (hX q h).2 hl) (by rw [rsp_back hsp1 hsp2]) (by rw [hcs2 .rbp rfl]; exact hrbp1)
      (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp)) (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp))
      (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp)) (hcf2.df.trans hI.fx.cf.df.symm) hk2,
    (fw_keep hpre hq.2.2.1 (by decide) fun p hp => ?_).trans hw80,
    ⟨nb_kept hA.nb hk2, hA.al, fun w hw => ?_⟩⟩
  · rcases (hX p hp).1 with ⟨hl, -⟩ | hx | hx
    · rcases hp with h | h
      · obtain ⟨j, hj, rfl⟩ := in_off (by rw [hdst, hlen] at h; exact h)
        exact absurd (hA.nb.fresh j hj) (stk_some hpre hI.k0 hl)
      · rw [hzone, inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
        omega_only [h, g1]
    · have bw := base_nw (self := ‹AllocModel›)
      have gK := hpre.gK
      unfold Apart KN at gK
      unfold NoWrap at bw
      rw [inRange_iff bw] at hx
      omega_only [hx, gK, g1, g2, g3, g4]
    · by_cases hc : (F m).toNat + 80 ≤ p.toNat ∧ p.toNat < (F m).toNat + 88
      · exact absurd hx (stk_some hpre hI.k0 ⟨by omega_only [hc, g1], by omega_only [hc]⟩)
      · omega_only [hc]
  · have hmA : Mapped st2.data.dmem (Memset.dst st1.data) (Memset.len st1.data) := by
      rw [hdst, hlen]; exact hA.nb.map.of_kept hk2
    have hb : Memset.byte st1.data = 0 := by
      unfold Memset.byte reg; rw [reg_of hm1 hsi, show (Sym.lit 0).eval E = 0 from rfl]; decide
    have hz0 := hq.1
    rw [hb] at hz0
    have h0 := word_zero_of (o := 8 * w) hz0 hmA (by rw [hlen]; omega_only [hw])
    rw [hdst] at h0
    exact h0

end

end X86.Pilot.NC3Zero
