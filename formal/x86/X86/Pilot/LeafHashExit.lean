module

public import X86.Pilot.LeafHashCall
public import X86.Pilot.LeafHashWalks

/-!
# `LeafHasher::hash`: the exit

From directive 71 (`AtX`): an empty images' vector returns, else `free` (a tail jump) releases the block, whose bytes
were not data memory at the entry, so the frame and the registry come out as the contract states.
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHashWalks X86.Code.F.Hash_d0f4fd82 X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [AllocModel] [XHostV] in
theorem b128 (m : MachineData) : B m + BitVec.ofNat 64 128 = rspOf m := BitVec.sub_add_cancel _ _

omit [AllocModel] [XHostV] in
theorem b136 (m : MachineData) : B m + BitVec.ofNat 64 136 = rspOf m + 8#64 := by
  unfold B
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] [XHostV] in
theorem pops_words {m : MachineData} {d : MachineData} (h : CallFrame m (B m) (ws m) d) :
    ∀ q ∈ pops, q.2 + 8 ≤ 136 ∧ word d.dmem (B m + BitVec.ofNat 64 q.2) = m.regs.get64 q.1 := by
  have w := h.words
  simp only [pops, List.forall_mem_cons]
  exact ⟨⟨by decide, w (80, m.regs.get64 .rbx) (by simp [ws])⟩, ⟨by decide, w (88, m.regs.get64 .r12) (by simp [ws])⟩,
    ⟨by decide, w (96, m.regs.get64 .r13) (by simp [ws])⟩, ⟨by decide, w (104, m.regs.get64 .r14) (by simp [ws])⟩,
    ⟨by decide, w (112, m.regs.get64 .r15) (by simp [ws])⟩, ⟨by decide, w (120, m.regs.get64 .rbp) (by simp [ws])⟩,
    fun _ h => absurd h List.not_mem_nil⟩

omit [AllocModel] [XHostV] in
theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hn
  apply hn
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops]

/-- **The exit**: the return, or `free` of the images and its return. -/
theorem exitStep {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {p : BitVec 64} (st : MachineState) (hX : AtX k m p st) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hX.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have hL63 : lenL m < 2 ^ 63 := by have := hpre.l63; unfold lenL; omega
  let E := Env.ofMachine st.data [(B m, 136)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have h56 : E.load 0 56 8 = BitVec.ofNat 64 (lenL m) :=
    (load_eq (r := 0) rfl fm (by decide)).trans (hX.lw (56, BitVec.ofNat 64 (lenL m)) (by simp [lw]))
  have hpop := pops_words hX.cf
  ok_split wX_ok with s0 p0 m0 s1 p1 di1 m1
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- The return: no images.
    have hL0 : lenL m = 0 := by leaf_only hc [h56] [hL63]
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m0
    refine ⟨exit_ret (r := 0) (o := 128) rfl fm (by decide) (hX.cf.words (128, word m.dmem (rspOf m))
      (by simp [ws])) hpc',
      exit_rsp hm' rfl s0 (b136 m), ⟨fun i hi j hj => by rw [hd]; exact hX.done i hi j hj, ?_, ⟨p, ?_, ?_⟩⟩,
      exit_saved hm' rfl fm p0 hpop fun q hq hn => (pops_all q hq hn).elim, by rw [hd]; exact hk,
      hm'.df.trans hX.cf.df⟩
    · rw [hd]
      refine hX.fr.mono fun q hq => ?_
      rcases hq with hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
      · rw [hL0] at hq
        exact absurd hq (Nat.not_lt_zero _)
    · intro i hi
      have : imOf m.dmem (sfOf m) * (nOf m).toNat = 0 := hL0
      omega
    · intro q _
      rw [hd]
      exact (hX.blk.z hL0).2 q
  · -- `free` of the images.
    have hL0 : lenL m ≠ 0 := by leaf_only hc1 [h56] [hL63]
    simp only [Stop.Ok] at hpc1
    subst hpc1
    obtain ⟨hp0, hF, hadd⟩ := hX.blk.nz hL0
    have hd1 : d1.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m1
    have hsp1 : rspOf d1 = rspOf m := (reg_of hm1 s1).trans ((eval_ptr (sz := 136) rfl 128).trans (b128 m))
    have hrdi : reg d1 .rdi = p := (reg_of hm1 di1).trans hX.rbx
    have hcs := exit_saved hm1 rfl fm p1 hpop fun q hq hn => (pops_all q hq hn).elim
    have hkd : Kept m.dmem d1.dmem := by rw [hd1]; exact hk
    have hdf1 : d1.df = m.df := hm1.df.trans hX.cf.df
    -- The allocator's window, below the return address.
    have hwin : (Alloc.win d1).toNat = (rspOf m).toNat - stack := by
      unfold Alloc.win
      rw [hsp1, toNat_below (by omega)]
    have k1 := hpre.kNw
    unfold NoWrap at k1
    have wM0 : Mapped m.dmem (Alloc.win d1) (stack + 8) :=
      mapped_sub hpre.kMap hpre.kNw (by rw [hwin]; omega) (by rw [hwin]; omega)
    have wNw : NoWrap (Alloc.win d1) (stack + 8) := by unfold NoWrap; rw [hwin]; omega
    have hlive : live d1.dmem p = some (lenL m) := by rw [hd1]; exact hadd.1
    have hP : FreePre d1 := by
      refine ⟨⟨by rw [hsp1]; omega, wM0.of_kept hkd, wNw, ?_, hdf1.trans hpre.df⟩, .inr ⟨lenL m, ?_⟩⟩
      · have kG := hpre.kG
        unfold Apart at kG ⊢
        rw [hwin]
        omega
      · rw [hrdi]
        exact ⟨hlive, by rw [hd1]; exact hF.2.2.1, hF.1, hF.2.2.2,
          AllocZeroed.fresh_apart hF (by omega) wM0 (by omega) wNw⟩
    have hret : retOf d1 = retOf m := by
      have hw := hX.cf.words (128, word m.dmem (rspOf m)) (by simp [ws])
      rw [b128] at hw
      show Int64.ofBitVec (word d1.dmem (rspOf d1)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hd1, hsp1]
      exact congrArg _ hw
    refine Eventually.mono (hfree d1 hP) fun st2 ⟨hpc2, hsp2, hq⟩ => ⟨hpc2.trans hret, hsp2.trans (by rw [hsp1]), ?_⟩
    obtain ⟨hnone, -, hlv, hfr2, hso⟩ := hq.2 (lenL m) (by rw [hrdi]; exact hlive) (by rw [hrdi]; exact hp0)
    rw [hrdi] at hnone hlv hfr2 hso
    unfold AFrame at hfr2
    have o1 := hpre.oNw
    have oK := hpre.oK
    have oG := hpre.oG
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at o1 hb
    unfold Apart at oK oG
    -- A byte of the block in the entry's memory, and its place.
    have hpq : ∀ q, InRange p (lenL m) q → m.dmem.get? q = none ∧ st2.data.dmem.get? q = none := fun q h => by
      have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [← e]
      exact ⟨hF.2.1 _ h, hnone _ h⟩
    have hwinK : ∀ q, InRange (Alloc.win d1) stack q → InRange (KOf (rspOf m)) (stack + 3152) q := fun q h => by
      rw [inRange_iff (by rw [hwin]; omega_only [g2, g3])] at h
      rw [inRange_iff (by omega_only [k1])]
      omega_only [h, hwin, g0, g2]
    have hout : ∀ x < 32 * (nOf m).toNat, ¬(InRange p (lenL m) (otOf m + BitVec.ofNat 64 x) ∨
        InRange base size (otOf m + BitVec.ofNat 64 x) ∨
        InRange (Alloc.win d1) stack (otOf m + BitVec.ofNat 64 x)) := by
      intro x hx h
      rcases h with h | h | h
      · exact RustAlloc.not_fresh hF (hpre.oMap x hx) h
      · rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega_only [o1, hx])] at h
        omega_only [h, oG, hx]
      · have h' := hwinK _ h
        rw [inRange_iff (by omega_only [k1]), toNat_add_ofNat _ _ (by omega_only [o1, hx])] at h'
        omega_only [h', oK, hx]
    refine ⟨⟨fun i hi j hj => ?_, fun q hq => ?_, ⟨p, fun i hi => hF.2.1 i hi, fun q hq => (hlv q hq).trans ?_⟩⟩,
      fun r hr => (hso.1 r hr).trans (hcs r hr), fun q hq => ?_, hso.2.2.trans hdf1⟩
    · rw [hfr2.word fun t ht => by rw [← add_ofNat_add]; exact hout _ (by omega), hd1]
      exact hX.done i hi j hj
    · by_cases hin : InRange p (lenL m) q
      · rw [(hpq q hin).2, (hpq q hin).1]
      · rw [hfr2 q fun h => h.elim hin fun h => h.elim (fun h => hq (.inr (.inr h)))
          fun h => hq (.inr (.inl (hwinK q h))), hd1]
        exact hX.fr q fun h => h.elim (fun h => hq (.inl h)) fun h => h.elim (fun h => hq (.inr (.inl h)))
          fun h => h.elim (fun h => hq (.inr (.inr h))) hin
    · rw [hd1]
      exact hadd.2 q hq
    · exact hso.2.1 q (RustAlloc.not_fresh hF hq) (hkd q hq)

end

end

end X86.Pilot.LeafHash
