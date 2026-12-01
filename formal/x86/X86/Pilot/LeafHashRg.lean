module

public import X86.Pilot.LeafHash
public import X86.Pilot.LeafHashShim
public import X86.Pilot.Reg0Inv

/-!
# `LeafHasher::hash` restores the registry

`hash` frees the images' block it allocates, fresh at its entry: when the entry has `Alloc.RegInv` (so no entry at that
block), every registry entry at the return is the entry's (`PostRg`). `exitRg`: `exitStep` with that clause; `specRg`:
the contract with it. `LeafHashShim.specClosureRg`: `commit_words`' closure with it.
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHashWalks X86.Code.F.Hash_d0f4fd82 X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- `Post`, and every registry entry as at the entry when the entry has `RegInv`. -/
def PostRg (m m' : MachineData) : Prop := Post m m' ∧ (RegInv m.dmem → ∀ q, live m'.dmem q = live m.dmem q)

variable [XHostV]

def RetRg (m : MachineData) (st : MachineState) : Prop :=
  Ret m st ∧ (RegInv m.dmem → ∀ q, live st.data.dmem q = live m.dmem q)

/-- **The exit**, with the registry as at the entry when the entry has `RegInv`. -/
theorem exitRg {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {p : BitVec 64} (st : MachineState) (hX : AtX k m p st) :
    Eventually (stepX) (RetRg m) st := by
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
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ⟨?_, ?rs0⟩,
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
  case rs0 =>
    intro _ q
    rw [Match.dmem_eq hm' hwf m0]
    exact (hX.blk.z (by leaf_only hc [h56] [hL63])).2 q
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
    refine Eventually.mono (hfree d1 hP) fun st2 ⟨hpc2, hsp2, hq⟩ => ⟨⟨hpc2.trans hret, hsp2.trans (by rw [hsp1]), ?_⟩,
      ?rs⟩
    case rs =>
      intro r q
      obtain ⟨-, hvn, hlv', -, -⟩ := hq.2 (lenL m) (by rw [hrdi]; exact hlive) (by rw [hrdi]; exact hp0)
      rw [hrdi] at hvn hlv'
      by_cases hqp : q = p
      · have h0 := hF.2.1 0 (by omega)
        rw [BitVec.add_zero] at h0
        rw [hqp, hvn]
        exact (r.r0 p h0).symm
      · rw [hlv' q hqp, hd1]
        exact hadd.2 q hqp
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


/-- **The contract restoring the registry**: `spec` with `PostRg`. -/
theorem specRg {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemU8.Pre FromElemU8.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre PostRg := by
  intro m hpre
  refine Eventually.bind (allocStep hp hfe hpre) fun st1 ⟨p, hV⟩ => ?_
  refine Eventually.bind (divStep hp hhm hpre st1 hV) fun st2 h2 => ?_
  have hX : Eventually (stepX) (AtX k m p) st2 :=
    h2.elim (fun hL => loop hp hmc hhm hpre st2 hL) fun hX => .done _ hX
  exact Eventually.bind hX fun st3 h3 => Eventually.mono (exitRg hp hfree hpre st3 h3) fun _ ⟨⟨h1, h2, h3⟩, h4⟩ =>
    ⟨h1, h2, h3, h4⟩


end

end

end X86.Pilot.LeafHash

namespace X86.Pilot.LeafHashShim

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.LeafHash X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- `Post`, and every registry entry as at the entry when the entry has `RegInv`. -/
def PostRg (m m' : MachineData) : Prop := Post m m' ∧ (RegInv m.dmem → ∀ q, live m'.dmem q = live m.dmem q)

variable [XHostV]

/-- `leaf` with `PostRg`. -/
theorem leafRg {m d : MachineData} (hfc : Spec (Labels.label hashL) LeafHash.Pre LeafHash.PostRg) (hpre : Pre m)
    (hdi : d.regs.get64 .rdi = word m.dmem (m.regs.get64 .rdi)) (hsi : d.regs.get64 .rsi = m.regs.get64 .rsi)
    (hdx : d.regs.get64 .rdx = m.regs.get64 .rdx) (hcx : d.regs.get64 .rcx = m.regs.get64 .rcx)
    (h8 : d.regs.get64 .r8 = m.regs.get64 .r8) (hsp : rspOf d = rspOf m)
    (hcs : ∀ q, calleeSaved q = true → d.regs.get64 q = m.regs.get64 q) (hd : d.dmem = m.dmem) (hdf : d.df = m.df) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostRg m st.data)
      ⟨d, Labels.label hashL⟩ := by
  have hret : retOf d = retOf m := by simp only [retOf, hd, hsp]
  have hP : LeafHash.Pre d := by
    unfold LeafHash.Pre sfOf rwOf nwOf otOf nOf
    rw [hdi, hsi, hdx, hcx, h8, hsp, hd, hdf]
    exact hpre.2.2
  refine Eventually.mono (hfc d hP) fun st ⟨hpc, hsp2, ⟨hq, hsv⟩, hrs⟩ => ⟨hpc.trans hret, hsp2.trans (by rw [hsp]),
    ⟨?_, fun q hq' => (hsv.1 q hq').trans (hcs q hq'), hd ▸ hsv.2.1, hsv.2.2.trans hdf⟩,
    fun r q => (hrs (by rw [hd]; exact r) q).trans (by rw [hd])⟩
  unfold sfOf rwOf otOf nOf at hq
  rw [hdi, hsi, hcx, h8, hsp, hd] at hq
  exact hq

/-- **`commit_words`'s closure restoring the registry**: `specClosure` with `PostRg`. -/
theorem specClosureRg {k : Nat} (hp : Placed X86.Code.F.Commit_words_closure_0_6eccea46.code k)
    (hfc : Spec (Labels.label hashL) LeafHash.Pre LeafHash.PostRg) : Spec (Host.addrOf k) Pre PostRg := by
  intro m hpre
  obtain ⟨hwf, hm⟩ := env_ok hpre
  refine walk_then hp wC hwf (by walk_ret) rfl hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨a, b, c, e, f, g, h, i, j⟩ := run_leaf hpre hm1 hwf wC_ok
  exact leafRg hfc hpre a b c e f g h i j

end

end

end X86.Pilot.LeafHashShim
