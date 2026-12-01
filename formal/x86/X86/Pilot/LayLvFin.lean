module

public import X86.Pilot.LayEntry

/-!
# `AdditiveNttF64::layers`: the exit keeping liveness

`fin` with the registry's entries at data memory kept (`LvPost`): for `g = 0` every entry is kept; else the only
entry changed is `pairs`' block, freed, which is fresh, so never a byte of data memory at the entry (`finLv`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Layers_5895b2a7

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The postcondition with the registry's entries at data memory kept. -/
def LvPost (m m' : MachineData) : Prop :=
  Post m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

def RetLv (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LvPost m st.data

/-- The end, keeping liveness. -/
def FinLvOk (k : Nat) (m : MachineData) : Prop := ∀ pb st, At183 k m pb st → Eventually (stepX) (RetLv m) st

/-- **The exit**, keeping liveness. -/
theorem finLv {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (h : Pre m) : FinLvOk k m := by
  intro pb st hA
  have hcap := cap_lt h.g32
  have hk := hA.mem.cf.kept
  let E := EF m st.data 0
  have hwf : E.WF := wf_F h hk 0
  have hm : Match E S183 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 168 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) ho
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (capOf m) := (hl 64 (by decide)).trans (vec64 hA.mem.vec)
  have hsv : ∀ {S : SState} {d1 : MachineData}, Match E S d1 → popsOk S 0 pops = true →
      ∀ q, calleeSaved q = true → d1.regs.get64 q = m.regs.get64 q := fun hm1 hok =>
    exit_saved (st := ⟨_, 0⟩) hm1 (r := 0) rfl (hwf.mapped 0 _ _ rfl) hok (ws_pops hA.mem.cf.words)
      fun q hq hn => absurd (pops_all q hq) hn
  ok_split w183_ok with s0sp s0pop s0mem s0rg s1sp s1pop s1di s1mem s1rg
  walk_open hp w183 hwf hA.pc hm [l64] [hcap] as st1 hm1 hc1 hpc1
  · have hc0 : capOf m = 0 := by leaf_only hc1 [l64] [hcap]
    have hg := g_of_cap hc0
    have hd := Match.dmem_eq hm1 hwf s0mem
    refine .done _ ⟨exit_ret (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide) (ws160 hA.mem.cf.words) hpc1,
      exit_rsp hm1 (r := 0) rfl s0sp ?_, ⟨fun k' hk' w hw => by rw [hd]; exact hA.done k' hk' w hw,
      fun q => .inl (by rw [hd]; exact (hA.mem.blk.z hg).2 q), by rw [hd]; exact hA.mem.f,
      hsv hm1 s0pop, by rw [hd]; exact hk, hm1.df.trans hA.mem.cf.df⟩,
      fun q _ => by rw [hd]; exact (hA.mem.blk.z hg).2 q⟩
    rw [← B_add m, BitVec.add_assoc]
    rfl
  · have hc1' : capOf m ≠ 0 := by leaf_only hc1 [l64] [hcap]
    have hg : gOf m ≠ 0 := fun hg => hc1' (by unfold capOf; rw [hg])
    obtain ⟨hpb0, hF, hlv, hlo⟩ := hA.mem.blk.nz hg
    have hd := Match.dmem_eq hm1 hwf s1mem
    have hsp1 : rspOf st1.data = rspOf m := (reg_of hm1 s1sp).trans ((eval_ptr rfl 160).trans (B_add m))
    have hdi : reg st1.data .rdi = pb := (reg_of hm1 s1di).trans ((hl 72 (by decide)).trans (vec72 hA.mem.vec))
    have hk1 : Kept m.dmem st1.data.dmem := by rw [hd]; exact hk
    have hdf1 : st1.data.df = m.df := hm1.df.trans hA.mem.cf.df
    have hcs1 := hsv hm1 s1pop
    obtain ⟨wM, wN, wG, winW⟩ := win_facts h hsp1
    have hn0 : 0 < 24 * capOf m := by omega
    have hsp0 := h.stk.sp
    have hB : Base st1.data := ⟨by rw [hsp1]; omega, wM.of_kept hk1, wN, wG, hdf1.trans h.stk.df⟩
    have hP : FreePre st1.data := ⟨hB, .inr ⟨24 * capOf m, by rw [hdi, hd]; exact hlv,
      by rw [hdi, hd]; exact hF.2.2.1, by rw [hdi]; exact hF.1, by rw [hdi]; exact hF.2.2.2,
      by rw [hdi]; exact AllocZeroed.fresh_apart hF hn0 wM (by omega) wN⟩⟩
    have e1 : st1 = ⟨st1.data, Labels.label "free"⟩ := by rw [← hpc1]
    rw [e1]
    refine Eventually.bind (hfree st1.data hP) fun st2 ⟨hpc2, hsp2, hq⟩ => .done _ ⟨?_, by rw [hsp2, hsp1], ?_⟩
    · rw [hpc2]
      show Int64.ofBitVec (word st1.data.dmem (rspOf st1.data)) = Int64.ofBitVec (word m.dmem (rspOf m))
      rw [hsp1, hd]
      exact congrArg _ ((congrArg (word st.data.dmem) (B_add m)).symm.trans (ws160 hA.mem.cf.words))
    obtain ⟨-, hlvo, hoth, hfr2, hso⟩ := hq.2 (24 * capOf m) (by rw [hdi, hd]; exact hlv) (by rw [hdi]; exact hpb0)
    rw [hdi] at hlvo hoth hfr2 hso
    have f1 : SameOutside m.dmem st1.data.dmem (fun q => InRuns m q ∨ Fr m q) := by rw [hd]; exact hA.mem.f
    refine ⟨⟨fun k' hk' w hw => (hfr2.word fun i hi hx => ?_).trans (by rw [hd]; exact hA.done k' hk' w hw),
      fun q => ?_, (f1.trans hfr2).mono fun q hq => ?_,
      fun r hr => (hso.1 r hr).trans (hcs1 r hr), fun q hq => hso.2.1 q (fresh_out' hF hq) (hk1 q hq),
      hso.2.2.trans hdf1⟩, fun q hq => ?_⟩
    · have r := h.runs k' hk'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact fresh_out' hF (r.map _ (by omega)) hx
      · exact not_inRange_of_apart r.g r.nw base_nw (by omega) hx
      · exact not_inRange_of_apart (r.w.mono (Nat.le_refl _) (by omega)) r.nw (h.stk.wNw.mono (by omega))
          (by omega) (winW _ hx)
    · by_cases hq : q = pb
      · exact .inr (hq ▸ hlvo)
      · exact .inl ((hoth q hq).trans (by rw [hd]; exact hlo q hq))
    · rcases hq with hq | hq | hq | hq
      · exact hq
      · exact .inr (.inr (.inr (fresh_none' hF hq)))
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl (winW _ hq)))
    · have hne : q ≠ pb := fun e => fresh_out' hF hq (by
        rw [e]; show (pb - pb).toNat < _; rw [BitVec.sub_self, BitVec.toNat_zero]; exact hn0)
      exact (hoth q hne).trans (by rw [hd]; exact hlo q hne)

/-- **The contract from the steps**, the exit keeping liveness. -/
theorem spec_ofLv {k : Nat} (hp : Placed code k)
    (hs : ∀ m, Pre m → EntryOk k m ∧ S72Ok k m ∧ S133Ok k m ∧ S146Ok k m ∧ FinLvOk k m) :
    Spec (Host.addrOf k) Pre LvPost := by
  intro m h
  obtain ⟨he, h72, h133, h146, hfin⟩ := hs m h
  have toEnd : ∀ pb st, At133 k m pb 0 st ∨ At183 k m pb st → Eventually (stepX) (RetLv m) st := fun pb st h1 =>
    h1.elim (fun h1 => Eventually.bind (chunks133 h133 h146 h1) fun st2 h2 => hfin pb st2 h2) (hfin pb st)
  refine Eventually.bind he fun st1 h1 => ?_
  rcases h1 with ⟨pb, h1⟩ | ⟨pb, h1⟩ | ⟨pb, h1⟩
  · exact Eventually.bind (layers55 hp h h72 h1) fun st2 h2 => toEnd pb st2 h2
  · exact toEnd pb st1 (.inl h1)
  · exact toEnd pb st1 (.inr h1)

/-- **`AdditiveNttF64::layers`'s contract keeping liveness**, given its callees'. -/
theorem specLv {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (htw : Spec (Labels.label twL) Twiddle.Pre Twiddle.Post)
    (hbf : Spec (Labels.label bfL) NttButterfly.Pre NttButterfly.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre LvPost :=
  spec_ofLv hp fun _ h => ⟨entry hp hra h, s72 hp htw h, s133 hp h, s146 hp hbf h, finLv hp hfree h⟩

end

end

end X86.Pilot.Lay
