module

public import ProverAsm.Commit.X64.Keep.New
public import ProverAsm.Contract.Commit.Standard
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping` from `new`'s return to `standard`'s (`cN` to `cS`)

At `cN` the facts are `PN`. The walk `wN` reaches `standard`'s call (`cN_step`) with the table's slot `1712(%rsp)`
in RDI and the codeword's log (ghost 29) in RSI; there `StandardPre` holds (`std_call`): the runtime along the
fragment, the slot and `standard`'s tables off the callee's stack (`regions_slot`, `tablesAt_leaf`). After
`standard` the cut is `cS` with `PS`: `PN`'s facts, the builder kept (`same_on`: the walk writes the callees'
return slot, `standard` the table's slot, the runtime's memory and its stack), and the table of `standard(N)` at
`1712(%rsp)`, its buffers handed out along the fragment (`NttK`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The facts at `cS`: `PN`'s, and the table of `standard(N)` at `1712(%rsp)`. -/
def PS (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ GhostN m0 g ∧ ∃ σ, RtK rt σ0 T pool wp cell sc m0 σ d ∧ BNK σ0 lanes m0 σ d

/-- `standard`'s tables each have some bytes. -/
theorem standardTables_pos : ∀ r ∈ ProverAsm.Statement.tableRegions standardTables, 0 < r.2 := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp ht with ht | ht
  · have : standardPools.all (fun t => 0 < t.2.length) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this t ht)
  · rw [List.mem_singleton.mp ht]
    show 0 < frobeniusBytes.length
    rw [ProverAsm.Contract.Commit.Standard.length_frobeniusBytes]
    decide

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}

theorem cN_step (hp : Placed code k) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H cN P g st (rtRel σ0.own)) {R : MachineState → Prop}
    (hstd : ∀ st1 : MachineState, Match (cN.envAt k g st.data) wN.S0 st1.data →
      st1.pc = Kraken.Labels.label! standardLabel → retOf st1.data = Host.addrOf (k + 3317) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st :=
  At2.walk (cuts := cuts) (jt := jt) hp hA wN ⟨rfl, trivial⟩
    ⟨fun s h => hstd s h.1 h.2.2.1 h.2.2.2, trivial⟩

/-- **`standard`'s call to `cS`**: from `wN`'s leaf at the call, `standard`'s contract (with `Sr + 8 ≤ S` bytes of
stack) returns at `cS` with `PS`, or the run stops. -/
theorem std_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hstd : StandardSpec rt Sr) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cN (PN rt σ0 T pool wp cell sc lanes m0) g st
      (rtRel σ0.own))
    (hm : Match (cN.envAt k g st.data) wN.S0 st1.data)
    (hpc : st1.pc = Kraken.Labels.label! standardLabel) (hret : retOf st1.data = Host.addrOf (k + 3317)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cS
      (PS rt σ0 T pool wp cell sc lanes m0) (gC [] [] [] (cN.envAt k g st.data) st2.data) st2 (rtRel σ0.own) ∨ AtStop
        st2) st1 := by
  obtain ⟨hdf, hG, σ, hrt, np, up, ups, hb⟩ := hA.p
  have hF := h.2.2.1
  have hRt : RtPre rt S σ0 m0 := h.2.2.2.1
  have hstk : StackOk m0 S := hRt.1
  have hS8 : 8 ≤ S := by omega
  obtain ⟨-, -, -, -, hN, -, -⟩ := start_vals h
  have hρ : 1 ≤ proveCommitLoc.rate m0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h63 : proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0 ≤ 63 :=
    Nat.le_trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  have hrs : cN.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨rdi, rsi, rsp⟩ := wN_std_regs
  obtain ⟨hok, hcov, hwr⟩ := wN_std_ok
  have hrsp := rsp_frag hA hrs hm rsp
  have hrdi : reg st1.data .rdi = frameAt m0 1712 := reg_frame hA hrs hm rdi rfl
  have hkw : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptOff σ0.own m0.dmem st.data.dmem := hA.kept.off
  have hk1 : KeptOff σ0.own m0.dmem st1.data.dmem := hk0.trans_kept hkw
  have hrt1 : RtK rt σ0 T pool wp cell sc m0 σ st1.data := RtK.walk h hS8 hA hrs hrt hm (by decide) (by decide) hwr
  have hσ := hrt1.2.2.2.1
  have hlog : (reg st1.data .rsi).toNat = codeLogOf m0 := by
    have := hm.regs _ _ rsi
    simp only [Sym.eval] at this
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [this]
    show (g 29).toNat = _
    rw [hG.2.1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hN (by decide))
  have hpre : StandardPre rt Sr σ (codeLogOf m0) st1.data := by
    refine ⟨hm.df.trans hdf, ?_, Fragment.callee_rtPre_rt hRt hSr hrsp hk1.rel hrt1.1 hrt1.2.1 hrt1.2.2.1 hσ, ?_,
      tablesAt_leaf h hSr (fragSame_leaf h hA hrs (by decide) hm (by decide) hwr) hrsp
        fun t ht => List.mem_append_left _ ht, ?_, hlog, by unfold codeLogOf; omega, by unfold codeLogOf; omega⟩
    · rw [hrsp, Fragment.fragBase_toNat hF.1]
      have := h.2.1
      have := hF.1
      omega
    · rw [hrdi]
      exact frame_mapped h hS8 (hk1.mono fun _ => .inl) (o := 1712) (n := 48) (by decide)
    · rw [hrdi]
      refine regions_slot h hSr hσ hrsp (List.mem_map.mpr ⟨(1712, 48), by decide, rfl⟩) (by decide) (by decide)
        ((List.Sublist.map _ (List.sublist_append_left standardTables transformTables)).trans
          ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) (fun r hr => ?_)
        standardTables_pos
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact (h.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)).2.1
  refine At2.callS (σ := []) (res := []) (resM := []) (p := 5) (lim := [(0, 0, 8)]) (clim := [(0, 1720, 1768)])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    hA hm ⟨hpc, hret⟩ (hstd σ _) hpre rfl hok fun st2 hq => ?_
  obtain ⟨σ', ev, tb, hpost, hng, hdf2, hkl, hnl, hntt, hfev, hftb, hhk⟩ := hq
  rw [hrdi] at hpost hntt
  -- the builder's bytes: the walk writes the callees' return slot, `standard` the table's slot
  have hb1 : BuilderKe σ0 lanes m0 np up ups σ st1.data := hb.same h hS8 hrt hk0 (Kept.off hkw) (fun _ h => h)
    (hm.sameOutside_within hA.wf hwr) fun a hw => writes_lim h h0 (by decide) (by decide) hw
  have hb2 : BuilderKe σ0 lanes m0 np up ups σ' st2.data :=
      hb1.same h hS8 hrt1 hk1 hpost.keepOff hkl hpost.2.2.2.1 fun a hw => by
    rcases hw with ho | hs | hg | hu
    · exact .inr (.inl ho)
    · exact .inr (.inr (.inl (Fragment.callee_scratch hstk hSr hrsp hs).1))
    · exact writes_slot (o' := 1712) (n' := 48) h (by decide) (by decide) (by decide) hg
    · exact .inr (.inr (.inr hu))
  refine ⟨call_eff h hSr hA (fun r b n hr i hi => keepF_region hA rfl rfl hr hi) hm hrsp hσ (fun a ha => ?_) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cS] at hq,
    fun q hq => by simp [cS] at hq, fun a ha => .inl (covered_all (gC_gok [] [] [] _ st2.data) hcov
      (ha.resolve_right fun h => h)),
    hdf2, hG, σ', hrt1.post hk1 hpost hng hkl hhk
      (call_notPool h hSr hrt1 hrsp fun a ha => slotW_frame (o := 1712) (n := 48) (by decide) ha)
      (new_of_fresh hnl), np, up, ups, ev, tb, hb2, ⟨hntt, fun r hr hn => ?_⟩, fun r hr hn ht => ?_⟩
  · -- the table's 48 bytes are the range `(0, 1720, 1768)` of the frame region
    have hnw : NoWrap (frameAt m0 1712) 48 :=
      (hF.offStack hstk hSr hrsp (o := 1712) (n := 48) (by decide) (by decide)).1
    have hfa : (frameAt m0 1712).toNat = (Fragment.fragBase m0).toNat + 1720 := by
      show (rspOf m0 + BitVec.ofNat 64 (1720 - 8)).toNat = _
      rw [← Fragment.fragBase_add m0 (j := 1720) (by omega)]
      have : NoWrap (Fragment.fragBase m0) 2896 := hF.noWrap
      unfold NoWrap at this
      exact toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff hnw, hfa] at ha
    exact ⟨_, List.mem_singleton_self _, _, _, h0, by simp only; omega, by simp only; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact freshK_of_fresh hRt.2.2.1 hk1 hσ hfev hn
    · exact freshK_of_fresh hRt.2.2.1 hk1 hσ hftb hn
  · -- the table's buffers were not live before `standard`, the builder's were
    have hl := (hb1.2.1 r hr hn).1
    simp only [tableBlocks, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hfev.2.2 hl
    · exact hftb.2.2 hl

/-- **`PS` across a walk** from a cut of the fragment (region 0 the frame) whose writes `lim` miss the builder's
and the table's slots, with ghosts `g'` that hold `GhostN`. -/
theorem PS.walk (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
    {S' : SState} (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) H A (PS rt σ0 T pool wp cell sc lanes m0) g st
      (rtRel σ0.own))
    (hrs : A.rs[0]? = some (17, 2888 + 8)) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hsl : InSlots lim = true) (hw : writesWithin S' lim = true)
    (hb : LimApart 1344 328 lim = true)
    (ht : LimApart 1712 48 lim = true) (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    {g' : Nat → BitVec 64} (hg : GhostN m0 g') : PS rt σ0 T pool wp cell sc lanes m0 g' st1.data := by
  obtain ⟨hdf, -, σ, hrt, hbn⟩ := hA.p
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have h0 := Fragment.region0 hA hrs st.data
  exact ⟨hm.df.trans hdf, hg, σ, RtK.walk h hS hA hrs hrt hm hlim hsl hw,
    hbn.same h hS hrt hA.kept.off (Kept.off hk) (fun _ h => h) hs (fun a ha => writes_lim h h0 (by decide) hb ha)
      fun a ha => writes_lim h h0 (by decide) ht ha⟩

end

end

end ProverAsm.Commit.X64.Keep
