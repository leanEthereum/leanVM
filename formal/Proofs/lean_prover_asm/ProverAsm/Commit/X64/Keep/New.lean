module

public import ProverAsm.Commit.X64.Keep.Hold
public import ProverAsm.Commit.X64.Keep.Stops
public import ProverAsm.Commit.X64.Keep.Walks
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping` from its start to `MerkleBuilder::new`'s return (`c0` to `cN`)

At `c0` the state is the start `m0` (`P0`). The walk `w0` reaches five panics and `new`'s call (`c0_step`); at the
call, `new`'s arguments are `2^N` leaves, `row_words`, `n_lanes` data words and 64 leaf words (`Keep.NewArgs`), and
`NewPre` holds (`new_pre`): the runtime unchanged since the start (the walk writes only frame slots), the builder's
slot and the round constants off the callee's stack. After `new` the cut is `cN` with `PN`: the ghosts `GhostN`,
the runtime along the fragment, the builder of `builder0` at `1344(%rsp)` with its buffers handed out along the
fragment (`BuilderK`, `new_call`).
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

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The facts at `cN`: the direction flag clear; the ghosts from `new` on; the runtime along the fragment at some
`σ`; the builder of `builder0` at `1344(%rsp)`, its buffers handed out along the fragment. -/
def PN (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ GhostN m0 g ∧ ∃ σ, RtK rt σ0 T sc m0 σ d ∧ BuilderK σ0 lanes m0 σ d

/-- **The start's arguments** as the ghosts hold them: `log_inv_rate` (22), `log_n` (25), the message's length
(24) `n_lanes · 2^(log_n - 6)`, with `CommitPre`'s bounds. -/
theorem start_vals {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    (startG m0 22).toNat = proveCommitLoc.rate m0 ∧ (startG m0 25).toNat = proveCommitLoc.logN m0 ∧
    (startG m0 24).toNat = nLanesOf m0 * 2 ^ (proveCommitLoc.logN m0 - 6) ∧ 6 ≤ proveCommitLoc.logN m0 ∧
    codeLogOf m0 < 64 ∧ 1 ≤ nLanesOf m0 ∧ nLanesOf m0 ≤ 64 := by
  obtain ⟨-, -, hF, -, -, -, -, -, -, -, hlen, hL, -, hN, ⟨nl, hmsg, h1, h64⟩, -⟩ := h
  have hmap : Mapped m0.dmem (rspOf m0) 2888 := hF.2.2.1
  have hnl : nLanesOf m0 = nl := by
    unfold nLanesOf
    rw [hlen, hmsg, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  refine ⟨word_frameAt hmap (by omega), word_frameAt hmap (by omega), ?_, by omega,
    by unfold codeLogOf; omega, by omega, by omega⟩
  rw [show startG m0 24 = word m0.dmem (frameAt m0 1840) from rfl, word_frameAt hmap (by omega), hnl]
  exact hlen.trans hmsg

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}

theorem c0_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) c0 (P0 m0) g st)
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (hnew : ∀ st1 : MachineState, Match (c0.envAt k g st.data) w0.S5 st1.data →
      st1.pc = Kraken.Labels.label! newLabel → retOf st1.data = Host.addrOf (k + 3314) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  have hrs : c0.rs[0]? = some (17, 2896) := rfl
  refine At2.walk (cuts := cuts) (jt := jt) hp hA w0 ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  obtain ⟨r0, r1, r2, r3, r4⟩ := w0_stop_rsp
  refine ⟨fun s h => (stop_leaf hp hA hrs h.1 r0 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r1 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r2 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r3 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => (stop_leaf hp hA hrs h.1 r4 (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s h => hnew s h.1 h.2.2.1 h.2.2.2, trivial⟩

/-- **`new`'s call to `cN`**: from `w0`'s leaf at the call, `new`'s contract (with `Sr + 8 ≤ S` bytes of stack)
returns at `cN` with `PN`, or the run stops. -/
theorem new_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hgot : FrameGotApart m0) (hnew : NewSpec rt Sr lanes) {st st1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) c0 (P0 m0) (startG m0) st)
    (hm : Match (c0.envAt k (startG m0) st.data) w0.S5 st1.data)
    (hpc : st1.pc = Kraken.Labels.label! newLabel) (hret : retOf st1.data = Host.addrOf (k + 3314)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cN
      (PN rt σ0 T sc lanes m0) (gC σN [] [] (c0.envAt k (startG m0) st.data) st2.data) st2 ∨ AtStop st2)
      st1 := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS8 : 8 ≤ S := by omega
  obtain ⟨h22, h25, h24, hL, hN, hnl1, hnl64⟩ := start_vals h
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have h0 : (c0.envAt k (startG m0) m0).regions[0]? = some (Fragment.fragBase m0, 2888 + 8) :=
    Fragment.region0 hA rfl m0
  have hb0 : (c0.envAt k (startG m0) m0).base 0 = Fragment.fragBase m0 := Fragment.base17 hA
  obtain ⟨rdi, rsi, rdx, rcx, r8, rsp, -, -, -⟩ := w0_new_regs
  obtain ⟨hok, hcov, hwr⟩ := w0_new_ok
  have hrsp : rspOf st1.data = Fragment.fragBase m0 := by
    have := hm.regs _ _ rsp
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = frameAt m0 1344 := by
    have := hm.regs _ _ rdi
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 1352) (by omega))
  -- the walk wrote only frame slots: the runtime and the round constants are as at the start
  have hsame : SameOutside m0.dmem st1.data.dmem (InLim (c0.envAt k (startG m0) m0) limN) :=
    hm.sameOutside_within hA.wf hwr
  have hfr : ∀ a, InLim (c0.envAt k (startG m0) m0) limN a → Fragment.InFrag m0 2888 a := fun a ha =>
    Fragment.inFrag_of_inLim h0 hF.noWrap (by decide) ha
  have hrt1 : RtK rt σ0 T sc m0 σ0 st1.data := (rtK_start h).frame hk1 hsame fun a ha =>
    ⟨(hF.byte (hfr a ha)).1, fun l hl i hi he => hgot l hl i hi (he ▸ hfr a ha)⟩
  have hregs := hm.regs
  -- the round constants, as at the start and off the callee's stack
  have hrcR : (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize) ∈
      (proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0 ++
        ProverAsm.Statement.tableRegions commitTables ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hrcReg := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hrcR
  have hrcl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
    rfl
  have hrc1 : BytesAt st1.data.dmem ProverAsm.Statement.TranscriptTier.rcAddr
      ProverAsm.Statement.Keccak.rcBytes := fun i hi => by
    rw [hsame _ fun hl => slotW_not h hS8 (.inr (List.mem_append_right _ (List.mem_singleton_self _)))
      (inRange_add _ (n := 192) (by omega) (by omega))
      (slotW_of_inLim hF.1 hF.2.1 h0 (by decide) hl)]
    exact h.2.2.2.2.2.2.2.2.1 i hi
  have hpre : NewPre rt Sr σ0 (2 ^ codeLogOf m0) (rowWordsOf (nLanesOf m0)) (nLanesOf m0) 64 st1.data := by
    refine ⟨Fragment.callee_rtPre h.2.2.2.1 hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 fun _ h => .inl h,
      hm.df.trans h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
    · rw [hrsp, Fragment.fragBase_toNat hF.1]
      have := h.2.1
      have := hF.1
      omega
    · rw [hrdi]
      exact fun i hi => hk1 _ (hF.2.2.1.shift (o := 1344) (n' := 328) (by decide) i hi)
    · intro t ht
      simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht
      subst ht
      have hoff := hrcReg.1.callee hstk hSr hrsp
      refine ⟨hrc1, ⟨fun i hi => (hrc1 i hi).symm ▸ rfl, by rw [hrcl]; exact hoff.1, by rw [hrcl]; exact hoff.2⟩,
        ?_⟩
      rw [show ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel = 1 by decide, Nat.mod_one]
    · rw [hrdi]
      show Regions σ0 st1.data Sr [(frameAt m0 1344, 328),
        (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.Keccak.rcBytes.length)]
      rw [hrcl]
      refine regions_slot h hSr (fun _ h => .inl h) hrsp (List.mem_map.mpr ⟨(1344, 328), by decide, rfl⟩)
        (by decide) (by decide) (List.singleton_sublist.mpr (List.mem_append_right _ (List.mem_singleton_self _)))
        (fun r hr => ?_) fun r hr => by rw [List.mem_singleton.mp hr]; exact Nat.succ_pos _
      rw [List.mem_singleton.mp hr]
      exact fun i hi => by rw [h.2.2.2.2.2.2.2.2.1 i (by rw [hrcl]; exact hi)]; rfl
||||||| 175ba8252f (Merge commit 'cc1355454a' into prover-fv/a-commitasm)
      have hslot : ∀ x, InRange (frameAt m0 1344) 328 x → Fragment.InFrag m0 2888 x := fun x hx =>
        hF.inFrag_slot (o := 1344) (n := 328) (by decide) hx
      refine ⟨fun r hr => ?_, List.pairwise_pair.mpr ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hF.offStack hstk hSr hrsp (o := 1344) (n := 328) (by decide) (by decide),
            fun i hi => (hF.byte (hslot _ (inRange_add _ hi (by decide)))).1, GotApart.sub hgot hslot⟩
        · exact ⟨hrcReg.1.callee hstk hSr hrsp, hrcReg.2.1, hrcReg.2.2⟩
      · have hmemF : (frameAt m0 1344, 328) ∈ proveCommitLoc.frame m0 :=
          List.mem_map.mpr ⟨(1344, 328), by decide, rfl⟩
        exact Fragment.apart_of_disjoint (show 0 < 328 by decide) (show 0 < 192 by decide)
          (hF.offStack hstk hSr hrsp (o := 1344) (n := 328) (by decide) (by decide)).1 hrcReg.1.1
          fun p h1 h2 => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p ⟨_, hmemF, h1⟩ ⟨_, hrcR, h2⟩
    · exact (leavesS_eval (env := c0.envAt k (startG m0) m0) h22 h25 hL hN) ▸ congrArg BitVec.toNat (hregs _ _ rsi)
    · rw [show reg st1.data .rdx = _ from hregs _ _ rdx]
      exact rowS_eval h24 h25 hL (by unfold codeLogOf at hN; omega) hnl64
    · rw [show reg st1.data .rcx = _ from hregs _ _ rcx]
      exact lanesS_eval h24 h25 hL (by unfold codeLogOf at hN; omega)
    · rw [show reg st1.data .r8 = _ from hregs _ _ r8]
      rfl
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _)) (by decide)
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hnl64) (by decide)
  have hown : ∀ a, σ0.own a → OutK S σ0 pool wp T sc m0 a ∨ Unm m0 a := fun a ha => .inl (outK_own h hS8 ha)
  refine At2.callS (σ := σN) (res := []) (resM := []) (p := 5) (lim := limN) (clim := [(0, 1352, 1680)])
    (cp := []) (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    hA hm ⟨hpc, hret⟩ (hnew σ0 _ _ _ _) hpre rfl hok fun st2 hq => ?_
  obtain ⟨σ', np, up, ups, hpost, hng, hkl, hdf2, hbuild, hfresh⟩ := hq
  rw [hrdi] at hbuild hfresh
  refine ⟨CallEff.of_rtpost_in hpost hk1 hown
      (fun a ha => .inl (outK_below h hS8 (Fragment.callee_scratch hstk hSr hrsp ha).1))
      (fun a ha => ?_) (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cN] at hq,
    fun q hq => by simp [cN] at hq, fun a ha => .inl (covered_all (gC_gok σN [] [] _ st2.data) hcov
      (ha.resolve_right fun h => h)),
    hdf2, ⟨fun j h1 h2 => ?_, ?_, ?_, ?_⟩, σ', hrt1.post hk1 hpost hng hkl, np, up, ups, hbuild,
    fun r hr hn => freshK_of_fresh h.2.2.2.1.2.2.1 hk1 (fun _ h => .inl h) (hfresh r hr hn) hn⟩
  · -- the builder's 328 bytes are the range `(0, 1352, 1680)` of the frame region
    rw [hrdi] at ha
    have hnw : NoWrap (frameAt m0 1344) 328 :=
      (hF.offStack hstk hSr hrsp (o := 1344) (n := 328) (by decide) (by decide)).1
    have hfa : (frameAt m0 1344).toNat = (Fragment.fragBase m0).toNat + 1352 := by
      show (rspOf m0 + BitVec.ofNat 64 (1352 - 8)).toNat = _
      rw [← Fragment.fragBase_add m0 (j := 1352) (by omega)]
      have : NoWrap (Fragment.fragBase m0) 2896 := hF.noWrap
      unfold NoWrap at this
      exact toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff hnw, hfa] at ha
    exact ⟨_, List.mem_singleton_self _, _, _, h0, by simp only; omega, by simp only; omega⟩
  · have hkp := keep_callee h hSr (σ := σ0) (fun _ h => .inl h) hrsp
      ⟨(b, n), List.mem_of_getElem? hr, inRange_add b hi (by have := hA.wf.noWrap r b n hr; omega)⟩
    exact fun hh => hh.elim hkp.1 hkp.2
  · -- the live-ins: `σN` sets only the ghosts 29 to 33
    interval_cases j <;> rfl
  · show logS.eval (c0.envAt k (startG m0) m0) = _
    exact logS_eval h22 h25 hL
  · show lanesS.eval (c0.envAt k (startG m0) m0) = _
    apply BitVec.eq_of_toNat_eq
    rw [lanesS_eval h24 h25 hL (by unfold codeLogOf at hN; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnl64 (by decide))]
  · show rowS.eval (c0.envAt k (startG m0) m0) = _
    apply BitVec.eq_of_toNat_eq
    rw [rowS_eval h24 h25 hL (by unfold codeLogOf at hN; omega) hnl64, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (show rowWordsOf (nLanesOf m0) ≤ 64 from Nat.min_le_right _ _) (by decide : 64 < 2 ^ 64))]

end

end

end ProverAsm.Commit.X64.Keep
