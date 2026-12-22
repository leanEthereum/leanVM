module

public import ProverAsm.Layout.X64.Frag.Kit
public import ProverAsm.Layout.X64.Frag.Walks
public import ProverAsm.Runtime.LibcWitness.Bcmp
public meta import ProverAsm.Layout.X64.Frag.Walks

/-!
# The `layout_of` fragment from its start to `layout_of`'s return (`c0` to `cL`)

At `c0` the state is the start `m0` (`P0`). The walk `w0` reaches the call of `panic_fmt` (a length that is not a
power of two, `stop_site`) or `layout_of`'s call (`start_call`): there the lengths are powers of two, their
`tzcnt` their `log2` (`log2_of_popcnt`), the row counts copied to `480(%rsp)`, and `LayoutOfPre` holds: the
runtime as at the start (the walk writes only frame slots), the `Layout`'s slot and the row counts' array off the
callee's stack. After `layout_of` the cut is `cL` with `PL`: the lengths, the ghosts, the runtime after the call
owning nothing new but what was unmapped and the `Layout`'s slot, its blocks handed out from the start, and the
model's layout at `2432(%rsp)` (`LayoutIn`).
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Commit.X64.Keep (inRange_add word_wordAt unm_of_kept)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The facts at `cL`: both lengths powers of two; ghost 21 the program's length's `log2`, 23 the length, 18 to
20 the regions' bases as at the start; the runtime after `layout_of` at some `σ'`, keeping every live block, owning
only what it owned at `m0`, what was not data memory then, or the `Layout`'s slot; the blocks `bs` it handed out
fresh since `m0`; the model's layout at `2432(%rsp)` in the `Layout`'s 208 bytes and `bs` (`LayoutIn`). -/
def PL (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  proveLayoutOfLoc.progLen m0 = 2 ^ (proveLayoutOfLoc.progLen m0).log2 ∧
    proveLayoutOfLoc.memLen m0 = 2 ^ (proveLayoutOfLoc.memLen m0).log2 ∧
    g 21 = BitVec.ofNat 64 (proveLayoutOfLoc.progLen m0).log2 ∧
    g 23 = BitVec.ofNat 64 (proveLayoutOfLoc.progLen m0) ∧
    g 18 = startG m0 18 ∧ g 19 = startG m0 19 ∧ g 20 = startG m0 20 ∧
    ∃ σ' bs, RtAt rt σ' d.dmem ∧ KeepsLive σ0 σ' ∧
      (∀ p, σ'.own p → σ0.own p ∨ Unm m0 p ∨ InRange (proveLayoutOfLoc.layout m0) 208 p) ∧
      (∀ b ∈ bs, Fresh S σ0 σ' m0 d b.1 b.2) ∧
      LayoutIn d.dmem (proveLayoutOfLoc.layout m0) bs (proveLayoutOfLoc.layoutRs m0)

end

section
variable [Host] {k : Nat}

/-- **The stop call** (1266): from a state there whose 8 bytes below RSP are data memory, the run is at a stop. -/
theorem stop_site (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1266))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st :=
  stop_call hp wStop (fun lf hlf => by
    simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **A leaf at the stop call**, RSP 8 into the frame region. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 8 Out H A P g st)
    (hrs : A.rs[0]? = some (17, 2888 + 8)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hpc : st'.pc = Host.addrOf (k + 1266)) :
    Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (Fragment.region0 (size := 2888) hA hrs st.data) (by decide) hm hrsp (fun _ => stop_site hp) hpc

variable {rt : Runtime} {S Sl : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches}
  {m0 : MachineData}

/-- **From the start to `layout_of`'s return**: from `c0`, `layout_of`'s contract (with `Sl + 8 ≤ S` bytes of
stack) returns at `cL` with `PL`, or the run stops. -/
theorem start_call (hp : Placed code k) (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0)
    (hSl : Sl + 8 ≤ S) (hlo : LayoutOfSpec rt Sl) {st : MachineState}
    (hA : At2 k m0 8 (OutL S σ0 m0) (fun _ _ => False) c0 (P0 m0) (startG m0) st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g, At2 k m0 8 (OutL S σ0 m0) (fun _ _ => False) cL
      (PL rt S σ0 m0) g st2) ∨ AtStop st2) st := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  have hS8 : 8 ≤ S := by omega
  have hF := h.2.2.1
  have hRt := h.2.2.2.1
  have hstk : StackOk m0 S := hRt.1
  have hrs0 : c0.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 : (c0.envAt k (startG m0) m0).regions[0]? = some (Fragment.fragBase m0, 2888 + 8) :=
    Fragment.region0 hA hrs0 m0
  refine At2.walk (cuts := cuts) (jt := jt) hp hA w0 ⟨trivial, trivial, rfl, trivial⟩ ?_
  obtain ⟨r0, r1⟩ := w0_stops
  refine ⟨fun s h => (stop_leaf hp hA hrs0 h.1 r0 h.2.2).mono fun _ h => .inr h,
    fun s h => (stop_leaf hp hA hrs0 h.1 r1 h.2.2).mono fun _ h => .inr h, fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, ⟨hcm, hcp, -⟩, hpc, hret⟩ := hl
  -- the environment at the start: the regions, the lengths
  set env := c0.envAt k (startG m0) m0 with henv
  have hr1 : env.regions[1]? = some (off (reg m0 .rsi) 16, 8) := by rw [henv, c0_env_regions]; rfl
  have hr2 : env.regions[2]? = some (execReads m0) := by rw [henv, c0_env_regions]; rfl
  have hmem0 : env.mem0 = m0.dmem := rfl
  have hrm := h.2.2.2.2.1
  have hmapP : Mapped m0.dmem (off (reg m0 .rsi) 16) 8 := hrm _ List.mem_cons_self
  have hmapE : Mapped m0.dmem (execReads m0).1 224 := hrm _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hload : ∀ (r : Nat) (b : BitVec 64) (n o : Nat), env.regions[r]? = some (b, n) → o + 8 ≤ n →
      Mapped m0.dmem b n → env.load r o 8 = BitVec.ofNat 64 (wordOf m0.dmem (b + BitVec.ofNat 64 o) 8) :=
    fun r b n o hr ho hmp => ProverAsm.Commit.X64.Finish.load_of_wordAt (by
      rw [Env.base_eq hr, hmem0]; exact ⟨hmp.shift (o := o) (n' := 8) ho, rfl⟩)
  have hprog : env.load 1 0 8 = BitVec.ofNat 64 (proveLayoutOfLoc.progLen m0) := by
    rw [hload 1 _ 8 0 hr1 (by decide) hmapP, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hmemL : env.load 2 0 8 = BitVec.ofNat 64 (proveLayoutOfLoc.memLen m0) := by
    rw [hload 2 _ 224 0 hr2 (by decide) hmapE, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hpl : proveLayoutOfLoc.progLen m0 < 2 ^ 64 := ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  have hml : proveLayoutOfLoc.memLen m0 < 2 ^ 64 := ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  -- the lengths are powers of two, their `tzcnt` their `log2`
  have hpp : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (proveLayoutOfLoc.progLen m0)))
      (BitVec.ofNat 64 1) = true := by
    rw [← hprog]; simpa [SBool.eval, Sym.eval] using hcp
  have hpm : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (proveLayoutOfLoc.memLen m0)))
      (BitVec.ofNat 64 1) = true := by
    rw [← hmemL]; simpa [SBool.eval, Sym.eval] using hcm
  obtain ⟨hpow, hctz⟩ := log2_of_popcnt hpp
  obtain ⟨hmow, hctzm⟩ := log2_of_popcnt hpm
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl] at hpow hctz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml] at hmow hctzm
  have hlg : (proveLayoutOfLoc.progLen m0).log2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.log2_le_self _) hpl
  have hlgm : (proveLayoutOfLoc.memLen m0).log2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.log2_le_self _) hml
  -- the walk wrote only frame slots: the runtime is as at the start
  obtain ⟨rdi, rsi, rdx, rcx, rsp⟩ := w0_call_regs
  obtain ⟨hok, hcov, hwr⟩ := w0_call_ok
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrsp : rspOf st1.data = Fragment.fragBase m0 :=
    ProverAsm.Commit.X64.Keep.rsp_frag hA hrs0 hm rsp
  have hrdi : reg st1.data .rdi = frameAt m0 2432 :=
    ProverAsm.Commit.X64.Keep.reg_frame hA hrs0 hm rdi rfl
  have hrcx : reg st1.data .rcx = frameAt m0 480 :=
    ProverAsm.Commit.X64.Keep.reg_frame hA hrs0 hm rcx rfl
  have hsame : SameOutside m0.dmem st1.data.dmem (InLim env limL) := hm.sameOutside_within hA.wf hwr
  have hfr : ∀ a, InLim env limL a → Fragment.InFrag m0 2888 a := fun a ha =>
    Fragment.inFrag_of_inLim h0 hF.noWrap (by decide) ha
  have hinv1 : rt.Inv σ0 st1.data.dmem :=
    rt.inv_frame σ0 _ _ hRt.2.1 fun p hp => hsame p fun hl => (hF.byte (hfr p hl)).1 hp
  have hla1 : LiveApart σ0 st1.data.dmem := LibcWitness.LiveApart.kept hRt.2.2.1 hk1
  have hgot1 : GotSlots σ0 st1.data.dmem := LibcWitness.GotSlots.frame hRt.2.2.2.2.1
    fun l hl i hi => hsame _ fun hl' => hF.gotApart l hl i hi (hfr _ hl')
  -- the row counts at `480(%rsp)`
  have hrows : Words6At st1.data.dmem (frameAt m0 480) (proveLayoutOfLoc.rows m0) := by
    intro i hi
    have hb := ProverAsm.Bus.X64.Coarsen.word_at hm h0 (off := 488 + 8 * i) (by omega)
      fun t ht => w0_rows i hi t ht
    have hv : (rowS i).eval env = BitVec.ofNat 64 (wordOf m0.dmem (rowCountAt m0 i) 8) := by
      show env.load 2 (56 + 32 * i) 8 = _
      rw [hload 2 _ 224 (56 + 32 * i) hr2 (by omega) hmapE]
      congr 2
      show off (execAt m0) 24 + BitVec.ofNat 64 (56 + 32 * i) = off (execAt m0) (80 + 32 * i)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [hv] at hb
    have hu := ProverAsm.Bus.X64.Coarsen.usizeAt_of_bytes hb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Runtime.LibcWitness.wordOf_lt _ _)] at hu
    have ha : Fragment.fragBase m0 + BitVec.ofNat 64 (488 + 8 * i) = off (frameAt m0 480) (8 * i) := by
      rw [Fragment.fragBase_add m0 (by omega), show 488 + 8 * i - 8 = 480 + 8 * i by omega]
      show _ = rspOf m0 + BitVec.ofNat 64 480 + BitVec.ofNat 64 (8 * i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha] at hu
    simpa [proveLayoutOfLoc] using hu
  -- `layout_of`'s precondition
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hslot : ∀ o n, 0 < n → o + n ≤ 2888 → (∀ i < n, ¬ σ0.own (off (frameAt m0 o) i)) ∧
      GotApart (frameAt m0 o) n := fun o n hn hon =>
    ⟨fun i hi => (hF.byte (hF.inFrag_slot hon (inRange_add _ hi (by omega)))).1,
      ProverAsm.Commit.X64.Keep.GotApart.sub hF.gotApart fun x hx => hF.inFrag_slot hon hx⟩
  have hpre : LayoutOfPre rt Sl σ0 (proveLayoutOfLoc.progLen m0).log2 (proveLayoutOfLoc.memLen m0).log2
      (proveLayoutOfLoc.rows m0) st1.data := by
    have hrt1 := Fragment.callee_rtPre hRt hSl hrsp hk1 hinv1 hla1 hgot1 fun _ h => .inl h
    obtain ⟨-, -, -, -, -, -, -, -, hbp, hbm, hbr⟩ := h
    refine ⟨hrt1, ?_, ?_, ?_, ?_, ?_, layoutOfGot_of hrt1 fun a ha => ?_, hbp, hbm, hbr⟩
    · rw [hrdi]
      exact fun i hi => hk1 _ (hF.2.2.1.shift (o := 2432) (n' := 208) (by decide) i hi)
    · rw [show reg st1.data .rsi = _ from hm.regs _ _ rsi]
      show (UnOp.apply .ctz .W64 (env.load 1 0 8)).toNat = _
      rw [hprog, hctz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlg]
    · rw [show reg st1.data .rdx = _ from hm.regs _ _ rdx]
      show (UnOp.apply .ctz .W64 (env.load 2 0 8)).toNat = _
      rw [hmemL, hctzm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlgm]
    · rw [hrcx]; exact hrows
    · rw [hrdi, hrcx]
      have hL := hslot 2432 208 (by decide) (by decide)
      have hR := hslot 480 48 (by decide) (by decide)
      unfold Regions
      refine ⟨?_, List.pairwise_pair.mpr ?_⟩
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hF.offStack hstk hSl hrsp (o := 2432) (n := 208) (by decide) (by decide), hL⟩
        · exact ⟨hF.offStack hstk hSl hrsp (o := 480) (n := 48) (by decide) (by decide), hR⟩
      · show Apart (rspOf m0 + BitVec.ofNat 64 2432) 208 (rspOf m0 + BitVec.ofNat 64 480) 48
        unfold Apart
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
    · rw [hrdi, hrcx] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨(hF.offStack hstk hSl hrsp (o := 2432) (n := 208) (by decide) (by decide)).1,
          (hslot 2432 208 (by decide) (by decide)).2⟩
      · exact ⟨(hF.offStack hstk hSl hrsp (o := 480) (n := 48) (by decide) (by decide)).1,
          (hslot 480 48 (by decide) (by decide)).2⟩
  -- the call
  refine (At2.callS (σ := σL) (res := []) (resM := []) (p := 4) (lim := limL) (clim := [(0, 2440, 2648)])
    (cp := []) (Rc := fun a => σ0.own a ∨ scratch st1.data Sl a ∨ (st1.data.dmem.get? a).isNone)
    (H' := fun _ _ => False) (P' := PL rt S σ0 m0)
    hA hm ⟨hpc, hret⟩ (hlo σ0 _ _ _) hpre rfl hok fun st2 hq => ?_).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
  obtain ⟨σ', bs, hpost, hkl, hfresh, hin⟩ := hq
  rw [hrdi] at hpost hin
  refine ⟨CallEff.of_rtpost_in hpost hk1 (fun a ha => .inl (outL_own h hS8 ha))
      (fun a ha => .inl (outL_below h hS8 (Fragment.callee_scratch hstk hSl hrsp ha).1))
      (fun a ha => ?_) (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cL] at hq,
    fun q hq => by simp [cL] at hq, fun a ha => .inl (covered_all (gC_gok σL [] [] _ st2.data) hcov
      (ha.resolve_right fun h => h)),
    ?_⟩
  · -- the `Layout`'s 208 bytes are the range `(0, 2440, 2648)` of the frame region
    have hfa : (frameAt m0 2432).toNat = (Fragment.fragBase m0).toNat + 2440 := by
      have hfb := Fragment.fragBase_toNat (m := m0) hF.1
      have h1 : (frameAt m0 2432).toNat = (rspOf m0).toNat + 2432 := toNat_add_ofNat _ _ (by omega)
      have := hF.1
      omega
    have hfb := Fragment.fragBase_toNat (m := m0) hF.1
    have h8 := hF.1
    rw [inRange_iff (by rw [hfa]; omega), hfa] at ha
    exact ⟨_, List.mem_singleton_self _, _, _, h0, by simp only; omega, by simp only; omega⟩
  · have hnw := hA.wf.noWrap r b n hr
    have hk := lf_off h hS8 ⟨(b, n), by rw [← c0_env_regions m0 m0 k]; exact List.mem_of_getElem? hr,
      inRange_add b hi (by omega)⟩
    exact fun hh => hh.elim hk.1 fun hs => hk.2.2 (Fragment.callee_scratch hstk hSl hrsp hs).1
  · -- the facts at `cL`
    refine ⟨hpow, hmow, ?_, hprog, rfl, rfl, rfl, σ', bs, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, hkl,
      fun p hp => ?_, fun b hb => ?_, hin⟩
    · show UnOp.apply .ctz .W64 (env.load 1 0 8) = _
      rw [hprog, hctz]
    · rcases hpost.2.2.2.2.1 p hp with ho | hu | hg
      · exact .inl ho
      · exact .inr (.inl (unm_of_kept hk1 hu))
      · exact .inr (.inr hg)
    · obtain ⟨⟨hmb, hnw, hby⟩, hlv, hnlv⟩ := hfresh b hb
      refine ⟨⟨hmb, hnw, fun i hi => ⟨?_, (hby i hi).2.1, fun hs => ?_⟩⟩, hlv, hnlv⟩
      · rcases (hby i hi).1 with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl (unm_of_kept hk1 h1))
        · exact h1.elim
      · rcases (hby i hi).1 with h1 | h1 | h1
        · exact hRt.2.2.2.1 _ hs h1
        · have := scratchRet_mapped hstk hs
          rw [Option.isNone_iff_eq_none.mp (unm_of_kept hk1 h1)] at this
          cases this
        · exact h1

end

end

end ProverAsm.Layout.X64.Frag
