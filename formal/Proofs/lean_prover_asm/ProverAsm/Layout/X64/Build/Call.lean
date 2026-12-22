module

public import ProverAsm.Layout.X64.Build.Start
public import ProverAsm.Commit.X64.Keep.Call
public import Elf.X64.Sym.Cfg.Rt

/-!
# The build fragment's calls into the runtime, once for all its cuts

The steps from a cut of the fragment (entered from `m0` with `fsz = 8`, region 0 the frame) through a walk to a
call share their arguments. The runtime along the fragment is `Keep.RtK` (its invariant, owning only what it owned
at `m0` or what was not data memory then).

- `rtK_start`: the runtime along the fragment at its start;
- `b_callee`: a byte of the start's regions (`buildRegions`) is off a callee's footprint;
- `RtK.walkB`: a walk that writes only frame bytes keeps the runtime along the fragment;
- `call_effB`: a call into the runtime entered at the frame's base, whose gift lies in the callee's ranges, is a
  `CallEff` with the fragment's outer memory `OutB`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (RtK unm_of_kept)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The runtime along the fragment at its start.** -/
theorem rtK_start (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) :
    RtK rt σ0 T sc m0 σ0 m0 :=
  ⟨h.rtPre.2.1, h.rtPre.2.2.1, h.rtPre.2.2.2.2.1, fun _ h => .inl h, fun _ hb _ => hb⟩

/-- **The start's regions are off a callee's footprint**: none of the runtime's at a state `σ` that owns only what
the start's owned or what was not data memory then, nor a callee's stack (entered at the frame's base with
`Sr + 8 ≤ S`). -/
theorem b_callee (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} (hσ : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {p : BitVec 64} (hp : InRegions (buildRegions (tb + dtpoff) m0) p) :
    ¬ σ.own p ∧ ¬ scratch d Sr p := by
  obtain ⟨hno, hsome, hbel⟩ := b_off h (by omega) hp
  refine ⟨fun ho => ?_, fun hs => hbel (Fragment.callee_scratch h.rtPre.1 hSr hd hs).1⟩
  rcases hσ p ho with h' | h'
  · exact hno h'
  · unfold Unm at h'
    rw [Option.isNone_iff_eq_none.mp h'] at hsome
    cases hsome

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tb tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **A walk that writes only frame bytes keeps the runtime along the fragment.** -/
theorem RtK.walkB (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) {σ : RtState}
    (hrt : RtK rt σ0 T sc m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    (hw : writesWithin S' lim = true) : RtK rt σ0 T sc m0 σ st1.data := by
  have hF := h.frame
  refine hrt.frame (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun p hp => ?_
  have hf := Fragment.inFrag_of_inLim (Fragment.region0 hA hrs st.data) hF.noWrap hlim hp
  exact ⟨hF.not_own h.rtPre.1 hS (X := fun _ => False) (fun _ h => h.elim)
      (fun p h => (hrt.2.2.2.1 p h).elim .inl fun u => .inr (.inl u)) hf,
    fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hf)⟩

/-- **A call into the runtime from the fragment** entered at the frame's base with `Sr + 8 ≤ S` bytes, every byte
of the cut's regions one of the start's, the runtime at `σ` owning only what the start's owned or what was not
data memory then, its gift `G` in the callee's ranges `clim`: its `RtPost` is a `CallEff` with the fragment's outer
memory. -/
theorem call_effB (h : BuildPre rt S σ0 T pool wp cell tb tlsIndex dtpoff sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hA : At2 k m0 8 (OutB S σ0 pool wp T sc (tb + dtpoff) m0) H A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (buildRegions (tb + dtpoff) m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    {σ σ' : RtState} (hσ : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p) {G : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (hG : ∀ p, G p → InLim (A.envAt k g st.data) clim p) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutB S σ0 pool wp T sc (tb + dtpoff) m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 := by
  have hS8 : 8 ≤ S := by omega
  exact CallEff.of_rtpost_in hpost (hA.kept.trans (hm.kept_ro hA.wf))
    (fun q hq => (hσ q hq).imp_left (outB_own h hS8))
    (fun q hq => .inl (outB_below h hS8 (Fragment.callee_scratch h.rtPre.1 hSr hrsp hq).1)) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi => by
      have hk := b_callee h hSr hσ hrsp (hreg r b n hr i hi)
      exact fun hh => hh.elim hk.1 hk.2

/-- **A byte of S1's cuts' regions** (the frame, `buildReads`, the GOT slots, `IN_TASK`'s byte, over the start's
ghosts 17 to 20 and 56) is one of the start's. -/
theorem s1_region (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs = rs1) (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + dtpoff) m0 18 ∧ g 19 = startG (tb + dtpoff) m0 19 ∧ g 56 = tb + dtpoff) {r : Nat}
    {b : BitVec 64} {n : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (buildRegions (tb + dtpoff) m0) (b + BitVec.ofNat 64 i) := by
  have hnw := hA.wf.noWrap r b n hr
  have hb := ProverAsm.Commit.X64.Keep.base_of_get hr
  have hr' := hr
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hrs] at hr'
  have key : (b, n) ∈ buildRegions (tb + dtpoff) m0 := by
    match r, hr' with
    | 0, hr' =>
      cases hr'
      rw [← hb, ProverAsm.Commit.X64.Keep.base0 hA (by rw [hrs]; rfl)]
      exact List.mem_cons_self
    | 1, hr' =>
      cases hr'
      rw [hg.1]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    | 2, hr' =>
      cases hr'
      rw [hg.2.1]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | 3, hr' =>
      cases hr'
      rw [← hb, hA.m.labels (gotLabel "malloc") 3 (by show A.labels.lookup (gotLabel "malloc") = some 3; rw [hl]; rfl)]
      simp [buildRegions, gotAddr]
    | 4, hr' =>
      cases hr'
      rw [hg.2.2]
      simp [buildRegions]
    | 5, hr' =>
      cases hr'
      rw [← hb, hA.m.labels (gotLabel "free") 5 (by show A.labels.lookup (gotLabel "free") = some 5; rw [hl]; rfl)]
      simp [buildRegions, gotAddr, gotS1]
    | 6, hr' =>
      cases hr'
      rw [← hb, hA.m.labels (gotLabel "syscall") 6
        (by show A.labels.lookup (gotLabel "syscall") = some 6; rw [hl]; rfl)]
      simp [buildRegions, gotAddr, gotS1]
    | 7, hr' =>
      cases hr'
      rw [← hb, hA.m.labels (gotLabel "memset") 7
        (by show A.labels.lookup (gotLabel "memset") = some 7; rw [hl]; rfl)]
      simp [buildRegions, gotAddr, gotS1]
    | 8, hr' =>
      cases hr'
      rw [← hb, hA.m.labels (gotLabel "memcpy") 8
        (by show A.labels.lookup (gotLabel "memcpy") = some 8; rw [hl]; rfl)]
      simp [buildRegions, gotAddr, gotS1]
    | _ + 9, hr' => cases hr'
  exact ⟨(b, n), key, ProverAsm.Commit.X64.Keep.inRange_add b hi (by omega)⟩

end

end

end ProverAsm.Layout.X64.Build
