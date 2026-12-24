module

public import ProverAsm.Layout.X64.Build.Start
public import ProverAsm.Commit.X64.Keep.Call
public import Elf.X64.Sym.Cfg.Rt

/-!
# The build fragment's calls into the runtime, once for all its cuts

The steps from a cut of the fragment (entered from `m0` with `fsz = 8`, region 0 the frame) through a walk to a
call share their arguments. The runtime along the fragment is `RtB` (its invariant, owning only what it owned
at `m0` or what was not data memory then). `RunB` (Pool) carries the pool's bytes and the live blocks beside it.

- `RtB`, `RtB.frame`, `RtB.post`: the runtime along the fragment, across writes and across a call;
- `rtK_start`: the runtime along the fragment at its start;
- `b_callee`: a byte of the start's regions (`buildRegions`) is off a callee's footprint;
- `RtB.walkB`: a walk that writes only frame bytes keeps the runtime along the fragment;
- `call_effB`: a call into the runtime entered at the frame's base, whose gift lies in the callee's ranges, is a
  `CallEff` with the fragment's outer memory `OutB`;
- `freshK_of_handed`: a block an allocator handed out is one along the fragment;
- `aligned_at`: the frame's aligned slots at the cut after an edge;
- `writes_of_callOk2`: a call leaf's checked writes.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (unm_of_kept)
open ProverAsm.Statement.Build.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime along the fragment** at `σ` in `d`: its invariant, its live blocks apart and mapped, its GOT
slots; it owns only what it owned at `m0` or what was not data memory then, and keeps every live block of `m0`
but the `T` workers' scratches' lines. -/
def RtB (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a) ∧
    ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∈ σ.live

/-- **The runtime along the fragment across memory writes** `W` that miss its memory and its GOT slots. -/
theorem RtB.frame {rt : Runtime} {σ0 σ : RtState} {T : Nat} {sc : Scratches} {m0 d d' : MachineData}
    (h : RtB rt σ0 T sc m0 σ d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) :
    RtB rt σ0 T sc m0 σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun p hp => hs p fun hw => (hW p hw).1 hp, LibcWitness.LiveApart.kept h.2.1 hk,
    LibcWitness.GotSlots.frame h.2.2.1 fun l hl i hi => hs _ fun hw => (hW _ hw).2 l hl i hi rfl, h.2.2.2⟩

/-- **The runtime after a call** that gives it nothing (`NoGift`), from the runtime along the fragment: its
`RtPost` with memory kept since the start. -/
theorem RtB.post {rt : Runtime} {σ0 σ σ' : RtState} {T : Nat} {sc : Scratches} {m0 d1 d2 : MachineData}
    {Sr : Nat} {G : BitVec 64 → Prop} (h : RtB rt σ0 T sc m0 σ d1) (hk : Kept m0.dmem d1.dmem)
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hng : NoGift σ σ' d1) (hkl : KeepsLive σ σ') :
    RtB rt σ0 T sc m0 σ' d2 :=
  ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => (hng a ha).elim (h.2.2.2.1 a)
    fun hn => .inr (unm_of_kept hk hn), fun b hb hn => hkl b (h.2.2.2.2 b hb hn)⟩

variable {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The runtime along the fragment at its start.** -/
theorem rtK_start (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    RtB rt σ0 T sc m0 σ0 m0 :=
  ⟨h.rtPre.2.1, h.rtPre.2.2.1, h.rtPre.2.2.2.2.1, fun _ h => .inl h, fun _ hb _ => hb⟩

/-- **The start's regions are off a callee's footprint**: none of the runtime's at a state `σ` that owns only what
the start's owned or what was not data memory then, nor a callee's stack (entered at the frame's base with
`Sr + 8 ≤ S`). -/
theorem b_callee (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} (hσ : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {p : BitVec 64} (hp : InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) p) :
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
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **The frame's aligned slots at the cut `B` after an edge** from a cut of the fragment, `B`'s region 0 the frame
and its facts `frameAligned`, the ghost 17 kept. -/
theorem aligned_at (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out H A P g st) {B : Cut2} (hrs : B.rs[0]? = some (17, 2896)) (hb : B.bounds = frameAligned)
    {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  rw [hb]
  refine frameAligned_ok h.frame.1 h.frame.2.1 h.2.1 ?_
  show (B.regions g')[0]? = _
  rw [Cut.regions_get, hrs, Option.map_some, h17, Fragment.base17 hA]

omit [Host] in
/-- A call leaf's check bounds its writes. -/
theorem writes_of_callOk2 {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {B : Cut2} {p : Nat} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S' lim clim cp = true) : writesWithin S' lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- **A walk that writes only frame bytes keeps the runtime along the fragment.** -/
theorem RtB.walkB (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) {σ : RtState}
    (hrt : RtB rt σ0 T sc m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    (hw : writesWithin S' lim = true) : RtB rt σ0 T sc m0 σ st1.data := by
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
theorem call_effB (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hA : At2 k m0 8 (OutB S σ0 pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) H A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    {σ σ' : RtState} (hσ : ∀ p, σ.own p → σ0.own p ∨ Unm m0 p) {G : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (hG : ∀ p, G p → InLim (A.envAt k g st.data) clim p) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutB S σ0 pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 := by
  have hS8 : 8 ≤ S := by omega
  exact CallEff.of_rtpost_in hpost (hA.kept.trans (hm.kept_ro hA.wf))
    (fun q hq => (hσ q hq).imp_left (outB_own h hS8))
    (fun q hq => .inl (outB_below h hS8 (Fragment.callee_scratch h.rtPre.1 hSr hrsp hq).1)) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi => by
      have hk := b_callee h hSr hσ hrsp (hreg r b n hr i hi)
      exact fun hh => hh.elim hk.1 hk.2

omit [Host] in
/-- **A block an allocator handed out along the fragment**: `Handed` from a runtime state that owns only what the
start's owned or what was not data memory then, live after the call, of some bytes. -/
theorem freshK_of_handed {σ σ' : RtState} {d1 d2 : MachineData} {Sr : Nat} {p : BitVec 64} {n : Nat}
    (hla0 : LiveApart σ0 m0.dmem) (hk : Kept m0.dmem d1.dmem) (hσ : ∀ q, σ.own q → σ0.own q ∨ Unm m0 q)
    (hH : Handed Sr σ σ' (fun _ => False) d1 d2 p n) (hl : (p, n) ∈ σ'.live) (hn : 0 < n) :
    ProverAsm.Commit.X64.Keep.FreshK σ0 σ' m0 (p, n) d2 := by
  have hby : ∀ i < n, σ0.own (p + BitVec.ofNat 64 i) ∨ Unm m0 (p + BitVec.ofNat 64 i) := fun i hi => by
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hσ _ h
    · exact .inr (unm_of_kept hk h)
    · exact h.elim
  refine ⟨hl, fun h0 => ?_, hH.1, hH.2.1, hby⟩
  rcases hby 0 hn with h | h
  · exact hla0.1 _ h0 0 hn h
  · have := (hla0.2.2 _ h0).1 0 hn
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A region of `labR` at its label is one of the start's. -/
theorem lab_mem {it : BitVec 64} {m : MachineData} {q : Label × Nat × Nat} (hq : q ∈ labR) :
    ((Kraken.Labels.label! q.1).toBitVec, q.2.2) ∈ buildRegions it m :=
  List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun q : Label × Nat × Nat => (addrOf q.1, q.2.2)) hq))

/-- **A byte of S1's regions** (the frame, `buildReads`, the GOT slots, `IN_TASK`'s byte, over the start's ghosts
17 to 20 and 56 and R12's, `labR`'s at their labels), the first 19 of a cut's, is one of the start's. -/
theorem s1_regionOf (hA : At2 k m0 8 Out H A P g st) {rest : List (Nat × Nat)} (hrs : A.rs = rs1 ++ rest)
    (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧ g 56 = tb + addrOf inTaskDtpoffLabel) {r : Nat}
    (hr19 : r < 19) {b : BitVec 64} {n : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) := by
  have hnw := hA.wf.noWrap r b n hr
  have hb := ProverAsm.Commit.X64.Keep.base_of_get hr
  have hr' := hr
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hrs] at hr'
  have key : (b, n) ∈ buildRegions (tb + addrOf inTaskDtpoffLabel) m0 := by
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
    | 9, hr' =>
      cases hr'
      rw [← hb, hA.m.labels topologyLabel 9 (by show A.labels.lookup topologyLabel = some 9; rw [hl]; rfl)]
      exact lab_mem (q := (topologyLabel, 80, 20)) (by decide)
    | 10, hr' =>
      cases hr'
      rw [← hb, hA.m.labels poolLabel 10 (by show A.labels.lookup poolLabel = some 10; rw [hl]; rfl)]
      exact lab_mem (q := (poolLabel, 81, 12)) (by decide)
    | 11, hr' =>
      cases hr'
      rw [← hb, hA.m.labels globalPanicCountLabel 11
        (by show A.labels.lookup globalPanicCountLabel = some 11; rw [hl]; rfl)]
      exact lab_mem (q := (globalPanicCountLabel, 82, 8)) (by decide)
    | 12, hr' =>
      cases hr'
      rw [← hb, hA.m.labels globalColumnBasesLabel 12
        (by show A.labels.lookup globalColumnBasesLabel = some 12; rw [hl]; rfl)]
      exact lab_mem (q := (globalColumnBasesLabel, 76, 48)) (by decide)
    | 13, hr' =>
      cases hr'
      rw [← hb, hA.m.labels arithVtableLabel 13 (by show A.labels.lookup arithVtableLabel = some 13; rw [hl]; rfl)]
      exact lab_mem (q := (arithVtableLabel, 71, 56)) (by decide)
    | 14, hr' =>
      cases hr'
      rw [← hb, hA.m.labels setVtableLabel 14 (by show A.labels.lookup setVtableLabel = some 14; rw [hl]; rfl)]
      exact lab_mem (q := (setVtableLabel, 72, 56)) (by decide)
    | 15, hr' =>
      cases hr'
      rw [← hb, hA.m.labels derefVtableLabel 15 (by show A.labels.lookup derefVtableLabel = some 15; rw [hl]; rfl)]
      exact lab_mem (q := (derefVtableLabel, 73, 56)) (by decide)
    | 16, hr' =>
      cases hr'
      rw [← hb, hA.m.labels jumpVtableLabel 16 (by show A.labels.lookup jumpVtableLabel = some 16; rw [hl]; rfl)]
      exact lab_mem (q := (jumpVtableLabel, 74, 56)) (by decide)
    | 17, hr' =>
      cases hr'
      rw [← hb, hA.m.labels keccakVtableLabel 17 (by show A.labels.lookup keccakVtableLabel = some 17; rw [hl]; rfl)]
      exact lab_mem (q := (keccakVtableLabel, 75, 56)) (by decide)
    | 18, hr' =>
      cases hr'
      rw [hA.fixed.regs .r12]
      exact List.mem_append_right _ List.mem_cons_self
    | _ + 19, _ => omega
  exact ⟨(b, n), key, ProverAsm.Commit.X64.inRange_add b hi⟩

/-- **A byte of S1's cuts' regions** is one of the start's. -/
theorem s1_region (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs = rs1) (hl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧ g 56 = tb + addrOf inTaskDtpoffLabel) {r : Nat}
    {b : BitVec 64} {n : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) := by
  have hr19 : r < 19 := by
    have := (List.getElem?_eq_some_iff.mp hr).1
    rwa [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions, List.length_map, hrs] at this
  exact s1_regionOf hA (rest := []) (by rw [hrs, List.append_nil]) hl hg hr19 hr hi

end

end

end ProverAsm.Layout.X64.Build
