module

public import ProverAsm.Commit.X64.Keep.Transform
public meta import ProverAsm.Commit.X64.Keep.Walks

/-!
# `commit_keeping`'s windows: `transform`'s call to `cT`

`transform` returns (`TransformPost`) with memory as its sink's calls left it up to the sink's `Same`, but for what
code that dispatches may write, the result and the window's words. Its footprint at the call (`TrW`) is what code
that dispatches may write, the window's buffer, and the blocks the sink's calls allocate (`NewB`, as `SinkFoot`
states them); a GOT slot's bytes are not in it, since the runtime's GOT slots hold its functions before and after
(`got_same`). That footprint is the fragment's outer memory (`trW_out`), and misses the frame (`prot_not_trW`)
and the table's buffers (`fresh_not_trW`). So `cL_step` reaches `cT` with `PT`: the runtime from the start is one
more dispatch on (`DispatchRt.trans`), the table and the window's buffer kept, `J` one window on (`SinkStep`), and
`transform`'s result for the window.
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

/-- A byte of one of the runtime's GOT slots. -/
def GotB (a : BitVec 64) : Prop := ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 a

/-- **What `transform`'s call from `d` may write**, the runtime at `σ` with the scratches holding `lines`: what code
that dispatches may write, the window's buffer `bb`, and what the sink may take besides the other blocks `os`
(`NewB`), but no GOT slot's byte. -/
def TrW (Sr : Nat) (σ0 σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (lines : Nat → BitVec 64 × Nat)
    (m0 : MachineData) (bb : BitVec 64 × Nat) (os : List (BitVec 64 × Nat)) (d : MachineData) (a : BitVec 64) :
    Prop :=
  ¬ GotB a ∧ (DispatchMem Sr σ pool wp T { sc with lines := lines } d a ∨ InRange bb.1 bb.2 a ∨ NewB σ0 σ T sc.lines m0 os a)

/-- **The GOT slots' bytes** at two states whose runtime's GOT slots hold its functions are the same. -/
theorem got_same {σ σ' : RtState} {d d' : DataMem} (h1 : GotSlots σ d) (h2 : GotSlots σ' d') {a : BitVec 64}
    (hg : GotB a) : d'.get? a = d.get? a := by
  obtain ⟨l, hl, hin⟩ := hg
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (h1.1 l hl).2.1 hin
  rw [(h2.1 l hl).1.byte hi, (h1.1 l hl).1.byte hi]

omit [Kraken.Labels] in
/-- What the runtime could change at the start is its memory, unmapped, or a scratch's. -/
theorem rtMem_out {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {a : BitVec 64}
    (h : RtMem σ0 T sc.lines m0.dmem a) : σ0.own a ∨ Unm m0 a ∨ InRegions (sc.regions T) a := by
  rcases h with h | h | ⟨i, hi, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩)

end

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- What the runtime could change after the dispatches since the start, it could change at the start. -/
theorem rtMem_start {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d.dmem) {p : BitVec 64} (hp : RtMem σ T lines d.dmem p) :
    RtMem σ0 T sc.lines m0.dmem p :=
  (rtMem_trans hrt (hk.mono fun _ => .inl) hp).elim id fun ⟨_, hr, _⟩ => absurd hr List.not_mem_nil

/-- The runtime owns no GOT slot's byte. -/
theorem own_not_got {σ : RtState} {d : DataMem} (h : GotSlots σ d) {p : BitVec 64} (hp : σ.own p) : ¬ GotB p :=
  fun ⟨l, hl, hin⟩ => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (h.1 l hl).2.1 hin
    exact (h.1 l hl).2.2 i hi hp

/-- A live block holds no GOT slot's byte. -/
theorem live_not_got {σ : RtState} {d : DataMem} (h : GotSlots σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ GotB p :=
  fun ⟨l, hl, hin⟩ => by
    refine h.2.1 b hb l hl _ hin ?_
    rwa [eq_add_off]

/-- **What the runtime could change at `transform`'s call is in its footprint**: none of it is a GOT slot's byte. -/
theorem rtMem_trW {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {bb : BitVec 64 × Nat} {os : List (BitVec 64 × Nat)}
    {p : BitVec 64} (hp : RtMem σ T lines d.dmem p) : TrW Sr σ0 σ T pool wp sc lines m0 bb os d p := by
  rcases hp with ho | hu | ⟨i, hi, hl⟩
  · exact ⟨own_not_got hrt.1.2.2 ho, .inl (.inr (.inl ho))⟩
  · refine ⟨fun ⟨l, hl, hin⟩ => ?_, .inl (.inr (.inr (.inl hu)))⟩
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hrt.1.2.2.1 l hl).2.1 hin
    exact not_none_of_some ((hrt.1.2.2.1 l hl).1.1 i hi) hu
  · exact ⟨live_not_got hrt.1.2.2 ((hrt.2.2.1.1.2.2.2.1 i hi).2.1 (line_pos hl)) hl,
      .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))))⟩

/-- **A byte of the fragment's outer memory**: no GOT slot's, and the runtime's, unmapped, a scratch's, the pool's
at the start, or below the frame. -/
theorem out_of (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {a : BitVec 64}
    (hng : ¬ GotB a)
    (ha : σ0.own a ∨ Unm m0 a ∨ InRegions (sc.regions T) a ∨ (PoolMem pool wp T m0.dmem a ∨ 2 ≤ T ∧ LateMem σ0 T
      sc.tbs a) ∨
      InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) a) :
    OutK S σ0 pool wp T sc m0 a ∨ Unm m0 a := by
  have hF := h.2.2.1
  -- a byte of the cuts' regions that is neither the frame's nor `TOPOLOGY`'s is a GOT slot's
  have hk : ∀ X : Prop, (Fragment.InFrag m0 2888 a → X) → (InRange (addrOf topologyLabel) 20 a → X) →
      InRegions (keepRegions m0) a → X := fun X h1 h2 ⟨r, hr, hin⟩ => by
    simp only [keepRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h1 hin
    · exact h2 hin
    · exact absurd ⟨"malloc", by simp [runtimeSyms], hin⟩ hng
    · exact absurd ⟨"free", by simp [runtimeSyms], hin⟩ hng
    · exact absurd ⟨"memcpy", by simp [runtimeSyms], hin⟩ hng
  rcases ha with ho | hu | ⟨r, hr, hin⟩ | hpm | hb
  · exact .inl (outK_own h hS ho)
  · exact .inr hu
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hsc : InRegions (sc.regions T) a := ⟨r, List.mem_flatMap.mpr ⟨i, hi, hr⟩, hin⟩
    refine .inl ⟨.inr (.inr (.inr (.inr (.inl ⟨i, List.mem_range.mp hi, ?_⟩)))), hk _ (fun hf => (hF.byte hf).2 hsc)
      fun ht => (hF.reads (.inr (.inl ht))).2.2.2 ⟨r, List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, hi, hr⟩), hin⟩⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl hin
    · rw [List.mem_singleton.mp hr] at hin
      exact .inr hin
  · exact .inl ⟨.inr (.inr (.inr (.inl hpm))), hk _
      (fun hf => (hF.written hpm).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hf⟩)
      fun ht => hpm.elim (fun hp => hF.sharedApart.1 a hp (.inl ht)) fun ⟨hT, hl⟩ =>
        (h.2.2.2.2.1.2.2.1 hT a hl).2.2.1 (.inl ht)⟩
  · exact .inl (outK_below h hS hb)

/-- **`transform`'s footprint is the fragment's outer memory**, at a call from the frame's base after the dispatches
since the start. -/
theorem trW_out (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) 
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d.dmem)
    (hd : rspOf d = Fragment.fragBase m0) {bb : BitVec 64 × Nat} (hfb : FreshK σ0 σ m0 bb d) {a : BitVec 64}
    {os : List (BitVec 64 × Nat)} (ha : TrW Sr σ0 σ T pool wp sc lines m0 bb os d a) : OutK S σ0 pool wp T sc m0 a ∨ Unm m0 a := by
  have hS : 8 ≤ S := by omega
  obtain ⟨hng, hx⟩ := ha
  have own : σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (sc.regions T) a := fun ho => by
    rcases hrt.2.2.2.2.2.2.1 a ho with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (blocks_regions h1))
  have rtm : RtMem σ0 T sc.lines m0.dmem a ∨ InRegions [] a →
      σ0.own a ∨ Unm m0 a ∨ InRegions (sc.regions T) a := fun h1 =>
    h1.elim rtMem_out fun ⟨_, hr, _⟩ => absurd hr List.not_mem_nil
  refine out_of h hS hng ?_
  rcases hx with (hs | ho | hu | hpm | (⟨i, hi, hc | hl⟩ | ho | hu)) | hb | (⟨ho, -⟩ | ⟨c, hc, hc0, -, hin⟩)
  · exact .inr (.inr (.inr (.inr (Fragment.callee_scratch h.2.2.2.1.1 hSr hd hs).1)))
  · exact (own ho).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
  · exact (rtMem_out (rtMem_of_none hk hu)).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
  · exact .inr (.inr (.inr (.inl (pool_start hrt hpm))))
  · exact .inr (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩))
  · exact (rtm (hrt.2.2.2.2.1 i hi a hl)).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
  · exact (own ho).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
  · exact (rtMem_out (rtMem_of_none hk hu)).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
  · exact (hfb.byte hb).elim .inl fun h1 => .inr (.inl h1)
  · exact (rtMem_out ho).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
  · exact (rtm (hrt.2.2.2.2.2.1 c hc hc0 a hin)).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))

/-- **A protected byte is not in `transform`'s footprint**, off the callee's stack and none of the pool's at the
start. -/
theorem prot_not_trW {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) 
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d.dmem)
    {bb : BitVec 64 × Nat} (hfb : FreshK σ0 σ m0 bb d) {p : BitVec 64} (hP : Prot σ0 T sc m0 p)
    (hns : ¬ scratch d Sr p) (hnp : ¬ (PoolMem pool wp T m0.dmem p ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs p))
      {os : List (BitVec 64 × Nat)} :
    ¬ (DispatchMem Sr σ pool wp T { sc with lines := lines } d p ∨ InRange bb.1 bb.2 p ∨ NewB σ0 σ T sc.lines m0 os p) := by
  have hsome : (d.dmem.get? p).isSome := hP.mapped hk
  have hnone : ¬ (d.dmem.get? p).isNone := fun hu => by
    rw [Option.isNone_iff_eq_none.mp hu] at hsome
    cases hsome
  have hsc : ¬ InRegions ({ sc with lines := lines }.regions T) p := hP.not_scratch hrt
  rintro ((hs | ho | hu | hpm | (⟨i, hi, hc | hl⟩ | ho | hu)) | hb | (⟨ho, -⟩ | ⟨c, hc, hc0, -, hin⟩))
  · exact hns hs
  · exact hP.not_own hrt ho
  · exact hnone hu
  · exact hnp (pool_start hrt hpm)
  · exact hsc ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  · exact hsc ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  · exact hP.not_own hrt ho
  · exact hnone hu
  · exact hP.not_fresh hfb hb
  · rcases rtMem_out ho with h2 | h2 | h2
    · exact hP.1 h2
    · exact not_new_of hP.1 hP.2.1 (.inr h2)
    · exact hP.2.2 h2
  · rcases hrt.2.2.2.2.2.1 c hc hc0 p hin with h1 | ⟨_, hr, _⟩
    · rcases rtMem_out h1 with h2 | h2 | h2
      · exact hP.1 h2
      · exact not_new_of hP.1 hP.2.1 (.inr h2)
      · exact hP.2.2 h2
    · exact absurd hr List.not_mem_nil

/-- **A frame byte is none of what `transform`'s call may write**, the GOT slots aside, at a call from the
frame's base. -/
theorem frame_not_out (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) 
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d.dmem)
    (hd : rspOf d = Fragment.fragBase m0) {bb : BitVec 64 × Nat} (hfb : FreshK σ0 σ m0 bb d) {p : BitVec 64}
    (hp : Fragment.InFrag m0 2888 p) {os : List (BitVec 64 × Nat)} :
    ¬ (DispatchMem Sr σ pool wp T { sc with lines := lines } d p ∨ InRange bb.1 bb.2 p ∨ NewB σ0 σ T sc.lines m0 os p) := by
  intro hx
  have hF := h.2.2.1
  refine prot_not_trW hrt hk hfb (prot_frame h (by omega) hp) (fun hs => ?_) (fun hpm => ?_) hx
  · have := (Fragment.callee_scratch h.2.2.2.1.1 hSr hd hs).2
    have hp' : (rspOf m0).toNat - 8 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 2888 := hF.inFrag_iff.mp hp
    omega
  · exact (hF.written hpm).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hp⟩

/-- **A frame byte is not in `transform`'s footprint** at a call from the frame's base. -/
theorem frame_not_trW (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) 
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d.dmem)
    (hd : rspOf d = Fragment.fragBase m0) {bb : BitVec 64 × Nat} (hfb : FreshK σ0 σ m0 bb d) {p : BitVec 64}
    (hp : Fragment.InFrag m0 2888 p) {os : List (BitVec 64 × Nat)} : ¬ TrW Sr σ0 σ T pool wp sc lines m0 bb os d p :=
  fun hx => frame_not_out h hSr hrt hk hd hfb hp hx.2

/-- **The table's buffers are not in `transform`'s footprint**: live blocks handed out along the fragment, off the
scratches' lines and apart from the window's buffer. -/
theorem fresh_not_trW (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {bb : BitVec 64 × Nat} (hbb : NoWrap bb.1 bb.2) {os : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat}
    (hro : r ∈ os) (hf : FreshK σ0 σ m0 r d) (hl : OffLines T lines r) (hap : Apart bb.1 bb.2 r.1 r.2)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : ¬ TrW Sr σ0 σ T pool wp sc lines m0 bb os d p := by
  have hF := h.2.2.1
  have hla := hrt.1.2.1
  have old : ¬ (¬ σ0.own p ∧ (m0.dmem.get? p).isSome) := fun ⟨h1, h2⟩ => not_new_of h1 h2 (hf.byte hp)
  rintro ⟨-, (hs | ho | hu | hpm | (⟨i, hi, hc | hl'⟩ | ho | hu)) | hb | (⟨-, hno⟩ | ⟨c, hc, hc0, hco, hin⟩)⟩
  · exact old (callee_old h hSr hd (inRange_mono hs (Nat.le_add_right _ _)))
  · exact live_not_own hla hf.1 hp ho
  · have := live_mapped hla hf.1 hp
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · have hpm0 := pool_start hrt hpm
    exact old ⟨(hF.written hpm0).2.1, used_mapped h (hpm0.imp .inl fun ⟨hT, hl⟩ => lateMem_worker hT hl)⟩
  · have htls := h.2.2.2.2.1.1.2.2.2.1 i hi
    exact old ⟨(htls.2.2.2.1 p hc).1, mapped_at htls.1.2.2.2.2.2.2.2.2.1 hc⟩
  · exact hl i hi p hl' hp
  · exact live_not_own hla hf.1 hp ho
  · have := live_mapped hla hf.1 hp
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact not_both_of_apart hap hbb hf.2.2.2.1 hb hp
  · exact hno ⟨r, hro, hp⟩
  · exact live_not_both hla hc hf.1 (fun e => hco (e ▸ hro)) hin hp

/-- A frame slot's byte is in a range `(0, o + 8, o + 8 + n)` of region 0 (the frame from `fragBase`). -/
theorem inLim_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) {o n : Nat} (hon : o + n ≤ 2888)
    {lim : List (Nat × Nat × Nat)} {lo hi : Nat} (hm : (0, lo, hi) ∈ lim) (hlo : lo ≤ o + 8) (hhi : o + 8 + n ≤ hi)
    {a : BitVec 64} (ha : InRange (frameAt m0 o) n a) : InLim env lim a := by
  have hF := h.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have h8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have hfa : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hnw' : (frameAt m0 o).toNat + n ≤ 2 ^ 64 := by rw [hfa]; omega
  rw [inRange_iff hnw', hfa] at ha
  refine ⟨_, hm, _, _, h0, ?_, ?_⟩ <;> simp only <;> rw [hfb] <;> omega

/-- **A frame slot misses the ranges `lim`** of region 0 (the frame from `fragBase`) that it is apart from. -/
theorem not_inLim_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) {o n : Nat} (hon : o + n ≤ 2888)
    {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1))) = true)
    {a : BitVec 64} (ha : InRange (frameAt m0 o) n a) : ¬ InLim env lim a := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hq0, hq'⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hF := h.2.2.1
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have h8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have hfa : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hnw' : (frameAt m0 o).toNat + n ≤ 2 ^ 64 := by rw [hfa]; omega
  rw [inRange_iff hnw', hfa] at ha
  rw [hfb] at h1 h2
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte of the regions from `cL` on** (`rsL`, `labsL`: the frame, the GOT slots of `malloc`, `free`, `memcpy`)
is a frame byte or a GOT slot's. -/
theorem regionL {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs = rsL)
    (hl : A.labels = labsL) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    Fragment.InFrag m0 2888 (b + BitVec.ofNat 64 i) ∨ GotB (b + BitVec.ofNat 64 i) := by
  have hnw := hA.wf.noWrap r b n hr
  have hlab : ∀ l j, labsL.lookup l = some j → (A.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by show A.labels.lookup l = some j; rw [hl]; exact h)
  have hb := base_of_get hr
  have hr' := hr
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hrs] at hr'
  have hin : InRange b n (b + BitVec.ofNat 64 i) := inRange_add b hi
  match r, hr' with
  | 0, hr' =>
    cases hr'
    rw [← hb, base0 hA (by rw [hrs]; rfl)] at hin ⊢
    exact .inl hin
  | 1, hr' =>
    cases hr'
    rw [← hb, hlab (gotLabel "malloc") 1 rfl] at hin ⊢
    exact .inr ⟨"malloc", by simp [runtimeSyms], hin⟩
  | 2, hr' =>
    cases hr'
    rw [← hb, hlab (gotLabel "free") 2 rfl] at hin ⊢
    exact .inr ⟨"free", by simp [runtimeSyms], hin⟩
  | 3, hr' =>
    cases hr'
    rw [← hb, hlab (gotLabel "memcpy") 3 rfl] at hin ⊢
    exact .inr ⟨"memcpy", by simp [runtimeSyms], hin⟩
  | _ + 4, hr' => cases hr'

/-- **What `transform`'s call keeps**: a byte neither of what it writes of the frame (`climL`: the result's slot
at `480`, the source's at `240`, the builder's at `1344`) nor of its footprint (`TrW`) keeps its bytes, across
the sink's calls (`SinkFoot`) and the dispatch's frame (`TransformPost`'s). -/
theorem keep_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) {σ σ' : RtState}
    {lines : Nat → BitVec 64 × Nat} {d1 d2 : MachineData} {dd : DataMem} {bb : BitVec 64 × Nat}
    {os : List (BitVec 64 × Nat)} {NL : BitVec 64 → Prop} (hg1 : GotSlots σ d1.dmem) (hg2 : GotSlots σ' d2.dmem)
    (hso : SameOutside dd d2.dmem (fun p ↦ (DispatchMem Sr σ pool wp T { sc with lines := lines } d1 p ∧ NL p) ∨
      InRange (frameAt m0 480) 48 p ∨ InRange bb.1 bb.2 p ∨ InRange (frameAt m0 240) 32 p))
    (hfoot : SameOutside d1.dmem dd (fun p => InRange (frameAt m0 1344) 328 p ∨ σ.own p ∨
      (d1.dmem.get? p).isNone ∨ NewB σ0 σ T sc.lines m0 os p ∨ InRange bb.1 bb.2 p ∨
      ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)) :
    ∀ a, ¬ InLim env climL a → ¬ TrW Sr σ0 σ T pool wp sc lines m0 bb os d1 a →
      d2.dmem.get? a = d1.dmem.get? a := fun a hl hw => by
  by_cases hg : GotB a
  · exact got_same hg1 hg2 hg
  · have hnw := fun hx => hw ⟨hg, hx⟩
    refine (hso a fun hx => ?_).trans (hfoot a fun hx => ?_)
    · rcases hx with ⟨hx, -⟩ | hx | hx | hx
      · exact hnw (.inl hx)
      · exact hl (inLim_slot h h0 (o := 480) (n := 48) (by decide) (show (0, 488, 536) ∈ climL by decide)
          (by decide) (by decide) hx)
      · exact hnw (.inr (.inl hx))
      · exact hl (inLim_slot h h0 (o := 240) (n := 32) (by decide) (show (0, 248, 280) ∈ climL by decide)
          (by decide) (by decide) hx)
    · rcases hx with hx | hx | hx | hx | hx | ⟨i, hi, hx⟩
      · exact hl (inLim_slot h h0 (o := 1344) (n := 328) (by decide) (show (0, 1352, 1680) ∈ climL by decide)
          (by decide) (by decide) hx)
      · exact hnw (.inl (.inr (.inl hx)))
      · exact hnw (.inl (.inr (.inr (.inl hx))))
      · exact hnw (.inr (.inr hx))
      · exact hnw (.inr (.inl hx))
      · exact hnw (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))))

/-- **`transform`'s call to `cT`**: from `cL`, `wL` calls `transform` on the window `g48` of `2^b` (`transform_pre`,
`Sr + 8 ≤ S` bytes of stack for it); it returns at `cT` with `PT`, or the run stops. `transform`'s contract is
`TransformSpec`'s for the sink's (`SinkSpec`, `SinkJob.Steps`, `SinkJob.Composes`); `J`'s bridge gives the sink's
clauses and the window's words off its `Fresh` (`SinkReady`), its footprint (`SinkFoot`) and its step
(`SinkStep`). -/
theorem cL_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hSr : Sr + 8 ≤ S) {Ss : Nat} {tb0 : BitVec 64} {off0 : Nat} (htr : TransformSpec rt Sr Ss cell tb0 off0)
    (htb : sc.tbs 0 = tb0) (hoff : sc.off = off0)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {J : JRel}
    (hsink : SinkSpec rt Ss (keepSink m0) j Jb H) (hsteps : j.Steps) (hJF : JFrame σ0 T sc m0 J)
    (hcomp : j.Composes Jb H) (hJR : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    (hJT : SinkFoot σ0 T sc m0 msg j J) (hJS : SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H J)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cT
      (PT rt σ0 T pool wp cell sc m0 msg J) g' s (relK σ0 T sc m0) ∧ (g' 48).toNat + 1 = (g 48).toNat) ∨ AtStop s)
        st := by
  obtain ⟨hdf, hG, v34, hfl, v43, v47, v49, v46, hw0, hwb, -, -, -, -, -, -, -, -, hal, -⟩ := hA.p
  have hF := h.2.2.1
  obtain ⟨b, hb1, v38⟩ : ∃ b, b ≤ 1 ∧ g 38 = BitVec.ofNat 64 b :=
    hfl.elim (fun e => ⟨0, by omega, e⟩) fun e => ⟨1, Nat.le_refl _, e.1⟩
  have hb38 : (g 38).toNat = b := by rw [v38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hb38] at v43 v47 v46 hwb
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  obtain ⟨rdi, -, -, -, -, -, rsp⟩ := wL_regs
  obtain ⟨hok, hcov, -⟩ := wL_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wL ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨σ, lines, ev, tb, hrt1, ⟨hN1, hft⟩, hfb1, hlb, hJ1, hAw, hpre⟩ := transform_pre h hSr hJF hJR hA hm
  rw [hb38] at hft hfb1 hlb hJ1 hAw hpre
  have e48 : ∀ d, (gC σT [] [] (cL.envAt k g st.data) d 48).toNat = (g 48).toNat - 1 := fun d => by
    rw [gC_gok σT [] [] _ d 48 (by simp [exOf])]
    show (BinOp.apply .sub .W64 (g 48) (BitVec.ofNat 64 1)).toNat = _
    conv_lhs => rw [show g 48 = BitVec.ofNat 64 (g 48).toNat from ProverAsm.Commit.X64.Absorb.eq_ofNat_toNat rfl]
    rw [sub_nat hw0 (g 48).isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (g 48).isLt; omega)]
  have hrsp := rsp_frag hA hrs hm rsp
  have hrdi : reg st1.data .rdi = frameAt m0 480 := reg_frame hA hrs hm rdi rfl
  have hk1 : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem st1.data.dmem :=
    hA.kept.off.trans_kept (hm.kept_ro hA.wf)
  refine (At2.callS (Stp := AtStop) (σ := σT) (res := []) (resM := []) (p := 4) (lim := limL) (clim := climL)
    (cp := []) (Rc := TrW Sr σ0 σ T pool wp sc lines m0 (g 42, 8 * winWords m0 b)
      (otherBlocks m0 (g 42, 8 * winWords m0 b) ev tb) st1.data) hA hm hpc
    (htr σ T pool wp { sc with lines := lines } (keepArgs m0 msg b (g 48).toNat (g 42)) j Jb H htb hoff hsink
      hsteps hcomp hAw) hpre rfl hok fun st2 hq => ?_).mono fun s h => h.elim (fun h => .inl ⟨_, h, by rw [e48]; omega⟩) .inr
  obtain ⟨σ', lines', deferred, deep, maxG, bs, dd, hbl, hsame, ⟨hD2, hsaved, hdf2, hso⟩, hheap, u0, u8, u16, u24, u32,
    hsd, hdN, hby, hdef1, hdef2, hrows⟩ := hq
  have hk12 : KeptOff (RtMem σ T lines st1.data.dmem) st1.data.dmem st2.data.dmem := hsaved.2
  have hfoot := hJT b (g 48).toNat (g 42) ev tb σ lines st1.data bs dd hb1 hw0 hwb hJ1 hbl hsame
  -- what neither the result's slot, the builder's, nor `transform`'s footprint holds keeps its bytes
  have keep12 : ∀ a, ¬ InLim (cL.envAt k g st.data) climL a →
      ¬ TrW Sr σ0 σ T pool wp sc lines m0 (g 42, 8 * winWords m0 b)
        (otherBlocks m0 (g 42, 8 * winWords m0 b) ev tb) st1.data a →
      st2.data.dmem.get? a = st1.data.dmem.get? a :=
    keep_call h h0 hrt1.1.2.2 hD2.1.2.2 (fun p hp => hso p (by rwa [hrdi])) hfoot
  have hE0 : ∀ a, InLim (cL.envAt k g st.data) climL a → Fragment.InFrag m0 2888 a := fun a ha =>
    Fragment.inFrag_of_inLim h0 hF.noWrap (by decide) ha
  refine ⟨⟨fun a ha => keep12 a (fun h => ha (.inl h)) (fun h => ha (.inr (.inl h))),
      fun a ha => trW_out h hSr hrt1 hk1 hrsp hfb1 ha, fun r b' n hr i hi hx =>
        (regionL hA rfl rfl hr hi).elim (fun hf => frame_not_trW h hSr hrt1 hk1 hrsp hfb1 hf hx) fun hg => hx.1 hg,
      hk12.map_rt fun p hp => ⟨rtMem_trW hrt1 hp, .inl (rtMem_start hrt1 hk1 hp)⟩, hsaved.1⟩, fun c hc => absurd hc
        List.not_mem_nil, fresh2_none (by decide),
    fun q hq => by simp [cT] at hq, fun q hq => by simp [cT] at hq,
    fun a ha => .inl (covered_all (l := cL.dirty ++ limL ++ climL) (gC_gok _ _ _ _ st2.data) hcov
      (ha.resolve_right fun h => h)), ?_⟩
  -- `PT` at `cT`: the ghosts but 48 as at `cL`, 48 the windows left after this one
  have look : ∀ i, i ≠ 48 → gC σT [] [] (cL.envAt k g st.data) st2.data i = g i := fun i hi => by
    rw [gC_gok σT [] [] _ st2.data i (by simp [exOf])]
    have hb : (i == 48) = false := by simpa using hi
    simp only [sv, σT, List.lookup, hb, Option.getD_none]
    rfl
  have l38 : (gC σT [] [] (cL.envAt k g st.data) st2.data 38).toNat = b := by rw [look 38 (by decide), hb38]
  have hpos8 : 0 < 8 * winWords m0 b :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (by have := (plan_vals h).2.2.2.1; omega))
  unfold PT
  rw [l38, look 42 (by decide), e48 st2.data]
  refine ⟨hdf2, hG.of_low fun i hi => look i (by omega), (look 34 (by decide)).trans v34,
    by show _ ∨ _; rw [look 38 (by decide)]; exact hfl, (look 43 (by decide)).trans v43,
    (look 47 (by decide)).trans v47, (look 49 (by decide)).trans (v49.trans (look 38 (by decide)).symm),
    (look 46 (by decide)).trans v46, by omega, σ', lines', ev, tb,
    DispatchRt.trans hrt1 hD2 (hk1.mono fun _ => .inl) ⟨(rtK_start h).1, (rtK_start h).2.1, (rtK_start h).2.2.1⟩
      h.2.2.2.2.1
      (fun _ h => absurd h List.not_mem_nil), ⟨?_, fun r hr hn => ⟨(hft r hr hn).1.keep_rt
        hrt1.1.2.1 (hft r hr hn).2.1 (live_step hD2 (hft r hr hn).1.1 hn (hft r hr hn).2.1) hk12, offLines_step hD2
          hrt1.1.2.1 (hft r hr hn).1.1
        (hft r hr hn).2.1, (hft r hr hn).2.2⟩⟩, hfb1.keep_rt hrt1.1.2.1 hlb (live_step hD2 hfb1.1 hpos8 hlb) hk12,
    offLines_step hD2 hrt1.1.2.1 hfb1.1 hlb, hal, ?_, ?_⟩
  · -- the table: its slot and buffers keep their bytes
    refine nttAt_agree hN1 (noWrap_slot h (by decide) (by decide)) fun a ⟨r, hr, ha⟩ => keep12 a ?_ ?_
    · simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr | hr
      · exact not_inLim_slot h h0 (o := 1712) (n := 48) (by decide) (by decide) ha
      all_goals
        have hr' : r ∈ [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)] := by
          rw [hr]; simp
        exact fun hl => (prot_frame h (by omega) (hE0 a hl)).not_fresh
          (hft r hr' (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).1 ha
    · simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | hr | hr
      · exact frame_not_trW h hSr hrt1 hk1 hrsp hfb1 (hF.inFrag_slot (show 1712 + 48 ≤ 2888 by decide) ha)
      all_goals
        have hr' : r ∈ [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)] := by
          rw [hr]; simp
        have hf := hft r hr' (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)
        exact fresh_not_trW h hSr hrt1 hrsp hfb1.2.2.2.1 (List.mem_cons_of_mem _ hr') hf.1 hf.2.1 hf.2.2 ha
  · -- `J` one window on
    have hJ2 := hJS b (g 48).toNat (g 42) ev tb σ σ' lines lines' st1.data st2.data bs dd hb1 hw0 hwb hrsp hrt1 hfb1
      hlb hJ1 hbl hsame hD2 (fun p hp => hso p (by rwa [hrdi])) hk12 hheap
    rwa [show 2 ^ b - ((g 48).toNat - 1) = 2 ^ b - (g 48).toNat + 1 by omega]
  · -- `transform`'s result for the window
    rw [show (g 48).toNat - 1 + 1 = (g 48).toNat by omega]
    rw [hrdi] at u0 u8 u16 u24 u32 hby
    exact ⟨deferred, deep, maxG, u0, u8, u16, u24, u32, hsd, hdN, hby, hdef1, hdef2, hrows⟩

end

end

end ProverAsm.Commit.X64.Keep
