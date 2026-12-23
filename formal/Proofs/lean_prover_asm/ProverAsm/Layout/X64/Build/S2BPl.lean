module

public import ProverAsm.Layout.X64.Build.S2BKit

/-!
# `split_stack` (S2): the layout's placements along the fragment

`split_stack` reads the layout's placements (the buffer of its `Vec` at `72`) from `c839` on, long after the fragment
has written its frame. `BuildPre` makes that buffer inputs off the frame (`BuildPre.placements`): such a byte
(`PlByte`) was data memory at the start, none of the runtime's, of the callees' stack, of the pool, of a scratch or
of `IN_TASK` (`plByte_fixed`, `plByte_notFrag`, `plByte_notOut`), so neither a walk of S2 nor a call into the runtime
writes it (`plByte_walk`, `plByte_call`), and the placements' words stay the start's (`PlAt`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Bus.Callees (OptPlacementAt)
open ProverAsm.Statement.Build.X64
open ProverAsm.Statement (tableRegions vtableRegions tlsIndexRegions)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The arguments' bytes** (`BuildPre`'s clause on `a.inputs`). -/
theorem _root_.ProverAsm.Contract.Layout.BuildPre.inputs
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {p : BitVec 64} (hp : a.inputs p) :
    ¬ σs.own p ∧ ¬ scratchRet m0 S p ∧
      (InRange (rspOf m0) proveBuildLoc.frameBytes p → InRange (proveBuildLoc.layout m0) 208 p) ∧
      ¬ PoolMem pool wp T m0.dmem p ∧ ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧
      ¬ InRegions (tableRegions (buildTables ++ blockLanesTables ++ runRodata ++
        ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize),
        (addrOf gPowersConst, 16), (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
        (addrOf gPowTablesLabel, 56)]) p ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 p :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 p hp

/-- **A byte of the layout's placements' buffer**: an input off the frame, data memory at the start. -/
def PlByte (a : BuildArgs) (m0 : MachineData) (q : BitVec 64) : Prop :=
  a.inputs q ∧ ¬ InRange (rspOf m0) proveBuildLoc.frameBytes q ∧ (m0.dmem.get? q).isSome

/-- The placements' buffer's bytes are `PlByte`s. -/
theorem plByte_of (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRange (vecBlock m0.dmem (off (proveBuildLoc.layout m0) 72) 24).1
      (vecBlock m0.dmem (off (proveBuildLoc.layout m0) 72) 24).2 q) : PlByte a m0 q := by
  obtain ⟨hm, -, hin⟩ := h.placements
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  exact ⟨(hin _ hq).1, (hin _ hq).2, hm j hj⟩

/-- **A placements' byte is fixed since the start.** -/
theorem plByte_fixed (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : PlByte a m0 q) : Fixed σs T sc m0 [] q :=
  ⟨hq.2.2, (h.inputs hq.1).1, fun hb => (h.inputs hq.1).2.2.2.2.1 (inRegions_blocks hb),
    fun ⟨_, hx, _⟩ => absurd hx List.not_mem_nil⟩

/-- **No placements' byte is the frame's.** -/
theorem plByte_notFrag (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : PlByte a m0 q) : ¬ Fragment.InFrag m0 2888 q := by
  intro hf
  have hF := h.frame
  have hstk := h.rtPre.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  rw [hF.inFrag_iff] at hf
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · apply (h.inputs hq.1).2.1
    have hsub := Fragment.sub_toNat hS0
    unfold scratchRet
    rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub]
    omega
  · apply hq.2.1
    have hnw := hF.noWrap
    unfold NoWrap at hnw
    rw [Fragment.fragBase_toNat hF.1] at hnw
    rw [inRange_iff (by show _ + 2888 ≤ _; omega)]
    exact ⟨by omega, hf.2⟩

/-- **No placements' byte is outer memory.** -/
theorem plByte_notOut (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : PlByte a m0 q) : ¬ OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q := by
  rintro ⟨hd, -⟩
  have hi := h.inputs hq.1
  have hm := hq.2.2
  rcases hd with hs | ho | hn | hp | hsf
  · exact hi.2.1 (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _))
  · exact hi.1 ho
  · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm
  · exact hi.2.2.2.1 hp
  · rcases hsf with ⟨i, hiT, hc | hl⟩ | ho | hn
    · exact hi.2.2.2.2.1 (cell_reg hiT hc)
    · exact hi.2.2.2.2.1 ⟨_, line_reg (List.mem_map.mpr ⟨i, List.mem_range.mpr hiT, rfl⟩), hl⟩
    · exact hi.1 ho
    · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm

/-- **No walk of S2 writes a placements' byte**: its writes are frame bytes, `IN_TASK` or blocks handed out along
the fragment. -/
theorem plByte_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : PlByte a m0 q) {σ : RtState} {d : MachineData}
    (hw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      ∃ b, FreshB σs T sc [] σ m0 b d ∧ b ∉ gPowBlocks d.dmem ∧ InRange b.1 b.2 q) : False := by
  rcases hw with hw | hw | ⟨b, hf, -, hb⟩
  · exact plByte_notFrag h hS hq hw
  · exact (h.inputs hq.1).2.2.2.2.2.2.2 hw
  · exact (plByte_fixed h hq).not_src (fun _ h => h) (src_fresh hf hb)

/-- **No call into the runtime from the frame's base writes a placements' byte**, its gift `G` none of them. -/
theorem plByte_call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {R : RtState → MachineData → Prop}
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {σ : RtState}
    {d : MachineData} (hr : R σ d) (hk : Kept m0.dmem d.dmem) {Sr : Nat} (hSr : Sr + 8 ≤ S)
    (hrsp : rspOf d = Fragment.fragBase m0) {G : BitVec 64 → Prop} {q : BitVec 64} (hq : PlByte a m0 q)
    (hG : ¬ G q) : ¬ (σ.own q ∨ scratch d Sr q ∨ G q ∨ (d.dmem.get? q).isNone) := by
  rintro (ho | hs | hg | hn)
  · rcases hRO.own hr ho with ho | hu | ⟨_, hx, _⟩
    · exact plByte_notOut h hq ho
    · unfold Unm at hu
      have := hq.2.2
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · exact absurd hx List.not_mem_nil
  · exact (h.inputs hq.1).2.1 (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs))
  · exact hG hg
  · have := hk _ hq.2.2
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **The placements `pl` at `b`**, 24 bytes each, their bytes `PlByte`s. -/
def PlAt (a : BuildArgs) (m0 : MachineData) (b : BitVec 64) (pl : List (Option LeanVM.Protocol.Verifier.Placement))
    (d : DataMem) : Prop :=
  NoWrap b (24 * pl.length) ∧ (∀ q, InRange b (24 * pl.length) q → PlByte a m0 q) ∧
    ∀ i (hi : i < pl.length), OptPlacementAt d (off b (24 * i)) pl[i]

omit [Kraken.Labels] in
/-- `PlAt` across memory that keeps its bytes. -/
theorem PlAt.keep {b : BitVec 64} {pl : List (Option LeanVM.Protocol.Verifier.Placement)} {d d' : DataMem}
    (h : PlAt a m0 b pl d) (hag : ∀ q, PlByte a m0 q → d'.get? q = d.get? q) : PlAt a m0 b pl d' := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hw : ∀ o, o + 8 ≤ 24 → ∀ j < 8, d'.get? (off b (24 * i + o) + BitVec.ofNat 64 j) =
      d.get? (off b (24 * i + o) + BitVec.ofNat 64 j) := fun o ho j hj => hag _ (h.2.1 _ (by
    have : i + 1 ≤ pl.length := hi
    exact inR2 (n := 24 * pl.length) b (show 24 * i + o + j < 24 * pl.length by omega)))
  have ho : ∀ o, off (off b (24 * i)) o = off b (24 * i + o) := fun o => by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 : ∀ j < 8, d'.get? (off b (24 * i) + BitVec.ofNat 64 j) = d.get? (off b (24 * i) + BitVec.ofNat 64 j) :=
    fun j hj => by simpa using hw 0 (by omega) j hj
  have hpi := h.2.2 i hi
  revert hpi
  cases pl[i] with
  | none => exact fun hp => usizeAt_agree hp h0
  | some p =>
    rintro ⟨h1, h2, h3⟩
    refine ⟨usizeAt_agree h1 h0, ?_, ?_⟩
    · rw [ho] at h2 ⊢
      exact usizeAt_agree h2 (hw 8 (by omega))
    · rw [ho] at h3 ⊢
      exact usizeAt_agree h3 (hw 16 (by omega))

end


section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The layout's placements at the start**: the pointer of its `Vec` at `72` (the start's ghost 40), the
placements `PlAt` there, at most the `Vec`'s capacity. -/
theorem start_pl (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    {g : Nat → BitVec 64} {d : MachineData} (hB : PB k it m0 g d) :
    PlAt a m0 (g 40) a.layout.placements m0.dmem := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt k (startG it m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 8 := by
    show ((c0.regions (startG it m0))[0]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have ha : (c0.envAt k (startG it m0) m0).base 0 + BitVec.ofNat 64 (2440 + 80) =
      off (off (proveBuildLoc.layout m0) 72) 8 := by
    rw [hb, Fragment.fragBase_add m0 (by omega), show 2440 + 80 - 8 = 2432 + 72 + 8 by omega]
    unfold off
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
    rfl
  obtain ⟨-, -, -, -, ⟨-, -, -, ⟨p, ⟨cap, hc0, hp8, hl16, hle, -⟩, hpl⟩, -⟩⟩ := h.args
  have h40 : g 40 = p := by
    rw [hσ 40 (by omega) (by omega), show sv σ0 40 = .load 0 2520 8 from rfl]
    refine (NativeRustcProverX64.Transcript.load_word (w := p.toNat.toUInt64) ?_).trans ?_
    · rw [show (2520 : Nat) = 2440 + 80 from rfl, ha]
      exact hp8.2
    · simp
  have hvb : vecBlock m0.dmem (off (proveBuildLoc.layout m0) 72) 24 = (p, 24 * cap) := by
    unfold vecBlock
    rw [wordOf_usizeAt hp8, wordOf_usizeAt hc0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hm, hnw, hin⟩ := h.placements
  rw [hvb] at hm hnw hin
  have hlen : 24 * a.layout.placements.length ≤ 24 * cap := Nat.mul_le_mul_left _ hle
  rw [h40]
  refine ⟨Nat.le_trans (Nat.add_le_add_left hlen _) hnw, fun q hq => ?_, hpl⟩
  have hq' := inRange_mono hq hlen
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq'
  exact ⟨(hin _ hq').1, (hin _ hq').2, hm j hj⟩

end

end

end ProverAsm.Layout.X64.Build
