module

public import ProverAsm.Layout.X64.Build.Link4

/-!
# The runtime along S4, `TABLES`' buffers off the scratches (`RunG`)

`RunG` is `RunD` with two facts about `g_pow`'s `TABLES` that S4 carries from its start to each table's fill call and
to D4's start: each of `TABLES`' buffers is the start's or off the workers' scratches (`GbOff`, what a fill's
`TableFillPre` asks of them), and `TABLES` holds its bytes since the start when it was built then (`TabKeep`).

A walk, a call into the runtime, `free` and `realloc` write none of `TABLES`' 56 bytes and none of the workers' cells
(`keep_walk`, `keep_call`), so they keep both. A call that dispatches is a table's fill, whose post puts `TABLES`'
buffers off the scratches (`RunOk.dispatch`'s last premise) and keeps a built `TABLES` (`tabKeep_dispatch`).

- `runG_ok`: `RunOk` for `RunG` from `RunD`'s;
- `freesTo_runG`: `free` of the `Blocks`' buffer takes `RunG []` to `RunG (tkB a)`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **`TABLES`' buffers along S4**: each the start's, or off the workers' scratches (`OffScratchAt`). -/
def GbOff (T : Nat) (sc : Scratches) (m0 d : MachineData) : Prop :=
  ∀ b ∈ gPowBlocks d.dmem, b ∈ gPowBlocks m0.dmem ∨ OffScratchAt d.dmem T sc.tbs sc.off b

/-- **The runtime along S4**: `RunD`, `TABLES`' buffers the start's or off the scratches (`GbOff`) and `TABLES` kept
since the start when built then (`TabKeep`). -/
def RunG (rt : Runtime) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (tk : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) : Prop :=
  RunD rt σs T pool wp cell sc m0 tk σ d ∧ GbOff T sc m0 d ∧ TabKeep m0 d

/-- The workers' cells hold the same bytes in `d'` as in `d`. -/
abbrev CellsKept (T : Nat) (sc : Scratches) (d d' : MachineData) : Prop :=
  ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → d'.dmem.get? q = d.dmem.get? q

omit [Kraken.Labels] in
/-- **A block off the scratches stays off them** while the workers' cells keep their bytes. -/
theorem OffScratchAt.keep {T : Nat} {sc : Scratches} {d d' : MachineData} {b : BitVec 64 × Nat}
    (h : OffScratchAt d.dmem T sc.tbs sc.off b) (hc : CellsKept T sc d d') : OffScratchAt d'.dmem T sc.tbs sc.off b :=
  ⟨fun i hi n p h8 h16 => h.1 i hi n p (h8.of_agree fun j hj => (hc i hi _ (inR2 _ (by unfold scratchCellBytes; omega))).symm)
    (h16.of_agree fun j hj => (hc i hi _ (inR2 _ (by unfold scratchCellBytes; omega))).symm), h.2⟩

/-- **`GbOff` stays** while `TABLES`' 56 bytes and the workers' cells keep their bytes. -/
theorem GbOff.keep {T : Nat} {sc : Scratches} {m0 d d' : MachineData} (h : GbOff T sc m0 d)
    (ht : ∀ p, T56 p → d'.dmem.get? p = d.dmem.get? p) (hc : CellsKept T sc d d') : GbOff T sc m0 d' := by
  intro b hb
  rw [gPowBlocks_agree ht] at hb
  exact (h b hb).imp_right fun ho => OffScratchAt.keep ho hc

/-- **`TabKeep` stays** while `TABLES`' 56 bytes keep theirs. -/
theorem TabKeep.keep {m0 d d' : MachineData} (h : TabKeep m0 d) (ht : ∀ p, T56 p → d'.dmem.get? p = d.dmem.get? p) :
    TabKeep m0 d' :=
  fun hb i hi => (ht _ (inR _ hi)).trans (h hb i hi)

/-- **`TABLES` built at the start is built** where it kept its bytes. -/
theorem TabKeep.built {m0 d : MachineData} (h : TabKeep m0 d) (hb : TablesBuilt m0.dmem) : TablesBuilt d.dmem := by
  unfold TablesBuilt at hb ⊢
  rw [← hb]
  refine wordOf_congr fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h hb (48 + j) (by omega)

variable {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {tk : List (BitVec 64 × Nat)} {σ : RtState} {d d' : MachineData}

/-- **A walk keeps `TABLES` and the workers' cells**: it writes the frame, `IN_TASK` and source bytes of live blocks
(`WriteD`), none of them. -/
theorem keep_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ q, W q → WriteD σs T sc m0 tk (tb + addrOf inTaskDtpoffLabel) σ q) :
    (∀ p, T56 p → d'.dmem.get? p = d.dmem.get? p) ∧ CellsKept T sc d d' := by
  refine ⟨fun p hp => hs p fun hw => ?_, fun i hi q hq => hs q fun hw => ?_⟩
  · obtain ⟨hfr, hit, -⟩ := gpow_off h hS htk hr (.inl hp)
    rcases hW p hw with hw | hw | ⟨hsrc, -⟩
    · exact hfr hw
    · exact hit hw
    · exact (fixed_tables h hp).not_src htk hsrc
  · rcases hW q hw with hw | hw | ⟨hsrc, -⟩
    · exact fragIt_cell h (.inl hw) hi hq
    · exact fragIt_cell h (.inr hw) hi hq
    · exact (fixed_cell h hi hq).not_src htk hsrc

/-- **A call into the runtime keeps `TABLES` and the workers' cells**, from the frame's base, its gift in `WriteD`:
`TABLES` is none of the runtime's, off the callees' stack, data memory and of no source; the cells are what a call
may not change (`call_off`). -/
theorem keep_call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) {Sr : Nat} (hSr : Sr + 8 ≤ S)
    (hrsp : rspOf d = Fragment.fragBase m0) {σ' : RtState} {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d d') (hG : ∀ q, G q → WriteD σs T sc m0 tk (tb + addrOf inTaskDtpoffLabel) σ q) :
    (∀ p, T56 p → d'.dmem.get? p = d.dmem.get? p) ∧ CellsKept T sc d d' := by
  obtain ⟨⟨lines, hD⟩, -⟩ := id hr
  refine ⟨fun p hp => hpost.2.2.2.1 p fun hw => ?_, fun i hi q hq => hpost.2.2.2.1 q fun hw =>
    call_off h hS htk hD hSr hrsp hG (.inl (.inr ⟨i, hi, hq⟩)) hw ?_⟩
  · obtain ⟨hfr, hit, hst, hno, hm, -⟩ := gpow_off h hS htk hr (.inl hp)
    rcases hw with ho | hs | hg | hn
    · exact hno ho
    · exact hst (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp (scratchRet_of_scratch hs))
    · rcases hG p hg with hg | hg | ⟨hsrc, -⟩
      · exact hfr hg
      · exact hit hg
      · exact (fixed_tables h hp).not_src htk hsrc
    · rw [Option.isNone_iff_eq_none.mp hn] at hm
      cases hm
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact (hD.2.2.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 j hj

/-- **A call that dispatches keeps a built `TABLES`**: built at the start, `TABLES` is built at the call
(`TabKeep.built`), so the call's writes miss it (as `runD_dispatch`'s). -/
theorem tabKeep_dispatch (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken) (hr : RunD rt σs T pool wp cell sc m0 tk σ d) (hkp : TabKeep m0 d)
    (hrsp : rspOf d = Fragment.fragBase m0) {Sr : Nat} (hSr : Sr + 8 ≤ S) {σ' : RtState}
    {l : Nat → BitVec 64 × Nat} {W : BitVec 64 → Prop}
    (hready : PoolReady σ T pool wp cell { sc with lines := l } d.dmem)
    (hpost : DispatchPost rt Sr σ σ' pool wp cell T { sc with lines := l } W d.dmem d d')
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ (∃ b, FreshB σs T sc tk σ m0 b d ∧ InRange b.1 b.2 q) ∨
      (¬ TablesBuilt d.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d'.dmem) q))) :
    TabKeep m0 d' := by
  intro hb0 i hi
  have hb := hkp.built hb0
  obtain ⟨⟨lines, hD⟩, -, hgp0, -⟩ := hr
  obtain ⟨_, _, _, _, hso⟩ := hpost
  have he := lines_eq hready.2.2.2.1 hD.2.2.1.2.2.2.1
  have hp : T56 (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := inR _ hi
  rw [hso _ fun hw => ?_]
  · exact hkp hb0 i hi
  rcases hw with ⟨hdm, -⟩ | hw
  · exact dispatchMem_tables h hS htk hD hgp0 hrsp hSr he hdm hp
  · rcases hW _ hw with hw | ⟨b, hf, hb'⟩ | ⟨hnb, -⟩
    · exact (tables_off h hS (.inl hp)).2.2.1 hw
    · exact (fixed_tables h hp).not_src htk (src_fresh hf hb')
    · exact hnb hb

/-- **`RunG` meets `RunOk`** where `RunD` does. -/
theorem runG_ok (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (htk : ∀ x ∈ tk, x ∈ a.taken)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk (RunD rt σs T pool wp cell sc m0 tk)) :
    RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk (RunG rt σs T pool wp cell sc m0 tk) where
  pre {σ d Sr} hr hk hrsp hSr := hRO.pre hr.1 hk hrsp hSr
  own {σ d q} hr ho := hRO.own hr.1 ho
  notOwn {σ d q} hr hq hm := hRO.notOwn hr.1 hq hm
  walk {σ d d' W} hr hk hs hW := by
    obtain ⟨h1, h2⟩ := hRO.walk hr.1 hk hs hW
    obtain ⟨ht, hc⟩ := keep_walk h hS htk hr.1 hs fun q hw => (hW q hw).elim .inl fun hw =>
      hw.elim (fun hw => .inr (.inl hw)) fun ⟨b, hf, _, hb⟩ => .inr (.inr ⟨src_fresh hf hb, b, hf.1.1, hb⟩)
    exact ⟨⟨h1, hr.2.1.keep ht hc, hr.2.2.keep ht⟩, h2⟩
  callG {σ σ' d d' Sr G} hSr hr hk hrsp hpost hng hkl hnew hG := by
    obtain ⟨h1, h2⟩ := hRO.callG hSr hr.1 hk hrsp hpost hng hkl hnew hG
    obtain ⟨ht, hc⟩ := keep_call h hS htk hr.1 hSr hrsp hpost (writeD_of_gift hG)
    exact ⟨⟨h1, hr.2.1.keep ht hc, hr.2.2.keep ht⟩, h2⟩
  handedG {σ σ' d d' Sr G b} hSr hr hk hrsp hpost hH hb hpos hG := hRO.handedG hSr hr.1 hk hrsp hpost hH hb hpos hG
  realloc {σ σ' d d' Sr G old} hSr hr hk hrsp hold hpost hown hG hlive hnew := by
    obtain ⟨h1, h2, h3⟩ := hRO.realloc hSr hr.1 hk hrsp hold hpost hown hG hlive hnew
    obtain ⟨ht, hc⟩ := keep_call h hS htk hr.1 hSr hrsp hpost (writeD_of_gift fun q hq =>
      (hG q hq).imp id fun ⟨x, hx, hin⟩ => ⟨x, (hold x hx).1, (hold x hx).2, hin⟩)
    exact ⟨⟨h1, hr.2.1.keep ht hc, hr.2.2.keep ht⟩, h2, h3⟩
  rod {σ d q} hr hq hm := hRO.rod hr.1 hq hm
  free {σ σ' d d' Sr b} hSr hr hk hrsp hf hbg hpost hlive := by
    obtain ⟨h1, h2⟩ := hRO.free hSr hr.1 hk hrsp hf hbg hpost hlive
    obtain ⟨ht, hc⟩ := keep_call h hS htk hr.1 hSr hrsp hpost (writeD_of_gift fun q hq => .inr ⟨b, hf, hbg, hq⟩)
    exact ⟨⟨h1, hr.2.1.keep ht hc, hr.2.2.keep ht⟩, h2⟩
  live {σ d b} hr hb hn ht := hRO.live hr.1 hb hn ht
  ready {σ d Sr} hr hk hrsp hSr := hRO.ready hr.1 hk hrsp hSr
  out {σ d Sr lines q} hr hk hrsp hSr hready hq := hRO.out hr.1 hk hrsp hSr hready hq
  rodK hr := hRO.rodK hr.1
  gpow hr := hRO.gpow hr.1
  dispatch {σ σ' d d' Sr lines W} hSr hr hk hrsp hready hpost hW hgt hfr hoff := by
    obtain ⟨h1, h2, h3, h4⟩ := hRO.dispatch hSr hr.1 hk hrsp hready hpost hW hgt hfr hoff
    exact ⟨⟨h1, fun b hb => .inr (hoff b hb), tabKeep_dispatch h hS htk hr.1 hr.2.2 hrsp hSr hready hpost hW⟩,
      h2, h3, h4⟩

/-- **`free` of the `Blocks`' buffer takes `RunG []` to `RunG (tkB a)`**: `RunD`'s (`hFT`), the freed block one of
`a.taken`, so its bytes sources (`RunD.mono`). -/
theorem freesTo_runG (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    (hFT : FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) (RunD rt σs T pool wp cell sc m0 [])
      (RunD rt σs T pool wp cell sc m0 (tkB a))) :
    FreesTo rt S σs T sc m0 (a.blocksBuf, 200 * a.blocksCap) (RunG rt σs T pool wp cell sc m0 [])
      (RunG rt σs T pool wp cell sc m0 (tkB a)) := by
  intro σ σ' d d' Sr hSr hr hk hrsp hbl hpost hlive
  obtain ⟨h1, h2⟩ := hFT hSr hr.1 hk hrsp hbl hpost hlive
  obtain ⟨⟨lines, hD⟩, -⟩ := id hr.1
  have hpos : 0 < 200 * a.blocksCap := (hD.1.2.1.2.2 _ hbl).2.2.2.2.1
  have htkB : tkB a = [(a.blocksBuf, 200 * a.blocksCap)] := by
    have : a.blocksCap ≠ 0 := fun h0 => by simp [h0] at hpos
    simp [tkB, this]
  have hm := RunD.mono (tk' := tkB a) (fun _ h => absurd h List.not_mem_nil) hr.1
  obtain ⟨ht, hc⟩ := keep_call h hS (fun _ hx => tkB_sub hx) hm hSr hrsp hpost fun q hq =>
    .inr (.inr ⟨.inr (.inr ⟨(a.blocksBuf, 200 * a.blocksCap),
      List.mem_append_left _ (htkB ▸ List.mem_singleton_self _), hq⟩), _, hbl, hq⟩)
  exact ⟨⟨h1, hr.2.1.keep ht hc, hr.2.2.keep ht⟩, h2⟩

/-- `RunG` is `RunD`. -/
theorem RunG.runD {tk : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (h : RunG rt σs T pool wp cell sc m0 tk σ d) : RunD rt σs T pool wp cell sc m0 tk σ d := h.1

end

end

end ProverAsm.Layout.X64.Build
