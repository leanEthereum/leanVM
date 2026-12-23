module

public import ProverAsm.Layout.X64.Build.S4
public import ProverAsm.Layout.X64.Build.S6Cuts
public import ProverAsm.Layout.X64.Build.EndModel

/-!
# The build's result at its stop

From D4 on the fragment's outer memory is `OutE`: S4's (`OutF`) and every block of `a.taken`, which S6 frees
(`widenE` widens a cut of S3's regions to it). At the stop `c8` (2656) the facts `P8` give the build's result:

- `TabKeep`: `TABLES`' 56 bytes as at the start, if built then;
- `P8`: S1's facts (`PB`), the `Pool` at ghost 83, `TabKeep`, the moved `mem_used` (ghost 271), and the runtime
  after the dispatches with `a.taken` freed (`DispatchRt`, `GPowTablesAt`), the `Witness`' blocks fresh, the trace
  at `536(%rsp)` with its blocks live and apart, the `Witness` at `1824(%rsp)` `build`'s for some chunk;
- `atEnd`: `P8` at `c8` gives `BuildPost`: RSP, RBP and the live slots from the cut's registers and frame words,
  `IN_TASK` clear from its word, memory as at the start outside the cut's dirty ranges (the frame, `IN_TASK`, the
  `Pool`, the blocks born in S2) and the outer memory.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Bus.Callees LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- The outer memory from D4 on: S4's (`OutF`), and every block of `a.taken`, which S6 frees. -/
def OutE (S : Nat) (σs : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (tb : BitVec 64)
    (m0 : MachineData) (a : BuildArgs) (q : BitVec 64) : Prop :=
  OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q ∨ InRegions a.taken q ∨
    InRange (addrOf gPowTablesLabel) 56 q

variable {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **The outer memory widened to every block of `a.taken`** at a cut of S3's regions with S4's facts. -/
theorem widenE (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    (hAr : A.rs = rs3) (hAl : A.labels = labs1) {R : RtState → MachineData → Prop}
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {t : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : ∀ g d, P g d → P4X R X σs T sc pool wp k tb m0 M t g d)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A P g st) :
    At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) A P g st := by
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -, -, h87⟩ := (hP _ _ hA.p).1
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  refine widen2 hA (fun _ h => h.imp_right (Or.imp_left fun ⟨x, hx, hin⟩ => ⟨x, tkB_sub hx, hin⟩))
    fun r b n hrb hnb i hi ho => ?_
  rcases ho with ho | ⟨x, hx, hin⟩ | ho
  · exact hA.outer r b n hrb hnb i hi (.inl ho)
  · exact taken_off3 h hS8 hA hAr hAl hg h83 h87 (hP _ _ hA.p).2 hb3 hx hrb hi hin
  · exact hA.outer r b n hrb hnb i hi (.inr (.inr ho))

end

section
variable [Host]

/-- `TABLES`' 56 bytes in `d` are the start's, if `TABLES` was built then. -/
def TabKeep (m0 d : MachineData) : Prop :=
  TablesBuilt m0.dmem → ∀ i < 56, d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
    m0.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i)

/-- **The facts at the stop** (`c8`): S1's (`PB`), the `Pool` at ghost 83, `TABLES` kept if built (`TabKeep`), the
moved `mem_used` (ghost 271); the runtime after the dispatches, `a.taken` freed (`DispatchRt`), `TABLES`' buffers
(`GPowTablesAt`); the `Witness`' blocks handed out (from the start's runtime, unmapped memory or the start's scratch lines); the trace at `536(%rsp)`, its blocks live, it and they apart and
off the stack; the `Witness` at `1824(%rsp)` `build`'s for some chunk. -/
def P8 (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (k : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB k (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 83 = pool ∧ TabKeep m0 d ∧ (g 271).toNat = a.memUsed ∧
  ∃ σ' chunk, 0 < chunk ∧ (∃ lines', DispatchRt rt σs σ' pool wp cell T sc a.taken lines' m0 d) ∧
    GPowTablesAt σ' d.dmem ∧
    (∀ b ∈ witnessBlocks d.dmem (frameAt m0 1824),
      Handed S σs σ' (InRegions (sc.blocks T)) m0 d b.1 b.2 ∧ b ∈ σ'.live) ∧
    TraceAt d.dmem (frameAt m0 536) a.trace a.bytecodeCount a.counts ∧
    (∀ b ∈ traceBlocks d.dmem (frameAt m0 536), b ∈ σ'.live) ∧
    Regions σ' d S ((frameAt m0 536, 224) :: traceBlocks d.dmem (frameAt m0 536)) ∧
    ∀ w, ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w →
      ProverAsm.Statement.WitnessAt (fun _ ↦ True) d.dmem (frameAt m0 1824) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList)) (fun d p ↦ LayoutAt d p a.layout)
        a.mem.len.log2 (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) keccakDepth
        a.trace.keccak.size

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- Region 0 of a cut of S3's regions is the frame, from `fragBase m0`. -/
theorem base0E {A : Cut2} (hAr : A.rs = rs3) {g : Nat → BitVec 64} {st : MachineState} {P}
    (hA : At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) A P g st) (d : MachineData) :
    (A.envAt k g d).base 0 = Fragment.fragBase m0 :=
  ProverAsm.Commit.X64.Keep.base0 hA (by rw [hAr]; rfl) d

/-- A frame word at offset `o + 8` of region 0 is at `frameAt m0 o`. -/
theorem frame_word {A : Cut2} (hAr : A.rs = rs3) {g : Nat → BitVec 64} {st : MachineState} {P}
    (hA : At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) A P g st) {o : Nat} {v : Sym}
    (hw : (⟨0, o + 8, 8, v⟩ : Write) ∈ A.words) :
    WordAt st.data.dmem (frameAt m0 o) 8 (v.eval (A.envAt k g st.data)).toNat := by
  have := cut_word8 hA hw
  rwa [base0E hAr hA, Fragment.fragBase_add m0 (Nat.le_add_left 8 o), Nat.add_sub_cancel] at this

omit [Host] in
/-- A byte at or past `b` and below `b + n` is in the `n` bytes from `b`. -/
theorem inRange_of_le {b p : BitVec 64} {n : Nat} (h1 : b.toNat ≤ p.toNat) (h2 : p.toNat < b.toNat + n) :
    InRange b n p := by
  unfold InRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  omega

/-- A byte of a region off the stack is not the stack's. -/
theorem off_notScratch {m : MachineData} {Sx : Nat} (hstk : StackOk m Sx) {b : BitVec 64} {n : Nat}
    (hoff : OffStack m Sx b n) {q : BitVec 64} (hq : InRange b n q) : ¬ scratchRet m Sx q := by
  obtain ⟨hS0, hS1, -⟩ := hstk
  obtain ⟨hnw, hap⟩ := hoff
  intro hs
  unfold scratchRet at hs
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_iff (by rw [Fragment.sub_toNat hS0]; omega), Fragment.sub_toNat hS0] at hs
  rw [inRange_iff hnw] at hq
  rw [Fragment.sub_toNat hS0] at hap
  omega

/-- **A buffer handed out along the fragment** (`FreshB`, no block given back) at the runtime `σ'` whose live blocks
are apart from its memory: handed out from the start's runtime, unmapped memory or the start's scratch lines,
as `BuildPost` states the `Witness`' buffers. -/
theorem handed_of_freshB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {σ' : RtState}
    {d : MachineData} {b : BitVec 64 × Nat} (hf : FreshB σs T sc [] σ' m0 b d) (hla : LiveApart σ' d.dmem) :
    Handed S σs σ' (InRegions (sc.blocks T)) m0 d b.1 b.2 ∧ b ∈ σ'.live := by
  obtain ⟨⟨hl, -, hmap, hnw, hsrc⟩, -, -⟩ := hf
  have hstk := h.rtPre.1
  refine ⟨⟨hmap, hnw, fun i hi => ⟨?_, hla.1 b hl i hi, ?_⟩⟩, hl⟩
  · rcases hsrc i hi with ho | hu | hr
    · exact .inl ho
    · exact .inr (.inl hu)
    · exact .inr (.inr (by simpa using hr))
  · rcases hsrc i hi with ho | hu | ⟨x, hx, hin⟩
    · exact fun hs => h.rtPre.2.2.2.1 _ hs ho
    · intro hs
      obtain ⟨j, hj, he⟩ := inRange_eq hs
      have := hstk.2.2 j hj
      unfold Unm at hu
      rw [← he, Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · rw [List.append_nil] at hx
      exact off_notScratch hstk (h.frame.2.2.2.2.2.2 x (line_reg hx)) hin

/-- **The build's result at the stop**: `P8` at `c8` gives `BuildPost`. -/
theorem atEnd (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutE S σs pool wp T sc tb m0 a) (fun _ _ => False) c8
      (P8 rt S σs T pool wp cell tb sc a k m0) g st) :
    BuildPost rt S σs T pool wp cell tb sc proveBuildLoc a m0 st.data := by
  obtain ⟨hB, h83, htk, h271, σ', chunk, hc, hD, hgp, hW, hT, hTl, hRg, hWit⟩ := hA.p
  have hfx := hA.fixed
  have hrsp : rspOf st.data = rspOf m0 := by
    have := hA.m.regs .rsp (.ptr 0 8) (by decide)
    simp only [Sym.eval] at this
    rw [base0E rfl hA] at this
    refine (show rspOf st.data = st.data.regs.get64 .rsp from rfl).trans (this.trans ?_)
    show Fragment.fragBase m0 + BitVec.ofInt 64 8 = _
    rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, Fragment.fragBase_add m0 (Nat.le_refl 8)]
    simp
  refine ⟨σ', chunk, hc, hrsp, hB.1, ?_, ?_, hD, hA.kept, ?_, hgp, ?_, hW, hT, hTl, hRg, hWit⟩
  · -- RBP the program
    intro r hr
    simp only [proveBuildLoc, List.mem_singleton] at hr
    subst hr
    have := hA.m.regs .rbp (.var Reg64.r12.idx) (by decide)
    simp only [Sym.eval] at this
    exact this.trans (hfx.regs .r12)
  · -- the live slots
    have hex := h.args.1
    have fw : ∀ {o : Nat} {j : Nat}, (⟨0, o + 8, 8, .var j⟩ : Write) ∈ c8.words →
        WordAt st.data.dmem (frameAt m0 o) 8 (g j).toNat := fun hw => frame_word rfl hA hw
    intro s hs
    simp only [proveBuildLoc, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show WordAt _ (frameAt m0 136) 8 (reg m0 .r13).toNat
      rw [show reg m0 .r13 = g 13 from (hfx.regs .r13).symm]
      exact fw (o := 136) (j := 13) (by decide)
    · show WordAt _ (frameAt m0 224) 8 (reg m0 .r12).toNat
      rw [show reg m0 .r12 = g 12 from (hfx.regs .r12).symm]
      exact fw (o := 224) (j := 12) (by decide)
    · show WordAt _ (frameAt m0 448) 8 (wordOf m0.dmem (off (proveBuildLoc.exec m0) 288) 8)
      rw [wordOf_usizeAt hex.2.2.2.2.2.2.2, ← h271]
      exact fw (o := 448) (j := 271) (by decide)
    · exact frame_word rfl hA (o := 920) (v := .lit 9223372036854775800) (by decide)
    · show WordAt _ (frameAt m0 1696) 8 (reg m0 .rbp).toNat
      rw [show reg m0 .rbp = g 7 from (hfx.regs .rbp).symm]
      exact fw (o := 1696) (j := 7) (by decide)
    · show WordAt _ (frameAt m0 1816) 8 (reg m0 .r14).toNat
      rw [show reg m0 .r14 = g 14 from (hfx.regs .r14).symm]
      exact fw (o := 1816) (j := 14) (by decide)
    · show WordAt _ (frameAt m0 2152) 8 (wordOf m0.dmem (off (proveBuildLoc.exec m0) 280) 8)
      have hcy := hex.2.2.2.2.2.2.1
      rw [wordOf_usizeAt hcy]
      have hb1 : (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0).base 1 = proveBuildLoc.exec m0 := by
        show ((c0.regions (startG (tb + addrOf inTaskDtpoffLabel) m0))[1]?.map (·.1)).getD 0 = _
        rw [c0_regions]
        rfl
      have h25 : g 25 = (a.cycles.toUInt64).toBitVec := by
        rw [hB.2.2.2.2.1 25 (by omega) (by omega), show sv σ0 25 = .load 1 280 8 from rfl]
        refine NativeRustcProverX64.Transcript.load_word ?_
        rw [hb1]
        exact hcy.2
      have := fw (o := 2152) (j := 25) (by decide)
      rwa [h25, UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcy.1] at this
  · -- `IN_TASK` clear
    have hw : (⟨4, 0, 1, .lit 0⟩ : Write) ∈ c8.words := by decide
    have hb4 : (c8.envAt k g st.data).base 4 = g 56 := rfl
    have := wordAt_of_digits (d := st.data.dmem) (a := (c8.envAt k g st.data).base 4 + BitVec.ofNat 64 0)
      (v := 0) (n := 1) (by decide) fun i hi => by
        rw [add_ofNat_add, show (0 : Nat) / 256 ^ i = (BitVec.ofNat 64 0).toNat / 256 ^ i by simp,
          ← ProverAsm.Commit.X64.Keep.byteOf_digit]
        exact hA.m.known _ hw i hi
    rwa [hb4, hB.2.2.2.1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · -- memory as at the start outside the cut's dirty ranges and the outer memory
    have h8 : 8 ≤ (rspOf m0).toNat := h.frame.1
    have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    have hSr : S ≤ (rspOf m0).toNat := h.rtPre.1.1
    intro p hp
    by_cases ht : TablesBuilt m0.dmem ∧ InRange (addrOf gPowTablesLabel) 56 p
    · obtain ⟨i, hi, rfl⟩ := inRange_eq ht.2
      exact htk ht.1 i hi
    have hOU : OutE S σs pool wp T sc tb m0 a p ∨ Unm m0 p → False := fun ho => by
      rcases ho with (ho | ho | ho) | hu
      · exact hp (.inl ho.1)
      · exact hp (.inr (.inr (.inr (.inl ho))))
      · exact hp (.inr (.inr (.inr (.inr ⟨fun hT => ht ⟨hT, ho⟩, ho⟩))))
      · exact hp (.inl (.inr (.inr (.inl hu))))
    refine hA.frame p fun hx => ?_
    rcases hx with ⟨q, hq, b, sz, hb, hl, hh⟩ | hf | ho | hu
    · have hreg : ∀ {r j n}, rs3[r]? = some (j, n) → (c8.envAt k g st.data).regions[r]? = some (b, sz) →
          b = g j ∧ sz = n := fun {r j n} h3 hb' => by
        rw [show (c8.envAt k g st.data).regions = c8.regions g from rfl, Cut.regions_get,
          show c8.rs = rs3 from rfl, h3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        exact ⟨hb'.1.symm, hb'.2.symm⟩
      have hg17 : (g 17).toNat = (rspOf m0).toNat - 8 := by
        rw [show g 17 = rspOf m0 - BitVec.ofNat 64 8 by rw [← hfx.base]; simp]
        exact Fragment.sub_toNat h8
      have hfr : ∀ o < 2888, (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho => by
        simp only [frameAt, off, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [show c8.dirty = [(0, 0, 480), (0, 488, 2896), (4, 0, 1), (19, 0, 640), (21, 0, 864),
        (22, 0, 648), (24, 0, 3360)] from rfl, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hl hh
      · obtain ⟨rfl, -⟩ := hreg (r := 0) rfl hb
        by_cases hlo : p.toNat < (rspOf m0).toNat
        · refine hp (.inl (.inl ?_))
          unfold scratch InRange
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [Fragment.sub_toNat hSr]; omega)),
            Fragment.sub_toNat hSr]
          omega
        · refine hp (.inr (.inr (.inl ⟨(frameAt m0 0, 472), by simp [proveBuildLoc], inRange_of_le ?_ ?_⟩)))
          all_goals rw [hfr 0 (by omega)]; omega
      · obtain ⟨rfl, -⟩ := hreg (r := 0) rfl hb
        refine hp (.inr (.inr (.inl ⟨(frameAt m0 480, 2408), by simp [proveBuildLoc], inRange_of_le ?_ ?_⟩)))
        all_goals rw [hfr 480 (by omega)]; omega
      · obtain ⟨rfl, -⟩ := hreg (r := 4) rfl hb
        exact hp (.inr (.inl (by rw [← hB.2.2.2.1]; exact inRange_of_le (by omega) (by omega))))
      · obtain ⟨rfl, -⟩ := hreg (r := 19) rfl hb
        refine hp (.inl (.inr (.inr (.inr (.inl (.inl ?_))))))
        rw [← h83]
        exact inRange_of_le (by omega) (by unfold poolBytes; omega)
      all_goals
        obtain ⟨-, hsz⟩ := hreg rfl hb
        have hpb := eq_add_sub b p
        have hlt : (p - b).toNat < sz := by
          have h3360 : 16 * nCols = 3360 := rfl
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]; omega
        have hbr := fun hr => hA.born _ hr b sz hb _ hlt
        rcases hbr (by decide) with ho | hu
        · exact hOU (.inl (hpb ▸ ho))
        · exact hOU (.inr (by rw [hpb]; unfold Unm; rw [hu]; rfl))
    · exact hf
    · exact hOU (.inl ho)
    · exact hOU (.inr hu)

end

end

end ProverAsm.Layout.X64.Build
