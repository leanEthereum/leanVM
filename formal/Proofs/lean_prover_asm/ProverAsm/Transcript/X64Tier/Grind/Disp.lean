module

public import ProverAsm.Transcript.X64Tier.Grind.Reserve
public import ProverAsm.Transcript.X64Tier.Grind.DispatchCall
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `grind`'s window dispatch in the window loop

From the dispatch's cut (`disp`, 153) with two threads or more, `disp_pre` gives `DispatchPre`
for the runtime state `σ'` and the scratches' lines `lines'` after the windows so far. The frame
is `F`, the entry's RSP less 664. Then `DispatchSpec` reaches directive 259. There `join_at` gives
the join's cut (`joinW`) with window `n`'s first hit in `best`, which `find_first` determines
(`findFirst_deterministic`). The runtime is composed with the earlier windows' by
`DispatchRt.trans`. `disp_step` is the
window's dispatch, as `loop_spec` asks it.

What the dispatch writes (`DispatchMem`, the lock's slots and `best`) is the frame, outer memory
(`Out`) or memory unmapped at the entry (`disp_cover`). It writes no byte of
the tables, the state, its blocks, or the frame from `F` but those slots (`disp_keep`).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (DispatchRt DispatchMem Scratches)
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)

set_option Elab.async false

@[expose] public section

/-- The scratches after the windows so far: the entry's cells, the lines `lines'`. -/
abbrev scOf (c : Call) (lines' : Nat → BitVec 64 × Nat) : Scratches := { c.sc with lines := lines' }

/-- The dispatch's frame: the entry's RSP less 664. -/
abbrev Fd (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 664

/-- A byte of one byte from `a` is `a`. -/
theorem eq_of_inRange1 {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists h
  obtain rfl : i = 0 := by omega
  exact BitVec.add_zero _

/-- The words the window loop's cuts know (`winWords`) lie in the frame from offset `36`, past
`best` or below it. -/
theorem winWords_off : ∀ w ∈ winWords, w.r = 0 ∧ 36 ≤ w.off ∧ w.off + w.n ≤ 680 ∧
    (w.off + w.n ≤ 88 ∨ 96 ≤ w.off) := by
  decide

/-- **A piece between two cuts of the same regions and ghosts that may unmap memory**: `At2.ofPiece` for a piece that keeps the
regions mapped (`hmapped`) and, from the entry on, all but what the function may release (`hkept`). -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.ofPieceOff [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H A P g st rel) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born)
    (hdirty : ∀ q ∈ A.dirty, q ∈ B.dirty) (hH : ∀ a, H g a → H' g a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n, (st'.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hkept : KeptRel rel m0.dmem st'.data.dmem) {W : BitVec 64 → Prop}
    (hframe : SameOutside st.data.dmem st'.data.dmem W)
    (hW : ∀ a, W a → InLim (B.envAt k g st'.data) B.dirty a ∨ H' g a ∨ Out a ∨ Unm m0 a)
    (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g st'.data))
    (hwords : ∀ w ∈ B.words, w ∈ A.words ∧
      w.v.eval (B.envAt k g st'.data) = w.v.eval (A.envAt k g st.data) ∧
      ∀ i < w.n, ¬W ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hl : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g st'.data) =
      (B.envAt k g st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st'.data)).toNat < q.2)
    (hv : B.vregs = []) (hP : P' g st'.data) : At2 k m0 fsz Out H' B P' g st' rel := by
  have hreg : B.regions g = A.regions g := regions_same hrs fun _ _ => rfl
  have hregE : (B.envAt k g st'.data).regions = (A.envAt k g st.data).regions := hreg
  have hroE : (B.envAt k g st'.data).roRegions = (A.envAt k g st.data).roRegions := hro
  have hb : ∀ r, (B.envAt k g st'.data).base r = (A.envAt k g st.data).base r := fun r => by
    show (((B.regions g)[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
    rw [hreg]
  have hwf := hA.wf
  have hm : Match (B.envAt k g st'.data) B.S st'.data := by
    refine Cut2.match_of hregs (fun w hw i hi => ?_) (fun p hp => ?_) hal (fun p hp => by rw [hv] at hp; cases hp) hbd
    · obtain ⟨hwA, hval, hnot⟩ := hwords w hw
      show st'.data.dmem.get? ((B.envAt k g st'.data).base w.r + _) = some (Sym.byteOf (w.v.eval (B.envAt k g st'.data)) i)
      rw [hb, hframe _ (hnot i hi), hval]
      exact hA.m.known w hwA i hi
    · show (B.envAt k g st'.data).base p.2 = _
      rw [hb]
      exact hA.m.labels p.1 p.2 (hl p hp)
  refine ⟨hpc, hA.fixed,
    ⟨fun r b n hb => hwf.noWrap r b n (hregE ▸ hb), fun r b n hb => hmapped r b n (hreg ▸ hb),
      fun r r' b b' n n' hr hne hb hb' => hwf.disjointOf r r' b b' n n' (hroE ▸ hr) hne (hregE ▸ hb) (hregE ▸ hb')⟩,
    hm, hkept, fun a ha => ?_, fun r b n hb hr => ?_, fun r hr b n hb => ?_, hP⟩
  · rw [hframe a fun hw => ha (hW a hw)]
    refine hA.frame a fun h => ha ?_
    rcases h with h | h | h | h
    · exact .inl (inLim_mono hregE hdirty h)
    · exact .inr (.inl (hH a h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rw [hreg] at hb
    rw [hborn] at hr
    exact hA.outer r b n hb hr
  · rw [hreg] at hb
    rw [hborn] at hr
    exact hA.born r hr b n hb

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- The entry's RSP, as a number, and the frame's. -/
theorem fd_toNat : (Fd c).toNat = (rspOf c.m0).toNat - 664 := by
  have := he.stack.1
  have := n_ge c
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of the tables, the state or its blocks is none of the stack. -/
theorem rest_not_stk {q : BitVec 64} (hq : InRegions c.rest q) : ¬InRange c.stk.1 c.stk.2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  have hnw : NoWrap r.1 r.2 := Disjoint.noWrap he.disj r (List.mem_cons_of_mem _ hr)
  obtain ⟨j, hj, rfl⟩ := InRange.exists hin
  exact not_inRange_of_apart (Apart.symm (he.stk_apart r hr)) hnw he.stk_nw hj

/-- A byte of the stack, the tables, the state or its blocks is none of the shared memory. -/
theorem rest_not_shared {q : BitVec 64} (hq : InRegions (c.stk :: c.rest) q) :
    ¬GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem q := fun h =>
  let ⟨r, hr, hin⟩ := hq
  (he.shared q h).1 ⟨r, List.mem_append_left _ hr, hin⟩

/-- A byte of the stack, the tables, the state or its blocks is none of the pool's or its threads'. -/
theorem rest_not_pool {q : BitVec 64} (hq : InRegions (c.stk :: c.rest) q) : ¬PoolByte c q := fun h =>
  let ⟨r, hr, hin⟩ := hq
  (he.pool_off h).1 ⟨r, List.mem_append_left _ hr, hin⟩

/-- A byte of the stack, the tables, the state or its blocks is in none of the entry's scratches. -/
theorem rest_not_sc {q : BitVec 64} (hq : InRegions (c.stk :: c.rest) q) :
    ¬InRegions (c.sc.regions c.T) q := fun h => he.scratch q h hq

omit he in
/-- **A byte a later scratch line holds** that is not the runtime's at the entry and mapped then
lies in an entry scratch's line. -/
theorem line_src {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 d) {i : Nat}
    (hi : i < c.T) {q : BitVec 64} (hq : InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q)
    (hown : ¬c.σ.own q) (hmap : (c.m0.dmem.get? q).isSome) : InRegions (c.sc.regions c.T) q := by
  rcases hrt.2.2.2.2.1 i hi q hq with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, -⟩
  · exact absurd h hown
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, h⟩
  · cases hr

omit [Kraken.Labels] he in
/-- A byte in an entry scratch's cell. -/
theorem cell_sc {i : Nat} (hi : i < c.T) {q : BitVec 64}
    (hq : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) :
    InRegions (c.sc.regions c.T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, hq⟩

/-- **What a later dispatch may write** (its `DispatchMem` and the frame's slots) holds no byte of
the stack, the tables, the state or its blocks that is not the runtime's at the entry, mapped then,
neither below `F` (the dispatch's stack) nor one of the frame's slots. -/
theorem disp_keep {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 d)
    (hk : KeptRel (rtRel c.R0) c.m0.dmem d.dmem) (hF : rspOf d = Fd c) {q : BitVec 64}
    (hq : InRegions (c.stk :: c.rest) q) (hown : ¬c.σ.own q) (hmap : (c.m0.dmem.get? q).isSome)
    (hlo : ¬scratch d (dispatchStack c.S) q) (hfw : ¬dispatchFrameW (Fd c) q) :
    ¬(DispatchMem (dispatchStack c.S) σ' c.p c.wp c.T (scOf c lines') d q ∨
      dispatchFrameW (rspOf d) q) := by
  have hown' : ¬σ'.own q := (rest_rt he hq hown hrt hmap fun ⟨_, hr, _⟩ => by cases hr).1
  have hmap' : (d.dmem.get? q).isSome := Call.kept_at hk (not_R0_of he hq hown hmap) hmap
  have hnone : ¬(d.dmem.get? q).isNone := by
    rw [Option.isNone_iff_eq_none]; intro h; rw [h] at hmap'; exact absurd hmap' (by decide)
  rintro ((hs | ho | hn | hp | (⟨i, hi, hsc⟩ | ho | hn)) | hf)
  · exact hlo hs
  · exact hown' ho
  · exact hnone hn
  · exact rest_not_pool he hq (hp.elim (.of_later hrt) (.of_late hrt))
  · rcases hsc with h | h
    · exact rest_not_sc he hq (cell_sc hi h)
    · exact rest_not_sc he hq (line_src hrt hi h hown hmap)
  · exact hown' ho
  · exact hnone hn
  · rw [hF] at hf
    exact hfw hf

omit [Kraken.Labels] he in
/-- The dispatch's stack below `F` and the frame fit the call's stack. -/
theorem ds_le : dispatchStack c.S + 664 ≤ c.n := by
  show c.S + drainFrame + 8 + 664 ≤ grindStack c.S
  unfold grindStack
  have := Nat.le_max_right (max duplexStack firstNonceStack) (c.S + drainFrame)
  omega

/-- **A byte of the stack from `F`**: the frame's bytes from offset `8` (`F`) and the return
address, not the runtime's, mapped at the entry, none below `F`. -/
theorem frame_byte {d : MachineData} (hF : rspOf d = Fd c) {o : Nat} (ho : o < 672) :
    InRegions (c.stk :: c.rest) (Fd c + BitVec.ofNat 64 o) ∧ ¬c.σ.own (Fd c + BitVec.ofNat 64 o) ∧
      (c.m0.dmem.get? (Fd c + BitVec.ofNat 64 o)).isSome ∧
      ¬scratch d (dispatchStack c.S) (Fd c + BitVec.ofNat 64 o) ∧
      (Fd c + BitVec.ofNat 64 o).toNat = (Fd c).toNat + o := by
  have h2 := he.stack.2.1
  have hf := fd_toNat he
  have hT : (Fd c + BitVec.ofNat 64 o).toNat = (Fd c).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hin : InRange (rspOf c.m0 - BitVec.ofNat 64 672) 680 (Fd c + BitVec.ofNat 64 o) := by
    have hb := base_toNat he
    unfold InRange
    rw [BitVec.toNat_sub, hT, hb]
    omega
  have hstk := (frame_in he hin).1
  refine ⟨⟨_, List.mem_cons_self .., hstk⟩, he.scrRet _ hstk, ?_, fun hs => ?_, hT⟩
  · obtain ⟨j, hj, e⟩ := InRange.exists hin
    rw [e]
    exact frame_mapped he j hj
  · have h1 := he.stack.1
    have := ds_le (c := c)
    have hsub := DispCall.toNat_subN (a := Fd c) (x := dispatchStack c.S) (by omega)
    unfold scratch InRange at hs
    rw [hF, BitVec.toNat_sub, hT, hsub] at hs
    have := (Fd c).isLt
    omega

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

omit he in
/-- **A byte off the call's memory but the tables, and off the runtime's, at a window cut**, but `IN_TASK` and the pool's
and its threads' memory, mapped at the entry, is as at the entry. -/
theorem shared_keep {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH A P g st (rtRel c.R0))
    (hdirty : ∀ a, InLim (A.envAt k g st.data) A.dirty a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.it 1 a) {q : BitVec 64}
    (hoff : ¬InRegions (c.stk :: (c.ps, psSize) :: c.h.blocks ++ c.sc.regions c.T) q ∧ ¬c.σ.own q)
    (hit : ¬InRange c.it 1 q) (hp : ¬PoolByte c q)
    (hmap : (c.m0.dmem.get? q).isSome) : st.data.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hreg, hown⟩ := hoff
  have hnone : ¬(c.m0.dmem.get? q).isNone := by
    rw [Option.isNone_iff_eq_none]; intro h; rw [h] at hmap; exact absurd hmap (by decide)
  have hsc : ¬InRegions (c.sc.regions c.T) q := fun ⟨r, hr, h⟩ => hreg ⟨r, List.mem_append_right _ hr, h⟩
  refine hA.frame q fun h => ?_
  rcases h with h | h | h | h
  · rcases hdirty q h with h | h
    · exact hreg ⟨_, List.mem_append_left _ (List.mem_cons_self ..), h⟩
    · exact hit h
  · exact h
  · rcases h with h | h | h | (⟨i, hi, hs⟩ | h | h) | ⟨b, hb, h⟩
    · exact hreg ⟨_, List.mem_append_left _ (List.mem_cons_self ..),
        InRange.mono h (by show c.n - 672 ≤ c.n + 8; omega)⟩
    · exact hown h
    · exact hp h.2
    · rcases hs with hs | hs
      · exact hsc (cell_sc hi hs)
      · exact hsc ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, hs⟩
    · exact hown h
    · exact hnone h
    · exact hreg ⟨b, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)))), h⟩
  · exact hnone h

omit he in
/-- **A word a cut knows**, of 8 bytes, is in memory. -/
theorem known_word {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k c.m0 672 (Out c) H A P g st (rtRel c.R0)) {w : Write} (hw : w ∈ A.words) (hn : w.n = 8) :
    WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8
      (w.v.eval (A.envAt k g st.data)).toNat :=
  wordAt_of_bytes fun i hi => by rw [addr_add]; exact hA.m.known w hw i (hn ▸ hi)

/-- **The frame at a window cut**: region 0 at the frame's base `F - 8`, RSP `F`. -/
theorem win_frame {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 672 (Out c) NoH A P g st (rtRel c.R0)) (hrs : A.rs = rsW)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) :
    (A.envAt k g st.data).base 0 = g 17 ∧ (∀ o, 8 ≤ o → g 17 + BitVec.ofNat 64 o = Fd c + BitVec.ofNat 64 (o - 8)) ∧
      rspOf st.data = Fd c := by
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 680) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hrs]; rfl
  have h8 : g 17 + BitVec.ofNat 64 8 = Fd c := by
    have h1 := he.stack.1
    have hn := n_ge c
    show _ = rspOf c.m0 - _
    rw [← hA.fixed.base]
    apply BitVec.eq_of_toNat_eq
    have := (g 17).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨Env.base_eq hb0, fun o ho => ?_, ?_⟩
  · rw [← h8, addr_add, show 8 + (o - 8) = o by omega]
  · rw [show rspOf st.data = _ from (hA.m.regs .rsp _ hrsp).trans (eval_ptr hb0 8), h8]

/-- **The job's invariant at the dispatch** (`GrindInv`): the closure's environment on the frame
(the window loop's words), `best` mapped, the tables as at the entry, the lane, the bits `17`, the
window's nonces below `2^64`, `best` apart from what the closure reads and from the tables. -/
theorem disp_inv {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0)) :
    GrindInv (frameData (Fd c)) (frameEnv (Fd c)) (tmplOf c.sponge) (posOf c.sponge)
      Whir.queryGrindingBits (512 * n) st.data.dmem := by
  obtain ⟨⟨-, -, htm, hpos, h34, hn, -, h33, -⟩, -⟩ := hA.p
  obtain ⟨hb0, hFo, hrspF⟩ := win_frame he hA rfl rfl
  have hf := fd_toNat he
  set F := Fd c with hF
  set E := disp.envAt k g st.data with hE
  have h2 := he.stack.2.1
  have hFT : ∀ o, o < 672 → (F + BitVec.ofNat 64 o).toNat = F.toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have kw : ∀ (o : Nat) (v : Sym), (⟨0, o, 8, v⟩ : Write) ∈ disp.words →
      WordAt st.data.dmem (g 17 + BitVec.ofNat 64 o) 8 (v.eval E).toNat := fun o v hw => by
    have := known_word hA hw rfl
    rwa [hb0] at this
  have hp : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval E = g 17 + BitVec.ofNat 64 o := fun o => by
    show E.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
  have w96 := kw 96 (.ptr 0 ((88 : Nat) : Int)) (by decide)
  have w104 := kw 104 (.ptr 0 ((144 : Nat) : Int)) (by decide)
  have w144 := kw 144 (.ptr 0 ((160 : Nat) : Int)) (by decide)
  have w152 := kw 152 (.ptr 0 ((136 : Nat) : Int)) (by decide)
  have w136 := kw 136 (.var 33) (by decide)
  have w160 := kw 160 (.ptr 0 ((424 : Nat) : Int)) (by decide)
  have w168 := kw 168 (.ptr 0 ((80 : Nat) : Int)) (by decide)
  have w176 := kw 176 (.ptr 0 ((36 : Nat) : Int)) (by decide)
  have w80 := kw 80 (.var 30) (by decide)
  rw [hp, hFo 96 (by decide), hFo 88 (by decide)] at w96
  rw [hp, hFo 104 (by decide), hFo 144 (by decide)] at w104
  rw [hp, hFo 144 (by decide), hFo 160 (by decide)] at w144
  rw [hp, hFo 152 (by decide), hFo 136 (by decide)] at w152
  rw [hp, hFo 160 (by decide), hFo 424 (by decide)] at w160
  rw [hp, hFo 168 (by decide), hFo 80 (by decide)] at w168
  rw [hp, hFo 176 (by decide), hFo 36 (by decide)] at w176
  rw [hFo 136 (by decide)] at w136
  rw [hFo 80 (by decide)] at w80
  have hw : (Sym.var 33).eval E = g 33 := rfl
  have hl : (Sym.var 30).eval E = g 30 := rfl
  rw [hw, h33, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at w136
  rw [hl, hpos] at w80
  -- The bits: the first byte of the frame's word at offset 36, `17`.
  have wbits : WordAt st.data.dmem (F + 28#64) 1 Whir.queryGrindingBits := by
    refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
    obtain rfl : i = 0 := by omega
    have hk := hA.m.known ⟨0, 36, 4, .lit 17⟩ (by decide) 0 (by decide)
    rw [hb0, hFo (36 + 0) (by decide)] at hk
    rw [BitVec.add_zero]
    exact hk.trans rfl
  have htm' : BytesAt st.data.dmem (F + 416#64) (lanesBytes (tmplOf c.sponge)) := by
    rw [hFo 424 (by decide)] at htm
    exact htm
  have htabs : ∀ q, InRegions (tableRegions firstNonceTables) q →
      st.data.dmem.get? q = c.m0.dmem.get? q :=
    fun q hq => tables_keep he hA (fun a h => dirtyW he rfl rfl
      (by rw [← hA.fixed.base, BitVec.add_sub_cancel]) h34 h) hq
  refine ⟨⟨w96, ?_, w144, ?_, w136, w160, ?_, ?_, htm', w80, wbits⟩, fun i hi => ?_, fun t ht => ?_,
    posOf_lt (FsAt.count_le he.fs), by decide, by omega, fun r hr => ?_⟩
  · rwa [show frameData F + 8#64 = F + BitVec.ofNat 64 96 from addr_add F 88 8]
  · rwa [show (frameEnv F).ctx + 8#64 = F + BitVec.ofNat 64 144 from addr_add F 136 8]
  · rwa [show (frameEnv F).inner + 8#64 = F + BitVec.ofNat 64 160 from addr_add F 152 8]
  · rwa [show (frameEnv F).inner + 16#64 = F + BitVec.ofNat 64 168 from addr_add F 152 16]
  · obtain ⟨hreg, hown, hm, -, -⟩ := frame_byte he hrspF (o := 80 + i) (by omega)
    rw [← addr_add] at hm hreg hown
    exact Call.kept_at hA.kept (not_R0_of he hreg hown hm) hm
  · obtain ⟨⟨hb, hal⟩, -, hnw, -⟩ := he.tables t ht
    refine ⟨fun i hi => ?_, hnw, hal⟩
    rw [htabs _ ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inRange_add _ hi⟩]
    exact hb i hi
  · -- `best` apart from what the closure reads and from the tables.
    have hbT : (F + 80#64).toNat = F.toNat + 80 := hFT 80 (by decide)
    have hbnw : NoWrap (F + 80#64) 8 := by unfold NoWrap; rw [hbT]; omega
    dsimp only [frameEnv]
    rcases List.mem_append.mp hr with hr | hr
    · simp only [GrindEnv.reads, frameEnv, frameData, List.mem_cons, List.not_mem_nil, or_false] at hr
      refine ⟨fun x hx => ?_, List.pairwise_pair.mpr ?_⟩
      · rcases List.mem_pair.mp hx with rfl | rfl
        · exact hbnw
        · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold NoWrap <;>
            first
            | rw [hFT _ (by decide)]; omega
      · unfold Apart
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hbT, hFT _ (by decide)] <;> omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      have hr' : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ c.rest :=
        List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      have hnwT := Disjoint.noWrap he.disj _ (List.mem_cons_of_mem _ hr')
      have hap := he.stk_apart _ hr'
      obtain ⟨hs, -, -, -, -⟩ := frame_byte he hrspF (o := 80) (by decide)
      have hst := he.stack.1
      have hsT := stk_toNat he
      have hstl : c.stk.2 = c.n + 8 := rfl
      refine ⟨fun x hx => ?_, List.pairwise_pair.mpr ?_⟩
      · rcases List.mem_pair.mp hx with rfl | rfl
        · exact hbnw
        · exact hnwT
      · have := n_ge c
        unfold Apart at hap ⊢
        rw [hbT]
        rw [hsT] at hap
        omega

/-- A byte of the call's stack is mapped at the entry. -/
theorem stk_mapped {q : BitVec 64} (hq : InRange c.stk.1 c.stk.2 q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨j, hj, rfl⟩ := InRange.exists hq
  exact he.stack.2.2 j hj

/-- **`DispatchPre` at the window's dispatch** (`disp`, with two threads or more), for the runtime
`σ'` and the scratches' lines `lines'` after the windows so far: window `n`'s first batch `512 n`,
the template and lane of the state, `17` bits. -/
theorem disp_pre (htb : c.sc.tbs 0 = c.tb) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0))
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 st.data) :
    DispatchPre k c.rt c.S c.cell σ' c.T c.p c.wp (scOf c lines') c.it (tmplOf c.sponge)
      (posOf c.sponge) Whir.queryGrindingBits (512 * n) st := by
  obtain ⟨⟨-, hdf, -, -, h34, hn, -, h33, -⟩, h2⟩ := hA.p
  obtain ⟨hb0, hFo, hrspF⟩ := win_frame he hA rfl rfl
  have hf := fd_toNat he
  have hst2 := he.stack.2.1
  have hst1 := he.stack.1
  have hds := ds_le (c := c)
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hdirty : ∀ a, InLim (disp.envAt k g st.data) disp.dirty a →
      InRange c.stk.1 c.stk.2 a ∨ InRange c.it 1 a := fun a h => dirtyW he rfl rfl hg17 h34 h
  have hb3 : (disp.envAt k g st.data).base 3 = c.it := (Env.base_eq (b := g 34) (n := 1) rfl).trans h34
  have kw : ∀ (o : Nat) (v : Sym), (⟨0, o, 8, v⟩ : Write) ∈ disp.words →
      WordAt st.data.dmem (g 17 + BitVec.ofNat 64 o) 8 (v.eval (disp.envAt k g st.data)).toNat :=
    fun o v hw => by
      have := known_word hA hw rfl
      rwa [hb0] at this
  have E0 := dispatchPre_of_grindPre he
  have hitR : ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem c.it := he.itReads
  -- Bytes of the shared memory but `IN_TASK`, the pool's and its threads' are as at the entry.
  have keepS : ∀ {q : BitVec 64}, GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem q ∨ GrindRo q →
      ¬InRange c.it 1 q → ¬PoolByte c q → (c.m0.dmem.get? q).isSome →
      st.data.dmem.get? q = c.m0.dmem.get? q := fun {q} hg hit hp hmap =>
    shared_keep hA hdirty (hg.elim (fun hg => off_call (he.shared q hg)) (he.ro q)) hit hp hmap
  have hvt40 : ∀ i < 8, InRange (addrOf grindVtableLabel) 48
      (addrOf grindVtableLabel + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi => by
    rw [addr_add]; exact inRange_add _ (by unfold vtableCall; omega)
  have vtNotIt : ∀ {q : BitVec 64}, InRange (addrOf grindVtableLabel) 48 q → ¬InRange c.it 1 q :=
    fun {q} hq hit => he.itVt q ⟨_, List.mem_singleton_self _, hit⟩
      ⟨(addrOf grindVtableLabel, vtableCall + 8), by simp [vtableRegions, dispatchVtables, grindVtables], hq⟩
  -- The area and the tables: the stack, the tables, none the runtime's, mapped.
  have areaF : ∀ q, InRange (dispatchArea c.S (rspOf st.data)).1 (dispatchArea c.S (rspOf st.data)).2 q →
      InRange c.stk.1 c.stk.2 q := fun q hq => area_stk he (by rwa [hrspF] at hq)
  have offReg : ∀ q, (InRange (dispatchArea c.S (rspOf st.data)).1 (dispatchArea c.S (rspOf st.data)).2 q ∨
      InRegions (tableRegions firstNonceTables) q) →
      InRegions (c.stk :: c.rest) q ∧ ¬c.σ.own q ∧ (c.m0.dmem.get? q).isSome := fun q hq => by
    rcases hq with ha | ⟨r, hr, hin⟩
    · have hs := areaF q ha
      exact ⟨⟨_, List.mem_cons_self .., hs⟩, he.scrRet q hs, stk_mapped he hs⟩
    · exact ⟨⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩,
        he.notOwned q ⟨r, List.mem_cons_of_mem _ hr, hin⟩, (Entry.tables_off he ⟨r, hr, hin⟩).1⟩
  -- A byte off the call's memory and the runtime's at the entry, mapped then, at the dispatch.
  have offRo : ∀ {q : BitVec 64}, ¬InRegions (c.stk :: (c.ps, psSize) :: c.h.blocks ++ c.sc.regions c.T) q ∧ ¬c.σ.own q →
      (c.m0.dmem.get? q).isSome → ¬InRegions ((scOf c lines').regions c.T) q ∧ ¬σ'.own q ∧
        ¬InRange (dispatchArea c.S (rspOf st.data)).1 (dispatchArea c.S (rspOf st.data)).2 q := fun {q} hoff hmap => by
    refine ⟨fun ⟨r, hr, hin⟩ => ?_, shared_rt hoff hmap hrt (by simp),
      fun ha => hoff.1 ⟨_, List.mem_append_left _ (List.mem_cons_self ..), areaF q ha⟩⟩
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hoff.1 ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_self ..⟩), hin⟩
    · rw [List.mem_singleton.mp hr] at hin
      obtain ⟨r', hr', hin'⟩ := line_src hrt (List.mem_range.mp hi) hin hoff.2 hmap
      exact hoff.1 ⟨r', List.mem_append_right _ hr', hin'⟩
  -- And one off the tables too.
  have offAll : ∀ {q : BitVec 64}, ¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q →
      (c.m0.dmem.get? q).isSome → ¬InRegions ((scOf c lines').regions c.T ++ tableRegions firstNonceTables) q ∧ ¬σ'.own q ∧
        ¬InRange (dispatchArea c.S (rspOf st.data)).1 (dispatchArea c.S (rspOf st.data)).2 q := fun {q} hoff hmap => by
    obtain ⟨h1, h2, h3⟩ := offRo (off_call hoff) hmap
    refine ⟨fun ⟨r, hr, hin⟩ => ?_, h2, h3⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h1 ⟨r, hr, hin⟩
    · exact hoff.1 ⟨r, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr)), hin⟩
  refine
    { pc := hA.pc
      align := by rw [hrspF, hf]; have := he.align; omega
      r15 := (hA.m.regs .r15 _ rfl).trans h33
      r14 := by
        rw [show reg st.data .r14 = _ from hA.m.regs .r14 (.ptr 3 0) rfl]
        show (disp.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
        rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rbp := hA.m.regs .rbp _ rfl
      df := hdf
      two := h2
      itEq := by
        show c.tb + _ = c.sc.tbs 0 + _
        rw [htb]
      ready := hrt.2.2.1
      pool := by
        have h := hrt.2.2.1.1.2.1 h2
        change PoolPre _ _ _ (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) _ _ _ at h
        rwa [htb] at h
      inTask := by
        refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
        obtain rfl : i = 0 := by omega
        have hk := hA.m.known ⟨3, 0, 1, .lit 1⟩ (by decide) 0 (by decide)
        rw [hb3] at hk
        exact hk.trans rfl
      topoNw := he.topoNw
      poolNw := he.poolNw
      panicNw := he.panicNw
      rtAt := hrt.1
      inv := by rw [hrspF]; exact disp_inv he hA
      best := by
        have := kw 88 (.lit 18446744073709551615) (by decide)
        rw [hFo 88 (by decide)] at this
        rw [hrspF]; exact this
      window := by
        have := kw 136 (.var 33) (by decide)
        rw [hFo 136 (by decide), show (Sym.var 33).eval (disp.envAt k g st.data) = g 33 from rfl, h33,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        rw [hrspF]; exact this
      stack := by
        refine ⟨by rw [hrspF, hf]; omega, by rw [hrspF, hf]; omega, fun i hi => ?_⟩
        have hq : InRange c.stk.1 c.stk.2 (rspOf st.data - BitVec.ofNat 64 (dispatchStack c.S) +
            BitVec.ofNat 64 i) := by
          have hsT := stk_toNat he
          have hsub := DispCall.toNat_subN (a := Fd c) (x := dispatchStack c.S) (by omega)
          have hstl : c.stk.2 = c.n + 8 := rfl
          rw [DispCall.inRange_toNat c.stk.2 hsT (by omega), hrspF, toNat_add_ofNat _ _ (by omega), hsub]
          omega
        exact stk_kept he hA.kept hq
      frameNw := by unfold NoWrap frameBytes; rw [hrspF, hf]; omega
      frameMapped := fun o ho => by
        rw [hrspF]
        obtain ⟨hreg, hown, hm, -, -⟩ := frame_byte he hrspF ho
        exact Call.kept_at hA.kept (not_R0_of he hreg hown hm) hm
      itSlot := by
        have := kw 64 (.ptr 3 0) (by decide)
        rw [hFo 64 (by decide), show (Sym.ptr 3 0).eval (disp.envAt k g st.data) = c.it by
          show (disp.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
          rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]] at this
        rw [hrspF]; exact this
      vt := ⟨he.vt.1.of_agree fun i hi => keepS (.inr (.inl (hvt40 i hi))) (vtNotIt (hvt40 i hi))
          (by have hvp := he.pool_vt (vtableCall + i) (by unfold vtableCall; omega); rwa [← addr_add] at hvp)
          (he.vt.1.1 i hi),
        he.vt.2⟩
      vtPool := fun i hi hp => he.pool_vt i hi (.of_later hrt hp)
      tablesOff := by rw [hrspF]; exact E0.2.2.1
      shared := fun q hq => by
        obtain ⟨hoff, hmap⟩ : (¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q) ∧
            (c.m0.dmem.get? q).isSome := by
          rcases hq with h | h
          · exact reads_shared he hrt h
          · refine ⟨he.shared q (grindShared_of_reads (.inr h)), ?_⟩
            rw [eq_of_inRange1 h]
            have := he.inTask.1 0 (by decide)
            rwa [BitVec.add_zero] at this
        exact offAll hoff hmap
      slotOff := fun q h => by
        have hoff := he.ro q (.inl (InRange.of_off h (by decide) he.vt.2))
        have hmap : (c.m0.dmem.get? q).isSome := by
          obtain ⟨j, hj, rfl⟩ := InRange.exists h
          exact he.vt.1.1 j hj
        exact offRo hoff hmap
      workers := fun q hq => by
        have h : (¬InRegions (c.stk :: c.rest ++ c.sc.regions c.T) q ∧ ¬c.σ.own q) ∧ (c.m0.dmem.get? q).isSome := by
          rcases hq with ⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ | ⟨-, hq⟩
          · -- A started worker's handle is the record that the runtime's state names.
            rw [((hrt.2.2.1.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2 ho, (disp_threads hrt).2] at hq
            exact ⟨he.pool_off (.of_record h0 hi hq), he.pool_mapped (.of_record h0 hi hq)⟩
          · have hw : ThreadWord c.sc.tbs i q := .inl hq
            exact ⟨he.threadWord_off hi hw, ((he.ready.1.2.2.2.1 i hi).2.2.2.2.2.1 q hw).1⟩
          · have hb : PoolByte c q := .of_late hrt ⟨h2, .inl hq⟩
            exact ⟨he.pool_off hb, he.pool_mapped hb⟩
        exact offAll h.1 h.2
      threadRo := fun q hq =>
        have h := he.threadRo h2 q hq
        ⟨offRo ⟨h.1, h.2.1⟩ ((he.start h2).1 q (.inr hq)), h.2.2⟩
      lateVt := fun q hq hin => by
        obtain ⟨j, hj, rfl⟩ := InRange.exists hin
        have hvp := he.pool_vt (vtableCall + j) (by unfold vtableCall; omega)
        rw [← addr_add] at hvp
        exact hvp (.of_late hrt ⟨h2, hq⟩)
      start := fun hro => by
        have h0 : StartReady σ' c.T c.sc.tbs c.m0.dmem := fun hT => by
          have h := he.start hT
          unfold StartApart StartMem at h ⊢
          rwa [(disp_threads hrt).2]
        refine h0.of_agree (fun hT q hq hm => ?_) fun hT q hq => ?_
        · exact Call.kept_at hA.kept (not_R0_off (he.pool_off (.of_late hrt ⟨hT, .inl hq⟩)) hm) hm
        · have h := he.threadRo hT q hq
          have hn := (he.ready.2.2.2 hT).2.2 q hq
          exact shared_keep hA hdirty ⟨h.1, h.2.1⟩ (fun h => hro (eq_of_inRange1 h ▸ hq)) (fun hb => hb.elim hn.1 fun hl => hn.2 hl.2)
            ((he.start hT).1 q (.inr hq))
      off := fun q hq => by
        obtain ⟨hreg, hown0, hmap⟩ := offReg q hq
        refine ⟨⟨(rest_rt he hreg hown0 hrt hmap fun ⟨_, h, _⟩ => by cases h).1, fun l hl j hj hin => ?_,
          fun i hi hs => hs.elim (fun h => rest_not_sc he hreg (cell_sc hi h))
            (fun h => rest_not_sc he hreg (line_src hrt hi h hown0 hmap))⟩,
          fun hp => rest_not_pool he hreg (.of_later hrt hp), fun hs => ?_,
          fun h => rest_not_shared he hreg (.inr (.inr h)),
          fun h => rest_not_shared he hreg (.inl (.inr (.inr (.inr h))))⟩
        · have e := eq_of_inRange1 hin
          rcases hq with ha | ⟨r, hr, hin'⟩
          · exact he.gotOff l hl j hj (e ▸ areaF q ha)
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
            exact he.tablesGot t ht l hl j hj (e ▸ hin')
        · rcases hs with h | h | h
          · exact rest_not_shared he hreg (.inl (.inr (.inl (InRange.mono h (by decide)))))
          · exact rest_not_shared he hreg (.inl (.inr (.inr (.inl (InRange.mono h (by decide))))))
          · exact rest_not_shared he hreg (.inr (.inl h)) }

/-- **What the dispatch writes** (`DispatchMem`, the lock's slots and
`best`) is the frame's first `672` bytes, outer memory or memory unmapped at the entry. -/
theorem disp_cover {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0))
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 st.data)
    {a : BitVec 64}
    (hw : DispatchMem (dispatchStack c.S) σ' c.p c.wp c.T (scOf c lines') st.data a ∨
      dispatchFrameW (rspOf st.data) a) :
    InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 a ∨ Out c a ∨ Unm c.m0 a := by
  obtain ⟨-, -, hrspF⟩ := win_frame he hA rfl rfl
  have h2 := hA.p.2
  have hf := fd_toNat he
  have hst1 := he.stack.1
  have hst2 := he.stack.2.1
  have hds := ds_le (c := c)
  have hb := base_toNat he
  have hsT := stk_toNat he
  have hFr : ∀ {q : BitVec 64}, (rspOf c.m0).toNat - 672 ≤ q.toNat → q.toNat < (rspOf c.m0).toNat →
      InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 q := fun h1 h2 =>
    (DispCall.inRange_toNat 672 hb (by omega)).mpr ⟨h1, by omega⟩
  have hunm : (st.data.dmem.get? a).isNone → Out c a ∨ Unm c.m0 a := fun h =>
    (hA.kept.isNoneRt h).elim (fun hr => .inl (Call.R0_out hr)) fun h' => .inr h'
  have hown : σ'.own a → Out c a ∨ Unm c.m0 a := fun ho => by
    rcases disp_owns hrt ho with h | h | ⟨r, hr, h⟩
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_append.mp hr |>.resolve_left (by simp))
      exact .inl (.inr (.inr (.inr (.inl (.inl ⟨i, List.mem_range.mp hi, .inr h⟩)))))
  rcases hw with (hs | ho | hn | hp | (⟨i, hi, hsc⟩ | ho | hn)) | hfw
  · have hsub := DispCall.toNat_subN (a := Fd c) (x := dispatchStack c.S) (by omega)
    unfold scratch at hs
    rw [hrspF, DispCall.inRange_toNat _ hsub (by omega)] at hs
    by_cases hlo : (rspOf c.m0).toNat - 672 ≤ a.toNat
    · exact .inl (hFr hlo (by omega))
    · refine .inr (.inl (.inl ((DispCall.inRange_toNat _ hsT (by omega)).mpr ⟨by omega, by omega⟩)))
  · exact .inr (hown ho)
  · exact .inr (hunm hn)
  · exact .inr (.inl (.inr (.inr (.inl ⟨h2, hp.elim (.of_later hrt) (.of_late hrt)⟩))))
  · rcases hsc with h | h
    · exact .inr (.inl (.inr (.inr (.inr (.inl (.inl ⟨i, hi, .inl h⟩))))))
    · rcases hrt.2.2.2.2.1 i hi a h with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, -⟩
      · exact .inr (.inl (.inr (.inl h)))
      · exact .inr (.inr h)
      · exact .inr (.inl (.inr (.inr (.inr (.inl (.inl ⟨j, hj, .inr h⟩))))))
      · cases hr
  · exact .inr (hown ho)
  · exact .inr (hunm hn)
  · have hF := hrspF ▸ hfw
    have hfb : frameBytes = 672 := rfl
    rcases hF with h | h
    · have := DispCall.frame_in (o := 12) (n := 12) (by rw [hf, hfb]; omega) (by decide) (by decide) h
      exact .inl (hFr (by omega) (by omega))
    · have := DispCall.frame_in (o := 80) (n := 8) (by rw [hf, hfb]; omega) (by decide) (by decide) h
      exact .inl (hFr (by omega) (by omega))

/-- **The dispatch writes no byte** of the stack, the tables, the state or its blocks that is off
the dispatch's area and the frame's slots: a byte of the regions, not the runtime's at the entry,
mapped then, below `F - dispatchStack` or above the frame's slots. -/
theorem disp_keep' {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0))
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 st.data)
    {q : BitVec 64} (hq : InRegions (c.stk :: c.rest) q) (hown : ¬c.σ.own q)
    (hmap : (c.m0.dmem.get? q).isSome)
    (hoff : ¬InRange c.stk.1 c.stk.2 q ∨ ∃ o, o < 672 ∧ q = Fd c + BitVec.ofNat 64 o ∧
      ¬(12 ≤ o ∧ o < 24) ∧ ¬(80 ≤ o ∧ o < 88)) :
    ¬(DispatchMem (dispatchStack c.S) σ' c.p c.wp c.T (scOf c lines') st.data q ∨
      dispatchFrameW (rspOf st.data) q) := by
  obtain ⟨-, -, hrspF⟩ := win_frame he hA rfl rfl
  have hf := fd_toNat he
  have hst2 := he.stack.2.1
  have hfb : frameBytes = 672 := rfl
  have hnw : (Fd c).toNat + frameBytes ≤ 2 ^ 64 := by rw [hf, hfb]; omega
  rcases hoff with hns | ⟨o, ho, rfl, h12, h80⟩
  · refine disp_keep he hrt hA.kept hrspF hq hown hmap (fun hs => hns ?_) fun hfw => hns ?_
    · unfold scratch at hs
      rw [hrspF] at hs
      exact area_stk he (InRange.mono hs (by show _ ≤ dispatchStack c.S + frameBytes; omega))
    · have hb := base_toNat he
      have hFr : ∀ {o n : Nat}, 0 < n → o + n ≤ frameBytes → InRange (Fd c + BitVec.ofNat 64 o) n q →
          InRange c.stk.1 c.stk.2 q := fun hn hon h => by
        have := DispCall.frame_in hnw hn hon h
        exact (frame_in he ((DispCall.inRange_toNat 680 hb (by omega)).mpr ⟨by omega, by omega⟩)).1
      rcases hfw with h | h
      · exact hFr (o := 12) (n := 12) (by decide) (by decide) h
      · exact hFr (o := 80) (n := 8) (by decide) (by decide) h
  · obtain ⟨hreg, hown', hmap', hlo, hT⟩ := frame_byte he hrspF ho
    refine disp_keep he hrt hA.kept hrspF hreg hown' hmap' hlo fun hfw => ?_
    rcases hfw with h | h
    · have := DispCall.frame_in (o := 12) (n := 12) hnw (by decide) (by decide) h
      omega
    · have := DispCall.frame_in (o := 80) (n := 8) hnw (by decide) (by decide) h
      omega

omit he in
/-- The words the join's cut knows evaluate at the dispatch's state and at the join's alike: they
read only the ghosts and the regions' bases. -/
theorem winWords_eval {g : Nat → BitVec 64} {d d' : MachineData} :
    ∀ w ∈ winWords, w.v.eval (joinW.envAt k g d') = w.v.eval (disp.envAt k g d) := by
  simp only [winWords, loopWords, pushWords, stateWords, List.forall_mem_append, List.forall_mem_cons]
  and_intros <;> first | rfl | intro _ h; cases h

omit he in
/-- **What the runtime could hand out at the window's dispatch** is what a run may release before the proof's growth. -/
theorem disp_rtMem {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH A P g st (rtRel c.R0)) {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 st.data) {q : BitVec 64}
    (h : RtMem σ' c.T lines' st.data.dmem q) : c.R0 q := by
  rcases h with h | h | ⟨i, hi, h⟩
  · rcases disp_owns hrt h with h | h | ⟨r, hr, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_append.mp hr |>.resolve_left (by simp))
      exact .inr (.inr ⟨i, List.mem_range.mp hi, h⟩)
  · exact (hA.kept.isNoneRt h).elim id fun h => .inr (.inl h)
  · exact (hrt.2.2.2.2.1 i hi q h).elim id fun ⟨_, h, _⟩ => by cases h

/-- **At the join after the window's dispatch** (`joinW`, 259): from `disp` and `DispatchPost`, the
window's facts with `best` the window's first hit (`Pj`), the runtime composed with the earlier
windows' (`DispatchRt.trans`). -/
theorem join_at {n : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0))
    {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 st.data)
    (hpost : DispatchPost k c.rt c.S c.cell σ' c.T c.p c.wp (scOf c lines') c.it (tmplOf c.sponge)
      (posOf c.sponge) Whir.queryGrindingBits (512 * n) st st') :
    At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st' (rtRel c.R0) := by
  obtain ⟨hpc, hrsp, hr15, hr14, hrbp, hdf', -, ⟨cs, ρ, hti, hre, hbest⟩, ⟨σ'', lines'', hrt2⟩, hkept,
    hframe, -⟩ := hpost
  obtain ⟨⟨hfs, -, htm, hpos30, h34, hn, h32, h33, hno, hold, -⟩, -⟩ := hA.p
  obtain ⟨hb0, hFo, hrspF⟩ := win_frame he hA rfl rfl
  have hb0' : (joinW.envAt k g st'.data).base 0 = g 17 := hb0
  have hb3 : (joinW.envAt k g st'.data).base 3 = c.it := (Env.base_eq (b := g 34) (n := 1) rfl).trans h34
  have hf := fd_toNat he
  have hst2 := he.stack.2.1
  have hb := base_toNat he
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  -- What the dispatch writes.
  let W : BitVec 64 → Prop := fun q =>
    DispatchMem (dispatchStack c.S) σ' c.p c.wp c.T (scOf c lines') st.data q ∨ dispatchFrameW (rspOf st.data) q
  -- A frame byte from `F` off the lock's slots and `best`, as at the dispatch.
  have keepF : ∀ o, o < 672 → ¬(12 ≤ o ∧ o < 24) → ¬(80 ≤ o ∧ o < 88) →
      ¬W (Fd c + BitVec.ofNat 64 o) := fun o ho h1 h2 hw => by
    obtain ⟨hreg, hown, hmap, -, -⟩ := frame_byte he hrspF ho
    exact disp_keep' he hA hrt hreg hown hmap (.inr ⟨o, ho, rfl, h1, h2⟩) hw
  -- A byte of the tables, the state or its blocks, not the runtime's, mapped, as at the dispatch.
  have keepR : ∀ q, InRegions (c.stk :: c.rest) q → ¬InRange c.stk.1 c.stk.2 q → ¬c.σ.own q →
      (c.m0.dmem.get? q).isSome → ¬W q := fun q hreg hns hown hmap hw =>
    disp_keep' he hA hrt hreg hown hmap (.inl hns) hw
  -- What the dispatch may unmap is outer memory, so none of the cut's regions.
  have hmapped : ∀ (r : Nat) (b : BitVec 64) (m : Nat), (disp.regions g)[r]? = some (b, m) → ∀ i < m,
      (st'.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome := fun r b m hb i hi =>
    hkept _ (fun h => hA.outer r b m hb List.not_mem_nil i hi (Call.R0_out (disp_rtMem hA hrt h)))
      (hA.wf.mapped r b m hb i hi)
  refine hA.ofPieceOff hpc rfl rfl rfl (fun _ h => h) (fun _ h => h) hmapped
    (hA.kept.trans_rt hkept.rel (fun _ h => h) fun _ h => .inl (disp_rtMem hA hrt h)) hframe
    (fun a hw => ?_) (fun p hp => ?_) (fun w hw => ⟨List.mem_append_left _ hw,
      winWords_eval w hw, fun i hi hW => ?_⟩) (fun p hp => by
        simp only [joinW, disp, List.mem_singleton] at hp ⊢; subst hp; rfl)
    (fun q hq => by cases hq) (fun q hq => by cases hq) rfl ⟨⟨?_, hdf', ?_, ?_, ?_, hn, ?_, ?_, hno, ?_, ?_⟩, ?_⟩
  · -- The dispatch's writes: the frame, outer memory or unmapped at the entry.
    rcases disp_cover he hA hrt hw with h | h
    · have := (DispCall.inRange_toNat 672 hb (by omega)).mp h
      refine .inl ⟨(0, 0, 672), List.mem_cons_self .., g 17, 680, rfl, ?_, ?_⟩ <;> dsimp only <;>
        rw [hg17, hb] <;> omega
    · exact .inr (.inr h)
  · -- The join's registers.
    simp only [joinW, setRegsW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf st'.data = _
      rw [hrsp, hrspF]
      show Fd c = (joinW.envAt k g st'.data).base 0 + BitVec.ofInt 64 8
      rw [hb0', show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, hFo 8 (by decide)]
      exact (BitVec.add_zero _).symm
    · exact hr15.trans h33.symm
    · show reg st'.data .r14 = (joinW.envAt k g st'.data).base 3 + BitVec.ofInt 64 0
      rw [hr14, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact hrbp
  · -- The words: frame bytes from offset `36`, off the lock's slots and `best`.
    obtain ⟨hr0, h36, hend, hb88⟩ := winWords_off w hw
    have hbase : (disp.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i) =
        Fd c + BitVec.ofNat 64 (w.off + i - 8) := by
      rw [hr0, hb0, hFo _ (by omega)]
    rw [hbase] at hW
    exact keepF _ (by omega) (by omega) (by omega) hW
  · -- The state.
    have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
    rw [hg5] at hfs ⊢
    refine FsAt.keep hfs hframe fun i hi => ?_
    have hi' : i < psSize := Nat.lt_of_lt_of_le hi (by decide)
    exact keepR _
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)), inRange_add _ hi'⟩
      (not_inRange_of_apart (Apart.symm he.stk_ps) he.ps_nw he.stk_nw hi')
      (he.psNO i hi') (he.psMap i hi')
  · -- The template.
    have hl := NativeProver.Transcript.length_lanesBytes (tmplOf c.sponge)
    unfold lanesSize at hl
    refine BytesAt.keep htm hframe fun i hi => ?_
    rw [addr_add, hFo _ (by omega)]
    exact keepF _ (by omega) (by omega) (by omega)
  · exact hpos30
  · exact h34
  · exact h32
  · exact h33
  · -- The proof's old block.
    intro q hq
    obtain ⟨hns, -, -, hown, hmap⟩ := he.old_off hq
    obtain ⟨b, hb', hin⟩ := hq
    exact (hframe q (keepR q ⟨b, old_rest hb', hin⟩ hns hown hmap)).trans (hold q ⟨b, hb', hin⟩)
  · -- The runtime: the windows so far, then this one.
    refine ⟨σ'', lines'', ?_⟩
    have h := hrt.trans hrt2 (hA.kept.off.mono fun _ h => .inl h) ⟨he.inv, he.liveApart, he.got⟩ he.ready (by simp)
    rwa [List.nil_append] at h
  · -- `best`: `find_first`'s word, the window's first hit.
    rw [findFirst_deterministic _ hti hre (by decide), hrspF] at hbest
    rw [hFo 88 (by decide)]
    exact hbest

/-- **The window's dispatch in the loop** (`loop_spec`'s `kD`): from `disp` with two threads or
more, `DispatchSpec` from `disp_pre`, to the join (`join_at`) or a stop entry. -/
theorem disp_step (hDS : DispatchSpec k c.rt c.S c.cell c.it c.sc.off) (htb : c.sc.tbs 0 = c.tb)
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → R st) {n : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0))
    (kN : ∀ g st, At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨σ', lines', hrt⟩ := hA.p.1.2.2.2.2.2.2.2.2.2.2
  exact (hDS _ _ _ _ (scOf c lines') _ _ _ _ _ rfl (disp_pre he htb hA hrt)).bind fun st' h =>
    h.elim (fun hpost => kN g st' (join_at he hA hrt hpost)) fun hs => .done _ (hstop st' hs)

end

end

end ProverAsm.Transcript.X64Tier.Grind
