module

public import ProverAsm.Layout.X64.Frag.Call
public import ProverAsm.Commit.X64.Absorb.ABuilder
public import ProverAsm.Bus.X64.Coarsen.Facts
public meta import ProverAsm.Layout.X64.Frag.Walks

/-!
# The `layout_of` fragment from `layout_of`'s return to its exits (`cL` to 118 or 112)

From `cL` (`PL`) the walk `wL` reaches `.LBB325_19` (118) when `mu < 31`, or writes `Err(WitnessOutOfRange)` and
reaches the call of `drop_glue::<Layout>` (112). At either exit (`exit_common`) the runtime is `layout_of`'s,
its blocks fresh, the layout in them and the `Layout`'s 208 bytes, and memory changed only in the runtime's
memory, the stack, the frame's clobbered slots and (on `Err`) the result; `cL_exit` gives `LayoutOfFragOk` or
`LayoutOfFragErr`.
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {T : Nat}
  {sc : Scratches} {m0 : MachineData}

/-- **The result's 16 bytes** are none of the runtime's, data memory, outside the frame, and hold no GOT slot's
byte. -/
theorem result_off (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0) {p : BitVec 64}
    (hp : InRange (reg m0 .r14) 16 p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0) 2888 p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨-, -, -, -, -, hresm, ⟨hreg, -⟩, hap, -⟩ := h
  have hr : (reg m0 .r14, 16) ∈ [(proveLayoutOfLoc.layout m0, 208), (proveLayoutOfLoc.rowsArg m0, 48),
      (proveLayoutOfLoc.result m0, 16)] ++ proveLayoutOfLoc.reads m0 :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨⟨hnw, -⟩, hno, hgot⟩ := hreg _ hr
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hp
  exact ⟨hno i hi, hresm i hi, fun hf => hap _ ⟨_, List.mem_cons_self, hp⟩ ⟨_, List.mem_singleton_self _, hf⟩,
    fun l hl j hj he => hgot l hl j hj (he ▸ hp)⟩

omit [Kraken.Labels] in
/-- The `Layout`'s 208 bytes are frame bytes: in `[RSP, RSP + 2888)` and in the clobbered slot `200(%rsp)`. -/
theorem layout_in_frame {m0 : MachineData} (hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64) {p : BitVec 64}
    (hp : InRange (proveLayoutOfLoc.layout m0) 208 p) :
    InRange (rspOf m0) 2888 p ∧ InRegions (proveLayoutOfLoc.frame m0) p := by
  have h1 : (proveLayoutOfLoc.layout m0).toNat = (rspOf m0).toNat + 2432 := toNat_add_ofNat _ _ (by omega)
  have h2 : (frameAt m0 200).toNat = (rspOf m0).toNat + 200 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [h1]; omega), h1] at hp
  refine ⟨(inRange_iff (by omega)).mpr ⟨by omega, by omega⟩, ⟨(frameAt m0 200, 2688), ?_, ?_⟩⟩
  · simp [proveLayoutOfLoc]
  · exact (inRange_iff (by rw [h2]; omega)).mpr ⟨by rw [h2]; omega, by rw [h2]; omega⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {T : Nat}
  {sc : Scratches} {m0 : MachineData}

/-- **At an exit** of `wL` whose writes `lim` lie in the result (and in `W`, which holds the frame's clobbered
slots): the runtime after `layout_of`, memory changed only where `FragRt` allows, its blocks fresh, the layout in
them and the `Layout`'s 208 bytes. -/
theorem exit_common (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 8 (OutL S σ0 m0) (fun _ _ => False) cL (PL rt S σ0 m0) g st (rtRel σ0.own)) {S' : SState}
    (hm : Match (cL.envAt k g st.data) S' st'.data) (hrsp : S'.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S' lim = true)
    (hlim : ∀ a, InLim (cL.envAt k g st.data) lim a → InRange (reg m0 .r14) 16 a)
    {W : BitVec 64 → Prop} (hW1 : ∀ a, InRegions (proveLayoutOfLoc.frame m0) a → W a)
    (hW2 : ∀ a, InLim (cL.envAt k g st.data) lim a → W a) :
    ∃ σ' bs, FragRt rt S σ0 σ' W m0 st'.data ∧ (∀ b ∈ bs, Fresh S σ0 σ' m0 st'.data b.1 b.2) ∧
      LayoutIn st'.data.dmem (proveLayoutOfLoc.layout m0) bs (proveLayoutOfLoc.layoutRs m0) := by
  obtain ⟨-, -, -, -, -, -, -, σ', bs, ⟨hinv, hla, hgot⟩, hkl, hown, hfresh, hin⟩ := hA.p
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hk' : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs' : SameOutside st.data.dmem st'.data.dmem (InLim (cL.envAt k g st.data) lim) :=
    hm.sameOutside_within hA.wf hw
  -- a byte the leaf writes is the result's: none of the runtime's, not the layout's, no block's, no GOT slot's
  have hres : ∀ a, InLim (cL.envAt k g st.data) lim a →
      ¬ σ'.own a ∧ ¬ InRange (proveLayoutOfLoc.layout m0) 208 a ∧ (∀ b ∈ bs, ¬ InRange b.1 b.2 a) ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
    intro a ha
    obtain ⟨hno, hmp, hfr, hgt⟩ := result_off h (hlim a ha)
    have hunm : ¬ Unm m0 a := fun hu => by
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hmp
      cases hmp
    refine ⟨fun ho => ?_, fun hl => hfr (layout_in_frame hnwF hl).1, fun b hb hin => ?_, hgt⟩
    · rcases hown a ho with h1 | h1 | h1
      · exact hno h1
      · exact hunm h1
      · exact hfr (layout_in_frame hnwF h1).1
    · obtain ⟨⟨-, hnw, hby⟩, -⟩ := hfresh b hb
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
      rcases (hby i hi).1 with h1 | h1 | h1
      · exact hno h1
      · exact hunm h1
      · exact h1
  have hb0 : (cL.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
  refine ⟨σ', bs, ⟨?_, ⟨rt.inv_frame σ' _ _ hinv fun p hp => hs' p fun hl => (hres p hl).1 hp,
      LibcWitness.LiveApart.kept hla hk', LibcWitness.GotSlots.frame hgot fun l hl i hi =>
        hs' _ fun hl' => (hres _ hl').2.2.2 l hl i hi rfl⟩, hkl, (hA.kept.trans hk').off, fun p hp => ?_, ?_⟩,
    fun b hb => ?_, fun d' hd' => hin d' fun p hp => (hd' p hp).trans (hs' p fun hl => ?_)⟩
  · -- RSP as at the start
    have := hm.regs _ _ hrsp
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.sub_add_cancel _ _)
  · rcases hown p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hW1 p (layout_in_frame hnwF h1).2))
  · -- memory: the cut's frame, then the leaf's writes
    refine (hA.frame.trans hs').mono fun a ha => ?_
    rcases ha with (ha | ha | ha | ha) | ha
    · have hsl := slotL_of_inLim hF.1 hF.2.1 (Fragment.region0 hA rfl st.data) (by decide) ha
      rcases slotL_cases hS8 hstk.1 hsl with h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inr (hW1 a h1)))
    · exact ha.elim
    · exact ha.1.imp id .inl
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr (hW2 a ha)))
  · obtain ⟨⟨hmb, hnw, hby⟩, hlv, hnlv⟩ := hfresh b hb
    exact ⟨⟨fun i hi => hk' _ (hmb i hi), hnw, hby⟩, hlv, hnlv⟩
  · obtain ⟨-, hnl, hnb, -⟩ := hres p hl
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact hnl hp
    · exact hnb b hb hp

/-- A word the cut `cL` knows in the frame (`(0, o + 8, 8, v)`), at an exit whose leaf writes nothing there: the
frame slot `o(%rsp)` holds `v`. -/
theorem cL_word {g : Nat → BitVec 64} {st st' : MachineState} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H cL P g st rel)
    (hs : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a)
    {o : Nat} {v : Sym} (hw : ⟨0, o + 8, 8, v⟩ ∈ cL.words)
    (hv : (v.eval (cL.envAt k g st.data)).toNat < 2 ^ 64) :
    WordAt st'.data.dmem (frameAt m0 o) 8 (v.eval (cL.envAt k g st.data)).toNat := by
  have hb0 : (cL.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
  have hu : UsizeAt st'.data.dmem (frameAt m0 o) (v.eval (cL.envAt k g st.data)).toNat := by
    refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => ?_
    have := hA.m.known _ hw i hi
    simp only at this
    rw [hb0, Fragment.fragBase_add m0 (by omega), show o + 8 + i - 8 = o + i by omega] at this
    rw [hs, show frameAt m0 o + BitVec.ofNat 64 i = rspOf m0 + BitVec.ofNat 64 (o + i) by
      show rspOf m0 + BitVec.ofNat 64 o + _ = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact this
  exact ProverAsm.Commit.X64.Absorb.wordAt_of_usizeAt hu (by decide) (by simpa using hv)

/-- `mu` at an exit: the `Layout`'s word `96` (`2528(%rsp)`), as `cL`'s environment loads it. -/
theorem mu_load (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutL S σ0 m0) (fun _ _ => False) cL (PL rt S σ0 m0) g st (rtRel σ0.own)) :
    (cL.envAt k g st.data).load 0 2536 8 = BitVec.ofNat 64 (proveLayoutOfLoc.layoutRs m0).shape.mu ∧
      (proveLayoutOfLoc.layoutRs m0).shape.mu < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, σ', bs, -, -, -, -, hin⟩ := hA.p
  have hL := hin st.data.dmem fun _ _ => rfl
  have hmu := hL.2.2.2.2.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  have h8 := h.2.2.1.1
  refine ⟨ProverAsm.Commit.X64.Finish.load_of_wordAt ?_, hmu.1⟩
  rw [ProverAsm.Commit.X64.Keep.base0 hA rfl st.data, Fragment.fragBase_add m0 (by omega)]
  have ha : rspOf m0 + BitVec.ofNat 64 (2536 - 8) = off (proveLayoutOfLoc.layout m0) 96 := by
    show _ = rspOf m0 + BitVec.ofNat 64 2432 + BitVec.ofNat 64 96
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha]
  exact ProverAsm.Commit.X64.Absorb.wordAt_of_usizeAt hmu (by decide) (by simpa using hmu.1)

/-- **From `layout_of`'s return to the fragment's exits**: the `Ok` exit (118) with `LayoutOfFragOk`, or the
`Err` exit (112) with `LayoutOfFragErr`. -/
theorem cL_exit (hp : Placed code k) (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutL S σ0 m0) (fun _ _ => False) cL (PL rt S σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (st'.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt S σ0 proveLayoutOfLoc m0 st'.data) ∨
      (st'.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt S σ0 proveLayoutOfLoc m0 st'.data) ∨
      AtStop st') st := by
  obtain ⟨hpow, hmow, h21, h23, h18, h19, h20, -⟩ := hA.p
  have hF := h.2.2.1
  have h8 := hF.1
  have hfix := hA.fixed
  set env := cL.envAt k g st.data with henv
  have hb1 : env.base 1 = off (reg m0 .rsi) 16 := (Env.base_eq (b := g 18) (n := 8) rfl).trans h18
  have hb3 : env.base 3 = reg m0 .r14 := (Env.base_eq (b := g 20) (n := 16) rfl).trans h20
  have hr3 : env.regions[3]? = some (reg m0 .r14, 16) := by
    show (cL.regions g)[3]? = _
    rw [Cut.regions_get]
    show some (g 20, 16) = _
    rw [h20]; rfl
  obtain ⟨hmu, hmul⟩ := mu_load h hA
  obtain ⟨hw0, hw1, hwt, hwm⟩ := wL_writes
  -- the registers both exits keep
  have hregs : ∀ (S' : SState) (st' : MachineState), S' ∈ [wL.S0, wL.S1] → Match env S' st'.data →
      reg st'.data .rbx = reg m0 .rcx ∧ reg st'.data .rbp = BitVec.ofNat 64 (proveLayoutOfLoc.progLen m0).log2 ∧
      reg st'.data .r12 = reg m0 .rsi ∧ reg st'.data .r13 = reg m0 .r9 ∧ reg st'.data .r14 = reg m0 .r14 ∧
      reg st'.data .r15 = reg m0 .r15 := by
    intro S' st' hS hm
    obtain ⟨-, hbx, hbp, h12, h13, h14, h15⟩ := wL_regs S' hS
    refine ⟨(hm.regs _ _ hbx).trans (hfix.regs .rcx), (hm.regs _ _ hbp).trans h21, ?_,
      (hm.regs _ _ h13).trans (hfix.regs .r9), ?_, (hm.regs _ _ h15).trans (hfix.regs .r15)⟩
    · rw [show reg st'.data .r12 = _ from hm.regs _ _ h12]
      show env.base 1 + BitVec.ofInt 64 (-16) = _
      rw [hb1]
      show reg m0 .rsi + BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = _
      bv_omega
    · rw [show reg st'.data .r14 = _ from hm.regs _ _ h14]
      show env.base 3 + BitVec.ofInt 64 0 = _
      rw [hb3]
      exact BitVec.add_zero _
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wL ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ (.inl ?_), fun st' hl => .done _ (.inr (.inl ?_)), trivial⟩
  · -- `mu < 31`: the `Ok` exit
    obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    obtain ⟨hbx, hbp, h12, h13, h14, -⟩ := hregs _ st' List.mem_cons_self hm
    have hrsp := (wL_regs wL.S0 List.mem_cons_self).1
    obtain ⟨σ', bs, hfr, hfresh, hin⟩ := exit_common h hS8 hA hm hrsp hw0
      (fun a ⟨_, hq, _⟩ => absurd hq List.not_mem_nil) (W := InRegions (proveLayoutOfLoc.frame m0))
      (fun _ h => h) fun a ⟨_, hq, _⟩ => absurd hq List.not_mem_nil
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
      fun a => hm.sameOutside_within hA.wf hw0 a fun ⟨_, hq, _⟩ => absurd hq List.not_mem_nil
    have hlt : (proveLayoutOfLoc.layoutRs m0).shape.mu < 31 := by
      have : CmpOp.apply .ult .W64 (env.load 0 2536 8) (BitVec.ofNat 64 31) = true := by
        simpa [SBool.eval, Sym.eval] using hc
      rw [hmu, ProverAsm.Bus.X64.Coarsen.ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hmul] at this
      simpa using this
    have hpl : proveLayoutOfLoc.progLen m0 < 2 ^ 64 := ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
    refine ⟨hpc, σ', bs, hfr, fun r hr => ?_, fun s hs => ?_, hpow, hmow, hfresh, hin,
      show _ ≤ 30 by omega⟩
    · simp only [proveLayoutOfLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact hbp
      · exact h12
      · exact h13
      · exact hbx
      · exact h14
    · simp only [proveLayoutOfLoc, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · have := cL_word (o := 112) (v := .var 23) hA hsame (by decide)
          (by show (g 23).toNat < 2 ^ 64; exact (g 23).isLt)
        rwa [show (Sym.var 23).eval env = g 23 from rfl, h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpl] at this
      · have := cL_word (o := 472) (v := .var Reg64.r8.idx) hA hsame (by decide)
          (by show (g Reg64.r8.idx).toNat < 2 ^ 64; exact (g _).isLt)
        rwa [show (Sym.var Reg64.r8.idx).eval env = g Reg64.r8.idx from rfl, hfix.regs .r8] at this
  · -- `mu ≥ 31`: the `Err` exit
    obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    obtain ⟨hbx, -, -, -, h14, h15⟩ := hregs _ st' (List.mem_cons_of_mem _ List.mem_cons_self) hm
    have hrsp := (wL_regs wL.S1 (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hres : ∀ a, InLim env [(3, 0, 16)] a → InRange (reg m0 .r14) 16 a := by
      rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
      obtain rfl := List.mem_singleton.mp hq
      rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hnw := hA.wf.noWrap 3 _ _ hr3
      exact (inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩
    obtain ⟨σ', bs, hfr, -, hin⟩ := exit_common h hS8 hA hm hrsp hw1 hres
      (W := fun p => InRegions (proveLayoutOfLoc.frame m0) p ∨ InRange (proveLayoutOfLoc.result m0) 16 p)
      (fun _ h => .inl h) fun a ha => .inr (hres a ha)
    have hge : ¬ (proveLayoutOfLoc.layoutRs m0).shape.mu < 31 := by
      have : CmpOp.apply .ult .W64 (env.load 0 2536 8) (BitVec.ofNat 64 31) = false := by
        simpa [SBool.eval, Sym.eval] using hc
      rw [hmu, ProverAsm.Bus.X64.Coarsen.ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hmul] at this
      simpa using this
    have hrdi : reg st'.data .rdi = frameAt m0 2432 :=
      ProverAsm.Commit.X64.Keep.reg_frame hA rfl hm wL_rdi rfl
    have htag := ProverAsm.Bus.X64.usizeAt_of_bytes
      (ProverAsm.Bus.X64.word_at hm hr3 (off := 0) (by decide) hwt)
    have hmuw := ProverAsm.Bus.X64.usizeAt_of_bytes
      (ProverAsm.Bus.X64.word_at hm hr3 (off := 8) (by decide) hwm)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at htag
    rw [show (Sym.load 0 2536 8).eval env = env.load 0 2536 8 from rfl, hmu, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hmul] at hmuw
    refine ⟨hpc, σ', hfr, fun r hr => ?_, hpow, hmow, hin st'.data.dmem fun _ _ => rfl,
      show 30 < _ by omega, htag, hmuw⟩
    simp only [proveLayoutOfLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hrdi
    · exact hbx
    · exact h14
    · exact h15

end

end

end ProverAsm.Layout.X64.Frag
