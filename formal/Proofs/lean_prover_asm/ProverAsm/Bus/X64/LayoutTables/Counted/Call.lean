module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Pass
public import ProverAsm.Bus.X64.LayoutTables.Counted.Facts

/-!
# `counted`'s closure: the call of `spec_extend`

From a cut before a pass, the leaf that calls `spec_extend(&vec, start, end)` and the cut it returns to
(`pass_call`): the leaf writes the return address only; the callee writes the `Vec` on the frame, its old buffer,
the runtime's memory and its stack (`pass_eff`); after it the `Vec` holds one slice more (`built_step`). The slice's
facts (its forms, trees, heights, where it lies) are the walk's module's.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S S' Sr H : Nat} {σ0 : RtState} {tc : Option Node}
  {m0 : MachineData} {c B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
/-- A `Std` cut has no region from 5 on. -/
theorem std_none (hc : Std c = true) {r : Nat} (hr : 5 ≤ r) : (c.regions g)[r]? = none := by
  rw [region_get hc r, List.getElem?_eq_none (by simp only [rs0, List.length_cons, List.length_nil]; omega)]
  rfl

/-- A frame byte by its address. -/
theorem frame_of_toNat (hC : Ctx 144 S (formBlocks tc) σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 144 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ0.own a :=
  ⟨frame_stack hC h1 h2, (frame_ok hC h1 h2).1, (frame_ok hC h1 h2).2.1⟩

/-- A byte of the `Vec` on the frame. -/
theorem vec_byte (hC : Ctx 144 S (formBlocks tc) σ0 m0) {a : BitVec 64} (h : InRange (frAt m0 16) 24 a) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hfr := frAt_toNat hC (o := 16) (by omega)
  rw [inRange_iff (by rw [hfr]; omega), hfr] at h
  exact frame_of_toNat hC (by omega) (by omega)

/-- **`spec_extend`'s effect on the cut's regions**, entered at the frame's base: it writes the `Vec` (the frame's
bytes 16 to 40), the old buffer, the runtime's memory, its stack and what was unmapped. -/
theorem pass_eff (hC : Ctx 144 S (formBlocks tc) σ0 m0) (hSr : S' + 144 ≤ S)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c P g st)
    (hstd : StdCut 144 5 [1] (formBlocks tc) σ0 S m0 c g)
    (hno5 : ∀ r, 5 ≤ r → (c.regions g)[r]? = none)
    {d1 d2 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 144)
    {σ σ' : RtState} (hrt1 : RtOk rt σ0 m0 σ d1) {sh : FormsShape}
    (hnb : ∀ x ∈ sh.buf.block 24, NewBlk σ0 m0 σ d1 x.1 x.2)
    (hpost : RtPost rt S' σ σ' (fun a => InRange (frAt m0 16) 24 a ∨ InRegions (sh.buf.block 24) a) d1 d2)
    {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (c.envAt k g st.data) (Out 144 (formBlocks tc) σ0 S m0) m0 B g' p [(0, 16, 40)]
      (fun a => σ.own a ∨ scratch d1 S' a ∨ InRegions (sh.buf.block 24) a ∨ (d1.dmem.get? a).isNone) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases h with h | h
      · obtain ⟨hS0, hS1⟩ := hC.stack
        have hlo := rsp_sub (x := rspOf m0) (n := 144) (by have := hC.hS; omega)
        have hfr := frAt_toNat hC (o := 16) (by omega)
        rw [inRange_iff (by rw [hfr]; have := hC.hS; omega), hfr] at h
        exact .inl ⟨(0, 16, 40), List.mem_singleton_self _, _, _, hstd.frame', by simp only [hlo]; omega,
          by simp only [hlo]; omega⟩
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  rc a h := by
    rcases h with h | h | h | h
    · exact (hrt1.2 a h).imp_left .inl
    · exact .inl (callee_out hC hSr hrsp h).1
    · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases h
      exact ((hnb x hx).2.2 i hi).1.imp_left .inl
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := (hA.kept.trans hk1) a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  apart r b n hr i hi h := by
    have h5 : r < 5 := Classical.byContradiction fun h5 => by
      have hr' : (c.regions g)[r]? = some (b, n) := hr
      rw [hno5 r (by omega)] at hr'
      cases hr'
    rcases h with h | h | h | h
    · exact reg0_not_own hC hstd hrt1 h5 hr hi h
    · exact scratch_miss hC hSr hstd hrsp (fun r h5 b n hr => by
        have hr' : (c.regions g)[r]? = some (b, n) := hr
        rw [hno5 r h5] at hr'
        cases hr') hr hi h
    · obtain ⟨x, hx, j, hj, he⟩ := InRegions.cases h
      obtain ⟨hm, hno⟩ := (reg0_ok hC hstd h5 hr).2 i hi
      rw [he] at hm hno
      rcases ((hnb x hx).2.2 j hj).1 with h' | h'
      · exact hno h'
      · unfold Unm at h'
        rw [Option.isNone_iff_eq_none.mp h'] at hm
        cases hm
    · have := hk1 _ (hA.wf.mapped r b n hr i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

/-- **A byte a leaf writes on the frame** (region 0, within its 152 bytes): a frame byte, at the range's
offsets. -/
theorem lim_frame (hC : Ctx 144 S (formBlocks tc) σ0 m0) (hstd : StdCut 144 5 [1] (formBlocks tc) σ0 S m0 c g)
    {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 152)) = true) {a : BitVec 64}
    (ha : InLim (c.envAt k g d) lim a) :
    ∃ q ∈ lim, (rspOf m0).toNat - 144 + q.2.1 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 144 + q.2.2 ∧
      (scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ0.own a) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hq'.1, hstd.frame', Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only [hlo] at h1 h2
  exact ⟨q, hq, h1, h2, frame_of_toNat hC (by omega) (by omega)⟩

/-- A byte a leaf writes on the frame: on the stack, data memory at the entry and none of the runtime's. -/
theorem lim_frame_byte (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hstd : StdCut 144 5 [1] (formBlocks tc) σ0 S m0 c g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 152)) = true) {a : BitVec 64}
    (ha : InLim (c.envAt k g d) lim a) : scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨_, _, _, _, h⟩ := lim_frame hC hstd hl ha
  exact h

/-- A leaf's ranges on the frame (region 0), within it and off the `Vec` (offsets 16 to 40). -/
def FrameLim (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ 152) && (decide (q.2.2 ≤ 16) || decide (40 ≤ q.2.1))

/-- **`Inv` across a leaf** that writes the frame off the `Vec`. -/
theorem inv_leaf {p s : BitVec 64} {pre suf : List FormRs} {tp ts : List (Option Node)} {fc : FormRs}
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    {fx : List (Nat × BitVec 64)} {fs : List FormRs}
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c (Inv rt σ0 m0 tc fx fs) g st)
    (hc : Std c = true) {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : WriteOk 5 [1] c lim = true)
    (hl0 : FrameLim lim = true) : Inv rt σ0 m0 tc fx fs g st1.data := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hfr := frAt_toNat hC (o := 16) (by omega)
  obtain ⟨hdf, hkx, hfx, σ, sh, hrt, hB⟩ := hA.p
  have hstd := std_cut h hC hA hc
  -- a byte the leaf writes: a frame byte off the `Vec`
  have hlim : ∀ a, InLim (c.envAt k g st.data) lim a →
      (scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ0.own a) ∧ ¬InRange (frAt m0 16) 24 a := by
    intro a ha
    obtain ⟨q, hq, h1, h2, hf⟩ := lim_frame hC hstd (lim := lim) (List.all_eq_true.mpr fun q hq => by
      have hq' := List.all_eq_true.mp hl0 q hq
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq' ⊢
      exact hq'.1) ha
    have hq' := List.all_eq_true.mp hl0 q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    refine ⟨hf, fun hv => ?_⟩
    rw [inRange_iff (by rw [hfr]; have := hC.hS; omega), hfr] at hv
    omega
  refine ⟨(df_leaf hm).trans hdf, hkx.frame (hm.sameOutside_within hA.wf hw)
      (fun a ha hx => (hC.xs a hx).2.2 (hlim a ha).1.1), hfx, σ, sh,
    rtOk_leaf hC hA hstd hm hw hl hrt (fun r hr b n hb => by
      have hb' : (c.regions g)[r]? = some (b, n) := hb
      rw [std_none hc hr] at hb'
      cases hb'),
    hB.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun i hi ha => (hlim _ ha).2 (inRange_add hi))
      fun x hx i hi ha => ?_⟩
  obtain ⟨-, hm0, hno⟩ := (hlim _ ha).1
  rcases ((hB.2.2.2.1 x hx).2.2 i hi).1 with h' | h'
  · exact hno h'
  · unfold Unm at h'
    rw [Option.isNone_iff_eq_none.mp h'] at hm0
    cases hm0

/-- **A pass**: from a cut before it, the leaf to `spec_extend(&vec, start, end)` (RSP the frame's base, RDI the
`Vec`, writing the return address only) and the cut `B` it returns to, where the `Vec` holds `fs2` more; a
capacity overflow or a failed allocation in it stops. The slice's facts after the leaf: its ends (`hrdx`), its
forms (`hsl`), their heights (`hhs`, `hhs'`), where it and its trees lie (`hq`, `htsL`, `htsS`, `htspw`). -/
theorem pass_call {p s : BitVec 64} {pre suf : List FormRs} {tp ts : List (Option Node)} {fc : FormRs}
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hspec : SpecExtendSpec rt Sr) (hS : countedClosureStack Sr H ≤ S) {fx : List (Nat × BitVec 64)}
    {fs : List FormRs}
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c (Inv rt σ0 m0 tc fx fs) g st)
    (hc : Std c = true) {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    {i : Nat} (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call specExtendLabel i)) (hi : B.i = i)
    (hok : callOk2 [] [] [] c B 5 Sy [(0, 0, 8)] [(0, 16, 40)] [] = true)
    (hl : WriteOk 5 [1] c [(0, 0, 8)] = true)
    (hcov : (c.dirty ++ [(0, 0, 8)] ++ [(0, 16, 40)]).all (covered [] (exOf [] []) c B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = []) (hp5 : B.rs.length ≤ 5)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) (hdi : Sy.reg .rdi = some (.ptr 0 16))
    {fs2 : List FormRs} {ts2 : List (Option Node)} {hs : List Nat}
    (hrdx : reg st1.data .rdx = off (reg st1.data .rsi) (24 * fs2.length))
    (hsl : FormSliceAt st1.data.dmem (reg st1.data .rsi) fs2 ts2) (hhs : hs.length = fs2.length)
    (hhs' : ∀ i (h : i < hs.length), UsizeAt st1.data.dmem (off (reg st1.data .rsi) (24 * i + 8)) hs[i] ∧ hs[i] ≤ H)
    (hq : fs2 ≠ [] → NoWrap (reg st1.data .rsi) (24 * fs2.length) ∧
      (∀ i < 24 * fs2.length, (m0.dmem.get? (reg st1.data .rsi + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own (reg st1.data .rsi + BitVec.ofNat 64 i)) ∧
      Apart (frAt m0 16) 24 (reg st1.data .rsi) (24 * fs2.length) ∧
      Apart (reg st1.data .rsi) (24 * fs2.length)
        (rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 (specExtendStack Sr H)) (specExtendStack Sr H + 8) ∧
      ∀ x ∈ ts2.flatMap formBlocks, Apart (reg st1.data .rsi) (24 * fs2.length) x.1 x.2)
    (htsL : ∀ x ∈ ts2.flatMap formBlocks, x ∈ σ0.live)
    (htsS : ∀ x ∈ ts2.flatMap formBlocks, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
    (htspw : (ts2.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) B
      (Inv rt σ0 m0 tc fx (fs ++ fs2)) g' st2) ∨ AtStop st2) st1 := by
  have hSr : specExtendStack Sr H + 144 ≤ S := hS
  have hfx := hA.p.2.2.1
  have hstd := std_cut h hC hA hc
  have hno5 : ∀ r, 5 ≤ r → (c.regions g)[r]? = none := fun r hr => std_none hc hr
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin Sy [(0, 0, 8)] = true := callOk2_within hok
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = frAt m0 16 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 16) hdi]
    exact hstd.ptr 16
  obtain ⟨hdf1, hkx1, -, σ1, sh1, hrt1, hB1⟩ := inv_leaf h hC hA hc hm hw hl (by decide)
  have hpre := pass_pre (H := H) hC (pre_rt h).2.2.1 hSr h.2.2.1 hrsp hk0 hrt1 hdf1 hB1 hrdi hrdx hsl hhs hhs'
    hq htsL htsS htspw
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc
    (hspec (specExtendStack Sr H) H σ1 sh1.buf fs.length fs2 ts2 hs le_rfl) hpre hi (σ := []) (res := [])
    (resM := []) (p := 5) (lim := [(0, 0, 8)]) (clim := [(0, 16, 40)]) (cp := []) hok
    (Rc := fun a => σ1.own a ∨ scratch st1.data (specExtendStack Sr H) a ∨ InRegions (sh1.buf.block 24) a ∨
      (st1.data.dmem.get? a).isNone) ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 hQ
  have hfix : ∀ a, InRange (frAt m0 16) 24 a ∨ scratch st1.data (specExtendStack Sr H) a →
      (m0.dmem.get? a).isSome ∧ ¬σ0.own a := fun a ha => by
    rcases ha with ha | ha
    · exact (vec_byte hC ha).2
    · exact stack_ok hC (callee_out hC hSr hrsp ha).2.2
  have hL0 : ∀ x ∈ σ0.live, ∀ i < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (x.1 + BitVec.ofNat 64 i) :=
    fun x hx i hi => ⟨((pre_rt h).2.2.1.2.2 x hx).1 i hi, (pre_rt h).2.2.1.1 x hx i hi⟩
  obtain ⟨σ', sh', hB2, hrt2, hrp, hdf2⟩ := built_step hB1 hrt1 hk0 hL0 hfix hrdi hQ
  refine ⟨pass_eff hC hSr hA hstd hno5 hk1 hrsp hrt1 (fun x hx => hB1.2.2.2.1 x (List.mem_append_left _ hx)) hrp,
    nofun, fresh2_none hp5, by rw [hal]; nofun, by rw [hbd]; nofun,
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcov h))
      (fun h => .inr (.inl h)),
    hdf2, ?_, fun q hq => hfx q hq, σ', sh', hrt2, hB2⟩
  refine hkx1.frame hrp.2.2.2.1 fun a hR hx => ?_
  obtain ⟨hm0, hno, hns⟩ := hC.xs a hx
  rcases hR with ho | hsc | hG | hu
  · rcases hrt1.2 a ho with h' | h'
    · exact hno h'
    · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm0; cases hm0
  · exact hns (callee_out hC hSr hrsp hsc).2.2
  · rcases hG with hG | hG
    · exact hns (vec_byte hC hG).1
    · obtain ⟨x, hx', j, hj, he⟩ := InRegions.cases hG
      rw [he] at hm0 hno
      rcases ((hB1.2.2.2.1 x (List.mem_append_left _ hx')).2.2 j hj).1 with h' | h'
      · exact hno h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm0; cases hm0
  · have := hk0 _ hm0
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
