module

public import ProverX64V3Clmul.Shim.DecodeHint.Frame

/-!
# `decode_hint`: a cut's regions, its `ret` leaves

`cut_regions`: a cut's regions are `regs8` and its own (`mk`'s `extra`). `exit8`: a `ret` leaf
whose writes lie in the frame, `out` and `arm` returns with `RtPost` over `out` and `arm`, as
`Callees.exit_rt` for a function with read-only regions after its objects.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq WrIn inLim_ent
  inLim_out inLim_not_got)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat}

/-- **A cut's regions**: `regs8`, then its own, given the ghosts the cut keeps. -/
theorem cut_regions {c : Cut2} {ex : List (Nat × Nat)} (hrs : c.rs = stdRs ++ ex)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hlab : c.labels = [(".LJTI18_0", 4), (".LJTI18_1", 5), (".LCPI18_0", 6), (gotLabel "free", 7)]) :
    (c.envAt k g st.data).regions = regs8 m0 ++ ex.map fun p ↦ (g p.1, p.2) := by
  have hfx := hA.fixed
  have hl : ∀ l r, c.labels.lookup l = some r → (c.envAt k g st.data).base r = (Kraken.label! l).toBitVec :=
    fun l r h ↦ hA.m.labels l r (by simpa [Cut2.S, init] using h)
  have hbase : ∀ r, r < 8 → (c.envAt k g st.data).base r = g (stdRs[r]?.map (·.1) |>.getD 0) := by
    intro r hr
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [stdRs]; omega)]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨
      r = 5 ∨ r = 6 ∨ r = 7 := by omega
    all_goals rfl
  have h18 : g 18 = labAddr ".LJTI18_0" := (hbase 4 (by decide)).symm.trans (hl _ 4 (by rw [hlab]; rfl))
  have h19 : g 19 = labAddr ".LJTI18_1" := (hbase 5 (by decide)).symm.trans (hl _ 5 (by rw [hlab]; rfl))
  have h20 : g 20 = labAddr ".LCPI18_0" := (hbase 6 (by decide)).symm.trans (hl _ 6 (by rw [hlab]; rfl))
  have h21 : g 21 = gotAddr "free" := (hbase 7 (by decide)).symm.trans (hl _ 7 (by rw [hlab]; rfl))
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 frameSize := by rw [← hfx.base]; bv_omega
  show c.regions g = _
  unfold Cut.regions
  rw [hrs, List.map_append]
  congr 1
  simp only [stdRs, List.map_cons, List.map_nil, regs8, frameRs, objAddrs, ros]
  rw [h17, h18, h19, h20, h21, hfx.regs .rdi, hfx.regs .r8, hfx.regs .rsi]
  rfl

/-- The writes an `okq` range allows lie in the frame or the objects. -/
theorem inLim_frame {env : Env} {ex : List (BitVec 64 × Nat)} (he : env.regions = regs8 m0 ++ ex)
    {wr : List Nat} (hwr : ∀ j ∈ wr, j < 3) {L : List (Nat × Nat × Nat)}
    (hL : L.all (okq frameSize objs wr) = true) {a : BitVec 64} (h : InLim env L a) :
    InLim { env with regions := frameRs frameSize objs m0 } L a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq3 : q.1 < 3 := by
    have := List.all_eq_true.mp hL q hq
    simp only [okq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
      decide_eq_true_eq, bne_iff_ne] at this
    rcases this with ⟨h0, -⟩ | ⟨⟨hm, -⟩, -⟩
    · omega
    · exact hwr _ hm
  refine ⟨q, hq, b, sz, ?_, h1, h2⟩
  rw [he, regs8, List.append_assoc, List.getElem?_append_left (by rw [frameRs_length]; exact hq3)] at hb
  exact hb

/-- **A `ret` leaf**, its writes in the frame's first `frameSize` bytes and the objects `wr`
(`out` `1`, `arm` `2`): the return, DF clear, the runtime at `σ1`, `RtPost` over the objects. -/
theorem exit8 (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    {wr : List Nat} (hwr : ∀ j ∈ wr, j < 3) {c : Cut2} {ex : List (BitVec 64 × Nat)}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all (okq frameSize objs wr) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtH rt σ0 m0 σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtH rt σ0 m0 σ1 st'.data ∧
      RtPost rt S σ0 σ1 (fun a ↦ WrIn objs wr m0 a ∨ H g a) m0 st'.data ∧
      Kept st.data.dmem st'.data.dmem := by
  have hpf := pre_fpre hpre
  have hold := Callees.oldOk_nil S objs m0
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all (okq frameSize objs wr) = true := by
    rw [List.all_eq_true] at hL ⊢
    exact fun q hq => hL q (List.mem_append_right _ hq)
  have he' : ({ c.envAt k g st.data with regions := frameRs frameSize objs m0 } : Env).regions =
      frameRs frameSize objs m0 := rfl
  have hin : ∀ {L}, L.all (okq frameSize objs wr) = true → ∀ a, InLim (c.envAt k g st.data) L a →
      Ent σ0 S frameSize m0 [] a := fun hL a h ↦
    inLim_ent hpf hold hS he' hL (inLim_frame hreg hwr hL h)
  have hrt' := hrt.1.frame hso (hm.kept_ro hA.wf) (fun a h => hin hlimq a h)
    (fun l hl i hi h ↦ inLim_not_got hpf hS he' hlimq l hl i hi (inLim_frame hreg hwr hlimq h))
  have hS0 := hpf.2.1.1.1
  refine ⟨h1, h2, hm.df.trans hdf, ⟨hrt', Callees.hole_match hrt.2 hA.wf rfl hm⟩,
    ⟨rtPost_saved h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a h => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, hm.kept_ro hA.wf⟩
  · rcases h with h | h | h | h
    · rcases (inLim_out hpf hS he' hL (inLim_frame hreg hwr hL h)).2 hL' with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl h)))
    · exact .inr (.inr (.inl (.inr h)))
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · cases h with | intro r hr => cases hr.1
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · cases h with | intro r hr => cases hr.1

end

end

end ProverX64V3Clmul.Shim.DecodeHint
