module

public import ProverAsm.Bus.X64.LayoutTables.Concat.Entry
public import ProverAsm.Bus.X64.LayoutTables.Counted.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Concat.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormConcat

/-!
# `concat`: the two `spec_extend`s and the return

The `Vec` is built at the frame's offset 8 (`vecAt m0 64 8`): at `vec` its header (the buffer, length `0`), then
`spec_extend(&vec, a)` and `spec_extend(&vec, b)`, each from a cut whose `Vec` holds the forms so far (`PE`, by
`Counted.Built`): `ext_call` is one such call, from the leaf's facts, the slice one of the two vectors, which no
cut writes (`ObjsKept`). The return copies the `Vec` to RDI (`exit_step`). `concat_spec` puts the steps together.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Concat

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Counted
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.LayoutFormConcat

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **After a `spec_extend`**: the `Vec` at the frame's offset 8 holds `fs`, its blocks the call's new ones, each
nonempty form's height word at most `H`. -/
def PE (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (H : Nat) (fs : List FormRs) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ ∃ σ sh, RtOk rt σ0 m0 σ d ∧ Built σ0 m0 σ d (vecAt m0 64 8) fs sh ∧
    HtsOk d.dmem sh.buf.ptr fs H

end

/-- The heights a vector's forms hold, from `HeightsAt`. -/
theorem heights_of {d : DataMem} {q : BitVec 64} {n H : Nat} (hH : HeightsAt d q n H) :
    ∀ i (h : i < (heights d q n).length),
      UsizeAt d (off q (24 * i + 8)) (heights d q n)[i] ∧ (heights d q n)[i] ≤ H := by
  intro i hi
  rw [heights_length] at hi
  obtain ⟨hh, hu, hle⟩ := hH i hi
  have hw8 : (word d (off q (24 * i + 8))).toNat = hh := by
    rw [word_of_usizeAt hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  simp only [heights, List.getElem_map, List.getElem_range, hw8]
  exact ⟨hu, hle⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S H Sr : Nat} {σ0 : RtState} {fa fb : List FormRs}
  {sa sb : FormsShape} {m0 : MachineData}

/-- **A vector's facts**, for `spec_extend`'s precondition: its buffer data memory, none of the runtime's, apart from
the `Vec` on the frame, a callee's stack below the frame and the vector's trees. -/
theorem slice_hq (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S) {S' : Nat} (hSr : S' + 64 ≤ S)
    {sv : FormsShape} {fs : List FormRs} {a : BitVec 64} (hsv : ∀ x ∈ sv.blocks, x ∈ objs sa sb m0)
    (hpw : sv.blocks.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) (hv : VecHdrAt m0.dmem a sv.buf fs.length)
    (hne : fs ≠ []) :
    NoWrap sv.buf.ptr (24 * fs.length) ∧
      (∀ i < 24 * fs.length, (m0.dmem.get? (sv.buf.ptr + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own (sv.buf.ptr + BitVec.ofNat 64 i)) ∧
      Apart (vecAt m0 64 8) 24 sv.buf.ptr (24 * fs.length) ∧
      Apart sv.buf.ptr (24 * fs.length) (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 S') (S' + 8) ∧
      ∀ x ∈ sv.forms.flatMap formBlocks, Apart sv.buf.ptr (24 * fs.length) x.1 x.2 := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hl0 : 0 < fs.length := List.length_pos_of_ne_nil hne
  have hcap := hv.2.2.2.1
  have hbm : (sv.buf.ptr, 24 * sv.buf.cap) ∈ sv.buf.block 24 := buf_mem hcap hl0
  have hbo : (sv.buf.ptr, 24 * sv.buf.cap) ∈ objs sa sb m0 := hsv _ (List.mem_append_left _ hbm)
  obtain ⟨hnw, hap⟩ := objs_offStack hpre hbo
  have hfr := frame_toNat hC (F := 64) (j := 8) (by omega)
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  dsimp only at hnw hap
  have hle : 24 * fs.length ≤ 24 * sv.buf.cap := Nat.mul_le_mul_left _ hcap
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, ?_, ?_, fun x hx => ?_⟩
  · have := objs_mine hpre hS hbo (i := i) (by dsimp only; omega)
    exact ⟨this.1, this.2.1⟩
  · unfold Apart
    rw [hfr]
    omega
  · unfold Apart
    rw [rsp_sub (by rw [hlo]; omega), hlo]
    omega
  · have := (List.pairwise_append.mp hpw).2.2 _ hbm x hx
    unfold Apart at this ⊢
    dsimp only at this
    omega

/-- The vectors' blocks: `sa`'s and `sb`'s, each in the objects, each pairwise apart. -/
theorem vec_blocks (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) :
    (∀ x ∈ sa.blocks, x ∈ sa.blocks ++ sb.blocks) ∧ (∀ x ∈ sb.blocks, x ∈ sa.blocks ++ sb.blocks) ∧
      sa.blocks.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) ∧
      sb.blocks.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) := by
  have hpw := (List.pairwise_append.mp (objs_pairwise hpre)).2.1
  rw [List.pairwise_append] at hpw
  exact ⟨fun x hx => List.mem_append_left _ hx, fun x hx => List.mem_append_right _ hx, hpw.1, hpw.2.1⟩

/-- **A call of `spec_extend(&vec, start, end)`** from the leaf of a `Std` cut `c` to the cut `B` it returns to:
the `Vec` at the frame's offset 8 holding `fs` after the leaf (`hB1`), the slice the vector `sv` holding `fs2`
(`hF`, `hH` after the leaf); after it the `Vec` holds `fs ++ fs2`, or a capacity overflow or a failed allocation
stopped. -/
theorem ext_call (hspec : SpecExtendSpec rt Sr) (hS : concatFormsStack Sr H ≤ S)
    (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) {c B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hc : Std c = true) {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    {i : Nat} (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call specExtendLabel i)) (hi : B.i = i)
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 [] [] [] c B 4 Sy lim [(0, 8, 32)] [] = true)
    (hcov : (c.dirty ++ lim ++ [(0, 8, 32)]).all (covered [] (exOf [] []) c B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = []) (hp4 : B.rs.length ≤ 4)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) (hdi : Sy.reg .rdi = some (.ptr 0 8))
    {σ1 : RtState} {fs : List FormRs} {sh1 : FormsShape} (hdf1 : st1.data.df = false)
    (hrt1 : RtOk rt σ0 m0 σ1 st1.data) (hB1 : Built σ0 m0 σ1 st1.data (vecAt m0 64 8) fs sh1)
    (hH1 : HtsOk st1.data.dmem sh1.buf.ptr fs H)
    {sv : FormsShape} {fs2 : List FormRs} {a : BitVec 64} (hsv : ∀ x ∈ sv.blocks, x ∈ sa.blocks ++ sb.blocks)
    (hpw : sv.blocks.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) (hv0 : VecHdrAt m0.dmem a sv.buf fs2.length)
    (hF : FormsAt st1.data.dmem a fs2 sv) (hH : HeightsAt st1.data.dmem sv.buf.ptr fs2.length H)
    (hrsi : reg st1.data .rsi = sv.buf.ptr) (hrdx : reg st1.data .rdx = off (reg st1.data .rsi) (24 * fs2.length)) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) B
      (PE rt σ0 m0 H (fs ++ fs2)) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hSr : specExtendStack Sr H + 64 ≤ S := hS
  have hS64 : 64 ≤ S := by omega
  have hC := ctx hpre hS64
  have hstd := std_cut hpre hS64 hA hc
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = vecAt m0 64 8 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) hdi]
    exact hstd.ptr 8
  have hsl : FormSliceAt st1.data.dmem (reg st1.data .rsi) fs2 sv.forms := by
    rw [hrsi]
    exact ⟨hF.2.1, fun i h h' => hF.2.2 i h h'⟩
  have hblive := hpre.2.2.2.2.2.2.2.2.1
  have hts : ∀ x ∈ sv.forms.flatMap formBlocks, x ∈ sv.blocks := fun x hx => List.mem_append_right _ hx
  have hso : ∀ x ∈ sv.blocks, x ∈ objs sa sb m0 := fun x hx => List.mem_append_right _ (hsv x hx)
  have hpre' := ext_pre_rt (H := H) (o := 8) (hs := heights st1.data.dmem sv.buf.ptr fs2.length) hC hpre.1.2.2.1 hSr
    (by decide) (by decide) hpre.2.2.1 (by decide) hrsp hk0 hrt1 hdf1 hB1 hrdi hrdx hsl (heights_length _ _ _)
    (by rw [hrsi]; exact heights_of hH)
    (fun hne => by rw [hrsi]; exact slice_hq hpre hS64 (by omega) hso hpw hv0 hne)
    (fun x hx => (hblive x (hsv x (hts x hx))).1)
    (fun x hx => (objs_offStack hpre (hso x (hts x hx))).2)
    ((List.pairwise_append.mp hpw).2.1)
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc
    (hspec (specExtendStack Sr H) H σ1 sh1.buf fs.length fs2 sv.forms _ le_rfl) hpre' hi (σ := []) (res := [])
    (resM := []) (p := 4) (lim := lim) (clim := [(0, 8, 32)]) (cp := []) hok
    (Rc := fun a => σ1.own a ∨ scratch st1.data (specExtendStack Sr H) a ∨ InRegions (sh1.buf.block 24) a ∨
      (st1.data.dmem.get? a).isNone) ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 hQ
  have hfix : ∀ a, InRange (vecAt m0 64 8) 24 a ∨ scratch st1.data (specExtendStack Sr H) a →
      (m0.dmem.get? a).isSome ∧ ¬σ0.own a := fun a ha => by
    rcases ha with ha | ha
    · exact (vec_byte' hC (by decide) ha).2
    · exact stack_ok hC (callee_out hC hSr hrsp ha).2.2
  obtain ⟨σ', sh', hB2, hrt2, hrp, hdf2, hht⟩ := built_step hB1 hrt1 hk0 hfix hrdi hQ
  have hsrc : HtsOk st1.data.dmem (reg st1.data .rsi) fs2 H := fun i hi _ => by
    rw [hrsi]
    exact hH i hi
  exact ⟨ext_eff_rt (fun _ h => h) (fun _ h => .inl (.inl h)) hC hSr (by decide) hA hstd
      (fun r hr => std_none hc hr) hk1 hrsp hrt1
      (fun x hx => hB1.2.2.2.1 x (List.mem_append_left _ hx)) hrp,
    nofun, fresh2_none hp4, by rw [hal]; nofun, by rw [hbd]; nofun,
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcov h))
      (fun h => .inr (.inl h)),
    hdf2, σ', sh', hrt2, hB2, hht H hH1 hsrc⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Concat
