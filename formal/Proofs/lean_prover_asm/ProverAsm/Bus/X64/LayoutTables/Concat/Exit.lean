module

public import ProverAsm.Bus.X64.LayoutTables.Concat.Ext
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Concat.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormConcat

/-!
# `concat` meets its contract

From `vec` the header written and `spec_extend(&vec, a)` (`vec_step`), then `spec_extend(&vec, b)` (`ext24_step`),
then the `Vec` copied to RDI and the return (`exit_step`). `concat_spec`: the steps from the entry.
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
variable [Host] {k : Nat} {rt : Runtime} {S H Sr : Nat} {σ0 : RtState} {fa fb : List FormRs}
  {sa sb : FormsShape} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- A word of the vectors at a `Std` cut that keeps them. -/
theorem load_vecs (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true) {o : Nat}
        (ho : o + 8 ≤ 48) :
    (c.envAt k g st.data).load 2 o 8 = word st.data.dmem (off (reg m0 .rsi) o) := by
  have hk := objs_kept hpre hS hA (std_dirty hc)
  obtain ⟨hfa, hfb, -⟩ := vecs_at hpre hk
  have hb : (c.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 48) := by
    show (c.regions g)[2]? = _
    rw [region_get hc 2, ← (base0 hA hc).2.2.1]
    rfl
  rw [load_word (by rw [Env.base_eq hb]; exact (vecs_mapped hfa.1 hfb.1).shift ho), Env.base_eq hb]
  rfl

/-- **A slice's ends at a `Std` cut**: the buffer's pointer and its `24 · len` bytes, from the vector at `o`. -/
theorem slice_ends (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std c = true) {o : Nat}
        (ho : o + 24 ≤ 48)
    {fs : List FormRs} {sv : FormsShape} (hv : VecHdrAt st.data.dmem (off (reg m0 .rsi) o) sv.buf fs.length)
    (hlen : 24 * fs.length < 2 ^ 64) :
    (Sym.load 2 (o + 8) 8).eval (c.envAt k g st.data) = sv.buf.ptr ∧
      (Sym.bin .add .W64 (.load 2 (o + 8) 8) (.bin .mul .W64 (.bin .add .W64 (.load 2 (o + 16) 8)
        (.bin .mul .W64 (.load 2 (o + 16) 8) (.lit 2))) (.lit 8))).eval (c.envAt k g st.data) =
        off sv.buf.ptr (24 * fs.length) := by
  have h8 : (c.envAt k g st.data).load 2 (o + 8) 8 = sv.buf.ptr := by
    rw [load_vecs hpre hS hA hc (by omega), show off (reg m0 .rsi) (o + 8) = off (off (reg m0 .rsi) o) 8 by
      rw [off, off, addr_add], word_of_usizeAt hv.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h16 : (c.envAt k g st.data).load 2 (o + 16) 8 = BitVec.ofNat 64 fs.length := by
    rw [load_vecs hpre hS hA hc (by omega), show off (reg m0 .rsi) (o + 16) = off (off (reg m0 .rsi) o) 16 by
      rw [off, off, addr_add], word_of_usizeAt hv.2.2.1]
  have hx : (BitVec.ofNat 64 fs.length).toNat = fs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h24 : 24 * (BitVec.ofNat 64 fs.length).toNat < 2 ^ 64 := by rw [hx]; exact hlen
  refine ⟨h8, ?_⟩
  simp only [Sym.eval, BinOp.apply, low, NativeRustcX64.Sym.ext, Width.bits, BitVec.setWidth_eq]
  rw [h8, h16, show BitVec.ofNat 64 2 = 2#64 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl,
    tri_eight _ h24, hx]

theorem std_env_none (hc : Std c = true) {r : Nat} (hr : 4 ≤ r) {d : MachineData} :
    (c.envAt k g d).regions[r]? = none :=
  std_none hc hr

/-- **`Built` across a leaf** that writes the frame's first 8 bytes only (the return address of a call), the height
words with it. -/
theorem built_leaf (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hstd : StdCut 64 4 [1] [] σ0 S m0 c g)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, 8)] = true) {σ : RtState} {fs : List FormRs} {sh : FormsShape}
    (hB : Built σ0 m0 σ st.data (vecAt m0 64 8) fs sh) {H' : Nat} (hh : HtsOk st.data.dmem sh.buf.ptr fs H') :
    Built σ0 m0 σ st1.data (vecAt m0 64 8) fs sh ∧ HtsOk st1.data.dmem sh.buf.ptr fs H' := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  have hin : ∀ {a}, InLim (c.envAt k g st.data) [(0, 0, 8)] a →
      (rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 64 + 8 := fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    rw [List.mem_singleton] at hq
    subst hq
    rw [hstd.frame', Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hlo] at h1 h2
    exact ⟨by simpa using h1, h2⟩
  have hs := hm.sameOutside_within hA.wf hw
  have hR : ∀ x ∈ sh.blocks, ∀ i < x.2, ¬InLim (c.envAt k g st.data) [(0, 0, 8)] (x.1 + BitVec.ofNat 64 i) := by
    intro x hx i hi ha
    obtain ⟨h1, h2⟩ := hin ha
    obtain ⟨hm0, hno, -⟩ := frame_ok hC h1 (by omega)
    rcases ((hB.2.2.2.1 x hx).2.2 i hi).1 with h' | h'
    · exact hno h'
    · unfold Unm at h'
      rw [Option.isNone_iff_eq_none.mp h'] at hm0
      cases hm0
  refine ⟨hB.frame hs (hm.kept_ro hA.wf) (fun i hi ha => ?_) hR, hh.move hB.1 fun p hp => ?_⟩
  · have := (hin ha).2
    rw [vecAt, BitVec.add_assoc, ← BitVec.ofNat_add, frame_toNat hC (by omega)] at this
    omega
  · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
    exact hs _ (hR x hx i hi)

sym_walk wVec := run code (jumpTable code) cuts vec.i vec.S

/-- **From `vec`**: the `Vec`'s header (the buffer, length `0`) at the frame's offset 8, and `spec_extend(&vec,
a)`. -/
theorem vec_step (hp : Placed code k) (hspec : SpecExtendSpec rt Sr) (hS : concatFormsStack Sr H ≤ S)
    (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hb : fa.length + fb.length < 384307168202282326)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) vec (PV rt σ0 m0 (fa.length + fb.length)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) (ext 24)
      (PE rt σ0 m0 H fa) g' st' (rtRel σ0.own)) ∨ AtStop st') st := by
  have hS64 : 64 ≤ S := by unfold concatFormsStack specExtendStack at hS; omega
  have hC := ctx hpre hS64
  have hc : Std vec = true := by decide +kernel
  have hstd := std_cut hpre hS64 hA hc
  obtain ⟨hdf, h21, h22, h8, σ, hrt, hl, hnb⟩ := hA.p
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hsa, -, hpwa, -⟩ := vec_blocks hpre
  have hkx := objs_kept hpre hS64 hA (std_dirty hc)
  have hva := (vecs_at hpre hkx).1
  have hends := slice_ends (o := 0) hpre hS64 hA hc (by omega) (by simpa using hva.1) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wVec ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] vec (ext 24) 4 wVec.S0 [(0, 0, 32)] [(0, 8, 32)] [] = true := by decide +kernel
  have hw := callOk2_within hok
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt
    fun r hr b n hb => by rw [std_env_none hc hr] at hb; cases hb
  -- the header
  have w8 := usize_leaf (off := 8) (v := .var 21) hm hb0 (by decide) (wrote_spec (by decide +kernel))
  have w16 := usize_leaf (off := 16) (v := .var 22) hm hb0 (by decide) (wrote_spec (by decide +kernel))
  have w24 := usize_leaf (off := 24) (v := .lit 0) hm hb0 (by decide) (wrote_spec (by decide +kernel))
  have e : ∀ o, off (vecAt m0 64 8) o = rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 (8 + o) := fun o => by
    rw [off, vecAt, addr_add]
  have hcap : (g 21).toNat < 2 ^ 63 := by omega
  have hhdr : VecHdrAt st1.data.dmem (vecAt m0 64 8) (bufOf g) 0 :=
    ⟨w8, by rw [e]; exact w16, by rw [e]; exact w24, Nat.zero_le _, hcap, h22, h8⟩
  have hblk : ((⟨bufOf g, []⟩ : FormsShape).blocks) = (bufOf g).block 24 := by simp [FormsShape.blocks]
  have hB1 : Built σ0 m0 σ st1.data (vecAt m0 64 8) [] ⟨bufOf g, []⟩ := by
    refine ⟨⟨hhdr, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, by show 24 * (g 21).toNat < 2 ^ 63; omega,
      by rw [hblk, hl], fun x hx => ?_, ?_⟩
    · rw [hblk] at hx
      exact (hnb x hx).kept hk
    · rw [hblk]
      unfold Buf.block
      split
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
  have hrsi : reg st1.data .rsi = sa.buf.ptr := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.load 2 8 8) rfl]
    exact hends.1
  have hrdx : reg st1.data .rdx = off (reg st1.data .rsi) (24 * fa.length) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rfl, hrsi]
    exact hends.2
  have hkx1 := objs_leaf hpre hS64 hA (std_dirty hc) hm hw (by decide +kernel)
  have hv1 := vecs_at hpre hkx1
  have := ext_call (fs := []) (fs2 := fa) hspec hS hpre hA hc hm hpc rfl hok (by decide +kernel) rfl rfl
    (by decide) rfl rfl ((df_leaf hm).trans hdf) hrt1 hB1 (fun i hi => absurd hi (by simp)) hsa hpwa
    hpre.2.2.2.2.1.1 hv1.1 hv1.2.2.1 hrsi hrdx
  rwa [List.nil_append] at this

sym_walk wExt1 := run code (jumpTable code) cuts (ext 24).i (ext 24).S

/-- **After the first `spec_extend`**: `spec_extend(&vec, b)`. -/
theorem ext24_step (hp : Placed code k) (hspec : SpecExtendSpec rt Sr) (hS : concatFormsStack Sr H ≤ S)
    (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0) (hb : fa.length + fb.length < 384307168202282326)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) (ext 24) (PE rt σ0 m0 H fa) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) (ext 48)
      (PE rt σ0 m0 H (fa ++ fb)) g' st' (rtRel σ0.own)) ∨ AtStop st') st := by
  have hS64 : 64 ≤ S := by unfold concatFormsStack specExtendStack at hS; omega
  have hC := ctx hpre hS64
  have hc : Std (ext 24) = true := by decide +kernel
  have hstd := std_cut hpre hS64 hA hc
  obtain ⟨hdf, σ, sh, hrt, hB, hHt⟩ := hA.p
  obtain ⟨-, hsb, -, hpwb⟩ := vec_blocks hpre
  have hkx := objs_kept hpre hS64 hA (std_dirty hc)
  have hvb := (vecs_at hpre hkx).2.1
  have hends := slice_ends (o := 24) hpre hS64 hA hc (by omega) hvb.1 (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wExt1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] (ext 24) (ext 48) 4 wExt1.S0 [(0, 0, 8)] [(0, 8, 32)] [] = true := by
    decide +kernel
  have hw := callOk2_within hok
  have hrt1 : RtOk rt σ0 m0 σ st1.data := rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt
    fun r hr b n hb => by rw [std_env_none hc hr] at hb; cases hb
  have hrsi : reg st1.data .rsi = sb.buf.ptr := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.load 2 32 8) rfl]
    exact hends.1
  have hrdx : reg st1.data .rdx = off (reg st1.data .rsi) (24 * fb.length) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rfl, hrsi]
    exact hends.2
  have hkx1 := objs_leaf hpre hS64 hA (std_dirty hc) hm hw (by decide +kernel)
  have hv1 := vecs_at hpre hkx1
  obtain ⟨hB1, hH1⟩ := built_leaf hpre hS64 hA hstd hm hw hB hHt
  exact ext_call (fs := fa) (fs2 := fb) hspec hS hpre hA hc hm hpc rfl hok (by decide +kernel) rfl rfl
    (by decide) rfl rfl ((df_leaf hm).trans hdf) hrt1 hB1 hH1 hsb hpwb
    hpre.2.2.2.2.2.1.1 hv1.2.1 hv1.2.2.2 hrsi hrdx

sym_walk wExt2 := run code (jumpTable code) cuts (ext 48).i (ext 48).S

/-- Where a run of `concat` ends: the return with `ConcatFormsPost`, or a stop entry. -/
def Done (rt : Runtime) (S H : Nat) (σ0 : RtState) (fa fb : List FormRs) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ConcatFormsPost rt S H σ0 fa fb m0 st.data) ∨ AtStop st

/-- **After the second `spec_extend`**: the `Vec` copied to RDI, and the return. -/
theorem exit_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : ConcatFormsPre rt S H σ0 fa fb sa sb m0)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) (ext 48) (PE rt σ0 m0 H (fa ++ fb)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S H σ0 fa fb m0) st := by
  have hC := ctx hpre hS
  have hc : Std (ext 48) = true := by decide +kernel
  have hstd := std_cut hpre hS hA hc
  obtain ⟨hdf, σ, sh, hrt, hB, hHt⟩ := hA.p
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have h5 := (base0 hA hc).2.1
  have hb1 : ((ext 48).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show ((ext 48).regions g)[1]? = _
    rw [region_get hc 1, ← h5]
    rfl
  have m1 : (reg m0 .rdi, 24) ∈ objs sa sb m0 := by simp [objs]
  have hnwR := (objs_offStack hpre m1).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wExt2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
  have hw : writesWithin wExt2.S0 [(1, 0, 24)] = true := by decide +kernel
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtOk rt σ0 m0 σ st'.data := rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt
    fun r hr b n hb => by rw [std_env_none hc hr] at hb; cases hb
  -- the `Vec` copied
  have hcp := copy_same (rs := 0) (od := 0) (os := 8) (w := 3) hm hb1 (by decide) (by decide +kernel)
    (by rw [Env.base_eq hb0]; exact fun i hi => by rw [addr_add]; exact hA.wf.mapped 0 _ _ hb0 (8 + i) (by omega))
  rw [Env.base_eq hb0, show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at hcp
  have hag : Agree st.data.dmem st'.data.dmem sh.blocks := fun p hp => by
    refine hm.sameOutside_within hA.wf hw p fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 24) (by simpa using h1) h2
    have hmine := objs_mine hpre hS m1 (i := j) hj
    obtain ⟨x, hx, i, hi, he⟩ := InRegions.cases hp
    rw [he] at hmine
    rcases ((hB.2.2.2.1 x hx).2.2 i hi).1 with h' | h'
    · exact hmine.2.1 h'
    · exact hmine.not_unm h'
  have hF : FormsAt st'.data.dmem (reg m0 .rdi) (fa ++ fb) sh := hB.1.move hcp hag
  have hfr := exit_frame (R := InRange (reg m0 .rdi) 24) hC hA hstd (fun i hi b n hb j hj => by
      simp only [List.mem_singleton] at hi
      subst hi
      rw [region_get hc 1] at hb
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      exact (inRange_iff hnwR).mpr (range_of_addr hnwR hj)) (lim := [(1, 0, 24)]) (by decide +kernel) e4
  refine .done _ (.inl ⟨e1, e2, σ, sh, ⟨rtPost_saved e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1, hfr.mono fun a h => ?_,
    fun a ha => ?_, hrt'.1.2.2, hrt'.threads⟩, hF, fun hne i hi => ?_,
    ⟨fun x hx => handed_of hC ((hB.2.2.2.1 x hx).kept hk) (Kept.refl _), hB.2.2.2.2, hB.2.2.1⟩,
    fun p ⟨r, hr, hp⟩ ho => ?_, (df_leaf hm).trans hdf, hrt'.hole⟩)
  · rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact absurd h not_inRegions_nil
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · obtain ⟨v, hu, hle⟩ := hHt.move hB.1 hag i hi (hne _ (List.getElem_mem hi))
    exact ⟨v, hu, hle⟩
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨j, hj, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 24) ((inRange_iff hnwR).mp hp).1
      ((inRange_iff hnwR).mp hp).2
    exact mine_not_own hrt' (objs_mine hpre hS m1 hj) ho

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

/-- **`[a, b].concat()` meets its contract**, with `malloc`'s and `spec_extend`'s for `Sr` bytes of stack. -/
theorem concat_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hspec : SpecExtendSpec rt Sr) :
    ConcatFormsSpec rt Sr := by
  intro S H σ0 fa fb sa sb hS m0 hpre
  have hS64 : 64 ≤ S := by unfold concatFormsStack specExtendStack at hS; omega
  have hSr : Sr + 64 ≤ S := by unfold concatFormsStack specExtendStack at hS; omega
  have hl : Kraken.label! concatFormsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have hvec : ∀ st g, fa.length + fb.length < 384307168202282326 →
      At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) vec (PV rt σ0 m0 (fa.length + fb.length)) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Done rt S H σ0 fa fb m0) st := fun st g hb hA => by
    refine Eventually.bind (vec_step hp hspec hS hpre hb hA) fun st h => ?_
    obtain ⟨g, hA⟩ | h := h
    · refine Eventually.bind (ext24_step hp hspec hS hpre hb hA) fun st h => ?_
      obtain ⟨g, hA⟩ | h := h
      · exact exit_step hp hS64 hpre hA
      · exact .done _ (.inr h)
    · exact .done _ (.inr h)
  refine Eventually.bind (entry_step hp hS64 hpre) fun st h => ?_
  obtain h | ⟨hb, g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (tot_step hp hmal hSr hpre hb hA) fun st ⟨g, h⟩ => ?_
  rcases h with hA | ⟨hn0, hA⟩
  · exact hvec st g hb hA
  · refine Eventually.bind (post_step hp hpre hn0 hA) fun st h => ?_
    obtain h | ⟨g, hA⟩ := h
    · exact .done _ (.inr h)
    · exact hvec st g hb hA

end

end

#guard_axioms concat_spec

end ProverAsm.Bus.X64.LayoutTables.Concat
