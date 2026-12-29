module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Kit
public import ProverAsm.Bus.X64.LayoutTables.Limb.Off
public import ProverAsm.Bus.X64.LayoutTables.Recs.Callee

/-!
# `limb`: what its callees are given

The constants and tables for a callee (`fconsts_callee`), a frame range as a callee's result (`frame_regionsF`),
`layout_limb`'s precondition (`layoutLimbPre_of`, entered at the frame's base, its stack arguments at the frame's 8
and 16) and `add`'s on two frame forms (`formAddPre16`, entered at the frame's 16, a frame of 624 bytes above it).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverAsm.Bus.X64.LayoutTables.Tables (live_pairwise)

set_option Elab.async false

@[expose] public section

theorem rod_pos : ∀ ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata], ∀ t ∈ ts,
    0 < t.2.length := by
  decide +kernel

theorem keccakInRs_eq : keccakInRs = 18 := by decide +kernel

/-- `OptIs` of `e` lifted by 18 (`addq $18`): `e`'s lane plus `keccakInRs`. -/
theorem optIs_add18 {tag v : BitVec 64} {e : Option Nat} (h : OptIs tag v e) (hb : ∀ n ∈ e, keccakInRs + n < 2 ^ 64) :
    OptIs tag (BinOp.apply .add .W64 (BitVec.ofNat 64 18) v) (e.map (keccakInRs + ·)) := by
  rw [keccakInRs_eq] at hb ⊢
  cases e with
  | none => exact h
  | some n =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, ?_⟩
    have := hb n rfl
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_ofNat, h2]
    omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 σ : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 d0 d1 : MachineData}

/-- **The constants and tables for a callee** entered at the base of a frame of `F` bytes, apart from the frame's
ranges `ws` and the blocks `bl` the function allocated. -/
theorem fconsts_callee (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hC : Ctx F S [] σ0 m0)
    (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) (hrt : RtOk rt σ0 m0 σ d1)
    (hkm : KeptMine σ0 S m0 d1) {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 0 < w.2 ∧ w.1 + w.2 ≤ F + 8)
    {bl : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ bl, NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) :
    FlushesConstsAt σ Sr (frameAreas F m0 ws ++ bl) d1 := by
  have hcon := h.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨consts_callee hC hSr hrsp hrt hkm hcon.1 hws hnb, fun ts hts =>
    tables_callee hC hSr hrsp hrt hkm (hcon.2 ts hts).1 (hcon.2 ts hts).2.2 (rod_pos ts hts) hws hnb⟩

/-- **The frame's `l` bytes at `o` as a callee's result**, the callee entered at the base of a frame of `F` bytes:
off its stack, not the runtime's, apart from the GOT slots. -/
theorem frame_regionsF (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hrt : RtOk rt σ0 m0 σ d1) {o l : Nat} (ho : 8 ≤ o) (ho' : o + l ≤ F + 8) (hl : 0 < l) :
    Regions σ d1 Sr [(rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o, l)] := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hfr := frame_toNat hC (j := o) (by omega)
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  refine ⟨fun q hq => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hq
  subst hq
  refine ⟨⟨by unfold NoWrap; rw [hfr]; omega, ?_⟩, fun i hi => ?_, ?_⟩
  · unfold Apart
    rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo, hfr]
    omega
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_not_own hC hrt (frame_in hC (j := o + i) (by omega)).1 (frame_in hC (j := o + i) (by omega)).2
  · intro lb hlb t ht hin
    obtain ⟨j, -, hj, he⟩ := frame_index hC ho' hin
    exact (frame_byte hC (j := j) (by omega)).2.2.2.2 lb hlb t ht he.symm

/-- **`layout_limb`'s precondition** at a callee entered at the frame's base: its result the frame's 24 bytes at
128, `missing` the stack arguments `Some(fill)` at the frame's 8 and 16. -/
theorem layoutLimbPre_of (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hC : Ctx 640 S [] σ0 m0)
    {Sl : Nat} (hSl : layoutLimbStack Sl + 640 ≤ S) (hrt : RtOk rt σ0 m0 σ d1) (hrsp : rspOf d1 = frB 640 m0)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false)
    (hrdi : reg d1 .rdi = frB 640 m0 + BitVec.ofNat 64 128) {e' o' : Option Nat}
    (he : OptIs (reg d1 .rsi) (reg d1 .rdx) e') (ho : OptIs (reg d1 .rcx) (reg d1 .r8) o')
    (htag : UsizeAt d1.dmem (frB 640 m0 + BitVec.ofNat 64 8) 1)
    (hfill : UsizeAt d1.dmem (frB 640 m0 + BitVec.ofNat 64 16) fill) :
    LayoutLimbPre rt (layoutLimbStack Sl) σ e' o' (some fill) d1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hrsp' : rspOf d1 = rspOf m0 - BitVec.ofNat 64 640 := hrsp
  obtain ⟨h16, hret⟩ := ret_callee hC h.1.2.2.1 (by decide) hrt hrsp'
  obtain ⟨hA1, -, -, -⟩ := callee_env hC hSl hrsp' (d0 := d1) hrt hk0 (ws := [(128, 24)])
    (fun w hw => by rw [List.mem_singleton.mp hw]; decide) (List.pairwise_singleton _ _) (bl := [])
    (fun x hx => nomatch hx) (Kept.refl _) List.Pairwise.nil
  have hf8 := frame_toNat hC (j := 8) (by omega)
  have hf128 := frame_toNat hC (j := 128) (by omega)
  have hfa : frameAreas 640 m0 [(128, 24)] = [(reg d1 .rdi, 24)] := by
    rw [hrdi]; rfl
  unfold LayoutLimbPre
  refine ⟨⟨callee_rtPre_rt hC hSl hrsp' hk0 hrt, hdf, h16, hret⟩, he, ho,
    ⟨BitVec.ofNat 64 1, BitVec.ofNat 64 fill, ?_, ?_, rfl, ?_⟩, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · rw [off, hrsp]; exact htag
  · rw [off, hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfill.1]; exact hfill
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfill.1]
  · rw [off, hrsp, frB]
    exact frame_not_own hC hrt (frame_in hC (j := 8 + i) (by omega)).1 (frame_in hC (j := 8 + i) (by omega)).2
  · unfold Apart
    rw [off, hrsp, hrdi]
    show (frB 640 m0 + BitVec.ofNat 64 8).toNat + 16 ≤ (frB 640 m0 + BitVec.ofNat 64 128).toNat ∨ _
    rw [frB, hf8, hf128]
    omega
  · exact (hA1 _ (by rw [hfa]; exact List.mem_singleton_self _)).1
  · rw [hrdi]
    exact frame_regionsF hC hSl hrsp' hrt (by decide) (by decide) (by decide)
  · rw [← hfa, ← List.append_nil (frameAreas 640 m0 [(128, 24)])]
    exact fconsts_callee h hC hSl hrsp' hrt hkm (d0 := d1)
      (fun w hw => by rw [List.mem_singleton.mp hw]; decide) (bl := []) fun x hx => nomatch hx

/-- **`add`'s precondition** at a callee entered at the frame's 16: the result the frame's 24 bytes at `od`, the
two forms its 24 bytes at `os` (`f`, sorted) and `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem formAddPre16 (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hC : Ctx 640 S [] σ0 m0)
    {Sa : Nat} (hSa : formAddStack Sa + 624 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = frB 640 m0 + BitVec.ofNat 64 16) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
        (hkm : KeptMine σ0 S m0 d1)
    (hdf : d1.df = false) {od os ox : Nat}
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 24 ≤ w.1 ∧ w.1 + w.2 ≤ 648)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB 640 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = frB 640 m0 + BitVec.ofNat 64 os)
    (hrdx : reg d1 .rdx = frB 640 m0 + BitVec.ofNat 64 ox) {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB 640 m0 + BitVec.ofNat 64 os) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB 640 m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    FormAddPre rt (formAddStack Sa) σ f f2 tf tg d1 := by
  have hC' : Ctx (640 - 16) S [] σ0 m0 := ctx_sub hC (by decide)
  have hrsp' : rspOf d1 = rspOf m0 - BitVec.ofNat 64 (640 - 16) := hrsp.trans (frB_add hC (by decide))
  have hSr : formAddStack Sa + (640 - 16) ≤ S := hSa
  have hfr : ∀ x : Nat, 16 ≤ x → frB 640 m0 + BitVec.ofNat 64 x =
      rspOf m0 - BitVec.ofNat 64 (640 - 16) + BitVec.ofNat 64 (x - 16) := fun x hx => by
    rw [← frB_add hC (by decide), BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (x - 16) = x by omega]
  have hpos : ∀ x ∈ formBlocks tf ++ formBlocks tg, 0 < x.2 := fun x hx =>
    (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  have hw' : ∀ w ∈ [(od - 16, 24), (os - 16, 24), (ox - 16, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 640 - 16 + 8 ∧ 0 < w.2 := by
    intro w hw0
    have h1 := hw (od, 24) (by simp)
    have h2 := hw (os, 24) (by simp)
    have h3 := hw (ox, 24) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
    rcases hw0 with rfl | rfl | rfl <;> simp only <;> omega
  have hwp' : [(od - 16, 24), (os - 16, 24), (ox - 16, 24)].Pairwise
      fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by
    show List.Pairwise _ ([(od, 24), (os, 24), (ox, 24)].map fun w : Nat × Nat => (w.1 - 16, w.2))
    refine List.pairwise_map.mpr (hwp.imp_of_mem fun {a b} ha hb hab => ?_)
    have h1 := (hw a ha).1
    have h2 := (hw b hb).1
    simp only at hab ⊢
    omega
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC' hSr hrsp' hrt hk0 hw' hwp' hnb (Kept.refl _) hbp
  have hws : ∀ w ∈ [(od - 16, 24), (os - 16, 24), (ox - 16, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 640 - 16 + 8 :=
    fun w hw0 => ⟨(hw' w hw0).2.2, (hw' w hw0).2.1⟩
  have hbn : ∀ x ∈ formBlocks tf ++ formBlocks tg, NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx => (hnb x hx).2
  have hR := callee_rtPre_rt hC' hSr hrsp' hk0 hrt
  obtain ⟨h16, -⟩ := ret_callee hC' h.1.2.2.1 (by decide) hrt hrsp'
  have hc := fconsts_callee h hC' hSr hrsp' hrt hkm hws hbn
  have hrs : [(reg d1 .rdi, 24), (reg d1 .rsi, 24), (reg d1 .rdx, 24)] =
      frameAreas (640 - 16) m0 [(od - 16, 24), (os - 16, 24), (ox - 16, 24)] := by
    have h1 := (hw (od, 24) (by simp)).1
    have h2 := (hw (os, 24) (by simp)).1
    have h3 := (hw (ox, 24) (by simp)).1
    simp only [frameAreas, List.map_cons, List.map_nil, hrdi, hrsi, hrdx, hfr od (by omega), hfr os (by omega),
      hfr ox (by omega)]
  unfold FormAddPre
  rw [hrs, show reg d1 .rsi = _ from hrsi, show reg d1 .rdx = _ from hrdx]
  refine ⟨hR, hdf, h16, hf, hfs, hg, hA3, hA1, hA2, hA4, fun c hc' => hc.1 c (by
    simp only [List.mem_singleton] at hc'; simp [hc']), fun ts hts => hc.2 ts (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hts ⊢; tauto)⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
