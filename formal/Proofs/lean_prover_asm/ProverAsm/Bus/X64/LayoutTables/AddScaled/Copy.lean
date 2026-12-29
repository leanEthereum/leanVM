module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Search
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the key's `memcpy`

`kc2_step`: the key's words, a block of `other`'s tree, copied into the new spare block (`malloc(8 ·
len)`'s), which becomes the clone (28).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled
open LeanVM.Protocol.KeccakHash (wordBytes)

set_option Elab.async false

@[expose] public section

sym_walk wKc2 := run code jt cuts kc2.i kc2.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The key's `memcpy`** into the new block: the clone (28), the spare block. -/
theorem kc2_step (hp : Placed code k) {Sr : Nat} (hcpy : MemcpySpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kc2 (PKc rt σ0 m0 f g tf tg true) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) kc3 (PCl rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .kc3 g'' < μ .kc2 g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 kc2 = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, hG, h38, h29, h37, hm0, hcase⟩ := hA.p
  obtain ⟨h39, h8, σ, n, hW, hSp⟩ := hcase.resolve_left fun h => Bool.noConfusion h.2
  set L := m.length with hL
  set x : BitVec 64 × Nat := (g' 39, 8 * L) with hxdef
  -- the key's buffer: a block of `other`'s tree, its first `8 · len` bytes the function's to read
  have hV := hG.2.2.2.1.1
  have hcap : kb.cap ≠ 0 := by have := hV.1.2.2.2.1; omega
  have hkb : (kb.ptr, 8 * kb.cap) ∈ formBlocks tg := hG.2.2.2.1.2 hcap
  have hsb : ∀ j < 8 * L, Mine (xs0 m0 tf) σ0 S m0 (kb.ptr + BitVec.ofNat 64 j) := fun j hj =>
    other_mine hpre hS (.inr hkb) (by dsimp only; have := hV.1.2.2.2.1; omega)
  have hsnw : NoWrap kb.ptr (8 * L) := by
    have := (blk_ok hpre (List.mem_append_right _ hkb)).2.2.1
    have := hV.1.2.2.2.1
    unfold NoWrap at *
    dsimp only at *
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKc2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hW1 := world_leaf hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hSp1 : Spare σ0 m0 σ [x] st1.data := fun b hb => (hSp b hb).kept hk1
  have hnb : NewBlk σ0 m0 σ st1.data x.1 x.2 := hSp1 x List.mem_cons_self
  have hxl : x ∈ σ.live := by
    obtain ⟨r, hr⟩ := swapLive_spare hW1.2.2.2.2.1
    exact hr.mem_iff.mpr List.mem_cons_self
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hrdi : reg st1.data .rdi = g' 39 := hm.regs .rdi (.var 39) (by decide +kernel)
  have hrsi : reg st1.data .rsi = kb.ptr := (hm.regs .rsi (.var 38) (by decide +kernel)).trans h38
  have hrdx : (reg st1.data .rdx).toNat = 8 * L := by
    rw [show reg st1.data .rdx = g' 37 from hm.regs .rdx (.var 37) (by decide +kernel)]; exact h37
  -- the key's bytes at the call: the entry's
  have hsrc1 : ∀ j < 8 * L, st1.data.dmem.get? (kb.ptr + BitVec.ofNat 64 j) =
      m0.dmem.get? (kb.ptr + BitVec.ofNat 64 j) := fun j hj =>
    mine_leaf hC hA (std0_dirty hc) hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel) (hsb j hj)
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    refine ⟨?_, callee_stackOk_rt hC hSr hrsp hk01, hW1.2.1⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨callee_stackOk_rt hC (by omega) hrsp hk01, hnb.1, fun j hj => by rw [hsrc1 j hj]; exact (hsb j hj).1,
      hnb.2.1, hsnw, apart_of_new (by omega) (fun j hj => (hnb.2.2 j hj).1) (by omega)
        fun j hj => ⟨(hsb j hj).1, (hsb j hj).2.1⟩, ?_⟩
    rw [hrsp]
    exact apart_of_new (by omega) (fun j hj => (hnb.2.2 j hj).1) (by decide) fun j hj =>
      ⟨(frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).1,
        (frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).2.1⟩
  -- a byte of the new block: the runtime's or not data memory at the entry, none of `self`'s
  have hGx := fun a (ha : InRange x.1 x.2 a) => spare_byte hpre hS hW1 hSp1 List.mem_cons_self ha
  have hnot_own : ∀ a, InRange x.1 x.2 a → ¬σ.own a := fun a ha => by
    obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases (rs := [x]) ⟨x, List.mem_cons_self, ha⟩
    rw [List.mem_singleton.mp hb] at hi ⊢
    exact (hnb.2.2 i hi).2
  -- a scratch byte: on the entry's stack, data memory then, none of the runtime's
  have hscr : ∀ a, scratch st1.data Sr a → ¬σ.own a ∧ ¬σ0.own a ∧ ¬Unm m0 a := fun a hs => by
    obtain ⟨hm', hn'⟩ := stack_ok hC (callee_out hC hSr hrsp hs).2.2
    have hu : ¬Unm m0 a := fun h => by unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    exact ⟨fun ho => (hW1.1.2 a ho).elim hn' hu, hn', hu⟩
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (σ := [(28, .var 39)]) (res := []) (resM := [])
    (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => scratch st1.data Sr a ∨ InRange x.1 x.2 a) (by decide +kernel) ?_) fun st2 h =>
        ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨⟨⟨dd, ⟨_, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  have hfr : SameOutside st1.data.dmem st2.data.dmem (fun a => scratch st1.data Sr a ∨ InRange x.1 x.2 a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  have hW2 : World rt σ0 m0 tf σ (fk f g kk) n [x] st2.data := by
    refine world_frame hW1 hkept hfr (HoleKept.of_sameOutside hfr fun a ha => ha.elim
        (fun hs => hk01.getRt (stack_ok hC (callee_out hC hSr hrsp hs).2.2).2
            (stack_ok hC (callee_out hC hSr hrsp hs).2.2).1) fun hx => hnb.1.isSome_of_inRange hx)
      (fun a ha => ?_) (fun l hl i hi hr => ?_) hdf2
    · rcases ha with hs | hx
      · have hsr := (callee_out hC hSr hrsp hs).2.2
        refine ⟨(hscr a hs).1, fun h => ?_, fun h => ?_⟩
        · exact (world_byte hpre hS hk01 hW1 (.inl h)).2.2 hsr
        · obtain ⟨b, hb, hr⟩ := h
          exact (world_byte hpre hS hk01 hW1 (.inr ⟨b, List.mem_append_left _ hb, hr⟩)).2.2 hsr
      · exact ⟨hnot_own a hx, (hGx a hx).2.1, (hGx a hx).2.2⟩
    · rcases hr with hs | hx
      · exact hC.pre.2.2.2.2.2 l hl i hi (callee_out hC hSr hrsp hs).2.2
      · exact hW1.1.1.2.2.2.1 x hxl l hl i hi hx
  -- the ghosts: the clone (28) `malloc`'s block, the others kept
  set g'' := gC [(28, .var 39)] [] [] (kc2.envAt k g' st.data) st2.data
  have g28 : g'' 28 = g' 39 := rfl
  have hg : ∀ j, j ≠ 28 → g'' j = g' j := fun j hj => by
    rw [show g'' j = gC [(28, .var 39)] [] [] (kc2.envAt k g' st.data) st2.data j from rfl,
      gC_gok _ _ _ _ _ j (by simp [exOf]),
      sv_of_not_mem _ fun q hq e => hj (by rw [List.mem_singleton.mp hq] at e; exact e.symm)]
    rfl
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha),
      fun a ha => ha.elim (fun h => .inl (callee_out hC hSr hrsp h).1)
        fun h => (hGx a h).1.elim (fun h => .inl (.inl h)) .inr,
      fun r b sz hr j hj hrc => ?_, Kept.toRel hkept, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)), ?_⟩
  · -- the cut's regions: none of the scratch stack's nor the new block's
    have := call_apart0 hpre hS hA hc hSr hW1.1 hrsp (G := fun a => InRange x.1 x.2 a)
      (fun a h => (hGx a h).1) (D := st.data) (fun r h6 b sz hr => by
        have := regions_lt (B := kc2.toCut) (g' := g') hr
        have : kc2.rs.length = 6 := rfl
        omega) r b sz hr j hj
    exact this (hrc.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h))
  -- the clone holds the key
  have hs1 : ∀ j (hj : j < m.length), UsizeAt st1.data.dmem (off kb.ptr (8 * j)) m[j] :=
    fun j hj => UsizeAt.of_eq (hV.2 j hj) fun u hu => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsrc1 _ (by omega)
  have hm0' : L ≠ 0 := by omega
  refine ⟨t, h, kk, kb, m, c, σ, n, [x], ?_, hW2,
      ⟨?_, fun j hj => ?_, ?_, fun he => absurd (congrArg List.length he) (by rw [List.length_nil]; omega), ?_⟩,
    fun b hb => (hSp1 b hb).kept hkept⟩
  · obtain ⟨hO, hkk, hgk, hus, hlim, hfr', h22⟩ := hG
    exact ⟨hO, hkk, hgk, hus, by rw [hg 25 (by decide), hg 26 (by decide), hg 27 (by decide)]; exact hlim,
      by rw [hg 23 (by decide), hg 24 (by decide)]; exact hfr', by rw [hg 22 (by decide)]; exact h22⟩
  · rw [hg 29 (by decide)]; exact h29
  · rw [g28]
    -- word `j` of the copy: the key's
    have hcp : UsizeAt dd (off (g' 39) (8 * j)) m[j] := by
      refine ⟨(hs1 j hj).1, fun u hu => ?_⟩
      have hu8 : u < 8 := by simpa [wordBytes] using hu
      have h2 := (hs1 j hj).2 u hu
      have h1 := hby (8 * j + u) (by simp [NativeRustcX64.bytesOf]; omega)
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
      rw [h1]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [h2]
      rfl
    refine UsizeAt.of_eq hcp fun u hu => hsd _ fun hs => ?_
    have hx : InRange x.1 x.2 (off (g' 39) (8 * j) + BitVec.ofNat 64 u) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Clone.inRange_add (show 8 * j + u < 8 * L by omega)
    exact (hscr _ hs).2.2 ((hGx _ hx).1.resolve_left (hscr _ hs).2.1)
  · rw [Buf.block, g28]
    split
    · next he => exact absurd he hm0'
    · rfl
  · rw [g28]; exact h8

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
