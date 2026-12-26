module

public import ProverAsm.Bus.X64.LayoutTables.SD.Alloc
public import ProverAsm.Bus.X64.LayoutTables.Heap
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.SD.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesStateDerived

/-!
# `state_derived`: the call of `pair`

From `blk8`, the walk to `Flushes::pair(self, &push, &pull)` (`blk8_step`): RDI the `Flushes`, RSI and RDX
the push and pull rows' `Vec`s on the frame (offsets 56 and 8), RSP the frame's base. `pair`'s precondition
there (`pair_pre`), its effect through the `Flushes` and the old buffers (`gift_eff_rt`), and at `retp` what
the exit needs (`Paired`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.SD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.FlushesStateDerived

set_option Elab.async false

@[expose] public section

/-- The frame's byte at offset `o`. -/
abbrev frAt (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o

section
variable [Kraken.Labels]

/-- **After `pair`**: the moved forms' words in the ghosts 29 to 34; at the call, the runtime at `σ1` in
`d1`, the blocks `bsI 8` its newest live ones, each handed out during the call, the old buffers as at the
entry, RSP the frame's base, RDI the `Flushes`, RSI and RDX the push and pull rows' `Vec`s; and `pair`'s
postcondition from `d1`. -/
def Paired (rt : Runtime) (Sr : Nat) (σ0 : RtState) (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => (∀ p ∈ mvFix m0, g p.1 = p.2) ∧ ∃ σ1 d1, RtOk rt σ0 m0 σ1 d1 ∧ KeptRel (rtRel σ0.own) m0.dmem d1.dmem ∧
    KeptXs (old bP bL) m0 d1 ∧ σ1.live = blkLive (bsI 8) g ++ σ0.live ∧
    (∀ b ∈ bsI 8, g b.1 ≠ 0 ∧ (g b.1).toNat % 8 = 0 ∧ NewBlk σ0 m0 σ1 d1 (g b.1) b.2) ∧
    rspOf d1 = rspOf m0 - BitVec.ofNat 64 128 ∧ reg d1 .rdi = reg m0 .rdi ∧ reg d1 .rsi = frAt m0 56 ∧
    reg d1 .rdx = frAt m0 8 ∧ PairPost rt Sr σ1 bP bL lP lL d1 d

end

/-- A byte of a region of `rs`. -/
theorem inRegions_of {rs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hb : b ∈ rs) (hnw : NoWrap b.1 b.2)
    {i : Nat} (hi : i < b.2) : InRegions rs (b.1 + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  exact ⟨b, hb, by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {fP fF : FormRs} {tP tF : Option Node} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem flushes_rsA : (reg m0 .rdi, 48) ∈ rsA m0 := List.mem_cons_self ..

/-- A frame byte: on the stack. -/
theorem frAt_stack (hC : Ctx 128 S (old bP bL) σ0 m0) {o i : Nat} (h : o + i < 136) :
    scratchRet m0 S (frAt m0 o + BitVec.ofNat 64 i) := by
  rw [frAt, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact frame_stack hC (frame_in hC h).1 (frame_in hC h).2

/-- An old buffer's byte: in the old buffers, off the stack. -/
theorem old_byte (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    {b : BitVec 64 × Nat} (hb : b ∈ old bP bL) {i : Nat} (hi : i < b.2) :
    InRegions (old bP bL) (b.1 + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i) := by
  have hx := inRegions_of hb (pre_blk h (List.mem_append_left _ (List.mem_append_left _ hb))).2.2.1 hi
  exact ⟨hx, (hC.xs _ hx).2.2⟩

/-- The `Flushes`' bytes: the function's to read. -/
theorem flushes_mine (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx 128 S (old bP bL) σ0 m0) {i : Nat} (hi : i < 48) :
    Mine (old bP bL) σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
  (rsA_mine h hC flushes_rsA hi).2

/-- **`pair`'s precondition at its call**: RSP the frame's base, RDI the `Flushes` as at the entry, RSI and
RDX the rows' `Vec`s on the frame. -/
theorem pair_pre (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hSr : Sr + 128 ≤ S) (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hstd : StdCut 128 7 [1] (old bP bL) σ0 S m0 c g) {σ1 : RtState} {d1 : MachineData}
    (hk1 : Kept st.data.dmem d1.dmem) (hrt1 : RtOk rt σ0 m0 σ1 d1) (hl1 : ∀ b ∈ old bP bL, b ∈ σ1.live)
    (hF : Same m0.dmem d1.dmem (reg m0 .rdi) (reg m0 .rdi) 48) (hdf : d1.df = false)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 128) (hrdi : reg d1 .rdi = reg m0 .rdi)
    (hrsi : reg d1 .rsi = frAt m0 56) (hrdx : reg d1 .rdx = frAt m0 8) :
    PairPre rt Sr σ1 bP bL lP lL d1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hA.kept.trans hk1
  have hfnw : NoWrap (reg m0 .rdi) 48 := (rsA_mine h hC flushes_rsA (j := 0) (by omega)).1
  have hpre := callee_rtPre_rt hC hSr hrsp hk0 hrt1
  have hlo : (rspOf d1 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 128 - Sr := by
    rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  -- the callee's stack: the function's
  have hst : ∀ i < Sr + 8, scratchRet m0 S (rspOf d1 - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) := fun i hi =>
    (callee_stack hC hSr hrsp (by
      unfold scratchRet InRange
      rw [add_ofNat_sub, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
      exact hi)).1
  have hfr : ∀ o, o + 24 ≤ 136 → ∀ i < 24, scratchRet m0 S (frAt m0 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => frAt_stack hC (by omega)
  have hFl : ∀ i < 48, ¬scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
    (flushes_mine h hC hi).2.2.1
  have hold : ∀ b ∈ old bP bL, Apart (reg m0 .rdi) 48 b.1 b.2 := fun b hb =>
    (pre_blk h (List.mem_append_left _ (List.mem_append_left _ hb))).2.2.2.1 _ flushes_rsA
  have hpos : ∀ b ∈ old bP bL, 0 < b.2 := fun b hb => by
    simp only [old, Buf.block, List.mem_append] at hb
    rcases hb with hb | hb <;> split at hb <;> simp_all <;> omega
  have hfo : ∀ o, o + 24 ≤ 136 → ∀ b ∈ old bP bL, Apart (frAt m0 o) 24 b.1 b.2 := fun o ho b hb =>
    apart_of_sep (Q := scratchRet m0 S) (by omega) (hpos b hb) (hfr o ho) fun i hi => (old_byte h hC hb hi).2
  have hoff : ∀ o, 8 ≤ o → o + 24 ≤ 136 → OffStack d1 Sr (frAt m0 o) 24 := fun o h8 ho =>
    frame_offStack hC hSr hrsp h8 (by omega) (by omega)
  refine ⟨hpre, hdf, ?_, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, fun b hb => ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hrdi]
    exact VecHdrAt.move h.2.2.1 (hF.head (by omega))
  · rw [hrdi]
    exact VecHdrAt.move h.2.2.2.1 (hF.sub (by omega))
  · obtain ⟨hl, hm, hnw, -⟩ := pre_blk h (List.mem_append_left _ (List.mem_append_left _ hb))
    exact ⟨hl1 b hb, fun i hi => hk0.getRt (old_mine h (inRegions_of hb hnw hi)).2.1 (hm i hi), hnw⟩
  · rw [hrsi]
    exact frame_mapped hA hstd hk1 (by omega)
  · rw [hrdx]
    exact frame_mapped hA hstd hk1 (by omega)
  · intro r hr
    simp only [hrdi, hrsi, hrdx, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | hr
    · exact hfnw
    · exact (hoff 56 (by omega) (by omega)).1
    · exact (hoff 8 (by omega) (by omega)).1
    · show _ + _ ≤ _
      rw [Statement.TranscriptTier.stackRegion] at *
      simp only
      rw [hlo]
      omega
    · exact (pre_blk h (List.mem_append_left _ (List.mem_append_left _ hr))).2.2.1
  · rw [hrdi, hrsi, hrdx]
    simp only [Statement.TranscriptTier.stackRegion, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    have hsep : ∀ {b n}, 0 < n → (∀ i < n, scratchRet m0 S (b + BitVec.ofNat 64 i)) →
        Apart (reg m0 .rdi) 48 b n := fun hn hs =>
      apart_of_sep (Q := fun a => ¬scratchRet m0 S a) (by omega) hn hFl fun i hi h => h (hs i hi)
    refine ⟨⟨hsep (by omega) (hfr 56 (by omega)), hsep (by omega) (hfr 8 (by omega)),
        hsep (by omega) hst, hold⟩,
      ⟨?_, (hoff 56 (by omega) (by omega)).2, hfo 56 (by omega)⟩,
      ⟨(hoff 8 (by omega) (by omega)).2, hfo 8 (by omega)⟩,
      fun b hb => apart_of_sep (Q := scratchRet m0 S) (by omega) (hpos b hb) hst
        fun i hi => (old_byte h hC hb hi).2, ?_⟩
    · unfold Apart
      rw [frAt, frAt, frame_toNat hC (by omega), frame_toNat hC (by omega)]
      omega
    · exact (pre_disj h).2.sublist (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans
        ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)))
  · intro p hp
    obtain ⟨r, hr, i, hi, rfl⟩ := InRegions.cases hp
    simp only [hrdi, hrsi, hrdx, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact mine_not_own hrt1 (flushes_mine h hC hi)
    · rw [frAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_not_own hC hrt1 (frame_in hC (j := 56 + i) (by omega)).1 (frame_in hC (by omega)).2
    · rw [frAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_not_own hC hrt1 (frame_in hC (j := 8 + i) (by omega)).1 (frame_in hC (by omega)).2
  · rw [hrdi]
    exact (h.2.2.2.2.2.2.2.2.2.1 (reg m0 .rdi, 48) (List.mem_cons_self ..)).2

/-- **What `pair` may release**: the runtime's memory at the entry, and the old buffers (`pair` may give back
them, `RtPostGive`): the bytes the cuts after the call may no longer find mapped. -/
abbrev RelP (σ0 : RtState) (bP bL : Buf) : BitVec 64 → Prop := fun a => σ0.own a ∨ InRegions (old bP bL) a

/-- `gift_eff_rt` for a call that may give back the blocks `xs` of its gift (`RtPostGive`), in a function whose
`rtRel Rel` holds them (`hRx`): the written part of the gift lies in the callee's ranges `clim` or in `xs`. -/
theorem give_eff_rt {F N : Nat} {W : List Nat} {xs : List (BitVec 64 × Nat)} {Rel : BitVec 64 → Prop}
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} {G : BitVec 64 → Prop}
    {d1 d2 : MachineData} {σ1 σ2 : RtState}
    (hRl0 : ∀ a, σ0.own a → Rel a)
    (hR : ∀ a, Rel a → Out F xs σ0 S m0 a ∨ Unm m0 a) (hRx : ∀ a, InRegions xs a → Rel a)
    (hC : Ctx F S xs σ0 m0) (hSr : Sr + F ≤ S)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st (rtRel Rel))
    (hstd : StdCut F N W xs σ0 S m0 c g)
    (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hrt1 : RtOk rt σ0 m0 σ1 d1)
    (hblk : ∀ r, N ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬σ1.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧
        ¬InRegions xs (b + BitVec.ofNat 64 i))
    (hG : ∀ a, G a → InLim (c.envAt k g st.data) clim a ∨ InRegions xs a)
    (hpost : RtPostGive rt Sr σ1 σ2 G (InRegions xs) d1 d2) :
    CallEff (c.envAt k g st.data) (Out F xs σ0 S m0) m0 B g' p clim
      (fun a => σ1.own a ∨ scratch d1 Sr a ∨ InRegions xs a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel Rel) :=
  CallEff.of_rt_give hpost (hA.kept.trans hk1) (fun a h => (hrt1.2 a h).imp_left (hRl0 a)) hR
    (fun a h => .inl (callee_out hC hSr hrsp h).1) hG (fun a h => .inl (.inr (.inr h)))
    (fun a h => ⟨h, .inl (hRx a h)⟩)
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi h => by
      rcases h with h | h | h
      · rcases Nat.lt_or_ge r N with h5 | h5
        · exact reg0_not_own hC hstd hrt1 h5 hr hi h
        · exact (hblk r h5 b n hr i hi).1 h
      · exact scratch_miss hC hSr hstd hrsp (fun r h5 b n hr i hi => (hblk r h5 b n hr i hi).2.1) hr hi h
      · rcases Nat.lt_or_ge r N with h5 | h5
        · rcases hstd.cases h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
          · exact (hC.xs _ h).2.2 (frame_stack hC (frame_in hC hi).1 (frame_in hC hi).2)
          · exact (hmine i hi).2.2.2 h
        · exact (hblk r h5 b n hr i hi).2.2 h

sym_walk wBlk8 := run code (jumpTable code) cuts blk8.i blk8.S

/-- The leaf from `blk8` to the call: its writes. -/
abbrev limP : List (Nat × Nat × Nat) := [(0, 0, 128), (9, 0, 72), (14, 0, 544)]

/-- **From `blk8` to `retp`**: `Flushes::pair(self, &push, &pull)`; a failed allocation in it stops. The call may
give back the old buffers, so the cut after it leaves them out of what is kept (`RelP`). -/
theorem blk8_step (hp : Placed code k) (hpair : PairSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk8
      (Allocd rt σ0 m0 (old bP bL) (bsI 8) (mvFix m0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0)
      retp (Paired rt Sr σ0 m0 bP bL lP lL) g' st' (rtRel (RelP σ0 bP bL))) ∨ AtStop st') st := by
  have hc : Std blk8 = true := by decide +kernel
  have hd : DirtyOk 128 blk8 = true := by decide +kernel
  have hstd := std_cut h hC hA hc
  obtain ⟨-, h5, -⟩ := base0 hA hc
  have hb1 : (blk8.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 48) := by
    rw [← h5]; exact (region_get (g := g) hc (i := 1) (by decide)).trans rfl
  have hfnw : NoWrap (reg m0 .rdi) 48 := (rsA_mine h hC flushes_rsA (j := 0) (by omega)).1
  obtain ⟨hdf, hkx, hfx, σ1, hrt, hl0, hnb⟩ := hA.p
  have hb := Allocd.blk hC (N := 7) (c := blk8) (by decide +kernel) (by decide) hrt hl0
    fun b hb => (hnb b hb).2.2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlk8 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  -- the call goes from `σ0.own` to the larger set: it may give back the old buffers
  have hA' : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) blk8
      (Allocd rt σ0 m0 (old bP bL) (bsI 8) (mvFix m0)) g st (rtRel (RelP σ0 bP bL)) :=
    { hA with kept := hA.kept.mono_rt fun _ h => .inl h }
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = reg m0 .rdi := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 1 0) rfl]
    show (blk8.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb1]
    exact BitVec.add_zero _
  have hrsi : reg st1.data .rsi = frAt m0 56 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 56) rfl]
    exact hstd.ptr 56
  have hrdx : reg st1.data .rdx = frAt m0 8 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.ptr 0 8) rfl]
    exact hstd.ptr 8
  have hrt1 : RtOk rt σ0 m0 σ1 st1.data := rtOk_leaf hC hA hstd hm (lim := limP) (by decide +kernel)
    (by decide +kernel) hrt fun r hr b n hb' =>
      ⟨(hb r hr b n hb').1, (hb r hr b n hb').2.1, fun i hi => ((hb r hr b n hb').2.2 i hi).1⟩
  have hkx1 : KeptXs (old bP bL) m0 st1.data :=
    hkx.frame (hm.sameOutside_within hA.wf (lim := limP) (by decide +kernel))
      (lim_not_xs hC hstd (lim := limP) (by decide +kernel) fun r hr b n hb' i hi =>
        ((hb r hr b n hb').2.2 i hi).2.2)
  have hF : Same m0.dmem st1.data.dmem (reg m0 .rdi) (reg m0 .rdi) 48 := fun i hi =>
    mine_leaf hC hA hd hm (lim := limP) (by decide +kernel) (by decide +kernel) (flushes_mine h hC hi)
  have hl1 : ∀ b ∈ old bP bL, b ∈ σ1.live := fun b hb => by
    rw [hl0]
    exact List.mem_append_right _ (pre_blk h (List.mem_append_left _ (List.mem_append_left _ hb))).1
  have hpre := pair_pre h hC hSr hA hstd hk1 hrt1 hl1 hF ((df_leaf hm).trans hdf) hrsp hrdi hrsi hrdx
  refine Eventually.mono (At2.callS (Stp := AtStop) hA' hm hpc (hpair σ1 bP bL lP lL) hpre rfl (σ := [])
    (res := []) (resM := []) (p := 15) (lim := limP) (clim := [(1, 0, 48)]) (cp := []) (by decide +kernel)
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ InRegions (old bP bL) a ∨ (st1.data.dmem.get? a).isNone) ?_)
    fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 hQ
  obtain ⟨σ2, bP', bL', hpost, -⟩ := id hQ
  have hG : ∀ a, (InRange (reg st1.data .rdi) 48 a ∨ InRegions (old bP bL) a) →
      InLim (blk8.envAt k g st.data) [(1, 0, 48)] a ∨ InRegions (old bP bL) a := by
    rintro a (ha | ha)
    · rw [hrdi, inRange_iff hfnw] at ha
      exact .inl ⟨(1, 0, 48), List.mem_singleton_self _, _, _, hb1, by simp only; omega,
        by simp only; omega⟩
    · exact .inr ha
  refine ⟨give_eff_rt (Rel := RelP σ0 bP bL) (fun _ h => .inl h)
    (fun a h => Or.elim h (fun h => .inl (.inl h)) (fun h => .inl (.inr (.inr h)))) (fun _ h => .inr h) hC hSr hA'
    hstd hk1 hrsp hrt1 (fun r hr b n hb' i hi => (hb r hr b n hb').2.2 i hi) hG hpost,
    nofun, fresh2_none (by decide), nofun, nofun,
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)),
    hfx, σ1, st1.data, hrt1, hk0, hkx1, hl0, fun b hb => ⟨(hnb b hb).1, (hnb b hb).2.1, (hnb b hb).2.2.kept hk1⟩,
    hrsp, hrdi, hrsi, hrdx, hQ⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.SD
