module

public import ProverAsm.Bus.X64.LeafLayout.Call
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeafLayout.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLayout

/-!
# `leaf::layout`: the return

`rt_step`: `stack_offsets`' 32 bytes copied to the result, the frame popped; for no blocks the return, else the tail
call of `free` on the buffer (`jmpq *free@GOTPCREL`), whose return is `layout`'s: `LeafLayoutPost` either way. The
runtime's call of `free` composes with the function's (`RtPost.trans_heap`): what `free` takes back, the buffer, is
memory the runtime owned at the entry or that was no data memory then.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine base17 apart_of_disj inRange_elim and64 eq64)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus.LeafLayout

set_option Elab.async false

@[expose] public section

sym_walk wRt := run code (jumpTable code) cuts ret.i ret.S

/-- **Two runtime calls in a row**, the second with RSP where the first began and no more stack, its gift in the
first's or memory the runtime owned or that was no data memory at the first's entry. -/
theorem RtPost.trans_heap [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ1 σ2 : RtState}
    {G G' : BitVec 64 → Prop} {m0 m1 m2 : MachineData} (h1 : RtPost rt S σ0 σ1 G m0 m1)
    (h2 : RtPost rt S' σ1 σ2 G' m1 m2) (hrsp : rspOf m1 = rspOf m0) (hS : S' ≤ S)
    (hG : ∀ a, G' a → G a ∨ σ0.own a ∨ (m0.dmem.get? a).isNone) (hS0 : S ≤ (rspOf m0).toNat) :
    RtPost rt S σ0 σ2 G m0 m2 := by
  have hk := h1.1.2
  have hunm : ∀ a, (m1.dmem.get? a).isNone → (m0.dmem.get? a).isNone := fun a h =>
    ProverAsm.Commit.X64.unm_of_kept hk h
  have hscr : ∀ a, scratch m1 S' a → scratch m0 S a := fun a h => by
    unfold scratch at h ⊢
    rw [hrsp] at h
    rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; have := (rspOf m0).isLt; omega),
      toNat_sub_ofNat (by omega)] at h ⊢
    omega
  have hown : ∀ a, σ1.own a → σ0.own a ∨ (m0.dmem.get? a).isNone ∨ G a := h1.2.2.2.2.1
  have hG' : ∀ a, G' a → σ0.own a ∨ (m0.dmem.get? a).isNone ∨ G a := fun a h =>
    (hG a h).elim (fun h => .inr (.inr h)) fun h => h.elim .inl fun h => .inr (.inl h)
  refine ⟨⟨fun r hr => (h2.1.1 r hr).trans (h1.1.1 r hr), hk.trans h2.1.2⟩, h2.2.1, h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1 |>.mono fun a h => ?_, fun a ha => ?_, h2.2.2.2.2.2⟩
  · rcases h with (h | h | h | h) | (h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact (hown a h).elim .inl fun h => h.elim (fun h => .inr (.inr (.inr h))) fun h => .inr (.inr (.inl h))
    · exact .inr (.inl (hscr a h))
    · exact (hG' a h).elim .inl fun h => h.elim (fun h => .inr (.inr (.inr h))) fun h => .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (hunm a h)))
  · rcases h2.2.2.2.2.1 a ha with h | h | h
    · exact hown a h
    · exact .inr (.inl (hunm a h))
    · exact hG' a h

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-- **At the return or the tail call** (RSP at the entry's or above, the result written): the function's runtime
postcondition. -/
theorem rtpost_exit (hpre : LeafLayoutPre rt S σ0 bs m0) (hS : 80 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) ret (PRt rt σ0 m0 bs) g st)
    {d : MachineData} (hsv : Saved m0 d)
    (hso : SameOutside m0.dmem d.dmem (fun q => InLim (ret.envAt k g st.data) (ret.dirty ++ [(1, 0, 32)]) q ∨
      Hp σ0 m0 g q ∨ Out σ0 S m0 q ∨ Unm m0 q))
    {σ : RtState} (hra : RtAt rt σ0 m0 σ d) : RtPost rt S σ0 σ (InRange (reg m0 .rdi) 32) m0 d := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  obtain ⟨hnwr, -⟩ := (pre_regions hpre).1 (reg m0 .rdi, 32) (by simp)
  have hnwr' := hnwr.1
  unfold NoWrap at hnwr'
  obtain ⟨h0, h1, -⟩ := std_regions hA (fun r hr => by interval_cases r <;> rfl) rfl
  refine ⟨hsv, hra.1, hra.2.1.1, hso.mono fun a h => ?_, fun a h => (hra.2.2 a h).imp id .inl, hra.2.1.2⟩
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := h
    simp only [ret, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show (ret.envAt k g st.data).regions[0]? = (ret.regions g)[0]? from rfl, h0, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (.inl (frame_scratch hrt hS ?_))
      rw [inRange_iff (by rw [h80]; omega), h80]
      rw [h80] at hlo hhi
      simp only at hlo hhi
      omega
    · rw [show (ret.envAt k g st.data).regions[1]? = (ret.regions g)[1]? from rfl, h1, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (.inr (.inl ?_))
      rw [inRange_iff (by omega)]
      simp only at hlo hhi
      omega
  · exact h.elim .inl fun h => .inr (.inr (.inr h))
  · exact (out_scratch hrt h).elim .inl fun h => .inr (.inl h)
  · exact .inr (.inr (.inr h))

/-- **The return**: from `rt`, the return for no blocks, the tail call of `free` else; `LeafLayoutPost`. -/
theorem rt_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : LeafLayoutPre rt S σ0 bs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) ret (PRt rt σ0 m0 bs) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 bs m0) st := by
  have hS : 80 ≤ S := by omega
  have hrt := pre_rt hpre
  obtain ⟨hdf, h28, h30, h31, h29z, h29a, hoffs, σ, hra, hcase⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hn40 := len40 hpre
  have h3 : (g 3).toNat = bs.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hb1 : (ret.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 32) := by show some (g 5, 32) = _; rw [h5]
  have hlen : (layout bs).offsets.length = bs.length := by
    rw [layout_eq]; exact (offsets_length _).trans (List.length_map ..)
  -- a byte of the result: the function's to read until here
  have hres : ∀ a, InLim (ret.envAt k g st.data) [(1, 0, 32)] a → Mine σ0 S m0 a ∧ InRange (reg m0 .rdi) 32 a :=
    fun a ⟨q, hq, b, sz, hb, hlo, hhi⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 32) (by simpa using hlo) hhi
      exact ⟨res_mine hpre hi, ProverAsm.Commit.X64.inRange_add _ hi⟩
  -- a leaf: the runtime kept, the result's words, the offsets kept
  have hleaf : ∀ {s' : MachineState} {Sy : SState}, Match (ret.envAt k g st.data) Sy s'.data →
      writesWithin Sy [(1, 0, 32)] = true →
      (∀ t < 8, findWrite 1 (0 + t) Sy.mem = some (.var 28, t)) →
      (∀ t < 8, findWrite 1 (8 + t) Sy.mem = some (.var 29, t)) →
      (∀ t < 8, findWrite 1 (16 + t) Sy.mem = some (.var 30, t)) →
      (∀ t < 8, findWrite 1 (24 + t) Sy.mem = some (.var 31, t)) →
      RtAt rt σ0 m0 σ s'.data ∧ Kept st.data.dmem s'.data.dmem ∧
        VecUsizesAt s'.data.dmem (reg m0 .rdi) (g 29) (layout bs).offsets ∧
        UsizeAt s'.data.dmem (reg m0 .rdi) bs.length ∧
        UsizeAt s'.data.dmem (off (reg m0 .rdi) 24) (layout bs).mu ∧
        (0 < bs.length → UsizesAt s'.data.dmem (g 29) (layout bs).offsets) :=
    fun {s'} {Sy} hm hw u0 u8 u16 u24 => by
      have hso := hm.sameOutside_within hA.wf hw
      have hk := hm.kept_ro hA.wf
      have w0 := Coarsen.usize_leaf (off := 0) (v := .var 28) hm hb1 (by decide) u0
      have w8 := Coarsen.usize_leaf (off := 8) (v := .var 29) hm hb1 (by decide) u8
      have w16 := Coarsen.usize_leaf (off := 16) (v := .var 30) hm hb1 (by decide) u16
      have w24 := Coarsen.usize_leaf (off := 24) (v := .var 31) hm hb1 (by decide) u24
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
      simp only [Coarsen.envAt_vars, Sym.eval, h28, h30, h31] at w0 w8 w16 w24
      refine ⟨hra.frame hso hk (fun a ha => mine_not_own hra (hres a ha).1) (fun l hl i hi h => ?_), hk,
        ⟨⟨bs.length, w0, w8, by rw [hlen]; exact w16, by rw [hlen], by omega, h29z, h29a⟩,
          ?_⟩, w0, w24, fun _ => ?_⟩
      · exact ((pre_regions hpre).1 (reg m0 .rdi, 32) (by simp)).2.2 l hl i hi (hres _ h).2
      all_goals
        refine ProverAsm.Bus.X64.LayoutOf.StackOffsets.UsizesAt.of_eq hoffs fun i hi => hso _ fun ha => ?_
        rcases hcase with ⟨hn, -⟩ | ⟨-, -, hnb, -⟩
        · subst hn; rw [hlen] at hi; exact absurd hi (by simp)
        · rw [hlen] at hi; exact heap_not_mine (hnb.2.2 i hi).1 (hres _ ha).1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRt ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no blocks: the return
    have hc1 : (BinOp.apply .and .W64 (g 3) (g 3) == 0#64) = true := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have hn0 : bs.length = 0 := by rw [← h3, show g 3 = 0#64 by simpa [and64] using hc1]; rfl
    obtain ⟨hra', -, hvec, hw0, hw24, -⟩ := hleaf hm (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 32)]) (by decide +kernel)
    refine .done _ (.inl ⟨e1, e2, σ, g 29, rtpost_exit hpre hS hA e3 e4 hra', fun a h => hra'.2.2 a h, hvec, hw0,
      hw24, .inl ⟨hn0, ?_⟩, (Coarsen.df_leaf hm).trans hdf⟩)
    rcases hcase with ⟨-, hl⟩ | ⟨hn, -⟩
    · exact hl
    · omega
  · -- the tail call of `free`
    have hc1 : (BinOp.apply .and .W64 (g 3) (g 3) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have hn0 : bs.length ≠ 0 := fun h => by
      have : g 3 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h3, h]; rfl)
      simp [this, and64] at hc1
    obtain ⟨hra', hk1, hvec, hw0, hw24, hoffs'⟩ := hleaf hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨e1, e2, e3, e4⟩ := ProverAsm.Commit.X64.Finish.At2.tail hA hm (lim := [(1, 0, 32)]) (by decide +kernel)
    have hpost1 := rtpost_exit hpre hS hA e3 e4 hra'
    rcases hcase with ⟨hn, -⟩ | ⟨hn, hl, hnb29, hnb21, h21⟩
    · exact absurd (by rw [hn]; rfl) hn0
    have hoffs1 := hoffs' hn
    have hrdi : reg st'.data .rdi = g 21 := hm.regs .rdi (.var 21) rfl
    have hap : Apart (g 29) (8 * bs.length) (g 21) (8 * bs.length) := by
      have := hra'.2.1.1.2.1
      unfold LiveDisjoint at this
      rw [hl] at this
      exact (List.pairwise_cons.mp this).1 _ List.mem_cons_self
    have hnw29 := hnb29.2.1
    have hnw21 := hnb21.2.1
    unfold NoWrap at hnw29 hnw21
    -- `free`'s stack: the entry's
    have hsr : ∀ a, scratchRet st'.data Sr a → scratchRet m0 S a := fun a ha => by
      unfold scratchRet at ha ⊢
      rw [e1] at ha
      rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at ha
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
      omega
    have hk0 : Kept m0.dmem st'.data.dmem := e3.2
    have hPc : RtPre rt Sr σ st'.data := by
      refine ⟨⟨by rw [e1]; omega, by rw [e1]; omega, fun i hi => ?_⟩, hra'.1, hra'.2.1.1,
        fun a ha ho => heap_not_stack hrt (hra'.2.2 a ho) (hsr a ha), hra'.2.1.2,
        fun l hl i hi ha => hrt.2.2.2.2.2 l hl i hi (hsr _ ha)⟩
      have := hk0 _ (hrt.1.2.2 (S - Sr + i) (by omega))
      have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - Sr + i) =
          rspOf st'.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [e1, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
          toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
        omega
      rwa [he] at this
    have hdf' : st'.data.df = false := (Coarsen.df_leaf hm).trans hdf
    obtain ⟨d', pc⟩ := st'
    simp only at hpc
    subst hpc
    refine Eventually.mono (hfree σ (8 * bs.length) d'
      ⟨⟨hPc, .inr ⟨by rw [hrdi, hl]; simp, by rw [hrdi]; exact hnb21.1.of_kept hk1, by rw [hrdi]; exact hnb21.2.1⟩⟩,
        hdf'⟩) fun st'' h => ?_
    obtain ⟨hpc'', hrsp'', ⟨σ3, hfp⟩, hdf''⟩ := h
    rw [hrdi] at hfp
    obtain ⟨-, hpost2, hl3⟩ := hfp.1.resolve_left fun h => h21 h.1
    -- what `free` may change: none of the result's bytes, none of the offsets'
    have hnot : ∀ a, (Mine σ0 S m0 a ∨ ∃ i < 8 * bs.length, a = g 29 + BitVec.ofNat 64 i) →
        ¬(σ.own a ∨ scratch d' Sr a ∨ InRange (g 21) (8 * bs.length) a ∨ (d'.dmem.get? a).isNone) := by
      rintro a ha (h | h | h | h)
      · rcases ha with ha | ⟨i, hi, rfl⟩
        · exact mine_not_own hra' ha h
        · exact (hnb29.2.2 i hi).2 h
      · have hs : scratchRet m0 S a := hsr a (by
          have e1' : rspOf d' = rspOf m0 := e1
          have hlo := toNat_sub_ofNat (x := rspOf d') (n := Sr) (by rw [e1']; omega)
          unfold scratch at h
          show InRange (rspOf d' - BitVec.ofNat 64 Sr) (Sr + 8) a
          rw [inRange_iff (by rw [hlo, e1']; omega)] at h ⊢
          rw [hlo, e1'] at h ⊢
          omega)
        rcases ha with ha | ⟨i, hi, rfl⟩
        · exact ha.2.2 hs
        · exact heap_not_stack hrt (hnb29.2.2 i hi).1 hs
      · obtain ⟨j, hj, rfl⟩ := inRange_elim h
        rcases ha with ha | ⟨i, hi, he⟩
        · exact heap_not_mine (hnb21.2.2 j hj).1 ha
        · have := congrArg BitVec.toNat he
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
          unfold Apart at hap; omega
      · rcases ha with ha | ⟨i, hi, rfl⟩
        · have := hk0 _ ha.1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
        · have := (hnb29.kept hk1).1 i hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    have hkeep := fun a ha => hpost2.2.2.2.1 a (hnot a ha)
    have hresK : ∀ i < 32, d'.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
        st''.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi =>
      (hkeep _ (.inl (res_mine hpre hi))).symm
    refine .inl ⟨hpc''.trans e2, by rw [hrsp'', e1], σ3, g 29,
      RtPost.trans_heap hpost1 hpost2 e1 (by omega) (fun a h => ?_) hS0, fun a h => ?_, ?_, ?_, ?_,
      .inr ⟨by omega, ⟨fun i hi => hpost2.1.2 _ ((hnb29.kept hk1).1 i hi), hnb29.2.1, fun i hi => ⟨?_, ?_, ?_⟩⟩,
        ?_⟩, hdf''⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_elim h
      exact .inr ((hnb21.2.2 j hj).1.imp id id)
    · rcases hpost2.2.2.2.2.1 a h with h | h | h
      · exact hra'.2.2 a h
      · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
      · obtain ⟨j, hj, rfl⟩ := inRange_elim h
        exact (hnb21.2.2 j hj).1
    · obtain ⟨⟨cap, v0, v8, v16, hc, h63, hz, ha8⟩, hu⟩ := hvec
      refine ⟨⟨cap, ProverAsm.Bus.X64.UsizeAt.of_eq v0 fun t ht => ?_, ProverAsm.Bus.X64.UsizeAt.of_eq v8 fun t ht => ?_,
        ProverAsm.Bus.X64.UsizeAt.of_eq v16 fun t ht => ?_, hc, h63, hz, ha8⟩,
        ProverAsm.Bus.X64.LayoutOf.StackOffsets.UsizesAt.of_eq hu fun i hi => hkeep _ (.inr ⟨i, by rw [hlen] at hi; exact hi, rfl⟩)⟩
      · exact (hresK t (by omega)).symm
      · rw [off, addr_add]; exact (hresK _ (by omega)).symm
      · rw [off, addr_add]; exact (hresK _ (by omega)).symm
    · exact ProverAsm.Bus.X64.UsizeAt.of_eq hw0 fun t ht => (hresK t (by omega)).symm
    · exact ProverAsm.Bus.X64.UsizeAt.of_eq hw24 fun t ht => by rw [off, addr_add]; exact (hresK _ (by omega)).symm
    · exact (hnb29.2.2 i hi).1.imp id .inl
    · intro ho
      rcases hpost2.2.2.2.2.1 _ ho with h | h | h
      · exact (hnb29.2.2 i hi).2 h
      · have := (hnb29.kept hk1).1 i hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
      · exact hnot _ (.inr ⟨i, hi, rfl⟩) (.inr (.inr (.inl h)))
    · exact heap_not_stack hrt (hnb29.2.2 i hi).1
    · have hne : ¬((g 29, 8 * bs.length) == (g 21, 8 * bs.length)) := by
        simp only [beq_iff_eq, Prod.mk.injEq, and_true]
        intro h; rw [h] at hap; unfold Apart at hap; omega
      rw [hl3, hl, List.erase_cons_tail hne, List.erase_cons_head]

end

end

end ProverAsm.Bus.X64.LeafLayout
