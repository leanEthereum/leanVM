module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.PackedEq.Loop
public import ProverX64V3Clmul.KeccakGkr.Frame
import Elf.X64.Sym.Cfg.RtPost

/-!
# `packed_eq`'s contract (x86-64)

`packed_eq_spec`: `packed_eq` meets `PackedEqSpec`, given the contracts of `fill_eq_table`
(`FillTabSpec`), `malloc`, `posix_memalign` and `free`. The run: the entry's pushes (`wEntry`, the
frame `F` 64 below the entry's RSP), `malloc(24 · 2^n)` from `m1`, the null check (else
`handle_error`, `wAlloc`), `fill_eq_table(r, n, buf, 2^n)` from `m3`; then `W = 2^n / 8`: for
`W = 0` straight to the exit (`wFill`), else `posix_memalign(&slot, 64, 192 W)` from `m5`, its
result checked (else `handle_error`, `wPost`), the packing loop (`loop_run`) and the exit. The exit
(`exit_free`): the `Vec`'s stores, the pops and the tail call of `free(buf)` (`wExit`).

The runtime goes `σ` (entry) to `σ1` (`malloc`, which hands `buf` out) to `σ2` (`fill_eq_table`,
which may regrow the workers' scratches' lines) to `σ3` (`posix_memalign`, which hands `p` out and
takes nothing, `NoGift`) to `σf` (`free`, which takes `buf` back). The effect from the entry is the
steps' `Frame`s in turn (`Frame.trans`); the blocks handed out and given back drop out as bytes the
runtime owned or that were unmapped at the entry (`Frame.drop_born`).
-/

namespace ProverX64V3Clmul.Mle.PackedEq

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearPackedEq
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt load_eq_wordOf' load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree wordAt_of_find addr_ofNat_add)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area FillTabPre FillTabPost FillTabSpec Born
  inRange_self gotApart_byte)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_sub_of toNat_add Mapped.sub eq_add_of_inRange apart_of_out
  inRange_add)
open ProverX64V3Clmul.Mle.EqTab (frame_of_rtAt rtAt_of_frame)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.of_post not_isNone_of_isSome
  isNone_of_kept free_call_off)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.Powers (apart_of_ne handed_ne)

/-! ## Frames -/

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G W' G' : BitVec 64 → Prop}
  {m m' : MachineData}

/-- **A call that gives the runtime nothing** (`NoGift`): its `RtPost` is a `Frame` that writes its
scratch stack and `G`, and gives nothing. -/
theorem Frame.of_noGift {S : Nat} (h : RtPost rt S σ σ' G m m') (hn : NoGift σ σ' m) :
    Frame rt σ σ' (fun p ↦ scratch m S p ∨ G p) (fun _ ↦ False) m m' :=
  ⟨h.keepOff.mono fun _ ↦ .inl, h.2.1, h.2.2.1, fun p hp ↦ h.2.2.2.1 p fun h' ↦ hp (by
      rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inl h'))
      · exact .inr (.inl (.inr h'))
      · exact .inr (.inr (.inr h'))),
    fun p hp ↦ (hn p hp).elim .inl fun h' ↦ .inr (.inl h'), h.got, h.threads⟩

/-- **A `Frame`'s writes moved to its gifts**: a byte the run writes may be counted among the bytes
it gives, which the runtime may own after. -/
theorem Frame.mono' (h : Frame rt σ σ' W G m m') (hW : ∀ p, W p → W' p ∨ G' p)
    (hG : ∀ p, G p → G' p) : Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk.mono fun p h ↦ h.imp_right (hG p), hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_,
    fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · rcases hW p h with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

end

/-! ## A call of a stop entry -/

public section

variable [Host] {k : Nat}

/-- **A walk to a call of a stop entry** ends at the stop. -/
theorem stop_of_walk (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env stopS st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  exact walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun st' h ↦ .done _ (hR _ (h.2.2.call_stop fun st hpc ↦ ⟨l, hl, hpc⟩)), trivial⟩

end

/-! ## The function -/

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {X : Disp}

omit [Host] in
theorem shr3_ofNat [Kraken.Labels] {c : Nat} (h : c < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (c / 8) := by
  simp only [BinOp.apply, low_W64, ext_W64, FillDbl.shiftCount_ofNat (show 3 < 64 by omega)]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 c >>> 3).toNat = _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Width.bits]
  omega

set_option maxHeartbeats 3000000 in
/-- **`packed_eq` meets its contract**, or stops. -/
theorem packed_eq_spec (hp : Placed code k) (hmal : MallocSpec rt Sc)
    (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc) (hfill : FillTabSpec rt Sc X) :
    PackedEqSpec rt Sc X := by
  intro S σ lines D r m0 hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  obtain ⟨⟨hSR, hR8, hsmap⟩, hinv, hlive, hsown, hgot, hgoff⟩ := hpre.rt
  have hS := hpre.hS
  have hn := hpre.len
  unfold EqTab.frameSize FillTab.stackFor FillTab.levelBytes at hS
  have hSc := hpre.hSc
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  set R := (rspOf m0).toNat with hRdef
  set F := stackBelow m0 64 with hFdef
  set out := reg m0 .rdi with houtdef
  have hF : F.toNat = R - 64 := toNat_sub_of (by omega)
  -- The entry's stack, by `toNat`.
  have hsr : ∀ {p : BitVec 64}, scratchRet m0 S p ↔ R - S ≤ p.toNat ∧ p.toNat < R + 8 :=
    ProverX64V3Clmul.KeccakGkr.scratchRet_iff hSR hR8
  have hsmap' : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome := fun p hp ↦ by
    have := hsmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have hFnw : NoWrap F 72 := by unfold NoWrap; omega
  have hFin : ∀ {p : BitVec 64} {n : Nat}, n ≤ 72 → InRange F n p → R - 64 ≤ p.toNat ∧ p.toNat < R - 64 + n :=
    fun {p n} hn h ↦ by
      have := (Runtime.inRange_iff (show F.toNat + n ≤ 2 ^ 64 by omega)).mp h
      omega
  have hFstk : ∀ {p : BitVec 64} {n : Nat}, n ≤ 72 → InRange F n p → scratchRet m0 S p :=
    fun hn h ↦ by have := hFin hn h; exact hsr.mpr ⟨by omega, by omega⟩
  have hscr : ∀ {p : BitVec 64}, scratch m0 S p ↔ R - S ≤ p.toNat ∧ p.toNat < R :=
    ProverX64V3Clmul.KeccakGkr.scratch_iff hSR
  have hFscr : ∀ {p : BitVec 64} {n : Nat}, n ≤ 64 → InRange F n p → scratch m0 S p :=
    fun hn h ↦ by have := hFin (by omega) h; exact hscr.mpr ⟨by omega, by omega⟩
  have hsrr : ∀ {p : BitVec 64}, scratch m0 S p → scratchRet m0 S p := fun hp ↦
    Trace.scratchRet_of_scratch hp
  have hFmap : Mapped m0.dmem F 72 := fun i hi ↦
    hsmap' _ (hFstk le_rfl (inRange_add hFnw hi))
  -- `malloc`'s GOT slot.
  obtain ⟨hGw, hGnw, -⟩ := hgot.1 "malloc" (by simp [runtimeSyms])
  have hGout : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "malloc" + BitVec.ofNat 64 i) :=
    hgoff "malloc" (by simp [runtimeSyms])
  -- The entry's walk.
  let env0 : Env := { Env.ofMachine m0 [(F, 72), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 14)).toBitVec with roRegions := [1] }
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFmap, hFnw⟩, ⟨hGw.1, hGnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env0, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env0, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env0, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦ hGout j hj (hFstk le_rfl hin)
  have hm0 : Match env0 entryS m0 := by
    have h0 := match_ofMachine_ro (m := m0) (regions := [(F, 72), (gotAddr "malloc", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 14)).toBitVec) (ro := [1])
      (sregions := [72, 8]) (known := [(.rsp, .ptr 0 64)]) (labels := []) (bounds := [])
      (aliases := [(.label "malloc@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by
        show reg m0 .rsp = F + BitVec.ofInt 64 64
        rw [show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl]
        exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "malloc") fun i hi ↦ ?_
    rw [show env0.mem0 = m0.dmem from rfl, show env0.base 1 = gotAddr "malloc" from rfl,
      Nat.zero_add, hGw.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  refine walk_then hp wEntry hwf0 (by simp [AllOf, Stop.RetOk, env0]) rfl hm0
    ⟨fun st1 h ↦ ?_, trivial⟩
  -- `malloc(24 · 2^n)` from `m1`, RSP the frame's base.
  obtain ⟨hm1, -, hpc1⟩ := h
  obtain ⟨hmem1, hsp1, hdi1, h121, h131, h141, hkeep1⟩ := entryMalloc
  set m1 := st1.data with hm1def
  have hpow : 2 ^ r.length < 2 ^ 59 := Nat.pow_lt_pow_right (by omega) hn
  have hrsp1 : rspOf m1 = F := (hm1.regs _ _ hsp1).trans (BitVec.add_zero _)
  have hrdi1 : reg m1 .rdi = BitVec.ofNat 64 (24 * 2 ^ r.length) := by
    refine (hm1.regs _ _ hdi1).trans ?_
    simp only [sizeS, Sym.eval]
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (reg m0 .rdx) = _
    rw [hpre.rdx]
    exact ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by omega) (by omega)
  have s01 : SameOutside m0.dmem m1.dmem (InRange F 64) := fun p hp ↦
    hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hmem1] at hw
      obtain ⟨hr, hwn⟩ := entryWrites_in w hw
      rw [hr] at hb
      simp only [env0, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by omega)]
      omega)
  have k01 : Kept m0.dmem m1.dmem := hm1.kept_ro hwf0
  have hdf1 : m1.df = false := hm1.df.trans hpre.df
  have hrt0 : RtAt rt σ m0.dmem := ⟨hinv, hlive, hgot⟩
  have F01 : Frame rt σ σ (scratch m0 S) (fun _ ↦ False) m0 m1 :=
    (frame_of_rtAt hrt0 k01 s01 (fun q hq ↦ hsown q (hFstk (by omega) hq))
      fun l hl i hi hq ↦ hgoff l hl i hi (hFstk (by omega) hq)).mono (fun q hq ↦ hFscr (by omega) hq)
      fun _ h ↦ h
  have hrsp1' : rspOf m1 = rspOf m0 - BitVec.ofNat 64 64 := hrsp1
  have hpos1 : 0 < (reg m1 .rdi).toNat := by
    have : 24 * 2 ^ r.length < 2 ^ 64 := by omega
    rw [hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hpre1 : RtPre rt Sc σ m1 ∧ 0 < (reg m1 .rdi).toNat ∧ m1.df = false :=
    ⟨EqTab.RtPre.of_frame_below hpre.rt F01 hrsp1' (by omega) fun _ h ↦ h.elim, hpos1, hdf1⟩
  refine call_leaf hpc1 (hmal σ) hpre1 fun st2 hpc2 hrsp2 hpost2 ↦ ?_
  obtain ⟨⟨σ1, hal⟩, hdf2⟩ := hpost2
  -- Back from `malloc` in `m2`.
  set m2 := st2.data with hm2def
  have F12 : Frame rt σ σ1 (scratch m1 Sc) (fun _ ↦ False) m1 m2 := Frame.of_post hal.1
  have hsv12 := hal.1.1
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide
  have hreg12 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m2 q = reg m1 q :=
    fun q hq ↦ hsv12.1 q (hcs q hq)
  have hsc1 : ∀ q, scratch m1 Sc q → scratch m0 S q := fun q hq ↦ by
    unfold scratch at hq
    rw [hrsp1, Runtime.inRange_iff (by rw [toNat_sub_of (by omega), hF]; omega),
      toNat_sub_of (by omega), hF] at hq
    exact hscr.mpr ⟨by omega, by omega⟩
  have F02 : Frame rt σ σ1 (scratch m0 S) (fun _ ↦ False) m0 m2 :=
    (F01.trans F12).mono (fun q hq ↦ hq.elim id (hsc1 q)) fun _ h ↦ h.elim id id
  have hrsp2' : reg m2 .rsp = F + 8#64 := by rw [show reg m2 .rsp = rspOf m2 from rfl, hrsp2, hrsp1]
  have k02s : ∀ q, scratchRet m0 S q → (m2.dmem.get? q).isSome := fun q hq ↦
    KeccakGkr.Frame.kept_at F02 (hsmap' q hq) (hsown q hq) id
  have hFmap2 : Mapped m2.dmem F 72 := fun i hi ↦ k02s _ (hFstk le_rfl (inRange_add hFnw hi))
  -- The second walk.
  let env2 : Env := Env.ofMachine m2 [(F, 72)] (fun _ ↦ 0) (Host.addrOf (k + 24)).toBitVec
  have hwf2 : env2.WFRo := Env.wf_of_ro ⟨⟨hFmap2, hFnw⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env2, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm2 : Match env2 allocS m2 :=
    match_ofMachine (m := m2) (regions := [(F, 72)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 24)).toBitVec) (sregions := [72]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg m2 .rsp = F + BitVec.ofInt 64 8; rw [hrsp2']; rfl, trivial⟩
      trivial trivial trivial
  refine walk_then hp wAlloc hwf2 (by simp [AllOf, Stop.RetOk, env2]) hpc2 hm2
    ⟨fun st h ↦ ?_, fun st3 h ↦ ?_, trivial⟩
  · -- `malloc` failed: `handle_error`.
    obtain ⟨hm3, -, hpc3⟩ := h
    have hsp : reg st.data .rsp = F + 8#64 := hm3.regs _ _ allocErr
    refine stop_of_walk hp wErr (by simp [stopEntries]) hpc3 ?_ ?_ fun st h ↦ .inr h
    · rw [hsp, BitVec.add_sub_cancel]
      exact Mapped.of_kept (Mapped.sub hFmap2 le_rfl (by omega) (by omega)) (hm3.kept_ro hwf2)
    · rw [hsp, BitVec.add_sub_cancel]; unfold NoWrap; omega
  -- `fill_eq_table(r, n, buf, 2^n)` from `m3`.
  obtain ⟨hm3, hc3, hpc3⟩ := h
  obtain ⟨hmem3, hsp3, hdi3, hsi3, hdx3, hcx3, hbx3, h153, hkeep3⟩ := allocFill
  set m3 := st3.data with hm3def
  set buf := reg m2 .rax with hbufdef
  set N := 24 * 2 ^ r.length with hNdef
  have hN : 0 < N := by positivity
  have hbuf0 : buf ≠ 0 := by
    simp only [CondsOk, AllOf, and_true] at hc3
    change (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 = false
      at hc3
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc3
    exact hc3
  have hN1 : (reg m1 .rdi).toNat = N := by
    rw [hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal2 := hal.2.1
  rw [hN1] at hal2
  obtain ⟨-, hh, -, hlive1⟩ := hal2.resolve_left fun h ↦ hbuf0 h.1
  have s23 : SameOutside m2.dmem m3.dmem (InRange F 8) := fun p hp ↦
    hm3.get?_mem0_ro hwf2 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hmem3, List.mem_singleton] at hw
      subst hw
      simp only [env2, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have k23 : Kept m2.dmem m3.dmem := hm3.kept_ro hwf2
  have hnown1 : ∀ q, scratchRet m0 S q → ¬ σ1.own q := fun q hq ↦
    ProverX64V3Clmul.Mle.FillTab.Frame.not_own F02 (hsmap' q hq) (hsown q hq) id
  have F23 : Frame rt σ1 σ1 (scratch m0 S) (fun _ ↦ False) m2 m3 :=
    (frame_of_rtAt (rtAt_of_frame F02) k23 s23 (fun q hq ↦ hnown1 q (hFstk (by omega) hq))
      fun l hl i hi hq ↦ hgoff l hl i hi (hFstk (by omega) hq)).mono
      (fun q hq ↦ hFscr (by omega) hq) fun _ h ↦ h
  have F03 : Frame rt σ σ1 (scratch m0 S) (fun _ ↦ False) m0 m3 :=
    (F02.trans F23).mono (fun q hq ↦ hq.elim id id) fun _ h ↦ h.elim id id
  have k03 : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → (m3.dmem.get? q).isSome := fun q hm ho ↦
    KeccakGkr.Frame.kept_at F03 hm ho id
  have hrsp3 : rspOf m3 = F := (hm3.regs _ _ hsp3).trans (BitVec.add_zero _)
  have hrsp3' : rspOf m3 = rspOf m0 - BitVec.ofNat 64 64 := hrsp3
  set S' := S - 64 with hS'
  -- The shared bytes, as at the entry.
  have hdisp0 := hpre.disp
  have hagS : ∀ q, X.Shared lines m0.dmem q → m3.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    ProverX64V3Clmul.KeccakGkr.Frame.get_eq F03 (hdisp0.own q hq).1 (fun hs ↦ hpre.stack q (hsrr hs) hq) id
      (hdisp0.mapped q hq)
  have harr3 : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → m3.dmem.get? q = m0.dmem.get? q :=
    fun hT q hq ↦ hagS q (FillTab.Disp.shared_of_array hT hq)
  have hsh3 : ∀ q, X.Shared lines m3.dmem q ↔ X.Shared lines m0.dmem q := FillTab.Disp.shared_congr harr3
  have hnownS : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ σ1.own q := fun q hm ho ↦
    ProverX64V3Clmul.Mle.FillTab.Frame.not_own F03 hm ho id
  have hdisp3 : DispAt X σ1 lines m3.dmem :=
    hdisp0.of_frame F03 hagS (fun _ h ↦ False.elim h) (fun _ _ _ _ h ↦ h)
      (fun i hi hpos ↦ by rw [hlive1]; exact List.mem_cons_of_mem _ ((hdisp0.tls i hi).2.1 hpos))
      fun b hb ↦ (FillTab.allocated_fresh hal b hb).imp_right fun h q hq ↦ (h q hq).imp_right (isNone_of_kept k01)
  -- The stack below `m3`'s RSP is the entry's.
  have hstk3 : ∀ q, scratchRet m3 S' q → scratchRet m0 S q := fun q hq ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hrsp3, hF]; omega) (by rw [hrsp3, hF]; omega),
      hrsp3, hF] at hq
    exact hsr.mpr ⟨by omega, by omega⟩
  -- An area of the entry is one at `m3`.
  have hArea : ∀ {a : BitVec 64} {n : Nat}, Area S σ X lines m0 a n → Area S' σ1 X lines m3 a n :=
    fun {a n} ha ↦ by
      obtain ⟨hm, hnw, hap, hga, hos⟩ := ha
      exact ⟨fun i hi ↦ k03 _ (hm i hi) (hos i hi).1, hnw, fun i hi hs ↦ hap i hi (hstk3 _ hs), hga,
        fun i hi ↦ ⟨hnownS _ (hm i hi) (hos i hi).1, fun hs ↦ (hos i hi).2 ((hsh3 _).mp hs)⟩⟩
  -- A read-only area of the entry is one at `m3`: only `¬ X.W` carries over.
  have hAreaRo : ∀ {a : BitVec 64} {n : Nat}, FillTab.AreaRo S σ X lines m0 a n →
      FillTab.AreaRo S' σ1 X lines m3 a n :=
    fun {a n} ha ↦ by
      obtain ⟨hm, hnw, hap, hga, hos⟩ := ha
      exact ⟨fun i hi ↦ k03 _ (hm i hi) (hos i hi).1, hnw, fun i hi hs ↦ hap i hi (hstk3 _ hs), hga,
        fun i hi ↦ ⟨hnownS _ (hm i hi) (hos i hi).1, fun hw ↦ (hos i hi).2 ((FillTab.Disp.W_congr harr3 _).mp hw)⟩⟩
  -- A read-only area's bytes in `m3` are the entry's.
  have areaKeep : ∀ {a : BitVec 64} {n : Nat}, FillTab.AreaRo S σ X lines m0 a n →
      ∀ i < n, m3.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun {a n} ha i hi ↦ by
      refine ProverX64V3Clmul.KeccakGkr.Frame.get_eq F03 (ha.2.2.2.2 i hi).1 (fun hs ↦ ?_) id (ha.1 i hi)
      rw [hscr] at hs
      exact ha.2.2.1 i hi (hsr.mpr ⟨hs.1, by omega⟩)
  -- `buf`'s bytes are none of a byte mapped at the entry and not the runtime's.
  have hbne : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → ∀ i < N, buf + BitVec.ofNat 64 i ≠ q :=
    fun q hm ho i hi ↦ handed_ne hh (k01 _ hm) ho hi
  have hbufAp : ∀ (a : BitVec 64) (n : Nat), 0 < n →
      (∀ j < n, (m0.dmem.get? (a + BitVec.ofNat 64 j)).isSome ∧ ¬ σ.own (a + BitVec.ofNat 64 j)) →
      Apart buf N a n := fun a n hn h ↦
    apart_of_ne hN hn hh.2.1 fun i hi j hj ↦ hbne _ (h j hj).1 (h j hj).2 i hi
  have hAreaBuf : ∀ {a : BitVec 64} {n : Nat}, 0 < n → FillTab.AreaRo S σ X lines m0 a n → Apart buf N a n :=
    fun hn ha ↦ hbufAp _ _ hn fun j hj ↦ ⟨ha.1 j hj, (ha.2.2.2.2 j hj).1⟩
  have hbufArea : Area S' σ1 X lines m3 buf N := by
    refine ⟨fun i hi ↦ k23 _ (hh.1 i hi), hh.2.1, ?_, fun l hl i hi hin ↦ ?_, fun i hi ↦
      ⟨(hh.2.2 i hi).2.1, fun hs ↦ ?_⟩⟩
    · exact fun i hi hs ↦ hbne _ (hsmap' _ (hstk3 _ hs)) (hsown _ (hstk3 _ hs)) i hi rfl
    · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
      have hgm := (hgot.1 l hl).1.1 i hi
      exact hbne _ hgm ((hgot.1 l hl).2.2 i hi) j hj he.symm
    · rw [hsh3] at hs
      exact hbne _ (hdisp0.mapped _ hs) (hdisp0.own _ hs).1 i hi rfl
  have hregs1 : reg m1 .r13 = reg m0 .rsi ∧ reg m1 .r12 = reg m0 .rdx ∧
      reg m1 .r14 = reg m0 .rdi ∧ reg m1 .rbp = reg m0 .rbp :=
    ⟨hm1.regs _ _ h131, hm1.regs _ _ h121, hm1.regs _ _ h141,
      reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 (by simp)⟩
  have hr12 : reg m2 .r12 = BitVec.ofNat 64 r.length :=
    (hreg12 .r12 (by simp)).trans (hregs1.2.1.trans hpre.rdx)
  have hshl : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m2 .r12) =
      BitVec.ofNat 64 (2 ^ r.length) := by
    rw [hr12, ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by omega) (by omega), Nat.one_mul]
  have hrdi3 : reg m3 .rdi = reg m0 .rsi :=
    (hm3.regs _ _ hdi3).trans ((hreg12 .r13 (by simp)).trans hregs1.1)
  have hrdx3 : reg m3 .rdx = buf := hm3.regs _ _ hdx3
  have hFP : FillTabPre rt S' Sc σ1 X lines r m3 := {
    rt := EqTab.RtPre.of_frame_below hpre.rt F03 hrsp3' (by omega) fun _ h ↦ h.elim
    df := hm3.df.trans hdf2
    rsp16 := by rw [hrsp3, hF]; have := hpre.rsp16; omega
    hS := by unfold FillTab.stackFor FillTab.levelBytes; omega
    hSc := hSc
    rsi := (hm3.regs _ _ hsi3).trans hr12
    rcx := (hm3.regs _ _ hcx3).trans hshl
    rAt := fun i hi ↦ by
      rw [hrdi3]
      exact eAt_of_agree (hpre.rAt i hi) fun t ht ↦ by
        rw [addr_ofNat_add]
        exact areaKeep hpre.rA.ro _ (by omega)
    rA := hrdi3 ▸ hArea hpre.rA
    out := hrdx3 ▸ hbufArea
    apOR := fun hl ↦ by rw [hrdx3, hrdi3]; exact hAreaBuf (by omega) hpre.rA.ro
    one := hpre.one.of_agree fun i hi ↦ areaKeep hpre.oneA i hi
    oneA := hAreaRo hpre.oneA
    s32 := hpre.s32.of_agree fun i hi ↦ areaKeep hpre.s32A i hi
    s32Al := hpre.s32Al
    s32A := hAreaRo hpre.s32A
    s16 := hpre.s16.of_agree fun i hi ↦ areaKeep hpre.s16A i hi
    s16Al := hpre.s16Al
    s16A := hAreaRo hpre.s16A
    apOConst := by
      rw [hrdx3]
      exact ⟨hAreaBuf (by omega) hpre.oneA, hAreaBuf (by omega) hpre.s32A,
        hAreaBuf (by omega) hpre.s16A⟩
    disp := hdisp3
    stack := fun q hq hs ↦ hpre.stack q (hstk3 q hq) ((hsh3 q).mp hs)
    there := fun hT ↦ by
      have h0 := hpre.there hT
      exact h0.next (h0.entryOk hpre.rt hdisp0 hpre.stack (hdisp0.vtOk hpre.stack)) hT (hdisp0.since_frame hT F03 (fun _ h ↦ h.elim) hagS)
        hdisp3 (fun b hb _ _ ↦ by rw [hlive1]; exact List.mem_cons_of_mem _ hb) fun q hq ↦ hagS q (FillTab.Disp.shared_of_ro hT hq) }
  refine call_leafS hpc3 (hfill S' σ1 lines r) hFP (fun st4 hpc4 hrsp4 hpost4 ↦ ?_)
    fun st h ↦ .done _ (.inr h)
  -- Back from `fill_eq_table` in `m4`.
  set m4 := st4.data with hm4def
  obtain ⟨hsv34, hdf4, hhk34, hvals4, σ2, lines', Ffill, hlive2, hnl2, hdisp4, hsi4, hnew24⟩ := hpost4
  rw [hrdx3] at hvals4 Ffill
  have hrsp4 : rspOf m4 = F + 8#64 := by rw [hrsp4, hrsp3]
  have hreg34 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m4 q = reg m3 q :=
    fun q hq ↦ hsv34.regs q (hcs q hq)
  have hkeep23 : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14], reg m3 q = reg m2 q := fun q hq ↦
    reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 hq
  have hrbx4 : reg m4 .rbx = buf := (hreg34 .rbx (by simp)).trans (hm3.regs _ _ hbx3)
  have hr154 : reg m4 .r15 = BitVec.ofNat 64 (2 ^ r.length) :=
    (hreg34 .r15 (by simp)).trans ((hm3.regs _ _ h153).trans hshl)
  have hr144 : reg m4 .r14 = out := (hreg34 .r14 (by simp)).trans ((hkeep23 .r14 (by simp)).trans
    ((hreg12 .r14 (by simp)).trans hregs1.2.2.1))
  have hrbp4 : reg m4 .rbp = reg m0 .rbp := (hreg34 .rbp (by simp)).trans ((hkeep23 .rbp (by simp)).trans
    ((hreg12 .rbp (by simp)).trans hregs1.2.2.2))
  have k04 : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ X.Shared lines m0.dmem q →
      (m4.dmem.get? q).isSome := fun q hm ho hs ↦ by
    refine hsv34.keep _ ?_ (k03 q hm ho)
    rintro (h' | h' | h')
    · exact hnownS q hm ho h'
    · exact not_isNone_of_isSome (k03 q hm ho) h'
    · exact hs (.inl (.inr (.inr h')))
  have k04s : ∀ q, scratchRet m0 S q → (m4.dmem.get? q).isSome := fun q hq ↦
    k04 q (hsmap' q hq) (hsown q hq) (hpre.stack q hq)
  have kbuf4 : ∀ i < N, (m4.dmem.get? (buf + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
    refine hsv34.keep _ ?_ (k23 _ (hh.1 i hi))
    rintro (h' | h' | h')
    · exact (hh.2.2 i hi).2.1 h'
    · exact not_isNone_of_isSome (k23 _ (hh.1 i hi)) h'
    · have hs : X.Shared lines m0.dmem (buf + BitVec.ofNat 64 i) := .inl (.inr (.inr h'))
      exact hbne _ (hdisp0.mapped _ hs) (hdisp0.own _ hs).1 i hi rfl
  have hhk04 : HoleKept m0 m4 :=
    (((HoleKept.of_sameOutside s01 fun q hq ↦ hsmap' q (hFstk (by omega) hq)).trans hal.2.2).trans
      (HoleKept.of_sameOutside s23 fun q hq ↦ k02s q (hFstk (by omega) hq))).trans hhk34
  have hstkNS : ∀ q, scratchRet m0 S q → ¬ X.Shared lines m3.dmem q := fun q hq hs ↦
    hpre.stack q hq ((hsh3 q).mp hs)
  -- The frame from its offset `8`, from `m1` to `m4`.
  have keep14 : ∀ p, F.toNat + 8 ≤ p.toNat → p.toNat < R + 8 →
      m4.dmem.get? p = m1.dmem.get? p := fun p h1 h2 ↦ by
    have hst : scratchRet m0 S p := hsr.mpr ⟨by omega, h2⟩
    have hmap0 := hsmap' p hst
    rw [ProverX64V3Clmul.KeccakGkr.Frame.get_eq Ffill (hnown1 p hst) (fun hw ↦ ?_) (fun hg ↦ ?_)
      (k03 p hmap0 (hsown p hst))]
    · rw [s23 p fun h ↦ by rw [Runtime.inRange_iff (by omega)] at h; omega]
      exact ProverX64V3Clmul.KeccakGkr.Frame.get_eq F12 (hsown p hst) (fun hs ↦ by
        unfold scratch at hs
        rw [hrsp1, Runtime.inRange_iff (by rw [toNat_sub_of (by omega), hF]; omega),
          toNat_sub_of (by omega), hF] at hs
        omega) id (k01 p hmap0)
    · rcases hw with hs | hb | hW
      · unfold scratch at hs
        rw [hrsp3, Runtime.inRange_iff (by rw [toNat_sub_of (by omega), hF]; omega),
          toNat_sub_of (by omega), hF] at hs
        omega
      · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hb
        exact hbne p hmap0 (hsown p hst) j hj he.symm
      · exact hstkNS p hst (.inl hW)
    · exact hstkNS p hst (.inl (.inr (.inr hg)))
  -- What the run so far wrote and gave.
  set Ln : BitVec 64 → Prop := fun q ↦ ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q
    with hLn
  have hW3 : ∀ q, X.W lines m3.dmem q → D q := fun q hq ↦
    hpre.dW q ((FillTab.Disp.W_congr harr3 q).mp hq)
  have hbuf_born : ∀ q, InRange buf N q → Born σ m0 q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rcases (hh.2.2 j hj).1 with h' | h' | h'
    · exact .inl h'
    · exact .inr (isNone_of_kept k01 h')
    · exact h'.elim
  have hsc3 : ∀ q, scratch m3 S' q → scratch m0 S q := fun q hq ↦ by
    unfold scratch at hq
    rw [hrsp3, Runtime.inRange_iff (by rw [toNat_sub_of (by rw [hF]; omega), hF]; omega),
      toNat_sub_of (by rw [hF]; omega), hF] at hq
    exact hscr.mpr ⟨by omega, by omega⟩
  have F04 : Frame rt σ σ2 (fun q ↦ scratch m0 S q ∨ D q ∨ Born σ m0 q ∨ Ln q)
      (fun q ↦ Ln q ∨ Born σ m0 q) m0 m4 := by
    refine (F03.trans Ffill).mono (fun q hq ↦ ?_) fun q hq ↦ ?_
    · rcases hq with h' | h' | h' | h'
      · exact .inl h'
      · exact .inl (hsc3 q h')
      · exact .inr (.inr (.inl (hbuf_born q h')))
      · exact .inr (.inl (hW3 q h'))
    · rcases hq with h' | h'
      · exact h'.elim
      · exact .inl h'
  -- The new lines.
  have hnl0 : ∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p := fun i hi p hp ↦ by
    rcases hnl2 i hi p hp with h' | h' | ⟨j, hj, hl⟩
    · rcases F03.2.2.2.2.1 p h' with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inl h'')
      · exact h''.elim
    · rcases F03.none_at h' with (h'' | h'') | h''
      · exact .inl h''
      · exact h''.elim
      · exact .inr (.inl h'')
    · exact .inr (.inr (hpre.dW p (.inr (.inr ⟨j, hj, hl⟩))))
  have hnlB : ∀ i < X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      ¬ InRange buf N p := fun i hi p hp hb ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hb
    rcases hnl2 i hi _ hp with h' | h' | ⟨l, hl, hin⟩
    · exact (hh.2.2 j hj).2.1 h'
    · exact not_isNone_of_isSome (k23 _ (hh.1 j hj)) h'
    · have hs : X.Shared lines m0.dmem (buf + BitVec.ofNat 64 j) := .inl (.inr (.inr ⟨l, hl, hin⟩))
      exact hbne _ (hdisp0.mapped _ hs) (hdisp0.own _ hs).1 j hj rfl
  have hsi40 : 2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m0.dmem σ2 lines' m4.dmem :=
    fun hT ↦ (hdisp0.since_frame hT F03 (fun _ h ↦ h.elim) hagS).trans (hsi4 hT)
  have hout : Area S σ X lines m0 out 24 := hpre.out
  have hout_q : ∀ q, InRange out 24 q →
      (m0.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ X.Shared lines m0.dmem q ∧ GotApart q 1 := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ⟨hout.1 j hj, (hout.2.2.2.2 j hj).1, (hout.2.2.2.2 j hj).2,
      gotApart_byte hout.2.2.2.1 hout.2.1 hj⟩
  have hout_stk : ∀ q, InRange out 24 q → ¬ scratchRet m0 S q := fun q hq hs ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hout.2.2.1 j hj hs
  -- The shared bytes at `m4`: neither the stack, nor `out`, nor `buf`.
  have hshared4 : ∀ q, X.Shared lines' m4.dmem q →
      ¬ scratchRet m0 S q ∧ ¬ InRange out 24 q ∧ ¬ InRange buf N q := fun q hs ↦ by
    rcases FillTab.Disp.shared_iff.mp hs with hf | ⟨i, hi, hl⟩
    · replace hf := FillTab.Disp.fixed_since (fun hT ↦ .of_since (hsi40 hT) hdisp0.thr) hf
      have hs0 : X.Shared lines m0.dmem q := FillTab.Disp.shared_iff.mpr (.inl hf)
      refine ⟨fun h ↦ hpre.stack q h hs0, fun h ↦ (hout_q q h).2.2.1 hs0, fun h ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
      exact hbne _ (hdisp0.mapped _ hs0) (hdisp0.own _ hs0).1 j hj rfl
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_, hnlB i hi q hl⟩
      · rcases hnl2 i hi q hl with h' | h' | ⟨j, hj, hl'⟩
        · exact hnown1 q h h'
        · exact not_isNone_of_isSome (k03 q (hsmap' q h) (hsown q h)) h'
        · exact hpre.stack q h (.inl (.inr (.inr ⟨j, hj, hl'⟩)))
      · obtain ⟨hm, ho, hns, -⟩ := hout_q q h
        rcases hnl2 i hi q hl with h' | h' | ⟨j, hj, hl'⟩
        · exact hnownS q hm ho h'
        · exact not_isNone_of_isSome (k03 q hm ho) h'
        · exact hns (.inl (.inr (.inr ⟨j, hj, hl'⟩)))
  have hbufLine : ∀ i < X.T, (buf, N) ≠ lineBlock (lines i) := fun i hi he ↦ by
    have hl : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 buf := by
      rw [← he]; unfold InRange; simp; omega
    have hs : X.Shared lines m0.dmem buf := .inl (.inr (.inr ⟨i, hi, hl⟩))
    exact hbne _ (hdisp0.mapped _ hs) (hdisp0.own _ hs).1 0 hN (BitVec.add_zero _)
  have hbufLive2 : (buf, N) ∈ σ2.live :=
    hlive2 _ (by rw [hlive1]; exact List.mem_cons_self) hN fun i hi ↦ hbufLine i hi
  have hlive02 : ∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σ2.live :=
    fun b hb hpos hne ↦ hlive2 b (by rw [hlive1]; exact List.mem_cons_of_mem _ hb) hpos hne
  -- No block newly live but `buf`'s and the new lines.
  have hnew02 : NewLiveIn σ σ2 X.T lines lines' [(buf, N)] :=
    (NewLiveIn.of_sub (σ' := σ1) fun b hb ↦ by
      rw [hlive1] at hb
      exact (List.mem_cons.mp hb).symm.imp_right List.mem_singleton.mpr).trans_nil hnew24
  have hbufNotLive : ∀ b ∈ σ.live, b ≠ (buf, N) := fun b hb he ↦ by
    subst he
    rcases hbuf_born buf (by unfold InRange; simp; omega) with h' | h'
    · exact hlive.1 _ hb 0 hN (by simpa using h')
    · exact not_isNone_of_isSome (by simpa using (hlive.2.2 _ hb).1 0 hN) h'
  -- The frame's bytes at `m4`, from `F + 8`: the pushes and the return address.
  have hframe4 : ∀ q, F.toNat + 8 ≤ q.toNat → q.toNat < R + 8 → m4.dmem.get? q = m1.dmem.get? q :=
    keep14
  have hret1 : ∀ j < 8, m1.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = R + j := toNat_add (by omega)
    exact s01 _ fun h ↦ by have := hFin (by omega) h; omega
  have hpush1 : ∀ j < 5, WordAt m1.dmem (F + BitVec.ofNat 64 (24 + 8 * j)) 8
      (reg m0 (pushedAt j)).toNat := fun j hj ↦
    wordAt_of_find (q := 0) (o := 24 + 8 * j) (v := .reg (pushedAt j)) hm1 rfl (by omega) fun t ht ↦ by
      rw [hmem1]; exact entryWrites_pushed j hj t ht
  -- **The exit** (directive 80): the `Vec`'s stores, the pops, and the tail call of `free(buf)`.
  have exit : ∀ (st : MachineState) (σc : RtState) (p : BitVec 64) (lc : Nat → BitVec 64 × Nat),
      st.pc = Host.addrOf (k + 80) → reg st.data .rsp = F + 8#64 → reg st.data .r14 = out →
      reg st.data .rbx = buf → reg st.data .rax = p →
      reg st.data .r15 = BitVec.ofNat 64 (2 ^ r.length / 8) → reg st.data .rbp = reg m0 .rbp →
      st.data.df = false →
      Frame rt σ σc (fun q ↦ scratch m0 S q ∨ D q ∨ Born σ m0 q ∨ Ln q)
        (fun q ↦ Ln q ∨ Born σ m0 q) m0 st.data → HoleKept m0 st.data →
      (∀ q, F.toNat + 24 ≤ q.toNat → q.toNat < R + 8 → st.data.dmem.get? q = m1.dmem.get? q) →
      (∀ q, InRange out 24 q → st.data.dmem.get? q = m0.dmem.get? q) →
      (∀ c < 2 ^ r.length / 8, blockAt st.data.dmem p c = blockOf r c) →
      (0 < 2 ^ r.length / 8 → p ≠ 0 ∧ p.toNat % 64 = 0 ∧ (p, 192 * (2 ^ r.length / 8)) ∈ σc.live ∧
        Apart p (192 * (2 ^ r.length / 8)) buf N ∧
        ∀ i < 192 * (2 ^ r.length / 8), Born σ m0 (p + BitVec.ofNat 64 i) ∨ Ln (p + BitVec.ofNat 64 i)) →
      (buf, N) ∈ σc.live →
      (∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σc.live) →
      DispAt X σc lc st.data.dmem →
      (∀ q, X.Shared lc st.data.dmem q → ¬ scratchRet m0 S q ∧ ¬ InRange out 24 q ∧ ¬ InRange buf N q) →
      (∀ i < X.T, ∀ q, InRange (lineBlock (lc i)).1 (lineBlock (lc i)).2 q →
        σ.own q ∨ (m0.dmem.get? q).isNone ∨ D q) →
      (∀ i < X.T, ∀ q, InRange (lineBlock (lc i)).1 (lineBlock (lc i)).2 q →
        ¬ InRange p (192 * (2 ^ r.length / 8)) q) →
      (2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m0.dmem σc lc st.data.dmem) →
      NewLiveIn σ σc X.T lines lc [(buf, N), (p, 192 * (2 ^ r.length / 8))] →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        PackedEqPost rt S σ X lines D r m0 st.data) ∨ AtStop st) st := by
    intro st σc p lc hpcx hspx hr14x hrbxx hraxx hr15x hrbpx hdfx Fx hhkx hfrx houtx hblkx hpx hbufx
      hlivex hdispx hshx hnlx hnlpx hsix hnewx
    set m := st.data with hmdef
    set Wn := 2 ^ r.length / 8 with hWn
    have kx : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ X.Shared lines m0.dmem q → (m.dmem.get? q).isSome :=
      fun q hm ho hs ↦ KeccakGkr.Frame.kept_at Fx hm ho fun hg ↦ hg.elim (fun hl ↦ hs (.inl (.inr (.inr hl))))
        fun hb ↦ hb.elim ho (not_isNone_of_isSome hm)
    have kxo : ∀ q, InRange out 24 q → (m.dmem.get? q).isSome := fun q hq ↦
      kx q (hout_q q hq).1 (hout_q q hq).2.1 (hout_q q hq).2.2.1
    obtain ⟨hFw, hFgnw, -⟩ := (rtAt_of_frame Fx).2.2.1 "free" (by simp [runtimeSyms])
    have hFgout : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "free" + BitVec.ofNat 64 i) :=
      hgoff "free" (by simp [runtimeSyms])
    let envx : Env := { Env.ofMachine m [(F, 72), (out, 24), (gotAddr "free", 8)] (fun _ ↦ 0) 0 with
      roRegions := [2] }
    have hwfx : envx.WFRo := by
      refine Env.wf_of_ro ⟨⟨fun i hi ↦ have hs := hFstk le_rfl (inRange_add hFnw hi)
          kx _ (hsmap' _ hs) (hsown _ hs) (hpre.stack _ hs), hFnw⟩,
        ⟨fun i hi ↦ kxo _ (inRange_add hout.2.1 hi), hout.2.1⟩, ⟨hFw.1, hFgnw⟩, trivial⟩
        fun q q' b b' n n' hq hne h1 h2 ↦ ?_
      have hq2 := (List.getElem?_eq_some_iff.mp h1).1
      have hq2' := (List.getElem?_eq_some_iff.mp h2).1
      simp only [envx, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
      have hq01 : q = 0 ∨ q = 1 := by simp only [envx, List.mem_singleton] at hq; omega
      have hFo : Apart F 72 out 24 :=
        apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦
          hout.2.2.1 j hj (hFstk le_rfl hin)
      have hFG : Apart F 72 (gotAddr "free") 8 :=
        apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦ hFgout j hj (hFstk le_rfl hin)
      have hoG : Apart out 24 (gotAddr "free") 8 :=
        apart_of_ne (by omega) (by omega) hout.2.1 fun i hi j hj he ↦
          hout.2.2.2.1 "free" (by simp [runtimeSyms]) j hj (by
            rw [← he]; exact inRange_add hout.2.1 hi)
      rcases hq01 with rfl | rfl <;>
        rcases (by omega : q' = 0 ∨ q' = 1 ∨ q' = 2) with rfl | rfl | rfl <;>
        simp only [envx, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at h1 h2 hne <;>
        (try omega) <;>
        obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
      · exact hFo
      · exact hFG
      · exact (show Apart out 24 F 72 by unfold Apart at hFo ⊢; omega)
      · exact hoG
    have hmx : Match envx exitS m := by
      have h0 := match_ofMachine_ro (m := m) (regions := [(F, 72), (out, 24), (gotAddr "free", 8)])
        (vars := fun _ ↦ 0) (ret := 0) (ro := [2])
        (sregions := [72, 24, 8]) (known := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]) (labels := [])
        (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
        ⟨by show reg m .rsp = F + BitVec.ofInt 64 8; rw [hspx]; rfl,
          by show reg m .r14 = out + BitVec.ofInt 64 0; rw [hr14x]; exact (BitVec.add_zero _).symm,
          trivial⟩
        trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
      refine h0.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ ?_
      rw [show envx.mem0 = m.dmem from rfl, show envx.base 2 = gotAddr "free" from rfl,
        Nat.zero_add, hFw.byte hi]
      rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
    refine walk_then hp wExit hwfx (by simp [AllOf, Stop.RetOk]) hpcx hmx ⟨fun st' h ↦ ?_, trivial⟩
    obtain ⟨hm', -, hpc'⟩ := h
    obtain ⟨hmem', hsp', hdi', hkeep', hpop'⟩ := exitFree
    set m' := st'.data with hm'def
    have hrsp' : rspOf m' = rspOf m0 := by
      refine (hm'.regs _ _ hsp').trans ?_
      show F + BitVec.ofInt 64 64 = _
      rw [show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl]
      exact BitVec.sub_add_cancel _ _
    have c' : SameOutside m.dmem m'.dmem (InRange out 24) := fun q hq ↦
      hm'.get?_mem0_ro hwfx fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem'] at hw
        obtain ⟨hr, hwn⟩ := vecWrites_in w hw
        rw [hr] at hb
        simp only [envx, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have := hout.2.1
        unfold NoWrap at this
        rw [Runtime.inRange_iff (by omega)]
        omega)
    have k' : Kept m.dmem m'.dmem := hm'.kept_ro hwfx
    have hdf' : m'.df = false := hm'.df.trans hdfx
    -- `out` is no byte the runtime owns at `σc`.
    have houtOwn : ∀ q, InRange out 24 q → ¬ σc.own q := fun q hq ↦ by
      obtain ⟨hm0q, ho, hns, -⟩ := hout_q q hq
      refine ProverX64V3Clmul.Mle.FillTab.Frame.not_own Fx hm0q ho fun hg ↦ ?_
      rcases hg with ⟨i, hi, hl⟩ | h' | h'
      · exact hns (.inl (.inr (.inr ⟨i, hi, hl⟩)))
      · exact ho h'
      · exact not_isNone_of_isSome hm0q h'
    have Fw : Frame rt σc σc (InRange out 24) (fun _ ↦ False) m m' :=
      frame_of_rtAt (rtAt_of_frame Fx) k' c' houtOwn
        fun l hl i hi hq ↦ (hout_q _ hq).2.2.2 l hl i hi (inRange_self _)
    have hstkG : ∀ q, (Ln q ∨ Born σ m0 q) ∨ False → ¬ scratchRet m0 S q := fun q hq hs ↦ by
      rcases hq with (⟨i, hi, hl⟩ | h' | h') | h'
      · exact hpre.stack q hs (.inl (.inr (.inr ⟨i, hi, hl⟩)))
      · exact hsown q hs h'
      · exact not_isNone_of_isSome (hsmap' q hs) h'
      · exact h'
    have hpreF : RtPre rt Sc σc m' :=
      EqTab.RtPre.of_frame_below (d := 0) hpre.rt (Fx.trans Fw)
        (by rw [hrsp', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]) (by omega) hstkG
    have hrdi' : reg m' .rdi = buf := (hm'.regs _ _ hdi').trans hrbxx
    have hbufOff : ∀ i < N, ¬ scratchRet m' Sc (buf + BitVec.ofNat 64 i) := fun i hi hs ↦ by
      have hr' : (rspOf m').toNat = R := by rw [hrsp']
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega), hr'] at hs
      have hs0 : scratchRet m0 S (buf + BitVec.ofNat 64 i) := hsr.mpr ⟨by omega, by omega⟩
      exact hbne _ (hsmap' _ hs0) (hsown _ hs0) i hi rfl
    refine free_call_off (n := N) hfree hpc' hpreF hdf' (by rw [hrdi']; exact hbufx)
      (by rw [hrdi']; exact hbufOff) fun st'' σf hpc'' hrsp'' hsv'' hdf'' Ff hlf hhkf ↦ ?_
    rw [hrdi'] at Ff hlf
    set m'' := st''.data with hm''def
    -- The run's last two steps write only `out` and the free's stack, and give back `buf`.
    have hscr' : ∀ q, scratch m' Sc q → scratchRet m0 S q := fun q hq ↦ by
      unfold scratch at hq
      have e1 : (rspOf m0 - BitVec.ofNat 64 Sc).toNat = R - Sc := toNat_sub_of (by omega)
      rw [hrsp', Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
      exact hsr.mpr ⟨by omega, by omega⟩
    have hscr'' : ∀ q, scratch m' Sc q → scratch m0 S q := fun q hq ↦ by
      unfold scratch at hq
      have e1 : (rspOf m0 - BitVec.ofNat 64 Sc).toNat = R - Sc := toNat_sub_of (by omega)
      rw [hrsp', Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
      exact hscr.mpr ⟨by omega, by omega⟩
    -- A byte that neither step touches.
    have keepLast : ∀ q, ¬ InRange out 24 q → ¬ σc.own q → ¬ scratchRet m0 S q → ¬ InRange buf N q →
        (m.dmem.get? q).isSome → m''.dmem.get? q = m.dmem.get? q := fun q ho hown hs hb hm ↦ by
      rw [ProverX64V3Clmul.KeccakGkr.Frame.get_eq Ff hown (fun h ↦ hs (hscr' q h)) hb (k' q hm)]
      exact c' q ho
    -- The pops.
    have popVal : ∀ j < 5, reg m' (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
      refine (hm'.regs _ _ (hpop' j hj)).trans ?_
      have hw : WordAt m.dmem (F + BitVec.ofNat 64 (24 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat :=
        (hpush1 j hj).of_agree fun i hi ↦ by
          have : (F + BitVec.ofNat 64 (24 + 8 * j) + BitVec.ofNat 64 i).toNat =
              R - 64 + (24 + 8 * j + i) := by
            rw [addr_ofNat_add, toNat_add (by omega), hF]
          exact hfrx _ (by omega) (by omega)
      show envx.load 0 (24 + 8 * j) 8 = _
      rw [load_of_wordAt' hw, ofNat_toNat_eq]
    have hrbp' : reg m' .rbp = reg m0 .rbp :=
      (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep' (by simp)).trans hrbpx
    -- The effect from the entry.
    have Fall : Frame rt σ σf (fun q ↦ scratch m0 S q ∨ InRange out 24 q ∨ D q) Ln m0 m'' := by
      refine ProverX64V3Clmul.Mle.FillTab.Frame.drop_born (Frame.mono' ((Fx.trans Fw).trans Ff)
        (fun q hq ↦ ?_) fun q hq ↦ ?_)
      · rcases hq with ((h' | h' | h' | h') | h') | h'
        · exact .inl (.inl (.inl h'))
        · exact .inl (.inl (.inr (.inr h')))
        · exact .inl (.inr h')
        · exact .inr (.inl h')
        · exact .inl (.inl (.inr (.inl h')))
        · exact .inl (.inl (.inl (hscr'' q h')))
      · rcases hq with ((h' | h') | h') | h'
        · exact .inl h'
        · exact .inr h'
        · exact h'.elim
        · exact .inr (hbuf_born q h')
    have hsv : SavedOff (RtMem σ X.T lines m0.dmem) m0 m'' := by
      refine SavedOff.of (fun q hq ↦ (hsv'' q hq).trans ?_) (Fall.1.mono fun _ h ↦ h.elim .inl fun h ↦ .inr (.inr h))
      cases q <;> simp [calleeSaved] at hq
      · exact popVal 0 (by omega)
      · exact hrbp'
      · exact popVal 1 (by omega)
      · exact popVal 2 (by omega)
      · exact popVal 3 (by omega)
      · exact popVal 4 (by omega)
    -- The return address.
    have hretx : ∀ j < 8, m'.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
      have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = R + j := toNat_add (by omega)
      rw [c' _ fun h ↦ hout_stk _ h (hsr.mpr ⟨by omega, by omega⟩),
        hfrx _ (by omega) (by omega), hret1 j hj]
    -- The `Vec`'s words.
    have hword : ∀ o (v : Reg64), o + 8 ≤ 24 →
        (∀ t < 8, findWrite 1 (o + t) vecWrites = some (.reg v, t)) →
        WordAt m''.dmem (out + BitVec.ofNat 64 o) 8 (reg m v).toNat := fun o v ho hf ↦ by
      have h := wordAt_of_find (q := 1) (v := .reg v) hm' rfl ho fun t ht ↦ by
        rw [hmem']; exact hf t ht
      refine h.of_agree fun i hi ↦ ?_
      rw [addr_ofNat_add] at *
      have hq : InRange out 24 (out + BitVec.ofNat 64 (o + i)) := inRange_add hout.2.1 (by omega)
      rw [ProverX64V3Clmul.KeccakGkr.Frame.get_eq Ff (houtOwn _ hq) (fun h ↦ hout_stk _ hq (hscr' _ h))
        (fun h ↦ ?_) (k' _ (kxo _ hq))]
      obtain ⟨j, hj, he⟩ := eq_add_of_inRange h
      exact hbne _ (hout_q _ hq).1 (hout_q _ hq).2.1 j hj he.symm
    have hWnat : (BitVec.ofNat 64 Wn).toNat = Wn := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    -- The weights at `p`, kept by the last two steps.
    have hblk'' : ∀ c < Wn, blockAt m''.dmem p c = blockOf r c := fun c hc ↦ by
      obtain ⟨hp0, -, hpl, hpb, hpprov⟩ := hpx (by omega)
      obtain ⟨hpm, hpnw, -, -⟩ := (rtAt_of_frame Fx).2.1.2.2 _ hpl
      change Mapped m.dmem p (192 * Wn) at hpm
      change NoWrap p (192 * Wn) at hpnw
      rw [← hblkx c hc]
      refine blockAt_congr (by unfold NoWrap at hpnw ⊢; omega) fun q hq ↦ ?_
      have hq' : InRange p (192 * Wn) q := by
        unfold NoWrap at hpnw
        rw [Runtime.inRange_iff (by omega)] at hq ⊢
        omega
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq'
      refine keepLast _ (fun h ↦ ?_) ((rtAt_of_frame Fx).2.1.1 _ hpl j hj) (fun h ↦ ?_) (fun h ↦ ?_)
        (hpm j hj)
      · obtain ⟨hm0q, ho, hns, -⟩ := hout_q _ h
        rcases hpprov j hj with (h' | h') | ⟨i, hi, hl⟩
        · exact ho h'
        · exact not_isNone_of_isSome hm0q h'
        · exact hns (.inl (.inr (.inr ⟨i, hi, hl⟩)))
      · rcases hpprov j hj with (h' | h') | ⟨i, hi, hl⟩
        · exact hsown _ h h'
        · exact not_isNone_of_isSome (hsmap' _ h) h'
        · exact hpre.stack _ h (.inl (.inr (.inr ⟨i, hi, hl⟩)))
      · obtain ⟨i, hi, he⟩ := eq_add_of_inRange h
        have hpq : InRange p (192 * Wn) (p + BitVec.ofNat 64 j) := inRange_add hpnw hj
        have hbnw := hh.2.1
        unfold Apart at hpb
        unfold NoWrap at hpnw hbnw
        rw [Runtime.inRange_iff (by omega)] at hpq h
        omega
    have hhk : HoleKept m0 m'' :=
      (hhkx.trans (HoleKept.of_sameOutside c' kxo)).trans hhkf
    refine .done _ (.inl ⟨?_, by rw [hrsp'', hrsp'], hsv, hdf'', hhk, σf, p, Fall, ?_, ?_, ?_,
      fun threads ↦ weightsAt_done hblk'' rfl threads, ?_, ?_, lc, ?_, hnlx, hnlpx, ?_, ?_⟩)
    · rw [hpc'']
      exact retOf_congr hrsp' hretx
    · have := hword 0 .r15 (by omega) fun t ht ↦ (vecWrites_find t ht).1
      rwa [hr15x, hWnat, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · have := hword 8 .rax (by omega) fun t ht ↦ (vecWrites_find t ht).2.1
      rwa [hraxx] at this
    · have := hword 16 .r15 (by omega) fun t ht ↦ (vecWrites_find t ht).2.2
      rwa [hr15x, hWnat] at this
    · intro hW
      obtain ⟨hp0, hal, hpl, hpb, hpprov⟩ := hpx hW
      have hne : (p, 192 * Wn) ≠ (buf, N) := fun he ↦ by
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        unfold Apart at hpb
        omega
      refine ⟨hp0, hal, by rw [hlf]; exact (List.mem_erase_of_ne hne).mpr hpl, fun i hi ↦ ?_⟩
      rcases hpprov i hi with (h' | h') | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
    · intro b hb hpos hne
      rw [hlf]
      exact (List.mem_erase_of_ne (hbufNotLive b hb)).mpr (hlivex b hb hpos hne)
    · -- The dispatch's shared memory.
      refine hdispx.of_frame (Fw.trans Ff) (fun q hq ↦ ?_)
        (fun q hg hs ↦ (hshx q hs).2.2 (hg.elim False.elim id))
        (fun i hi q hq hg ↦ hdispx.thread_not_live hi hq hbufx (hg.elim False.elim id)) (fun i hi hpos ↦ ?_)
        fun b hb ↦ .inl (by rw [hlf] at hb; exact List.mem_of_mem_erase hb)
      · obtain ⟨hs, ho, hb⟩ := hshx q hq
        exact keepLast q ho (hdispx.own q hq).1 hs hb (hdispx.mapped q hq)
      · rw [hlf]
        refine (List.mem_erase_of_ne fun he ↦ ?_).mpr ((hdispx.tls i hi).2.1 hpos)
        have hl : InRange (lineBlock (lc i)).1 (lineBlock (lc i)).2 buf := by
          rw [he]; unfold InRange; simp; omega
        exact (hshx buf (.inl (.inr (.inr ⟨i, hi, hl⟩)))).2.2 (by unfold InRange; simp; omega)
    · intro hT
      have FE := (Fx.trans Fw).trans Ff
      refine ((hsix hT).step_to (FE.1.mono fun q hq ↦ ?_) (PoolAt.array (hdispx.pool hT).pool).2 fun q hq ↦ ?_).at_end (fun q hq ↦ ?_)
        (hsix hT).lines FE.2.2.2.2.2.2
      · rcases hq with h' | ((h' | h') | h') | h'
        · exact .inl (.inl h')
        · exact .inl (.inr (.inr h'))
        · exact .inl (h'.imp_right .inl)
        · exact h'.elim
        · exact .inl ((hbuf_born q h').imp_right .inl)
      · obtain ⟨hst, ho, hb⟩ := hshx q (Disp.shared_of_workers hT hq)
        exact keepLast q ho (hdispx.own q (Disp.shared_of_workers hT hq)).1 hst hb (hdispx.mapped q (Disp.shared_of_workers hT hq))
      · rcases FE.2.2.2.2.1 q hq with h' | h' | ((h' | h') | h') | h'
        · exact .inl (.inl h')
        · exact .inl (.inr (.inl h'))
        · exact .inl (.inr (.inr h'))
        · exact .inl (h'.imp_right .inl)
        · exact h'.elim
        · exact .inl ((hbuf_born q h').imp_right .inl)
    · -- `buf` freed: no block newly live but `p`'s and the new lines.
      refine (hnewx.trans_nil (NewLiveIn.of_sub (σ' := σf) fun b hb ↦ by
          rw [hlf] at hb; exact .inl (List.mem_of_mem_erase hb))).weaken fun b hb hbl ↦ ?_
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [hlf] at hbl
        exact absurd hbl (not_mem_erase (rtAt_of_frame Fx).2.1.2.1 hN)
      · exact hb
  -- `out` at `m4`, as at the entry.
  have hout4 : ∀ q, InRange out 24 q → m4.dmem.get? q = m0.dmem.get? q := fun q hq ↦ by
    obtain ⟨hm0q, ho, hns, -⟩ := hout_q q hq
    have h3 : m3.dmem.get? q = m0.dmem.get? q :=
      ProverX64V3Clmul.KeccakGkr.Frame.get_eq F03 ho (fun h ↦ hout_stk q hq (hsrr h)) id hm0q
    rw [← h3]
    refine ProverX64V3Clmul.KeccakGkr.Frame.get_eq Ffill (hnownS q hm0q ho) (fun hw ↦ ?_)
      (fun ⟨i, hi, hl⟩ ↦ hns (.inl (.inr (.inr ⟨i, hi, hl⟩)))) (k03 q hm0q ho)
    rcases hw with hs | hb | hW
    · exact hout_stk q hq (hstk3 q (Trace.scratchRet_of_scratch hs))
    · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hb
      exact hbne q hm0q ho j hj he.symm
    · exact hns ((hsh3 q).mp (.inl hW))
  -- The stack is no byte the runtime owns at `σ2`.
  have hnown2 : ∀ q, scratchRet m0 S q → ¬ σ2.own q := fun q hq ↦
    ProverX64V3Clmul.Mle.FillTab.Frame.not_own F04 (hsmap' q hq) (hsown q hq) fun hg ↦ by
      rcases hg with ⟨i, hi, hl⟩ | h' | h'
      · exact hpre.stack q hq (.inl (.inr (.inr ⟨i, hi, hl⟩)))
      · exact hsown q hq h'
      · exact not_isNone_of_isSome (hsmap' q hq) h'
  have hbufOwn2 : ∀ i < N, ¬ σ2.own (buf + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Mle.FillTab.Frame.not_own Ffill (k23 _ (hh.1 i hi)) (hh.2.2 i hi).2.1
      fun ⟨l, hl, hin⟩ ↦ by
        have hs : X.Shared lines m0.dmem (buf + BitVec.ofNat 64 i) := .inl (.inr (.inr ⟨l, hl, hin⟩))
        exact hbne (buf + BitVec.ofNat 64 i) (hdisp0.mapped _ hs) (hdisp0.own _ hs).1 i hi rfl
  have hGstk : ∀ q, Ln q ∨ Born σ m0 q → ¬ scratchRet m0 S q := fun q hq hs ↦ by
    rcases hq with ⟨i, hi, hl⟩ | h' | h'
    · exact hpre.stack q hs (.inl (.inr (.inr ⟨i, hi, hl⟩)))
    · exact hsown q hs h'
    · exact not_isNone_of_isSome (hsmap' q hs) h'
  set Wn := 2 ^ r.length / 8 with hWn
  clear_value Wn
  have hW64 : Wn < 2 ^ 56 := by omega
  have hWnat : (BitVec.ofNat 64 Wn).toNat = Wn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- The third walk, from `fill_eq_table`'s return.
  obtain ⟨hPw, hPnw, -⟩ := (rtAt_of_frame F04).2.2.1 "posix_memalign" (by simp [runtimeSyms])
  have hPout : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "posix_memalign" + BitVec.ofNat 64 i) :=
    hgoff "posix_memalign" (by simp [runtimeSyms])
  let env4 : Env := { Env.ofMachine m4 [(F, 72), (gotAddr "posix_memalign", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 34)).toBitVec with roRegions := [1] }
  have hwf4 : env4.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ k04s _ (hFstk le_rfl (inRange_add hFnw hi)), hFnw⟩, ⟨hPw.1, hPnw⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env4, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env4, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env4, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦ hPout j hj (hFstk le_rfl hin)
  have hm4 : Match env4 fillS m4 := by
    have h0 := match_ofMachine_ro (m := m4) (regions := [(F, 72), (gotAddr "posix_memalign", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 34)).toBitVec) (ro := [1])
      (sregions := [72, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label "posix_memalign@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show reg m4 .rsp = F + BitVec.ofInt 64 8; rw [show reg m4 .rsp = rspOf m4 from rfl, hrsp4]; rfl,
        trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "posix_memalign") fun i hi ↦ ?_
    rw [show env4.mem0 = m4.dmem from rfl, show env4.base 1 = gotAddr "posix_memalign" from rfl,
      Nat.zero_add, hPw.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  have hWS : wS.eval env4 = BitVec.ofNat 64 Wn := by
    show BinOp.apply .shr .W64 (reg m4 .r15) (BitVec.ofNat 64 3) = _
    rw [hr154, shr3_ofNat (by omega), hWn]
  have hWtest : (SBool.cmp .eq .W64 wS (.lit 0)).eval env4 = decide (Wn = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [hWS]
    by_cases h : Wn = 0
    · simp [h, Sym.eval]
    · simp only [h, decide_false, beq_eq_false_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      simp only [Sym.eval, BitVec.toNat_ofNat] at this
      omega
  refine walk_then hp wFill hwf4 (by simp [AllOf, Stop.RetOk, env4]) hpc4 hm4
    ⟨fun st5 h ↦ ?_, fun st5 h ↦ ?_, trivial⟩
  · -- `W = 0`: no weights; the pointer `64`.
    obtain ⟨hm5, hc5', hpc5⟩ := h
    have hc5 : (SBool.cmp .eq .W64 wS (.lit 0)).eval env4 = true := hc5'.1
    rw [hWtest] at hc5
    have hW0 : Wn = 0 := of_decide_eq_true hc5
    obtain ⟨hmem5, hsp5, hax5, hr155, hkeep5⟩ := fillNone
    have hd5 : st5.data.dmem = m4.dmem := hm5.dmem_eq_ro hwf4 hmem5
    have hk5 : ∀ q ∈ [Reg64.rbx, .rbp, .r14], reg st5.data q = reg m4 q := fun q hq ↦
      reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hkeep5 hq
    refine exit st5 σ2 (BitVec.ofNat 64 64) lines' hpc5 (hm5.regs _ _ hsp5)
      ((hk5 .r14 (by simp)).trans hr144) ((hk5 .rbx (by simp)).trans hrbx4) (hm5.regs _ _ hax5)
      ((hm5.regs _ _ hr155).trans hWS) ((hk5 .rbp (by simp)).trans hrbp4) (hm5.df.trans hdf4)
      (F04.congr hd5) (fun q hq hn ↦ by rw [hd5]; exact hhk04 q hq hn)
      (fun q h1 h2 ↦ by rw [hd5]; exact hframe4 q (by omega) h2)
      (fun q hq ↦ by rw [hd5]; exact hout4 q hq) (fun c hc ↦ by omega) (fun h ↦ by omega)
      hbufLive2 hlive02 (hd5 ▸ hdisp4) (fun q hq ↦ hshared4 q (hd5 ▸ hq)) hnl0
      (fun i hi q hq h ↦ by rw [hW0] at h; unfold InRange at h; omega)
      (fun hT ↦ by rw [hd5]; exact hsi40 hT)
      (hnew02.weaken fun _ hb _ ↦ List.mem_cons.mpr (.inl (List.mem_singleton.mp hb)))
  -- `W > 0`: `posix_memalign(&slot, 64, 192 W)` from `m5`.
  obtain ⟨hm5, hc5', hpc5⟩ := h
  have hc5 : (SBool.cmp .eq .W64 wS (.lit 0)).eval env4 = false := hc5'.1
  rw [hWtest] at hc5
  have hWpos : 0 < Wn := Nat.pos_of_ne_zero (of_decide_eq_false hc5)
  obtain ⟨hmem5, hsp5, hdi5, hsi5, hdx5, hr125, hr155, hkeep5⟩ := fillCall
  set m5 := st5.data with hm5def
  have hk5 : ∀ q ∈ [Reg64.rbx, .rbp, .r14], reg m5 q = reg m4 q := fun q hq ↦
    reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hkeep5 hq
  have hBytes : bytesS.eval env4 = BitVec.ofNat 64 (192 * Wn) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (wS.eval env4) (BitVec.ofNat 64 6))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (wS.eval env4) (BitVec.ofNat 64 6))
        (BitVec.ofNat 64 2)) = _
    rw [hWS, ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by omega) (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    ring
  have hrdx5 : (reg m5 .rdx).toNat = 192 * Wn := by
    rw [show reg m5 .rdx = bytesS.eval env4 from hm5.regs _ _ hdx5, hBytes, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 192 * Wn < 2 ^ 64 by omega)]
  have hrsi5 : (reg m5 .rsi).toNat = 64 := by
    rw [show reg m5 .rsi = (Sym.lit 64).eval env4 from hm5.regs _ _ hsi5]; rfl
  set slot := F + BitVec.ofNat 64 16 with hslot
  have hrdi5 : reg m5 .rdi = slot := hm5.regs _ _ hdi5
  have hslotF : ∀ q, InRange slot 8 q → InRange F 24 q := fun q hq ↦ by
    rw [Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
    rw [Runtime.inRange_iff (by omega)]
    omega
  have s45 : SameOutside m4.dmem m5.dmem (InRange F 24) := fun q hq ↦
    hm5.get?_mem0_ro hwf4 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmem5] at hw
      obtain ⟨hr, hoff, hwn⟩ := fillWrites_in w hw
      rw [hr] at hb
      simp only [env4, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by omega)]
      omega)
  have k45 : Kept m4.dmem m5.dmem := hm5.kept_ro hwf4
  have k05s : ∀ q, scratchRet m0 S q → (m5.dmem.get? q).isSome := fun q hq ↦ k45 q (k04s q hq)
  have F45 : Frame rt σ2 σ2 (scratch m0 S) (fun _ ↦ False) m4 m5 :=
    (frame_of_rtAt (rtAt_of_frame F04) k45 s45 (fun q hq ↦ hnown2 q (hFstk (by omega) hq))
      fun l hl i hi hq ↦ hgoff l hl i hi (hFstk (by omega) hq)).mono
      (fun q hq ↦ hFscr (by omega) hq) fun _ h ↦ h
  have F05 : Frame rt σ σ2 (fun q ↦ scratch m0 S q ∨ D q ∨ Born σ m0 q ∨ Ln q)
      (fun q ↦ Ln q ∨ Born σ m0 q) m0 m5 :=
    (F04.trans F45).mono (fun q hq ↦ hq.elim id .inl) fun q hq ↦ hq.elim id False.elim
  have hrsp5 : rspOf m5 = F := (hm5.regs _ _ hsp5).trans (BitVec.add_zero _)
  have hpre5 : RtPre rt Sc σ2 m5 :=
    EqTab.RtPre.of_frame_below hpre.rt F05 hrsp5 (by omega) hGstk
  have hslotStk : ∀ i < 8, scratchRet m0 S (slot + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine hFstk (n := 72) le_rfl ?_
    rw [addr_ofNat_add]
    exact inRange_add hFnw (by omega)
  refine call_leaf hpc5 (hpm σ2) ⟨⟨hpre5, ⟨6, by omega, by rw [hrsi5]⟩, ?_, ?_, ?_, ?_,
    by rw [hrdx5]; omega⟩, hm5.df.trans hdf4⟩ fun st6 hpc6 hrsp6 hpost6 ↦ ?_
  · rw [hrdi5]
    intro i hi
    rw [addr_ofNat_add]
    exact k05s _ (hFstk le_rfl (inRange_add hFnw (by omega)))
  · rw [hrdi5]; unfold NoWrap; rw [toNat_add (by omega)]; omega
  · rw [hrdi5]
    intro i hi
    refine ⟨hnown2 _ (hslotStk i hi), fun hs ↦ ?_⟩
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hrsp5, hF]; omega) (by rw [hrsp5, hF]; omega),
      hrsp5, addr_ofNat_add, toNat_add (by omega), hF] at hs
    omega
  · rw [hrdi5]
    intro l hl i hi hin
    have : scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) := hFstk (n := 24) (by omega) (hslotF _ hin)
    exact hgoff l hl i hi this
  -- Back from `posix_memalign` in `m6`.
  obtain ⟨⟨σ3, hpost⟩, hdf6⟩ := hpost6
  set m6 := st6.data with hm6def
  rw [hrdi5, hrdx5, hrsi5] at hpost
  have k56 : KeptOff σ2.own m5.dmem m6.dmem := by
    rcases hpost with ⟨-, q, hrt, -⟩ | ⟨-, hrt, -⟩ <;>
      exact hrt.keepOff
  have hrsp6 : rspOf m6 = F + 8#64 := by rw [hrsp6, hrsp5]
  let env6 : Env := Env.ofMachine m6 [(F, 72)] (fun _ ↦ 0) 0
  have hFmap6 : Mapped m6.dmem F 72 := fun i hi ↦
    have hs := hFstk le_rfl (inRange_add hFnw hi)
    k56 _ (hnown2 _ hs) (k05s _ hs)
  have hwf6 : env6.WFRo := Env.wf_of_ro ⟨⟨hFmap6, hFnw⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env6, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm6 : Match env6 allocS m6 :=
    match_ofMachine (m := m6) (regions := [(F, 72)]) (vars := fun _ ↦ 0)
      (ret := 0) (sregions := [72]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg m6 .rsp = F + BitVec.ofInt 64 8; rw [show reg m6 .rsp = rspOf m6 from rfl, hrsp6]; rfl,
        trivial⟩
      trivial trivial trivial
  have stop6 : ∀ (st : MachineState) {i : Nat}, Match env6 wPost.S0 st.data ∨ Match env6 wPost.S1 st.data →
      st.pc = Host.addrOf (k + 97) →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        PackedEqPost rt S σ X lines D r m0 st.data) ∨ AtStop st) st := fun st _ hm hpc ↦ by
    have hsp : reg st.data .rsp = F + 8#64 := by
      rcases hm with hm | hm
      · exact hm.regs _ _ postErr.1
      · exact hm.regs _ _ postErr.2
    have hk : Kept m6.dmem st.data.dmem := by rcases hm with hm | hm <;> exact hm.kept_ro hwf6
    refine stop_of_walk hp wErr2 (by simp [stopEntries]) hpc ?_ ?_ fun st h ↦ .inr h
    · rw [hsp, BitVec.add_sub_cancel]
      exact Mapped.of_kept (Mapped.sub hFmap6 le_rfl (by omega) (by omega)) hk
    · rw [hsp, BitVec.add_sub_cancel]; unfold NoWrap; omega
  refine walk_then hp wPost hwf6 (by simp [AllOf, Stop.RetOk]) hpc6 hm6
    ⟨fun st h ↦ stop6 st (i := 0) (.inl h.1) h.2.2, fun st h ↦ stop6 st (i := 1) (.inr h.1) h.2.2,
      fun st7 h ↦ ?_, trivial⟩
  -- `p` nonzero: the loop from `m7`.
  obtain ⟨hm7, hc7, hpc7⟩ := h
  obtain ⟨hmem7, hsp7, hax7, hcx7, hkeep7⟩ := postLoop
  set m7 := st7.data with hm7def
  have hcq := hc7.1
  have hceax := hc7.2.1
  have heax : (reg m6 .rax).setWidth 32 = 0 := by
    simp only [SBool.eval, Bool.not_eq_false', CmpOp.apply, BinOp.apply, Sym.eval, low, ext,
      Width.bits, BitVec.and_self, beq_iff_eq] at hceax
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at hceax
    exact hceax.trans (by decide)
  obtain ⟨hpost, hhk56⟩ := hpost
  rcases hpost with ⟨-, q, hrt3, hng3, hwq, hhq, hal3, hlive3⟩ | ⟨hne, -⟩
  swap
  · exact absurd heax hne
  have hl6 : env6.load 0 16 8 = q := by
    rw [load_of_wordAt' (show WordAt env6.mem0 (env6.base 0 + BitVec.ofNat 64 16) 8 q.toNat from hwq),
      ofNat_toNat_eq]
  have hq7 : reg m7 .rax = q := (hm7.regs _ _ hax7).trans hl6
  have hq0 : q ≠ 0 := by
    intro h
    have := hcq
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hl6, h,
      BitVec.and_self] at this
    revert this
    decide
  have hd7 : m7.dmem = m6.dmem := hm7.dmem_eq_ro hwf6 hmem7
  have hk7 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg m7 q = reg m6 q := fun q hq ↦
    reg_of_keepsAll (fun r v h ↦ hm7.regs r v h) hkeep7 hq
  have hsv56 := hrt3.1
  have hreg56 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m6 q = reg m5 q :=
    fun q hq ↦ hsv56.1 q (hcs q hq)
  have F56 := Frame.of_noGift hrt3 hng3
  -- `p`'s bytes: owned at `σ2` or unmapped at `m5`.
  have hqb : ∀ j < 192 * Wn, σ2.own (q + BitVec.ofNat 64 j) ∨ (m5.dmem.get? (q + BitVec.ofNat 64 j)).isNone :=
    fun j hj ↦ ((hhq.2.2 j hj).1).elim .inl fun h ↦ h.elim .inr False.elim
  have hqNot : ∀ x, (m4.dmem.get? x).isSome → ¬ σ2.own x → ¬ InRange q (192 * Wn) x := fun x hm ho hx ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
    rcases hqb j hj with h' | h'
    · exact ho h'
    · exact not_isNone_of_isSome (k45 _ hm) h'
  have hqprov : ∀ i < 192 * Wn, Born σ m0 (q + BitVec.ofNat 64 i) ∨ Ln (q + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rcases hqb i hi with h' | h'
      · rcases F04.2.2.2.2.1 _ h' with h'' | h'' | h'' | h''
        · exact .inl (.inl h'')
        · exact .inl (.inr h'')
        · exact .inr h''
        · exact .inl h''
      · rcases F05.none_at h' with (h'' | h'' | h'') | h''
        · exact .inl (.inl h'')
        · exact .inr h''
        · exact .inl h''
        · exact .inl (.inr h'')
  have hlen : 2 ^ r.length = 8 * Wn := by
    have h3 : 3 ≤ r.length := by
      by_contra h
      have : 2 ^ r.length < 2 ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    obtain ⟨t, ht⟩ : ∃ t, r.length = t + 3 := ⟨r.length - 3, by omega⟩
    rw [hWn, ht, pow_add, show (2 : ℕ) ^ 3 = 8 from rfl, Nat.mul_div_cancel _ (by norm_num)]
    ring
  have hN8 : N = 192 * Wn := by rw [hNdef, hlen]; ring
  -- `buf` at `m7`, as `fill_eq_table` left it.
  have hbuf7 : ∀ i < N, m7.dmem.get? (buf + BitVec.ofNat 64 i) = m4.dmem.get? (buf + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have hm4 := kbuf4 i hi
      have hns : ¬ scratchRet m0 S (buf + BitVec.ofNat 64 i) := fun hs ↦
        hbne _ (hsmap' _ hs) (hsown _ hs) i hi rfl
      rw [hd7, ProverX64V3Clmul.KeccakGkr.Frame.get_eq F56 (hbufOwn2 i hi) (fun hw ↦ ?_) id (k45 _ hm4)]
      · exact s45 _ fun h ↦ hns (hFstk (by omega) h)
      · rcases hw with h' | h'
        · exact hns (by
            unfold scratch at h'
            rw [hrsp5, Runtime.inRange_iff (by rw [toNat_sub_of (by rw [hF]; omega), hF]; omega),
              toNat_sub_of (by rw [hF]; omega), hF] at h'
            exact hsr.mpr ⟨by omega, by omega⟩)
        · exact hns (hFstk (by omega) (hslotF _ h'))
  have ok : LoopOk buf q Wn r m7 := {
    pos := hWpos
    len := hlen
    al := hal3
    pm := by rw [hd7]; exact hhq.1
    pnw := hhq.2.1
    bm := by
      rw [← hN8]
      intro i hi
      rw [hbuf7 i hi]
      exact kbuf4 i hi
    bnw := hN8 ▸ hh.2.1
    ap := by
      rw [← hN8]
      refine apart_of_ne hN (by omega) hh.2.1 fun i hi j hj he ↦ ?_
      rcases hqb j (by omega) with h' | h'
      · exact hbufOwn2 i hi (he ▸ h')
      · exact not_isNone_of_isSome (k45 _ (kbuf4 i hi)) (he ▸ h')
    eq := fun x hx ↦ eAt_of_agree (hvals4 x (by omega)) fun t ht ↦ by
      rw [addr_ofNat_add]
      exact hbuf7 _ (by omega) }
  have L0 : LoopAt buf q out F (reg m0 .rbp) Wn r m7 0 m7 := {
    rax := hq7
    rbx := (hk7 .rbx (by simp)).trans ((hreg56 .rbx (by simp)).trans ((hk5 .rbx (by simp)).trans hrbx4))
    rcx := hm7.regs _ _ hcx7
    r12 := (hk7 .r12 (by simp)).trans ((hreg56 .r12 (by simp)).trans ((hm5.regs _ _ hr125).trans hBytes))
    r14 := (hk7 .r14 (by simp)).trans ((hreg56 .r14 (by simp)).trans ((hk5 .r14 (by simp)).trans hr144))
    r15 := (hk7 .r15 (by simp)).trans ((hreg56 .r15 (by simp)).trans ((hm5.regs _ _ hr155).trans hWS))
    rbp := (hk7 .rbp (by simp)).trans ((hreg56 .rbp (by simp)).trans ((hk5 .rbp (by simp)).trans hrbp4))
    rsp := by rw [show reg m7 .rsp = _ from hm7.regs _ _ hsp7]; rfl
    df := hm7.df.trans hdf6
    kept := fun _ h ↦ h
    same := fun _ _ ↦ rfl
    done := fun c hc ↦ absurd hc (Nat.not_lt_zero _) }
  refine loop_run hp ok (fun st8 hpc8 L8 ↦ ?_) Wn 0 st7 (by omega) hWpos hpc7 L0
  set m8 := st8.data with hm8def
  -- A byte mapped at `m4`, not `σ2`'s, off the frame's first 24 bytes and `posix_memalign`'s stack.
  have agree48 : ∀ x, (m4.dmem.get? x).isSome → ¬ σ2.own x → ¬ InRange F 24 x → ¬ scratch m5 Sc x →
      m8.dmem.get? x = m4.dmem.get? x := fun x hm ho hF24 hsc ↦ by
    rw [L8.same x (hqNot x hm ho), hd7,
      ProverX64V3Clmul.KeccakGkr.Frame.get_eq F56 ho (fun hw ↦ hw.elim hsc fun h ↦ hF24 (hslotF x h)) id
        (k45 x hm)]
    exact s45 x hF24
  have hscr5 : ∀ x, scratch m5 Sc x → x.toNat < F.toNat := fun x hx ↦ by
    unfold scratch at hx
    rw [hrsp5, Runtime.inRange_iff (by rw [toNat_sub_of (by rw [hF]; omega)]; omega),
      toNat_sub_of (by rw [hF]; omega)] at hx
    omega
  have hsc5 : ∀ x, scratch m5 Sc x → scratch m0 S x := fun x hx ↦ by
    unfold scratch at hx
    rw [hrsp5, Runtime.inRange_iff (by rw [toNat_sub_of (by rw [hF]; omega)]; omega),
      toNat_sub_of (by rw [hF]; omega), hF] at hx
    exact hscr.mpr ⟨by omega, by omega⟩
  have hstkOut : ∀ x, ¬ scratchRet m0 S x → ¬ InRange F 24 x ∧ ¬ scratch m5 Sc x := fun x hx ↦
    ⟨fun h ↦ hx (hFstk (by omega) h), fun h ↦ hx (by
      have := hscr5 x h
      unfold scratch at h
      rw [hrsp5, Runtime.inRange_iff (by rw [toNat_sub_of (by rw [hF]; omega)]; omega),
        toNat_sub_of (by rw [hF]; omega), hF] at h
      exact hsr.mpr ⟨by omega, by omega⟩)⟩
  have houtOwn2 : ∀ x, InRange out 24 x → ¬ σ2.own x := fun x hx ↦ by
    obtain ⟨hm0x, ho, hns, -⟩ := hout_q x hx
    refine ProverX64V3Clmul.Mle.FillTab.Frame.not_own F04 hm0x ho fun hg ↦ ?_
    rcases hg with ⟨i, hi, hl⟩ | h' | h'
    · exact hns (.inl (.inr (.inr ⟨i, hi, hl⟩)))
    · exact ho h'
    · exact not_isNone_of_isSome hm0x h'
  have hsh84 : ∀ x, X.Shared lines' m4.dmem x → m8.dmem.get? x = m4.dmem.get? x := fun x hx ↦
    agree48 x (hdisp4.mapped x hx) (hdisp4.own x hx).1 (hstkOut x (hshared4 x hx).1).1
      (hstkOut x (hshared4 x hx).1).2
  have hst84 : 2 ≤ X.T → X.Started m4.dmem m8.dmem :=
    fun hT ↦ .of_eq fun x hx ↦ hsh84 x (FillTab.Disp.shared_of_array hT hx)
  have hlive3' : ∀ b ∈ σ2.live, b ∈ σ3.live := fun b hb ↦ by rw [hlive3]; exact List.mem_cons_of_mem _ hb
  have F68 : Frame rt σ3 σ3 (InRange q (192 * Wn)) (fun _ ↦ False) m6 m8 := by
    refine frame_of_rtAt (rtAt_of_frame F56) (fun x h ↦ L8.kept x (by rw [hd7]; exact h))
      (fun x hx ↦ by rw [L8.same x hx, hd7]) (fun x hx ↦ ?_) fun l hl i hi hx ↦ ?_
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      exact (hhq.2.2 j hj).2.1
    · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hx
      have hGm : (m4.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome :=
        ((rtAt_of_frame F04).2.2.1 l hl).1.1 i hi
      have hGo : ¬ σ2.own (gotAddr l + BitVec.ofNat 64 i) := ((rtAt_of_frame F04).2.2.1 l hl).2.2 i hi
      exact hqNot _ hGm hGo hx
  have hhk08 : HoleKept m0 m8 :=
    ((hhk04.trans (HoleKept.of_sameOutside s45 fun q hq ↦
      k04s q (hFstk (by omega) hq))).trans hhk56).trans
      (HoleKept.of_sameOutside (R := InRange q (192 * Wn)) (fun x hx ↦ by rw [L8.same x hx, hd7])
        fun x hx ↦ hhq.1.isSome_of_inRange hx)
  refine exit st8 σ3 q lines' hpc8 L8.rsp L8.r14 L8.rbx L8.rax L8.r15 L8.rbp L8.df ?_ hhk08 ?_ ?_ L8.done
    (fun _ ↦ ⟨hq0, hal3, by rw [hlive3]; exact List.mem_cons_self, ?_, hqprov⟩)
    (hlive3' _ hbufLive2) (fun b hb hpos hne ↦ hlive3' _ (hlive02 b hb hpos hne)) ?_ ?_ hnl0 ?_ ?_
    (hnew02.trans (NewLiveIn.of_sub (σ' := σ3) fun b hb ↦ by
      rw [hlive3] at hb
      exact (List.mem_cons.mp hb).symm.imp_right List.mem_singleton.mpr))
  · -- The effect from the entry.
    refine ((F05.trans F56).trans F68).mono (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rcases hx with (h' | h' | h') | h'
      · exact h'
      · exact .inl (hsc5 x h')
      · exact .inl (hFscr (by omega) (hslotF x h'))
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h'
        rcases hqprov j hj with h'' | h''
        · exact .inr (.inr (.inl h''))
        · exact .inr (.inr (.inr h''))
    · rcases hx with (h' | h') | h'
      · exact h'
      · exact h'.elim
      · exact h'.elim
  · -- The frame's pushes and return address.
    intro x h1 h2
    have hst : scratchRet m0 S x := hsr.mpr ⟨by omega, h2⟩
    rw [L8.same x fun hx ↦ by
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
        exact hGstk _ (hqprov j hj).symm hst, hd7,
      ProverX64V3Clmul.KeccakGkr.Frame.get_eq F56 (hnown2 x hst) (fun hw ↦ ?_) id
        (k45 x (k04s x hst)),
      s45 x fun h ↦ by have := hFin (by omega) h; omega]
    · exact hframe4 x (by omega) h2
    · rcases hw with h' | h'
      · have := hscr5 x h'; omega
      · have := hFin (by omega) (hslotF x h'); omega
  · intro x hx
    obtain ⟨hs1, hs2⟩ := hstkOut x (hout_stk x hx)
    rw [agree48 x (k04 x (hout_q x hx).1 (hout_q x hx).2.1 (hout_q x hx).2.2.1) (houtOwn2 x hx) hs1 hs2]
    exact hout4 x hx
  · -- `p`'s block apart from `buf`'s.
    have := ok.ap
    rw [hN8]
    unfold Apart at this ⊢
    omega
  · refine hdisp4.of_frame ((F45.trans F56).trans F68) hsh84 (fun _ h ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun i hi hpos ↦ hlive3' _ ((hdisp4.tls i hi).2.1 hpos)) fun b hb ↦ ?_
    · rcases h with (h | h) | h <;> exact False.elim h
    · rcases h with (h | h) | h <;> exact False.elim h
    · rw [hlive3] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine .inr fun x hx ↦ ?_
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
        exact (hqb j hj).imp_right (isNone_of_kept k45)
      · exact .inl hb
  · intro x hx
    exact hshared4 x (FillTab.Disp.shared_since hst84 hx)
  · intro i hi x hx hq
    have hs : X.Shared lines' m4.dmem x := FillTab.Disp.shared_iff.mpr (.inr ⟨i, hi, hx⟩)
    exact hqNot x (hdisp4.mapped x hs) (hdisp4.own x hs).1 hq
  · intro hT
    refine (hsi40 hT).trans (hdisp4.since_frame hT ((F45.trans F56).trans F68) (fun _ h ↦ ?_) hsh84)
    rcases h with (h | h) | h <;> exact False.elim h

#guard_axioms ProverX64V3Clmul.Mle.PackedEq.packed_eq_spec

end

end ProverX64V3Clmul.Mle.PackedEq
