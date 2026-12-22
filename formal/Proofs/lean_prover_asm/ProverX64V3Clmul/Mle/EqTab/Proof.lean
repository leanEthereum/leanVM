module

public import ProverX64V3Clmul.Mle.EqTab.Contract
public import ProverX64V3Clmul.Mle.EqTab.Exec
public import ProverX64V3Clmul.Mle.FillTab.Mid
public import ProverX64V3Clmul.Mle.EqTabSer.Proof

/-!
# `eq_table`'s contract (x86-64)

`eq_table_spec`: `eq_table` meets `EqTableSpec`, given `fill_eq_table`'s contract (`FillTabSpec`)
and `malloc`'s. The run: the entry's pushes (`wEntry`, the frame `F` 64 below the entry's RSP), the
check `n & 63 < 59` (else `capacity_overflow`), `malloc(24 · 2^n)` from `m1`, the null check (else
`handle_error`, `wAlloc`), `fill_eq_table(r, n, buf, 2^n)` from `m3`, and the `Vec`'s stores, the
pops and `ret` (`wExit`) from `m4`.

The runtime goes `σ` (entry) to `σ1` (`malloc`, which hands `buf` out) to `σ2` (`fill_eq_table`,
which may regrow the workers' scratches' lines). The effect from the entry is the `Frame`s of the
four steps in turn (`Frame.trans`), `buf`'s writes dropped as bytes the runtime owned or that were
unmapped at the entry (`Frame.drop_born`).
-/

namespace ProverX64V3Clmul.Mle.EqTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearEqTable
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 eAt_of_agree wordAt_of_find)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area FillTabPre FillTabPost FillTabSpec Born
  inRange_self gotApart_byte)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_sub_of toNat_add addr_eq Mapped.sub
  eq_add_of_inRange apart_of_out)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.of_post not_isNone_of_isSome
  isNone_of_kept)
open ProverX64V3Clmul.Calib (frameEnv load_ret)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.Powers (apart_of_ne handed_ne)

/-! ## The runtime's state along the run -/

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G : BitVec 64 → Prop}
  {m0 m m' : MachineData}

/-- **A run that only writes bytes the runtime does not own, off its GOT**, from a state where the
runtime's state holds, keeps it. -/
theorem frame_of_rtAt (h : RtAt rt σ m.dmem) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W G m m' :=
  ⟨hk, rt.inv_frame σ _ _ h.1 fun p hp ↦ hw p fun h' ↦ hown p h' hp, LiveApart.of_kept h.2.1 hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun _ hp ↦ .inl hp,
    GotSlots.of_sameOutside h.2.2 hw hgot⟩

/-- The runtime's state at a `Frame`'s end. -/
theorem rtAt_of_frame (h : Frame rt σ σ' W G m m') : RtAt rt σ' m'.dmem :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩

/-- **The runtime's precondition below the entry**: at a state `d` bytes below the entry's RSP,
with `T + d` of the entry's `S` bytes of stack, after a run from the entry whose gifts are off the
entry's stack. -/
theorem RtPre.of_frame_below {S T d : Nat} (h : RtPre rt S σ m0) (hf : Frame rt σ σ' W G m0 m)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 d) (hT : T + d ≤ S)
    (hG : ∀ p, G p → ¬ scratchRet m0 S p) : RtPre rt T σ' m := by
  obtain ⟨⟨hS, htop, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs⟩ := hf
  have hrd : (rspOf m).toNat = (rspOf m0).toNat - d := by rw [hr, toNat_sub_of (by omega)]
  have h1 : T ≤ (rspOf m).toNat := by rw [hrd]; omega
  have h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := by rw [hrd]; omega
  have hin : ∀ p, scratchRet m T p → scratchRet m0 S p := fun p hp ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h1 h2, hrd] at hp
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hS htop]
    omega
  have hmap0 : ∀ p, scratchRet m0 S p → (m0.dmem.get? p).isSome = true := fun p hp ↦ by
    unfold scratchRet InRange at hp
    have := hmap _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨by omega, by omega, fun i hi ↦ hk _ (hmap0 _ ?_)⟩, hinv, hla, fun p hp ho' ↦ ?_, hgs,
    fun l hl i hi hp ↦ hgo l hl i hi (hin _ hp)⟩
  · refine hin _ ?_
    unfold scratchRet
    exact ProverX64V3Clmul.Mle.EqTabSer.inRange_add (by unfold NoWrap; rw [toNat_sub_of h1]; omega) hi
  · have hp0 := hin p hp
    rcases ho p ho' with h | h | h
    · exact hsc p hp0 h
    · exact not_isNone_of_isSome (hmap0 p hp0) h
    · exact hG p h hp0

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
theorem nS_eval [Kraken.Labels] {env : Env} {n : Nat} (h : env.regs .rdx = BitVec.ofNat 64 n)
    (hn : n < 64) : nS.eval env = BitVec.ofNat 64 n :=
  ProverX64V3Clmul.Mle.EqTabSer.nS_eval h hn

/-- **`eq_table` meets its contract**, or stops. -/
theorem eq_table_spec (hp : Placed code k) (hmal : MallocSpec rt Sc) (hfill : FillTabSpec rt Sc X) :
    EqTableSpec rt Sc X := by
  intro S σ lines D r m0 hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  obtain ⟨⟨hSR, hR8, hsmap⟩, hinv, hlive, hsown, hgot, hgoff⟩ := hpre.rt
  have hS := hpre.hS
  have hn := hpre.len
  unfold frameSize FillTab.stackFor FillTab.levelBytes at hS
  have hSc := hpre.hSc
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  set R := (rspOf m0).toNat with hRdef
  set F := stackBelow m0 64 with hFdef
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
    hsmap' _ (hFstk le_rfl (ProverX64V3Clmul.Mle.EqTabSer.inRange_add hFnw hi))
  -- `malloc`'s GOT slot.
  obtain ⟨hGw, hGnw, -⟩ := hgot.1 "malloc" (by simp [runtimeSyms])
  have hGout : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "malloc" + BitVec.ofNat 64 i) :=
    hgoff "malloc" (by simp [runtimeSyms])
  -- The entry's walk.
  let env0 : Env := { Env.ofMachine m0 [(F, 72), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 21)).toBitVec with roRegions := [1] }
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
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 21)).toBitVec) (ro := [1])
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
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  rotate_left
  · -- `n & 63 ≥ 59`: `capacity_overflow`.
    obtain ⟨hm1, -, hpc1⟩ := h
    have hsp : reg st1.data .rsp = F + 8#64 := hm1.regs _ _ entryCap
    refine stop_of_walk hp wCap (by simp [stopEntries]) hpc1 ?_ ?_ fun st h ↦ .inr h
    · rw [hsp, BitVec.add_sub_cancel]
      exact Mapped.of_kept (Mapped.sub hFmap le_rfl (by omega) (by omega)) (hm1.kept_ro hwf0)
    · rw [hsp, BitVec.add_sub_cancel]; unfold NoWrap; omega
  -- `malloc(24 · 2^n)` from `m1`, RSP the frame's base.
  obtain ⟨hm1, hc1, hpc1⟩ := h
  obtain ⟨hmem1, hsp1, hdi1, hbx1, hbp1, h141, h151⟩ := entryMalloc
  set m1 := st1.data with hm1def
  have hnS : nS.eval env0 = BitVec.ofNat 64 r.length := nS_eval hpre.rdx (by omega)
  have hpow : 2 ^ r.length < 2 ^ 59 := Nat.pow_lt_pow_right (by omega) hn
  have hrsp1 : rspOf m1 = F := (hm1.regs _ _ hsp1).trans (BitVec.add_zero _)
  have hrdi1 : reg m1 .rdi = BitVec.ofNat 64 (24 * 2 ^ r.length) := by
    refine (hm1.regs _ _ hdi1).trans ?_
    simp only [sizeS, Sym.eval, hnS]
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
  have hpre1 : RtPre rt Sc σ m1 ∧ m1.df = false :=
    ⟨RtPre.of_frame_below hpre.rt F01 hrsp1' (by omega) fun _ h ↦ h.elim, hdf1⟩
  refine call_leaf hpc1 (hmal σ) hpre1 fun st2 hpc2 hrsp2 ⟨⟨σ1, hal⟩, hdf2⟩ ↦ ?_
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
  have k02 : Kept m0.dmem m2.dmem := F02.1
  -- The second walk.
  let env2 : Env := Env.ofMachine m2 [(F, 72)] (fun _ ↦ 0) (Host.addrOf (k + 31)).toBitVec
  have hwf2 : env2.WFRo := Env.wf_of_ro ⟨⟨Mapped.of_kept hFmap k02, hFnw⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env2, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm2 : Match env2 allocS m2 :=
    match_ofMachine (m := m2) (regions := [(F, 72)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 31)).toBitVec) (sregions := [72]) (known := [(.rsp, .ptr 0 8)])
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
      exact Mapped.of_kept (Mapped.of_kept (Mapped.sub hFmap le_rfl (by omega) (by omega)) k02)
        (hm3.kept_ro hwf2)
    · rw [hsp, BitVec.add_sub_cancel]; unfold NoWrap; omega
  -- `fill_eq_table(r, n, buf, 2^n)` from `m3`.
  obtain ⟨hm3, hc3, hpc3⟩ := h
  obtain ⟨hmem3, hsp3, hdi3, hsi3, hdx3, hcx3, h123, h133, hkeep3⟩ := allocFill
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
  have hal2 := hal.2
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
  have k03 : Kept m0.dmem m3.dmem := F03.1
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
    FillTab.DispAt.of_agree hdisp0 k03 hagS (fun q hq ↦ hnownS q (hdisp0.mapped q hq) (hdisp0.own q hq).1)
      fun i hi hpos ↦ by rw [hlive1]; exact List.mem_cons_of_mem _ ((hdisp0.tls i hi).2.1 hpos)
  -- The stack below `m3`'s RSP is the entry's.
  have hstk3 : ∀ q, scratchRet m3 S' q → scratchRet m0 S q := fun q hq ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hrsp3, hF]; omega) (by rw [hrsp3, hF]; omega),
      hrsp3, hF] at hq
    exact hsr.mpr ⟨by omega, by omega⟩
  have hsb3 : (rspOf m3 - BitVec.ofNat 64 S').toNat = R - S := by
    rw [hrsp3, toNat_sub_of (by rw [hF]; omega), hF]; omega
  -- An area of the entry is one at `m3`.
  have hArea : ∀ {a : BitVec 64} {n : Nat}, Area S σ X lines m0 a n → Area S' σ1 X lines m3 a n :=
    fun {a n} ha ↦ by
      obtain ⟨hm, hnw, hap, hga, hos⟩ := ha
      refine ⟨fun i hi ↦ k03 _ (hm i hi), hnw, ?_, hga, fun i hi ↦
        ⟨hnownS _ (hm i hi) (hos i hi).1, fun hs ↦ (hos i hi).2 ((hsh3 _).mp hs)⟩⟩
      have hsb0 : (rspOf m0 - BitVec.ofNat 64 S).toNat = R - S := toNat_sub_of hSR
      unfold Apart at hap ⊢
      rw [hsb3]
      rw [hsb0] at hap
      omega
  -- An area's bytes in `m3` are the entry's.
  have areaKeep : ∀ {a : BitVec 64} {n : Nat}, Area S σ X lines m0 a n →
      ∀ i < n, m3.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun {a n} ha i hi ↦ by
      refine ProverX64V3Clmul.KeccakGkr.Frame.get_eq F03 (ha.2.2.2.2 i hi).1 (fun hs ↦ ?_) id (ha.1 i hi)
      have hap := ha.2.2.1
      have hsb0 : (rspOf m0 - BitVec.ofNat 64 S).toNat = R - S := toNat_sub_of hSR
      have hnw := ha.2.1
      unfold Apart at hap
      unfold NoWrap at hnw
      rw [hsb0] at hap
      rw [hscr, toNat_add (by omega)] at hs
      omega
  -- `buf`'s bytes are none of a byte mapped at the entry and not the runtime's.
  have hbne : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → ∀ i < N, buf + BitVec.ofNat 64 i ≠ q :=
    fun q hm ho i hi ↦ handed_ne hh (k01 _ hm) ho hi
  have hbufAp : ∀ (a : BitVec 64) (n : Nat), 0 < n →
      (∀ j < n, (m0.dmem.get? (a + BitVec.ofNat 64 j)).isSome ∧ ¬ σ.own (a + BitVec.ofNat 64 j)) →
      Apart buf N a n := fun a n hn h ↦
    apart_of_ne hN hn hh.2.1 fun i hi j hj ↦ hbne _ (h j hj).1 (h j hj).2 i hi
  have hAreaBuf : ∀ {a : BitVec 64} {n : Nat}, 0 < n → Area S σ X lines m0 a n → Apart buf N a n :=
    fun hn ha ↦ hbufAp _ _ hn fun j hj ↦ ⟨ha.1 j hj, (ha.2.2.2.2 j hj).1⟩
  have hbufArea : Area S' σ1 X lines m3 buf N := by
    refine ⟨fun i hi ↦ k23 _ (hh.1 i hi), hh.2.1, ?_, fun l hl i hi hin ↦ ?_, fun i hi ↦
      ⟨(hh.2.2 i hi).2.1, fun hs ↦ ?_⟩⟩
    · have hsbnw : NoWrap (rspOf m3 - BitVec.ofNat 64 S') (S' + 8) := by
        unfold NoWrap; rw [hsb3]; omega
      have := apart_of_ne (by omega) hN hsbnw fun i hi j hj he ↦ by
        have hq : scratchRet m0 S (rspOf m3 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) :=
          hstk3 _ (ProverX64V3Clmul.Mle.EqTabSer.inRange_add hsbnw hi)
        exact hbne _ (hsmap' _ hq) (hsown _ hq) j hj he.symm
      exact this
    · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
      have hgm := (hgot.1 l hl).1.1 i hi
      exact hbne _ hgm ((hgot.1 l hl).2.2 i hi) j hj he.symm
    · rw [hsh3] at hs
      exact hbne _ (hdisp0.mapped _ hs) (hdisp0.own _ hs).1 i hi rfl
  have hregs1 : reg m1 .r15 = reg m0 .rsi ∧ reg m1 .r14 = reg m0 .rdx ∧
      reg m1 .rbx = reg m0 .rdi ∧ reg m1 .rbp = BitVec.ofNat 64 r.length :=
    ⟨hm1.regs _ _ h151, hm1.regs _ _ h141, hm1.regs _ _ hbx1, (hm1.regs _ _ hbp1).trans hnS⟩
  have hshl : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m2 .rbp) =
      BitVec.ofNat 64 (2 ^ r.length) := by
    rw [hreg12 .rbp (by simp), hregs1.2.2.2, ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by omega)
      (by omega), Nat.one_mul]
  have hrdi3 : reg m3 .rdi = reg m0 .rsi :=
    (hm3.regs _ _ hdi3).trans ((hreg12 .r15 (by simp)).trans hregs1.1)
  have hrdx3 : reg m3 .rdx = buf := hm3.regs _ _ hdx3
  have hFP : FillTabPre rt S' Sc σ1 X lines r m3 := {
    rt := RtPre.of_frame_below hpre.rt F03 hrsp3' (by omega) fun _ h ↦ h.elim
    df := hm3.df.trans hdf2
    rsp16 := by rw [hrsp3, hF]; have := hpre.rsp16; omega
    hS := by unfold FillTab.stackFor FillTab.levelBytes; omega
    hSc := hSc
    rsi := (hm3.regs _ _ hsi3).trans ((hreg12 .r14 (by simp)).trans (hregs1.2.1.trans hpre.rdx))
    rcx := (hm3.regs _ _ hcx3).trans hshl
    rAt := fun i hi ↦ by
      rw [hrdi3]
      exact eAt_of_agree (hpre.rAt i hi) fun t ht ↦ by
        rw [ProverX64V3Clmul.Mle.FillDbl.addr_ofNat_add]
        exact areaKeep hpre.rA _ (by omega)
    rA := hrdi3 ▸ hArea hpre.rA
    out := hrdx3 ▸ hbufArea
    apOR := fun hl ↦ by rw [hrdx3, hrdi3]; exact hAreaBuf (by omega) hpre.rA
    one := hpre.one.of_agree fun i hi ↦ areaKeep hpre.oneA i hi
    oneA := hArea hpre.oneA
    s32 := hpre.s32.of_agree fun i hi ↦ areaKeep hpre.s32A i hi
    s32Al := hpre.s32Al
    s32A := hArea hpre.s32A
    s16 := hpre.s16.of_agree fun i hi ↦ areaKeep hpre.s16A i hi
    s16Al := hpre.s16Al
    s16A := hArea hpre.s16A
    apOConst := by
      rw [hrdx3]
      exact ⟨hAreaBuf (by omega) hpre.oneA, hAreaBuf (by omega) hpre.s32A,
        hAreaBuf (by omega) hpre.s16A⟩
    disp := hdisp3
    stack := fun q hq hs ↦ hpre.stack q (hstk3 q hq) ((hsh3 q).mp hs) }
  refine call_leafS hpc3 (hfill S' σ1 lines r) hFP (fun st4 hpc4 hrsp4 hpost4 ↦ ?_)
    fun st h ↦ .done _ (.inr h)
  sorry

end

end ProverX64V3Clmul.Mle.EqTab
