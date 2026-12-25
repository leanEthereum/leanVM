module

public import ProverX64V3Clmul.Ntt.Transform.ValHead

/-!
# `transform`'s phase memory across `__tls_get_addr`

`pm_tls`: the phase-memory part `Call.pm` meets what the calls of `__tls_get_addr` need of it (`PMTls`). At each
call, RSP the frame's base, the dispatches' facts give the runtime's precondition (`Call.DoneAt.rtPre`) and its
ownership bound, and the read-only bytes the dispatches read give `IN_TASK`'s `tls_index` (`Call.TlsOk`). The
call's return writes only what the runtime owns, the stack below `transform`'s frame and what was not data
memory, so it keeps the dispatches' facts and the job's heap (`Call.DoneAt.tls`) and every byte the runtime could
not change at the entry and off `transform`'s stack (`Call.DoneAt.tls_same`): the window, the message, `IN_TASK`
and the read-only bytes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Model.Ntt (Buf)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a call of `__tls_get_addr` needs at `d`**, for the memory `Q` after it (`PMTls`'s body): the runtime's
precondition for some `σ`, which owns only what the entry's did, what was not data memory then or a worker's
scratch line; `IN_TASK`'s `tls_index`'s offset word `0`; and `Q` after any return from `σ` that keeps the live
blocks. -/
def Call.TlsOk (c : Call) (Q : MachineData → Prop) (d : MachineData) : Prop :=
  ∃ σ, RtPre c.rt (c.S - fsz) σ d ∧
    (∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p ∨ InRegions (c.sc.blocks c.T) p) ∧
    WordAt d.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    ∀ σ' d', RtPost c.rt (c.S - fsz) σ σ' (fun _ ↦ False) d d' → σ'.live = σ.live → Q d'

theorem Call.TlsOk.mono {c : Call} {Q Q' : MachineData → Prop} {d : MachineData} (h : c.TlsOk Q d)
    (hQ : ∀ d', Q d' → Q' d') : c.TlsOk Q' d :=
  let ⟨σ, h1, h2, h3, h4⟩ := h
  ⟨σ, h1, h2, h3, fun σ' d' hp hl ↦ hQ d' (h4 σ' d' hp hl)⟩

end

section
variable [Host] {c : Call} {bs : List Nat} {σc σ' : RtState} {lines : Nat → BitVec 64 × Nat} {d d' : MachineData}

/-- The stack below `transform`'s frame, at a call from the frame's base, starts where `transform`'s does. -/
theorem Pre.frame_base (h : Pre c) :
    rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 (c.S - fsz) = rspOf c.m0 - BitVec.ofNat 64 c.S := by
  obtain ⟨-, -, hRt, -⟩ := h.pre
  have hS := h.stack
  have hS0 := hRt.1.1
  have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have e2 : (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 (c.S - fsz)).toNat =
      (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat - (c.S - fsz) :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [e1]; omega)
  have e3 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat hS0
  apply BitVec.eq_of_toNat_eq
  rw [e2, e1, e3]
  omega

/-- A byte of the stack below `transform`'s frame and its return address, at a call from the frame's base, is
`transform`'s stack. -/
theorem Pre.below_frame (h : Pre c) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {q : BitVec 64}
    (hq : scratchRet d (c.S - fsz) q) : scratchRet c.m0 c.S q := by
  unfold scratchRet InRange at hq ⊢
  rw [hr, h.frame_base] at hq
  omega

/-- A byte of the stack below `transform`'s frame, at a call from the frame's base, is `transform`'s stack. -/
theorem Pre.below_frame' (h : Pre c) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {q : BitVec 64}
    (hq : scratch d (c.S - fsz) q) : scratch c.m0 c.S q := by
  unfold scratch InRange at hq ⊢
  rw [hr, h.frame_base] at hq
  omega

/-- **The runtime's precondition at a call from the frame's base**, after the dispatches so far. -/
theorem Call.DoneAt.rtPre (h : Pre c) (hd : c.DoneAt bs σc lines d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) : RtPre c.rt (c.S - fsz) σc d := by
  have ⟨_, hD, _, _, hK⟩ := hd
  obtain ⟨-, -, hRt, -⟩ := h.pre
  have hS := h.stack
  have hS0 := hRt.1.1
  have hS8 := hRt.1.2.1
  have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, hD.1.1, hD.1.2.1, fun p hp ho ↦ ?_, hD.1.2.2,
    fun l hl i hi hp ↦ hRt.2.2.2.2.2 l hl i hi (h.below_frame hr hp)⟩
  · rw [hr, e1]
    omega
  · rw [hr, e1]
    omega
  · rw [hr, h.frame_base]
    intro i hi
    exact hK _ (hRt.1.2.2 i (by omega))
  · have hs := h.safe_stack (h.below_frame hr hp)
    rcases hd.rtMem (.inl ho) with h1 | h1 | ⟨i, hi, h1⟩
    · exact hs.own h1
    · exact absurd hs.mapped (by rw [Option.isNone_iff_eq_none.mp h1]; decide)
    · exact hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- **A byte across `__tls_get_addr`**, from a call at the frame's base after the dispatches so far: one the
runtime could not change at the entry, off `transform`'s stack, keeps its value. -/
theorem Call.DoneAt.tls_same (h : Pre c) (hd : c.DoneAt bs σc lines d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz)
    (hpost : RtPost c.rt (c.S - fsz) σc σ' (fun _ ↦ False) d d') {q : BitVec 64}
    (hq : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q) (hs : ¬ scratchRet c.m0 c.S q) :
    d'.dmem.get? q = d.dmem.get? q :=
  hpost.2.2.2.1 q fun hw ↦ by
    rcases hw with hw | hw | hw | hw
    · exact hq (hd.rtMem (.inl hw))
    · exact hs (h.below_frame hr (scratch_ret hw))
    · exact hw
    · exact hq (hd.rtMem (.inr (.inl hw)))

/-- **Across `__tls_get_addr`**, from a call at the frame's base: the dispatches' facts and the job's heap, at
the runtime the call leaves, which keeps the live blocks. -/
theorem Call.DoneAt.tls (h : Pre c) (hd : c.DoneAt bs σc lines d) (hJH : c.HeapAt σc lines d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz)
    (hpost : RtPost c.rt (c.S - fsz) σc σ' (fun _ ↦ False) d d') (hlive : σ'.live = σc.live) :
    c.DoneAt bs σ' lines d' ∧ c.HeapAt σ' lines d' := by
  have hD := hd.choose_spec.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hIDP, -⟩ := h.pre
  have hk : Kept d.dmem d'.dmem := hpost.1.2
  -- a byte the pool reads: none the runtime owns at the call, off the stack below the frame
  have hag : ∀ q, PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem q → (d.dmem.get? q).isSome →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hm ↦ hpost.2.2.2.1 q fun hw ↦ by
    rcases PoolReads.cases hq with hdr | ⟨i, hi, hin⟩
    · obtain ⟨hm0, hst, hown, -, hscr⟩ := h.reads_off (hdr.imp_left (hD.2.2.2.1 q))
      have nrt : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
        rintro (h1 | h1 | ⟨j, hj, h1⟩)
        · exact hown h1
        · exact not_isNone_of_isSome hm0 h1
        · exact hscr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
            List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
      rcases hw with hw | hw | hw | hw
      · exact nrt (hd.rtMem (.inl hw))
      · exact hst (h.below_frame hr (scratch_ret hw))
      · exact hw
      · exact not_isNone_of_isSome hm hw
    · have hsc : InRegions (c.sc.regions c.T) q :=
        ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hin⟩
      have hTls : TlsScratch σc c.T c.sc.tbs c.sc.off lines d.dmem := hD.2.2.1.2.2.2.1
      rcases hw with hw | hw | hw | hw
      · exact ((hTls i hi).2.2.2 q hin).1 hw
      · exact hIDP.2.1 q hsc (h.below_frame hr (scratch_ret hw))
      · exact hw
      · exact not_isNone_of_isSome hm hw
  have hD2 : DispatchRt c.rt σc σ' c.pool c.wp c.cell c.T ⟨c.sc.tbs, c.sc.off, lines⟩ [] lines d d' :=
    DispatchRt.of_agree ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩ hD.2.2.1 hk hag hlive
      fun q hq ↦ (hpost.2.2.2.2.1 q hq).imp_right fun h1 ↦ h1.elim id False.elim
  refine hd.step h hJH hD2 hk (fun q hs _ _ _ hrt ↦ hpost.2.2.2.1 q fun hw ↦ ?_) fun b hb hn ↦ ?_
  · rcases hw with hw | hw | hw | hw
    · exact hrt (.inl hw)
    · exact hs (h.below_frame' hr hw)
    · exact hw
    · exact hrt (.inr (.inl hw))
  · rw [hlive] at hb
    exact hn.elim (fun h1 ↦ absurd hb h1) .inr

/-- A safe byte is none the runtime could change at the entry. -/
theorem Call.ArgSafe.rt0 {q : BitVec 64} (hs : c.ArgSafe q) : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact hs.own h1
  · exact not_isNone_of_isSome hs.mapped h1
  · exact hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- The dispatcher's `IN_TASK` byte is none the runtime could change at the entry, off `transform`'s stack. -/
theorem Pre.it_rt (h : Pre c) : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem c.itA ∧ ¬ scratchRet c.m0 c.S c.itA := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, hIDP, -, -, -, hSA, -⟩ := h.pre
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hst, hown, -, hscr, -⟩ := h.rs_off hR hSP hSA mI (ProverX64V3Clmul.DispKit.inRange_self _)
  have hm : (c.m0.dmem.get? c.itA).isSome := by rw [get_of_wordAt_one hIDP.2.2.2.2]; rfl
  refine ⟨?_, hst⟩
  rintro (h1 | h1 | ⟨i, hi, h1⟩)
  · exact hown h1
  · exact not_isNone_of_isSome hm h1
  · exact hscr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

/-- **A call of `__tls_get_addr` from the frame's base** after the dispatches so far, the read-only bytes the
dispatches read as at the entry: what it needs, for any memory `Q` that the dispatches' facts and the job's heap
at the runtime it leaves give, in memory that keeps every byte the runtime could not change at the entry and off
`transform`'s stack. -/
theorem Call.DoneAt.tlsOk (h : Pre c) (hd : c.DoneAt bs σc lines d) (hJH : c.HeapAt σc lines d)
    (hro : c.RoAt d.dmem) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {Q : MachineData → Prop}
    (hQ : ∀ σ' d', c.DoneAt bs σ' lines d' → c.HeapAt σ' lines d' →
      (∀ q, ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q → ¬ scratchRet c.m0 c.S q → d'.dmem.get? q = d.dmem.get? q) →
      Q d') : c.TlsOk Q d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hIDP, -⟩ := h.pre
  have hD := hd.choose_spec.1
  refine ⟨σc, hd.rtPre h hr, fun p hp ↦ hD.2.2.2.2.2.2 p hp, ?_, fun σ' d' hpost hlive ↦ ?_⟩
  · refine hIDP.2.2.2.1.of_agree fun i hi ↦ ?_
    refine hro _ ⟨_, List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), ?_⟩
    show ((addrOf inTaskTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) - addrOf inTaskTlsIndexLabel).toNat < 16
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  · obtain ⟨hD', hH'⟩ := hd.tls h hJH hr hpost hlive
    exact hQ σ' d' hD' hH' fun q hq hs ↦ hd.tls_same h hr hpost hq hs

/-- **Between two dispatches**, a call of `__tls_get_addr` from the frame's base: what it needs, the window
holding `f` after it. -/
theorem Call.Mid.tlsOk (h : Pre c) {f : Buf} (hm : c.Mid f d) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) :
    c.TlsOk (fun d' ↦ c.Mid f d' ∧ ∀ q, c.ArgSafe q → d'.dmem.get? q = d.dmem.get? q) d := by
  obtain ⟨σc, lines, hD, hH, hit, hw, hro⟩ := hm
  refine hD.tlsOk h hH hro hr fun σ' d' hD' hH' hsame ↦ ⟨⟨σ', lines, hD', hH', ?_, ?_, ?_⟩, fun q hq ↦
    hsame q hq.rt0 fun h1 ↦ hq.stk h1⟩
  · refine hit.of_agree fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [show c.itA + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _]
    exact hsame _ h.it_rt.1 h.it_rt.2
  · exact hw.congr fun q hq ↦ hsame q (h.argSafe (.inl hq)).rt0 (h.argSafe (.inl hq)).stk
  · exact fun q hq ↦ (hsame q (h.argSafe_ro hq).1.rt0 (h.argSafe_ro hq).1.stk).trans (hro q hq)

/-- **At a return**, a call of `__tls_get_addr` from the frame's base, the read-only bytes the dispatches read as at
the entry: what it needs, the return's facts after it. -/
theorem Call.Ends.tlsOk (h : Pre c) (he : c.Ends d) (hro : c.RoAt d.dmem)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) : c.TlsOk (fun d' ↦ c.Ends d' ∧ c.RoAt d'.dmem) d := by
  obtain ⟨bs, σc, lines, hD, hH, hB, hw, hit⟩ := he
  refine hD.tlsOk h hH hro hr fun σ' d' hD' hH' hsame ↦ ⟨⟨bs, σ', lines, hD', hH', hB, ?_, ?_⟩, ?_⟩
  · exact hw.congr fun q hq ↦ hsame q (h.argSafe (.inl hq)).rt0 (h.argSafe (.inl hq)).stk
  · refine hit.of_agree fun i hi ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [show c.sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _]
    exact hsame _ h.it_rt.1 h.it_rt.2
  · exact fun q hq ↦ (hsame q (h.argSafe_ro hq).1.rt0 (h.argSafe_ro hq).1.stk).trans (hro q hq)

/-- **A phase's memory**, at a call of `__tls_get_addr` from the frame's base: what the call needs, the phase's
memory after it. -/
theorem Call.PhN.tlsOk (h : Pre c) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) :
    ∀ n, n ≤ 4 → c.PhN n d → c.TlsOk (c.PhN n) d
  | 0, _, ⟨⟨f, hm⟩, hg⟩ => (hm.tlsOk h hr).mono fun _ ⟨hm', hs⟩ ↦
      ⟨⟨f, hm'⟩, hg.congr (fun q hq ↦ hs q (h.argSafe (.inr hq))) fun q hq _ _ ↦ hs q hq⟩
  | 1, _, ⟨⟨f, hm⟩, hg⟩ => (hm.tlsOk h hr).mono fun _ ⟨hm', hs⟩ ↦
      ⟨⟨f, hm'⟩, hg.congr (fun q hq ↦ hs q (h.argSafe (.inr hq))) fun q hq _ _ ↦ hs q hq⟩
  | 2, _, ⟨⟨pool, f, z, hT, hm⟩, hg⟩ => (hm.tlsOk h hr).mono fun _ ⟨hm', hs⟩ ↦
      ⟨⟨pool, f, z, hT, hm'⟩, hg.congr (fun q hq ↦ hs q (h.argSafe (.inr hq))) fun q hq _ _ ↦ hs q hq⟩
  | 3, _, ⟨⟨pool, f, z, hT, hm⟩, ht⟩ => (hm.tlsOk h hr).mono fun _ ⟨hm', hs⟩ ↦
      ⟨⟨pool, f, z, hT, hm'⟩, ht.congr fun q hq _ _ ↦ hs q hq⟩
  | 4, _, ⟨h1, h2⟩ => by
    cases hf : c.plan.fusesRows
    · obtain ⟨pool, f, z, hT, hm⟩ := h2 hf
      exact (hm.tlsOk h hr).mono fun _ ⟨hm', _⟩ ↦
        ⟨fun h' ↦ absurd h' (by rw [hf]; decide), fun _ ↦ ⟨pool, f, z, hT, hm'⟩⟩
    · obtain ⟨he, hro⟩ := h1 hf
      exact (he.tlsOk h hro hr).mono fun _ h' ↦ ⟨fun _ ↦ h', fun h'' ↦ absurd h'' (by rw [hf]; decide)⟩

/-- **The phase-memory part meets what the calls of `__tls_get_addr` need of it**: each call is between two
cuts of one phase. -/
theorem pm_tls : PMTls c c.pm where
  tls := by
    rintro i j g d hij ⟨h, h17, h8, hP⟩ hr
    rw [h17] at hr
    have hph : Call.phase j = Call.phase i ∧ Call.phase i ≤ 4 := by
      simp only [tlsEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hn : i ∉ segCuts ∧ j ∉ segCuts := by
      simp only [tlsEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [c.memAt_eq hn.1] at hP
    obtain ⟨σ, h1, h2, h3, h4⟩ := Call.PhN.tlsOk h hr _ hph.2 hP
    refine ⟨σ, h1, h2, h3, fun g' σ' d' hg hpost hlive ↦ ⟨h, ?_, ?_, by
      rw [c.memAt_eq hn.2]; exact hph.1 ▸ h4 σ' d' hpost hlive⟩⟩
    · rw [hg 17 (by decide)]
      exact h17
    · rw [hg 8 (by decide)]
      exact h8

end

end

end ProverX64V3Clmul.Ntt.Transform
