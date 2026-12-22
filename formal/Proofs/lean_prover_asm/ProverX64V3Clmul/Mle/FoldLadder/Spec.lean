module

public import ProverX64V3Clmul.Mle.FoldLadder.Entry

/-!
# `fold_ladder` on x86v3clmul meets its contract

**`fold_ladder_spec`**: placed anywhere, with the runtime's `free` meeting its contract, rustc's
`primitives::multilinear::fold_ladder` returns as `FoldPost` says, or stops (`panic_bounds_check`
on an empty table).

- `pairs_spec`, `coords_spec`: the loops, by `pair_step`, `head_step` and `next_step`, to `End`.
- `end_spec`: from `End`, an empty table panics (`wTest`); else `tail_spec`.
- `tail_spec`: the tail (`wTail`) copies the table's entry 0 to the result, restores the pushed
  registers and tail-calls `free` on the buffer, which returns to the caller. The run's effect up to
  `free`'s entry is a `Frame` by hand: the frame's words written, the table and the result given.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Field.MultilinearFoldLadder ProverX64V3Clmul.Pool ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverAsm.FieldE (F192 pair)
open ProverAsm.Mle (Buf foldLadder ladderPass)

@[expose] public section

/-- The run's end: back at the caller with `FoldPost`, or at a stop entry. -/
def Done [Kraken.Labels] (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    FoldPost c.rt c.S c.σ c.buf c.n c.cs c.ps c.m0 st.data) ∨ AtStop st

end

public section

variable [Host] {k : Nat} {c : Call} {m1 : MachineData}

/-- **The pairs**, from pair `i` on: the coordinate's pass, then `Next`. -/
theorem pairs_spec (hp : Placed code k) (hdk : DfKept) (C : Ctx c m1) {j : Nat}
    (hj : j < c.ps.length) {t : Buf E} {h : Nat} :
    ∀ e i (st : MachineState), h - i = e → Pair k c m1 j t h i st →
      Eventually (step1 Host.exe) (Next k c m1 j (ladderPass (c.ps[j]'hj) h t) h) st := by
  intro e
  induction e with
  | zero => intro i st he P; have := P.hi; omega
  | succ e ih =>
    intro i st he P
    refine Eventually.bind (pair_step hp hdk C P) fun st' h' ↦ ?_
    rcases h' with ⟨-, P'⟩ | ⟨-, N⟩
    · exact ih (i + 1) st' (by omega) P'
    · exact .done _ N

/-- **The coordinates**, from coordinate `j` on, then `End`. -/
theorem coords_spec (hp : Placed code k) (hdk : DfKept) (C : Ctx c m1) :
    ∀ e j (t : Buf E) L (st : MachineState), c.ps.length - j = e → Head k c m1 j t L st →
      Eventually (step1 Host.exe) (fun st' ↦ ∃ t', End k c m1 t' st') st := by
  intro e
  induction e with
  | zero => intro j t L st he H; have := H.hj; omega
  | succ e ih =>
    intro j t L st he H
    have hj := H.hj
    have hnext : ∀ st' t' L', Next k c m1 j t' L' st' →
        Eventually (step1 Host.exe) (fun st' ↦ ∃ t', End k c m1 t' st') st' := fun st' t' L' N ↦
      Eventually.bind (next_step hp hdk C N) fun st'' h'' ↦ h''.elim
        (fun H' ↦ ih (j + 1) t' L' st'' (by omega) H') (fun E ↦ .done _ ⟨t', E⟩)
    refine Eventually.bind (head_step hp hdk C H) fun st' h' ↦ ?_
    rcases h' with ⟨-, N⟩ | P
    · exact hnext st' t 0 N
    · exact Eventually.bind (pairs_spec hp hdk C hj _ 0 st' rfl P) fun st'' N ↦ hnext st'' _ _ N

omit [Host] in
/-- Every callee-saved register is one of the pushed ones. -/
theorem savedAt_cover : ∀ r, calleeSaved r = true → ∃ o, (r, o) ∈ savedAt := by
  intro r hr
  cases r <;> simp_all [calleeSaved, savedAt]

omit [Host] in
/-- A byte of a range none of whose bytes the runtime owns is not the runtime's. -/
theorem not_own_of_range {own : BitVec 64 → Prop} {b p : BitVec 64} {n : Nat}
    (h : ∀ i < n, ¬ own (b + BitVec.ofNat 64 i)) (hp : InRange b n p) : ¬ own p := by
  have := h _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- **The tail** (`wTail`, from 105), the table not empty: entry 0 copied to the result, the pushed
registers restored, and the tail call of `free` on the buffer, which returns to the caller. -/
theorem tail_spec (hfree : FreeSpec c.rt c.S) (hp : Placed code k) (hdk : DfKept) (C : Ctx c m1)
    {t : Buf E} {st st1 : MachineState} (E : End k c m1 t st) (h0 : 0 < c.len)
    (hpc1 : st1.pc = Host.addrOf (k + 105)) (hd1 : st1.data.dmem = st.data.dmem)
    (hrsp1 : rspOf st1.data = rspOf c.m0 - 72#64) (hdf1 : st1.data.df = false) :
    Eventually (step1 Host.exe) (Done c) st1 := by
  have V := C.V
  have hT := C.T
  have htop := C.top
  have hstk := C.stk
  have hfw := C.fw_toNat
  obtain ⟨hl, hn, hcap, hbm, hbnw⟩ := C.live h0
  obtain ⟨-, hgnw, hgs, hga⟩ := V.got.1 "free" (List.mem_singleton_self _)
  have hst80 : StackOk c.m0 80 := StackOk.mono V.pre.1 (by omega)
  have hk1 : Kept c.m0.dmem st1.data.dmem := fun a h ↦ by rw [hd1]; exact E.kept a (C.kept a h)
  -- Memory at 105 the loops do not write, the frame's words.
  have hoff : ∀ {a}, Off c a → st1.data.dmem.get? a = c.m0.dmem.get? a := fun ha ↦ by
    rw [hd1]; exact E.toFrm.get_off C ha
  have hframe : ∀ {o : Nat}, o + 8 ≤ 88 → ∀ {w : BitVec 64},
      KeccakF.WordAt m1.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 o) w →
      KeccakF.WordAt st1.data.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 o) w := fun ho _ h ↦ by
    rw [hd1]; exact E.toFrm.frame_word C ho h
  have hhdr : ∀ {o : Nat}, o + 8 ≤ 24 → ∀ {w : BitVec 64},
      KeccakF.WordAt c.m0.dmem (reg c.m0 .rsi + BitVec.ofNat 64 o) w →
      KeccakF.WordAt st1.data.dmem (reg c.m0 .rsi + BitVec.ofNat 64 o) w := fun ho _ h ↦
    Runtime.BytesAt.of_same h fun j hj ↦ by
      simp only [List.length_map, List.length_range] at hj
      rw [addr_add]
      exact hoff (C.off_hdr (by omega))
  -- The tail's environment: the frame, the vector, the table's entry 0, the result, the GOT slot.
  let env : Env := Env.ofMachine st1.data [(stackBelow c.m0 80, 88), (reg c.m0 .rsi, 24),
    (c.buf, 24), (reg c.m0 .rdi, 24), (gotAddr "free", 8)]
  have hwf : env.WF := by
    have hfa : ∀ {a : BitVec 64} {n : Nat},
        Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + 80)) (c.S + 88) →
        Apart (stackBelow c.m0 80) 88 a n := fun h ↦ Ctx.frame_apart (c := c) hT h
    have hb24 : NoWrap c.buf 24 := by unfold NoWrap at hbnw ⊢; omega
    refine Env.wf_of ⟨⟨fun j hj ↦ hk1 _ (hst80.2.2 j hj), Calib.frame_noWrap hst80⟩,
      ⟨fun j hj ↦ hk1 _ (V.hdr j hj), V.hdrNW⟩, ⟨fun j hj ↦ hk1 _ (hbm j (by omega)), hb24⟩,
      ⟨fun j hj ↦ hk1 _ (V.out j hj), V.outNW⟩,
      ⟨fun j hj ↦ hk1 _ (V.got.mapped (List.mem_singleton_self _) j hj), hgnw⟩, trivial⟩ ?_
    simp only [env, Env.ofMachine, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true]
    have hgh := hga (reg c.m0 .rsi, 24) (by simp)
    have hgo := hga (reg c.m0 .rdi, 24) (by simp)
    have hgb := hga (c.buf, c.n) (by simp)
    exact ⟨⟨hfa V.hdrStack, hfa (apart_shrink V.bufStack (by omega)), hfa V.outStack, hfa hgs⟩,
      ⟨KeccakGkr.apart_symm (apart_shrink V.bufHdr (by omega)), KeccakGkr.apart_symm V.outHdr,
        KeccakGkr.apart_symm hgh⟩,
      ⟨apart_shrink (KeccakGkr.apart_symm V.outBuf) (by omega),
        apart_shrink (KeccakGkr.apart_symm hgb) (by omega)⟩, KeccakGkr.apart_symm hgo⟩
  have hbuf : env.load 1 8 8 = c.buf := KeccakF.load_of_wordAt (hhdr (by omega) V.wbuf)
  have hm : Match env tailS st1.data := by
    apply Match.withKnownBytes
    · refine match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
        ⟨?_, ?_, ?_, (BitVec.add_zero _).symm, trivial⟩
      · show rspOf st1.data = stackBelow c.m0 80 + BitVec.ofInt 64 8
        rw [hrsp1, frame8]
      · exact (KeccakF.load_of_wordAt (hframe (o := 16) (by omega) C.w16)).trans
          (BitVec.add_zero _).symm
      · exact hbuf.trans (BitVec.add_zero _).symm
      · exact (KeccakF.load_of_wordAt (hframe (o := 24) (by omega) C.w24)).trans
          (BitVec.add_zero _).symm
    · intro j hj
      simp only [env, Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      rw [hoff (C.off_got hj)]
      exact V.got.byte (List.mem_singleton_self _) hj
  refine Eventually.bind (walk_df hp hdk wTail hwf.toWFRo (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc1 hm) fun st2 ⟨lf, hlf, hh, hdf2⟩ ↦ ?_
  have hcapL : env.load 1 0 8 = c.cap := KeccakF.load_of_wordAt (hhdr (by omega) V.wcap)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl <;> obtain ⟨hm2, hc, hpc2⟩ := hh <;>
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hcapL, and_true] at hc
  · -- A zero capacity: never, the table not empty.
    exact absurd (eq_of_beq hc) hcap
  -- The tail call of `free`.
  obtain ⟨hcopy, hwithin, hrsp2, hrdi2, hsv2⟩ := tail_free
  have ersp : rspOf st2.data = rspOf c.m0 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp2]
    show stackBelow c.m0 80 + BitVec.ofInt 64 80 = _
    rw [show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl, stackBelow, BitVec.sub_add_cancel]
  have erdi : reg st2.data .rdi = c.buf := (hm2.regs .rdi _ hrdi2).trans hbuf
  have esaved : ∀ q ∈ savedAt, st2.data.regs.get64 q.1 = c.m0.regs.get64 q.1 := fun q hq ↦ by
    rw [hm2.regs _ _ (hsv2 q hq)]
    have hq2 : q.2 + 8 ≤ 88 := by
      simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact KeccakF.load_of_wordAt (hframe hq2 (C.words q hq))
  -- The result: the table's entry 0.
  have hE0 : EAt env.mem0 (env.base 2 + BitVec.ofNat 64 0) (t 0) := by
    show EAt st1.data.dmem (c.buf + BitVec.ofNat 64 (24 * 0)) (t 0)
    rw [hd1]
    exact E.tab 0 h0
  have hres : EAt st2.data.dmem (reg c.m0 .rdi) (t 0) := by
    have h := eAt_of_writes hm2 (r := 3) rfl hcopy
    obtain ⟨e0, e1, e2⟩ := EAt.loadsAt hE0
    simp only [copyLimb, Sym.eval] at h
    rwa [Nat.mul_zero, Nat.mul_one, e0, show 8 * 2 = 0 + 16 from rfl, e2,
      show (8 : Nat) = 0 + 8 from rfl, e1, ProverAsm.Mle.F192.toE_ofE] at h
  -- Memory at `free`'s entry: the frame's words, the table and the result written.
  have hsame2 : ∀ a, ¬ InRange (reg c.m0 .rdi) 24 a → st2.data.dmem.get? a = st1.data.dmem.get? a :=
    fun a ha ↦ hm2.get?_mem0_ro hwf.toWFRo (not_written rfl V.outNW hwithin ha)
  have hso : ∀ a, ¬ InRange c.fw 64 a → ¬ InRange (reg c.m0 .rdi) 24 a →
      ¬ InRange c.buf (24 * c.len) a → st2.data.dmem.get? a = c.m0.dmem.get? a :=
    fun a h1 h2 h3 ↦ by rw [hsame2 a h2, hd1, E.same a h3, C.same a h1]
  have hk2 : Kept c.m0.dmem st2.data.dmem := fun a h ↦ hm2.kept_ro hwf.toWFRo a (hk1 a h)
  have hbufsub : ∀ {a}, InRange c.buf (24 * c.len) a → InRange c.buf c.n a := fun h ↦ by
    unfold NoWrap at hbnw
    rw [Runtime.inRange_iff (by omega)] at h
    rw [Runtime.inRange_iff hbnw]
    omega
  have hfwS : ∀ {a}, InRange c.fw 64 a → scratchRet c.m0 (c.S + 80) a := fun h ↦ by
    rw [KeccakGkr.inRange_num hfw (by omega)] at h
    rw [KeccakGkr.scratchRet_iff (by omega) htop]
    omega
  have hstkNW : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 80)) (c.S + 88) := by
    unfold NoWrap; rw [hstk]; omega
  have hgS : ∀ {a}, (InRange (reg c.m0 .rdi) 24 a ∨ InRange c.buf c.n a) →
      ¬ scratchRet c.m0 (c.S + 80) a := fun h ↦ by
    unfold scratchRet
    rcases h with h | h
    · exact KeccakGkr.not_inRange_of_apart' V.outNW hstkNW V.outStack h
    · exact KeccakGkr.not_inRange_of_apart' hbnw hstkNW V.bufStack h
  have hf : KeccakGkr.Frame c.rt c.σ c.σ (InRange c.fw 64)
      (fun a ↦ InRange (reg c.m0 .rdi) 24 a ∨ InRange c.buf c.n a) c.m0 st2.data := by
    have hown : ∀ {a}, c.σ.own a → st2.data.dmem.get? a = c.m0.dmem.get? a := fun {a} ho ↦
      hso a (fun h ↦ V.pre.2.2.2.1 a (hfwS h) ho) (fun h ↦ not_own_of_range V.outOwn h ho)
        (fun h ↦ not_own_of_range (V.pre.2.2.1.1 _ hl) (hbufsub h) ho)
    refine ⟨hk2, c.rt.inv_frame c.σ _ _ V.pre.2.1 fun _ ho ↦ hown ho,
      LiveApart.of_kept V.pre.2.2.1 hk2,
      fun a ha ↦ hso a (fun h ↦ ha (.inr (.inl h))) (fun h ↦ ha (.inr (.inr (.inl (.inl h)))))
        (fun h ↦ ha (.inr (.inr (.inl (.inr (hbufsub h)))))), fun _ h ↦ .inl h,
      GotSlots.of_sameOutside V.pre.2.2.2.2.1 (W := fun a ↦ InRange c.fw 64 a ∨
          InRange (reg c.m0 .rdi) 24 a ∨ InRange c.buf (24 * c.len) a)
        (fun a ha ↦ hso a (fun h ↦ ha (.inl h)) (fun h ↦ ha (.inr (.inl h)))
          (fun h ↦ ha (.inr (.inr h))))
        fun l hs i hi h ↦ ?_⟩
    rcases h with h | h | h
    · exact V.pre.2.2.2.2.2 l hs i hi (hfwS h)
    · exact V.outGot l hs i hi h
    · exact V.pre.2.2.2.2.1.2.1 _ hl l hs i hi (hbufsub h)
  have hpre : RtPre c.rt c.S c.σ st2.data :=
    KeccakGkr.RtPre.of_frame V.pre hf ersp (by omega) fun _ h ↦ hgS h
  have hdf2' : st2.data.df = false := hdf2.trans hdf1
  refine KeccakGkr.free_call (n := c.n) hfree hpc2 hpre hdf2' (by rw [erdi]; exact hl)
    fun st3 σ' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 ↦ .done _ (.inl ⟨?_, by rw [hrsp3, ersp], ?_, σ',
      KeccakGkr.RtPost.of_frame (fun r hr ↦ (hsv3.1 r hr).trans (by
        obtain ⟨o, ho⟩ := savedAt_cover r hr
        exact esaved _ ho)) ((hf.trans hf3).mono (fun _ h ↦ h) fun a h ↦ ?_) fun a h ↦ ?_,
      by rw [hl3, erdi], hdf3⟩)
  · -- Back at the caller: the return address is the entry's.
    rw [hpc3]
    refine retOf_congr ersp fun j hj ↦ hso _ (C.off_ret hj).1 (fun h ↦ ?_) (C.off_ret hj).2
    have ha : (rspOf c.m0 + BitVec.ofNat 64 j).toNat = (rspOf c.m0).toNat + j :=
      Sym.toNat_add_ofNat _ _ (by omega)
    have hs := V.outStack
    have hnw := V.outNW
    unfold Apart at hs
    unfold NoWrap at hnw
    rw [hstk] at hs
    rw [Runtime.inRange_iff hnw, ha] at h
    omega
  · -- The result, which `free` does not write.
    rw [show foldLadder (curBuf c.cs) c.cs.length c.ps = t 0 from E.model]
    refine EAt.of_agree hres fun j hj ↦ hf3.get_eq (V.outOwn j hj) (fun h ↦ ?_) (fun h ↦ ?_)
      (hk2 _ (V.out j hj))
    · rw [KeccakGkr.scratch_iff (by rw [ersp]; omega), ersp] at h
      have hs := V.outStack
      unfold Apart at hs
      rw [hstk] at hs
      rw [Sym.toNat_add_ofNat _ _ (by have := V.outNW; unfold NoWrap at this; omega)] at h
      omega
    · rw [erdi] at h
      exact notIn_of_apart V.outNW hbnw V.outBuf hj h
  · rcases h with h | h
    · exact h
    · rw [erdi] at h
      exact .inr h
  · rcases h with h | h
    · rw [KeccakGkr.inRange_num hfw (by omega)] at h
      rw [KeccakGkr.scratch_iff (by omega)]
      omega
    · rw [KeccakGkr.scratch_iff (by rw [ersp]; omega), ersp] at h
      rw [KeccakGkr.scratch_iff (by omega)]
      omega

/-- **The end**: an empty table panics; else entry 0 to the result, and the tail call of `free`. -/
theorem end_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec c.rt c.S) (C : Ctx c m1)
    {t : Buf E} {st : MachineState} (E : End k c m1 t st) :
    Eventually (step1 Host.exe) (Done c) st := by
  have hst80 : StackOk c.m0 80 := StackOk.mono C.V.pre.1 (by have := C.T; omega)
  have hk : Kept c.m0.dmem st.data.dmem := fun a h ↦ E.kept a (C.kept a h)
  -- The test's environment: the frame, the panic's return address after its call.
  let env : Env := Env.ofMachine st.data [(stackBelow c.m0 80, 88)] (fun _ ↦ 0)
    (Host.addrOf (k + 142)).toBitVec
  have hwf : env.WF :=
    Env.wf_of ⟨⟨fun j hj ↦ hk _ (hst80.2.2 j hj), Calib.frame_noWrap hst80⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm : Match env testS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨E.rsp.trans frame8.symm, trivial⟩ trivial trivial trivial
  refine Eventually.bind (walk_df hp hdk wTest hwf.toWFRo (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> first | rfl | trivial) E.pc hm) fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh
  · -- An empty table: `panic_bounds_check`.
    exact .done _ (.inr ⟨_, by simp [stopEntries], hpc1.1⟩)
  · -- On to the tail.
    have hr : env.regs .rsi = BitVec.ofNat 64 c.len := E.rsi.trans C.lenBV_eq
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64,
      BitVec.and_self, hr, and_true] at hc
    rw [ofNat_eq_zero (by have := C.len_lt; omega)] at hc
    obtain ⟨hrsp, hmem⟩ := test105
    exact tail_spec hfree hp hdk C E (Nat.pos_of_ne_zero (of_decide_eq_false hc)) hpc1
      (hm1.dmem_eq hwf hmem) ((hm1.regs .rsp _ hrsp).trans (E.rsp ▸ frame8))
      (hdf1.trans E.df)

/-- **`fold_ladder` meets its contract**, the runtime's `free` meeting its. -/
theorem fold_ladder_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S : Nat}
    (hfree : FreeSpec rt S) : FoldSpec rt S := by
  intro σ cap buf lenBV n cs ps m0 hpre
  let c : Call := ⟨rt, S, σ, cap, buf, lenBV, n, cs, ps, m0⟩
  rw [hp.label entry_at, show entryOffset = 0 from rfl, Nat.add_zero]
  refine Eventually.bind (entry_spec hp hdk (c := c) hpre) fun st ⟨m1, C, h⟩ ↦ ?_
  rcases h with H | E
  · exact Eventually.bind (coords_spec hp hdk C _ 0 _ _ st rfl H) fun st' ⟨t', E⟩ ↦
      end_spec hp hdk hfree C E
  · exact end_spec hp hdk hfree C E

end

end ProverX64V3Clmul.Mle.FoldLadder
