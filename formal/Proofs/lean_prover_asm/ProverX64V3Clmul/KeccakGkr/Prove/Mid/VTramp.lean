module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampStep
public import ProverAsm.Heavy

/-!
# `AtInstance::value`'s trampoline meets the pool's contract (x86-64)

**`valueTrampSpec`**: `drain_into_slots`' claim closure for `AtInstance::value` (`vTramp`, the
pinned assembly's `.Lfunc_begin270`), placed in the program, meets `ValueTrampSpec`: on every
claim it writes `vEff` into its worker's accumulator, keeps the runtime (after `__tls_get_addr`,
through its procedure linkage table entry, on `WORKER_ID@TLSLD`) and keeps no heap, or panics.
`WORKER_ID`'s cell is the module's block `tb` plus the `tls_index`'s offset `dtp` plus
`WORKER_ID@DTPOFF`, and the callee's stack `S'` fits below the closure's frame.

- `steps`, `tasks`: the loops, by induction on the steps and the tasks left;
- `tv_steps`: the tasks' values XORed are the steps' products XORed;
- `slot_bytes`: the epilogue's accumulator words are `slotWrite`'s bytes;
- `epi`: the epilogue and the return, `ClaimPost`, `RtStep` and the (empty) heap.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1 (code)

public section

/-! ## The model's side -/

theorem qOf_ofQ (q : Nat → BitVec 64) {j : Nat} (hj : j < 6) : qOf (ofQ q) j = q j := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [ofQ, qOf, ProverAsm.FieldE.lane_pair_zero, ProverAsm.FieldE.lane_pair_one]

/-- **The tasks' values XORed are their steps' products XORed.** -/
theorem tv_steps (M : VModel) (a : F192Unreduced) (s : Nat) : ∀ n,
    fold uxor a ((List.range' s n).map M.tv) =
      fold uxor a ((List.range' (s * M.chunk) (n * M.chunk)).map
        fun t ↦ mulUnreduced (M.eqv t) (M.sumv t))
  | 0 => by simp [fold]
  | n + 1 => by
    have h1 : List.range' s (n + 1) = List.range' s n ++ [s + n] := by
      simp [List.range'_concat]
    have h2 : List.range' (s * M.chunk) ((n + 1) * M.chunk) =
        List.range' (s * M.chunk) (n * M.chunk) ++ List.range' ((s + n) * M.chunk) M.chunk := by
      rw [Nat.succ_mul, ← List.range'_append, Nat.one_mul, Nat.add_mul]
    rw [h1, h2, List.map_append, List.map_append, fold_append, fold_append, tv_steps M a s n,
      fold_eq commOp_uxor _ (List.map _ (List.range' ((s + n) * M.chunk) M.chunk))]
    rfl

variable [Host]

namespace Cx

variable {x : Cx} (hx : x.Ok) {k : Nat}
include hx

/-! ## The loops -/

/-- **A task's steps**: from step `t` of task `i`, to the next task, the epilogue or a panic. -/
theorem steps (hp : Placed code k) : ∀ n {i t : Nat} {g : Nat → BitVec 64} {st : MachineState},
    (i + 1) * x.M.chunk - t = n → At2 k x.m0 80 x.Out NoH c76 (PL x (L76 x i t)) g st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g',
      At2 k x.m0 80 x.Out NoH c60 (PL x (L60 x (i + 1))) g' st' ∨
      At2 k x.m0 80 x.Out NoH c125 (PL x (L125 x)) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i t g st hn hA
    have hlt := hA.p.2.2.2.2.1
    refine Eventually.bind (edge76 hx hp hA) fun st1 h1 ↦
      h1.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, hB⟩ ↦ ?_
    refine Eventually.bind (edge82 hx hp hB) fun st2 ⟨_, h2⟩ ↦ ?_
    rcases h2 with h2 | h2 | h2
    · exact ih ((i + 1) * x.M.chunk - (t + 1)) (by omega) rfl h2
    · exact .done _ (.inr ⟨_, .inl h2⟩)
    · exact .done _ (.inr ⟨_, .inr h2⟩)

/-- **The claim's tasks**: from task `i`'s start, to the epilogue or a panic. -/
theorem tasks (hp : Placed code k) : ∀ n {i : Nat} {g : Nat → BitVec 64} {st : MachineState},
    x.c.stop - i = n → At2 k x.m0 80 x.Out NoH c60 (PL x (L60 x i)) g st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g',
      At2 k x.m0 80 x.Out NoH c125 (PL x (L125 x)) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i g st hn hA
    have hlt := hA.p.2.2.1
    refine Eventually.bind (edge60 hx hp hA) fun st1 ⟨_, h1⟩ ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih (x.c.stop - (i + 1)) (by omega) rfl h1
    · refine Eventually.bind (steps hx hp _ rfl h1) fun st2 h2 ↦
        h2.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h2⟩ ↦ ?_
      rcases h2 with h2 | h2
      · exact ih (x.c.stop - (i + 1)) (by omega) rfl h2
      · exact .done _ (.inr ⟨_, h2⟩)
    · exact .done _ (.inr ⟨_, h1⟩)

/-! ## The epilogue -/

omit hx in
/-- **The accumulator's words, as `slotWrite` writes them**: a cut's accumulator words give its 56
bytes. -/
theorem slot_bytes {env : Env} {s : BitVec 64} (hb9 : env.base 9 = s)
    (hk : ∀ w ∈ accWords, ∀ i < w.n, env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval env) i)) :
    ∀ i < 56, env.mem0.get? (s + BitVec.ofNat 64 i) =
      some (slotBytes (env.vars 42).toNat (accOf env.vars) i) := by
  intro i hi
  subst hb9
  by_cases h8 : i < 8
  · have := hk ⟨9, 0, 8, .var 42⟩ (by simp [accWords]) i h8
    rw [Nat.zero_add] at this
    rw [this, slotBytes, ite_eq_left h8, Sym.byteOf, Nat.pow_mul]
    rfl
  · obtain ⟨j, b, hj, hb, rfl⟩ : ∃ j b, j < 6 ∧ b < 8 ∧ i = 8 + 8 * j + b :=
      ⟨(i - 8) / 8, (i - 8) % 8, by omega, by omega, by omega⟩
    have hw : (⟨9, 8 + 8 * j, 8, .var (accIdx j)⟩ : Write) ∈ accWords := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp [accWords, accIdx, accIx]
    have := hk _ hw b hb
    rw [this, slotBytes, ite_eq_right (by omega), show (8 + 8 * j + b - 8) / 8 = j by omega,
      show (8 + 8 * j + b - 8) % 8 = b by omega, accOf, qOf_ofQ _ hj, Sym.byteOf, Nat.pow_mul]
    rfl

/-- **The epilogue and the return**: the claim's effect `vEff` (the accumulator's bytes as
`slotWrite` writes them, memory elsewhere as at the entry outside the stack and the runtime's), the
callee-saved registers, the runtime's step from `σ` with the workers' scratches kept, no heap. -/
theorem epi (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 80 x.Out NoH c125 (PL x (L125 x)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧ ∃ σ' lines',
        ClaimPost x.S (vEffJ x.E x.M) Eq x.σ σ' x.M.T x.lines lines' x.c x.m0 st'.data ∧
        RtStep x.rt x.M.T x.tbs x.off x.σ x.lines σ' lines' x.m0 st'.data ∧
        JobHeap σ' x.M.T x.tbs x.off lines' (fun _ ↦ []) st'.data.dmem) st := by
  obtain ⟨⟨hv, -, hdf, hrt⟩, h42, hacc⟩ := hA.p
  obtain ⟨h0, h9, -⟩ := regs_loop hx (k := k) (c := c125) rfl hA.fixed hv (d := st.data)
  refine At2.walk hp hA w125 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨hpc', hrsp', hsv', hso'⟩ := hA.exit hm hpc (lim := []) ok_w125
  have hw : writesWithin w125.S0 [] = true := by
    have := ok_w125
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf hw p (by rintro ⟨q, hq, -⟩; cases hq)
  obtain ⟨σ', hrtσ, htls, hlive, hown, -⟩ :=
    hrt.frame (hm.kept_ro hA.wf) (W := fun _ ↦ False) (fun p _ ↦ hsame p) fun _ h ↦ h.elim
  have hdf' : st'.data.df = false := hm.df.trans hdf
  have hnew : ∀ p, ¬ NewLive x.σ σ' x.M.T x.lines x.lines p := fun p ⟨b, hb, hn, hnl, _⟩ ↦ by
    rw [hlive, List.nil_append] at hb
    rcases hn with h | ⟨i, hi, he⟩
    · exact h hb
    · exact hnl i hi he
  have hst := hx.st
  have h88 := S88 hx
  refine ⟨hpc', hrsp', σ', x.lines, ⟨⟨_, rfl, fun p hp ↦ ?_⟩, hsv', hdf'⟩,
    ⟨hrtσ, htls, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩),
      fun b hb _ ↦ by rw [hlive, List.nil_append]; exact hb,
      fun p hp ↦ (hown p hp).elim .inl fun h ↦ .inr (.inl h),
      fun b hb hn ↦ absurd (by rw [hlive, List.nil_append] at hb; exact hb) hn⟩,
    fun b hb ↦ by cases hb⟩
  have hns : ¬ scratch x.m0 x.S p := fun h ↦ hp (.inl h)
  have hnrt : ¬ RtMem x.σ x.M.T x.lines x.m0.dmem p := fun h ↦ hp (.inr ⟨h, hnew p⟩)
  by_cases hs : InRange x.slot 56 p
  · -- The accumulator: its words at the epilogue.
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hs
    have hb9 : (c125.envAt k g st.data).base 9 = x.slot := Env.base_eq h9
    have hbytes := slot_bytes hb9 (fun w hw i hi ↦ hA.m.known w (by
      show w ∈ chainWords
      simp only [chainWords, readWords, List.mem_append]
      exact .inr (.inr hw)) i hi) i hi
    rw [hsame, show st.data.dmem = (c125.envAt k g st.data).mem0 from rfl, hbytes]
    simp only [vEffJ, vEff, ite_eq_left (worker_lt hx)]
    rw [get?_slotWrite_in _ _ _ _ hi]
    congr 2
    · show (g 42).toNat = _
      rw [h42, toNat_ofNat_lt (by
        unfold Cx.tag; split
        · exact wordOf_lt_pow _ _ 8
        · decide)]
      rfl
    · show accOf g = _
      rw [hacc, Cx.accAt, ← Nat.sub_mul, tv_steps]
      rfl
  · -- Elsewhere: as at the entry.
    rw [vEffJ, vEff_out _ _ _ _ _ hs]
    refine hso' p fun h ↦ ?_
    rcases h with h | h | h | h
    · obtain ⟨q, hq, h'⟩ := h
      simp only [c125, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine hns ?_
        have hf := inLim_one (r := 0) (n := 80) h0 (lim := [(0, 0, 80)]) (fun q hq ↦ by
          simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩)
          ⟨_, List.mem_singleton_self _, h'⟩
        have h1 := hst.1
        have h2 := hst.2.1
        unfold scratch InRange at *
        bv_omega
      · exact hs (inLim_one (r := 9) (n := 56) h9 (lim := [(9, 0, 56)]) (fun q hq ↦ by
          simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩)
          ⟨_, List.mem_singleton_self _, h'⟩)
    · exact h
    · rcases h with h | h
      · exact hnrt (.inl h)
      · refine hns ?_
        unfold scratch InRange at *
        omega
    · exact hnrt (.inr (.inl h))

end Cx

/-! ## The contract -/

/-- **`AtInstance::value`'s trampoline meets the pool's contract**, under `__tls_get_addr`'s
contract on the dispatching thread's block `tb` (through its procedure linkage table entry), with
`WORKER_ID`'s cell at `tb + dtp + WORKER_ID@DTPOFF` (not wrapping around) and the callee's stack
`S'` below the closure's `88` bytes. -/
theorem valueTrampSpec {k : Nat} (hp : Placed code k) {rt : Runtime} {S S' : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {cell tb : BitVec 64} {dtp : Nat}
    (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hcell : cell = tb + BitVec.ofNat 64 dtp + addrOf workerIdDtpoff) (hcellNW : NoWrap cell 8)
    (hS : S' + 88 ≤ S) : ValueTrampSpec rt S tbs off cell dtp := by
  rintro E M Ready hcellJ c hc σ lines m ⟨⟨hrdi, hrsi, hrdx, hst, -, hJ, hcw, hinv, -, hdf⟩, -, hrt,
    hts, hoff⟩
  let x : Cx := ⟨m, rt, S, S', tbs, off, σ, lines, E, M, c, cell, tb, dtp⟩
  have hx : x.Ok :=
    ⟨hS, hst, hrdi, hrsi, hrdx, hc, hcw, hinv, hJ, hcellJ, hcellNW, hcell, hrt, hts, hoff, hdf⟩
  have hentry : (vJob E M).entry = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  refine Eventually.bind (Cx.edgeE hx hp (Cx.at_entry hx)) fun st1 h1 ↦ ?_
  refine Eventually.bind (Cx.edge12 hx hp htls hplt h1) fun st2 ⟨_, h2⟩ ↦ ?_
  refine Eventually.bind (Cx.edge14 hx hp h2) fun st3 h3 ↦
    h3.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h3⟩ ↦ ?_
  refine Eventually.bind (Cx.tasks hx hp _ rfl h3) fun st4 h4 ↦
    h4.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h4⟩ ↦ ?_
  exact (Cx.epi hx hp h4).mono fun _ h ↦ .inl h

end

#guard_axioms valueTrampSpec

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
