module

public import ProverAsm.Transcript.X64Tier.Grind.ClaimSeg
public import ProverAsm.Transcript.X64Tier.Grind.DispatchJob
public import ProverAsm.Runtime.SlotJob
public import ProverAsm.Runtime.Placed
public import Elf.X64.Sym.WalkIn

/-!
# The grind job is safe on the pool's machine

The claims of a window share `best`: each puts its first hit there by an atomic minimum. So the job is no `LocalJob`, and
`grind_safe` proves `Safe` from an invariant of its own (`GInv`): `best` holds nothing found or a hit of the window, all other shared
memory is the entry's, each running claim is at a point (`AtPt`), and each hit among the tasks taken is at or above `best` or is a
task that a running claim has still to answer for (`Pend`). At the end no claim runs, so `best` is the first hit (`first_hit`).

The end is stated as a `LocalPost` whose claims' bytes are `best`'s for every claim, with one claim of all tasks: so the kit's
lemmas for the real memory (`LocalEnd.real`, `LocalMid.late`) apply, which do not ask that the claims' bytes are apart.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LocalJob
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverAsm.Transcript.X64Tier.GrindClaim
open ProverX64V3Clmul.Transcript
open ProverX64V3Clmul.Runtime (StackOk.mono)

@[expose] public section

/-- The dispatch `D` runs the grind job at `data` in a place where its claims may run: the entry's facts, the job's invariant in the
memory at the entry, `best` empty, the job's bytes shared data memory that the pool does not use, `best` not read by it. -/
structure GJob [Host] (D : Disp) (data : BitVec 64) (e : GrindEnv) (tmpl : KeccakState) (pos bits w : Nat) : Prop where
  ent : EntryOk D
  job : D.job = grindJob data
  first : D.first = 0
  room : grindClaimStack ≤ D.S
  inv : GrindInv data e tmpl pos bits w D.mem
  best : WordAt D.mem e.best 8 usizeMax
  al : e.best.toNat % 8 = 0
  bytes : ∀ q, GrindJ e data q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ v < D.T, ¬ InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q
  fixed : ∀ q, InRange e.best 8 q → ¬ D.Fixed q
  pos : 0 < D.T

/-- The ghost state: no claim calls the runtime. -/
def gh0 (D : Disp) : Ghost := ⟨D.σ, fun v ↦ lineTok (D.lines v), fun _ ↦ False⟩

/-- A running claim of worker `v`, at the point `pt`: `M` is the shared memory, where `best` holds `x`, `nx` the next task to take. -/
structure Wk [Host] (D : Disp) (k : Nat) (data : BitVec 64) (e : GrindEnv) (pred : Nat → Bool) (M : DataMem) (nx x v : Nat) (pt : Pt)
    (r : Running) : Prop where
  claim : ClaimOf D.T 512 r.c
  worker : r.c.worker = v
  taken : r.c.stop ≤ nx
  once : r.once = none
  rdi : r.m0.regs.get64 .rdi = data
  rsi : (r.m0.regs.get64 .rsi).toNat = r.c.start
  rdx : (r.m0.regs.get64 .rdx).toNat = r.c.stop
  df : r.m0.df = false
  rsp : rspOf r.m0 = D.stk v
  stack : StackOk r.m0 D.S
  shared : ∀ q, ¬ D.Local q → r.st.data.dmem.get? q = M.get? q
  own : ∀ q, D.Local q → (r.st.data.dmem.get? q).isSome
  here : AtPt k e r.m0.regs (word r.m0.dmem (rspOf r.m0)) pt r.st
  fact : PtFact pred r.c.start r.c.stop pt x r.left

/-- **The invariant**, with the value `x.1` of `best` and the point `x.2 v` of worker `v`'s claim. -/
structure GInv [Host] (D : Disp) (k : Nat) (data : BitVec 64) (e : GrindEnv) (pred : Nat → Bool) (x : Nat × (Nat → Pt)) (C : Conf) :
    Prop where
  gh : C.gh = gh0 D
  next : C.next ≤ 512
  mem : ∀ q, ¬ D.Local q → ¬ InRange e.best 8 q → C.mem.get? q = D.mem.get? q
  loc : ∀ q, D.Local q → (C.mem.get? q).isSome
  best : WordAt C.mem e.best 8 x.1
  val : x.1 = usizeMax ∨ x.1 < C.next ∧ pred x.1 = true
  wk : ∀ v r, C.thr v = some r → Wk D k data e pred C.mem C.next x.1 v (x.2 v) r
  done : ∀ j < C.next, pred j = true → x.1 ≤ j ∨ ∃ v r, C.thr v = some r ∧ Pend r.c.start r.c.stop (x.2 v) j

/-- What a running claim reads but its stack. -/
def GRd [Kraken.Labels] (e : GrindEnv) (data : BitVec 64) (q : BitVec 64) : Prop :=
  ∃ r ∈ e.reads data ++ tableRegions firstNonceTables, InRange r.1 r.2 q

/-- Its footprint: its stack to write; that, the job's data and the tables to read; `best` is in none. -/
def gfp [Kraken.Labels] (e : GrindEnv) (data : BitVec 64) (C : Conf) (v : Nat) : Foot :=
  match C.thr v with
  | none => ⟨fun _ ↦ False, fun _ ↦ False⟩
  | some r => ⟨fun q ↦ scratchRet r.m0 grindClaimStack q ∨ GRd e data q, scratchRet r.m0 grindClaimStack⟩

/-- The fact of the one claim of all tasks, in which the end is stated: `best` holds its scan, from nothing found. -/
def GQ (pred : Nat → Bool) (best : BitVec 64) (c : Claim) (bs : List (BitVec 64 × Nat)) (M : DataMem) : Prop :=
  bs = [] ∧ (c.start = 0 ∧ c.stop = 512) ∧ WordAt M best 8 (findClaim pred c usizeMax)

end

public section

/-- **The first hit**: a value that is a hit of the range and no more than any hit, or nothing found, is the scan's. -/
theorem first_hit (pred : Nat → Bool) (x : Nat) : ∀ (n a : Nat), a + n ≤ 512 → (x = usizeMax ∨ a ≤ x ∧ x < a + n ∧ pred x = true) →
    (∀ j, a ≤ j → j < a + n → pred j = true → x ≤ j) → ProverAsm.Runtime.findScan pred (List.range' a n) usizeMax = x
  | 0, a, _, hx, _ => by
    rcases hx with hx | hx
    · exact hx.symm
    · omega
  | n + 1, a, hn, hx, hj => by
    have hm : usizeMax = 2 ^ 64 - 1 := rfl
    rw [List.range'_succ]
    unfold ProverAsm.Runtime.findScan
    rw [ite_eq_right (by omega)]
    split
    · rename_i h
      have := hj a (Nat.le_refl _) (by omega) h
      rcases hx with hx | hx <;> omega
    · rename_i h
      refine first_hit pred x n (a + 1) (by omega) (hx.imp id fun ⟨h1, h2, h3⟩ ↦ ⟨?_, by omega, h3⟩) fun j h1 h2 ↦ hj j (by omega) (by omega)
      rcases Nat.lt_or_ge a x with h4 | h4
      · exact h4
      · obtain rfl : x = a := by omega
        exact absurd h3 h

section
variable [Host] {D : Disp} {data : BitVec 64} {e : GrindEnv} {tmpl : KeccakState} {pos bits w k kf : Nat}

omit [Host] in
theorem bestJ [Kraken.Labels] {q : BitVec 64} (h : InRange e.best 8 q) : GrindJ e data q :=
  ⟨_, List.mem_cons_self, h⟩

omit [Host] in
theorem GRd.job [Kraken.Labels] {q : BitVec 64} (h : GRd e data q) : GrindJ e data q := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

omit [Host] in
/-- `best` is no byte that a claim reads. -/
theorem GRd.off_best [Kraken.Labels] {d : DataMem} (hi : GrindInv data e tmpl pos bits w d) {q : BitVec 64} (h : GRd e data q) :
    ¬ InRange e.best 8 q := fun hb ↦ by
  obtain ⟨r, hr, h⟩ := h
  have hd := hi.2.2.2.2.2.2 r hr
  have hap : Apart e.best 8 r.1 r.2 := List.rel_of_pairwise_cons hd.2 (List.mem_singleton_self _)
  have n1 : NoWrap e.best 8 := hd.1 _ (List.mem_cons_self ..)
  have n2 : NoWrap r.1 r.2 := hd.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [inRange_iff n1] at hb
  rw [inRange_iff n2] at h
  unfold Apart at hap
  omega

omit [Host] in
/-- The word at an address, in a memory with the same bytes there. -/
theorem word_eq [Kraken.Labels] {d d' : DataMem} {a : BitVec 64} (hm : Mapped d a 8)
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a = word d a := by
  have hm' : Mapped d' a 8 := fun i hi ↦ by rw [h i hi]; exact hm i hi
  have h1 := (GrindClaim.wordAt_of_bytes (w := word d' a) fun i hi ↦ get?_of_word hm' hi).2
  have h2 := (GrindClaim.wordAt_of_bytes (w := word d a) fun i hi ↦ (h i hi).trans (get?_of_word hm hi)).2
  exact BitVec.eq_of_toNat_eq (h1.symm.trans h2)

/-- **A point's facts read the claim's own stack.** -/
theorem atPt_congr {R : Reg64s} {ra : BitVec 64} {pt : Pt} {st : MachineState} (h : AtPt k e R ra pt st) {M : DataMem}
    (hm : ∀ q, InRange (fr R) 72 q → (st.data.dmem.get? q).isSome) (hs : ∀ q, InRange (fr R) 72 q → M.get? q = st.data.dmem.get? q) :
    AtPt k e R ra pt ⟨{ st.data with dmem := M }, st.pc⟩ := by
  have hF : Fr R ra st.data.dmem → Fr R ra M := fun h ↦ h.of_same fun i _ hi ↦ hs _ (inRange_base_add hi)
  cases pt with
  | ent =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hb : ∀ i < 8, InRange (fr R) 72 (R.get64 .rsp + BitVec.ofNat 64 i) := fun i hi ↦ by
      have : R.get64 .rsp + BitVec.ofNat 64 i = fr R + BitVec.ofNat 64 (64 + i) := by
        unfold fr
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      rw [this]
      exact inRange_base_add (by omega)
    exact ⟨h1, h2, h3, (word_eq (fun i hi ↦ hm _ (hb i hi)) fun i hi ↦ hs _ (hb i hi)).trans h4⟩
  | scan i u => exact ⟨h.1, ⟨h.2.1.df, h.2.1.rsp, h.2.1.best, h.2.1.ctx, h.2.1.hi, h.2.1.ones⟩, hF h.2.2.1, h.2.2.2⟩
  | hit i u => exact ⟨h.1, ⟨h.2.1.df, h.2.1.rsp, h.2.1.best, h.2.1.ctx, h.2.1.hi, h.2.1.ones⟩, hF h.2.2.1, h.2.2.2⟩
  | won i => exact ⟨h.1, ⟨h.2.1.df, h.2.1.rsp, h.2.1.best, h.2.1.ctx, h.2.1.hi, h.2.1.ones⟩, hF h.2.2⟩
  | out => exact h

variable (J : GJob D data e tmpl pos bits w)

section
variable {x : Nat × (Nat → Pt)} {C : Conf} (hI : GInv D k data e (windowPred tmpl pos bits w) x C)

/-- A claim's stack is among the bytes its worker has for itself. -/
theorem Wk.stk {v : Nat} {pt : Pt} {r : Running} {pred : Nat → Bool} {M : DataMem} {nx n : Nat} (hr : Wk D k data e pred M nx n v pt r)
    (hS : grindClaimStack ≤ D.S) {q : BitVec 64} (h : scratchRet r.m0 grindClaimStack q) : D.Stk v q ∧ D.Local q := by
  have h' := scratchRet_mono hr.stack hS h
  have hs := scratch_stk hr.rsp h'
  exact ⟨hs, .inl (.inl ⟨v, hr.worker ▸ hr.claim.2.2, hs⟩)⟩

/-- The frame's bytes are of the claim's stack. -/
theorem Wk.frame {v : Nat} {pt : Pt} {r : Running} {pred : Nat → Bool} {M : DataMem} {nx n : Nat} (hr : Wk D k data e pred M nx n v pt r)
    {q : BitVec 64} (h : InRange (fr r.m0.regs) 72 q) : scratchRet r.m0 grindClaimStack q := by
  have h1 := hr.stack.1
  have h2 := hr.stack.2.1
  have hg : grindClaimStack = 2744 := rfl
  have h3 : fr r.m0.regs = rspOf r.m0 - BitVec.ofNat 64 64 := rfl
  rw [h3] at h
  unfold scratchRet InRange at *
  rw [hg]
  bv_omega

include J hI

omit J in
/-- All mapped memory of the entry is mapped still. -/
theorem kept_view {d : DataMem} (h1 : ∀ q, ¬ D.Local q → d.get? q = C.mem.get? q) (h2 : ∀ q, D.Local q → (d.get? q).isSome) :
    Kept D.mem d := fun q hq ↦ by
  by_cases hl : D.Local q
  · exact h2 q hl
  · rw [h1 q hl]
    by_cases hb : InRange e.best 8 q
    · exact Mapped.isSome_of_inRange hI.best.1 hb
    · rw [hI.mem q hl hb]
      exact hq

/-- The job's invariant holds in each view. -/
theorem inv_view {d : DataMem} (h1 : ∀ q, ¬ D.Local q → d.get? q = C.mem.get? q) (h2 : ∀ q, D.Local q → (d.get? q).isSome) :
    GrindInv data e tmpl pos bits w d ∧ WordAt d e.best 8 x.1 := by
  refine ⟨grindInv_of_agree J.inv (kept_view hI h1 h2) fun r hr i hi ↦ ?_, hI.best.of_agree fun i hi ↦
    h1 _ (J.bytes _ (bestJ (inRange_base_add hi))).1⟩
  have hq : GRd e data (r.1 + BitVec.ofNat 64 i) := ⟨r, hr, inRange_base_add hi⟩
  have hl := (J.bytes _ hq.job).1
  rw [h1 _ hl, hI.mem _ hl (hq.off_best J.inv)]

/-- The ghost state of the entry holds. -/
theorem ghost_ok : GhostOk D.rt D.T C.gh C.mem := by
  have E := J.ent
  have h0 : GhostOk D.rt D.T (gh0 D) D.mem := by
    refine ⟨E.rt, fun v hv b hb ↦ ?_, fun v hv v' hv' hne b hb hb' ↦ ?_, fun _ h ↦ h.elim⟩
    · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
      exact (E.tls v hv).2.1 h
    · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
      obtain ⟨e', -⟩ := mem_lineTok.1 hb'
      have h0 : InRange (lineBlock (D.lines v)).1 (lineBlock (D.lines v)).2 (lineBlock (D.lines v)).1 := by
        simp [InRange, lineBlock, lineBytes]; omega
      exact (E.tls v hv).2.2.1 v' hv' hne _ (.inr h0) (.inr (e' ▸ h0))
  rw [hI.gh]
  refine ghostOk_congr h0 (fun q hq ↦ hI.mem q (fun hl ↦ (E.loc q hl).1.1 hq) fun hb ↦ (J.bytes q (bestJ hb)).2.2.1 (.inl hq))
    (kept_view hI (fun _ _ ↦ rfl) hI.loc) fun l hl i hi ↦ ?_
  have hg : ¬ GotApart (gotAddr l + BitVec.ofNat 64 i) 1 := fun h ↦ h l hl i hi (by simp [InRange])
  exact hI.mem _ (fun h ↦ hg (E.loc _ h).1.2.1) fun hb ↦ J.fixed _ hb (.inr (.inr (.inr (.inr (.inr (.inl hg))))))

omit J hI in
theorem gfp_some {v : Nat} {r : Running} (h : C.thr v = some r) : gfp e data C v =
    ⟨fun q ↦ scratchRet r.m0 grindClaimStack q ∨ GRd e data q, scratchRet r.m0 grindClaimStack⟩ := by
  unfold gfp
  rw [h]

/-- **No conflict**: the claims write their stacks only, and nobody else's footprint holds a byte of a stack. -/
theorem good : C.Good D (gfp e data C) := by
  have E := J.ent
  refine ⟨ghost_ok J hI, fun v r hr ↦ ?_⟩
  have W := hI.wk v r hr
  have st : ∀ q, scratchRet r.m0 grindClaimStack q → D.Stk v q ∧ D.Local q ∧ D.Stacks q := fun q hq ↦
    ⟨(W.stk J.room hq).1, (W.stk J.room hq).2, .inl ⟨v, W.worker ▸ W.claim.2.2, (W.stk J.room hq).1⟩⟩
  rw [gfp_some hr]
  refine ⟨fun q hq ↦ ?_, fun q hq hf ↦ (E.fix q hf).1 (st q hq).2.2, fun o ho ↦ (by rw [W.once] at ho; cases ho),
    fun _ _ _ _ q hq hl ↦ absurd (st q hq).2.1 hl⟩
  have hq : scratchRet r.m0 grindClaimStack q ∨ GRd e data q := hq.elim id .inl
  rw [hI.gh]
  rcases hq with hq | hq
  · obtain ⟨h1, h2, h3⟩ := st q hq
    exact ⟨W.own q h2, (E.loc q h2).1.1, id, fun hb ↦ (E.bar q hb).1 h3, fun _ ↦ .inl h1⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := J.bytes q hq.job
    refine ⟨?_, fun h ↦ h3 (.inl h), id, h4, fun h ↦ absurd h h1⟩
    rw [W.shared q h1, hI.mem q h1 (hq.off_best J.inv)]
    exact h2

/-- **A move keeps the invariant**, if the mover's new state (`y`, at the point `pt'`) is right in the new shared memory `d`, only
`best` changed in it, to a smaller value, and no hit is lost. -/
theorem moved {v : Nat} {y : Option Running} {d : DataMem} {n' v' : Nat} {pt' : Pt} {C' : Conf}
    (hM : C.Moved D v y d C.gh n' C') (hn : C.next ≤ n') (h5 : n' ≤ 512)
    (hd : ∀ q, ¬ D.Local q → ¬ InRange e.best 8 q → d.get? q = C.mem.get? q) (hb : WordAt d e.best 8 v') (hle : v' ≤ x.1)
    (hv : v' = usizeMax ∨ v' < n' ∧ windowPred tmpl pos bits w v' = true)
    (hy : ∀ r', y = some r' → Wk D k data e (windowPred tmpl pos bits w) d n' v' v pt' r')
    (hp : ∀ j < n', windowPred tmpl pos bits w j = true → v' ≤ j ∨ (∃ r', y = some r' ∧ Pend r'.c.start r'.c.stop pt' j) ∨
      ∃ u r0, u ≠ v ∧ C.thr u = some r0 ∧ Pend r0.c.start r0.c.stop (x.2 u) j) :
    ∃ x', GInv D k data e (windowPred tmpl pos bits w) x' C' ∧ ∀ u, u ≠ v → (∀ q, (gfp e data C u).rd q → (gfp e data C' u).rd q) ∧
      ∀ q, (gfp e data C u).wr q → (gfp e data C' u).wr q := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := hM
  have nl : ∀ q, InRange e.best 8 q → ¬ D.Local q := fun q hq ↦ (J.bytes q (bestJ hq)).1
  have hbest : WordAt C'.mem e.best 8 v' := hb.of_agree fun i hi ↦ (m3 _).1 (nl _ (inRange_base_add hi))
  refine ⟨(v', fun u ↦ if u = v then pt' else x.2 u), ⟨m1.trans hI.gh, by rw [m2]; exact h5, fun q h1 h2 ↦ ?_, fun q hq ↦ (m3 q).2 hq,
    hbest, by rw [m2]; exact hv, fun u r hr ↦ ?_, fun j hj hpj ↦ ?_⟩, fun u hu ↦ ?_⟩
  · rw [(m3 q).1 h1, hd q h1 h2]
    exact hI.mem q h1 h2
  · by_cases hu : u = v
    · subst hu
      simp only [ite_true]
      have W := hy r (m4.symm.trans hr)
      exact { W with taken := by rw [m2]; exact W.taken, shared := fun q hq ↦ (W.shared q hq).trans ((m3 q).1 hq).symm }
    · simp only [ite_eq_right hu]
      cases h0 : C.thr u with
      | none =>
        rw [(m5 u hu).1 h0] at hr
        cases hr
      | some r0 =>
        obtain ⟨M, h1, h2⟩ := (m5 u hu).2 r0 h0
        obtain rfl := Option.some.inj (h1.symm.trans hr)
        have W := hI.wk u r0 h0
        have own : ∀ q, InRange (fr r0.m0.regs) 72 q → D.Local q := fun q hq ↦ (W.stk J.room (W.frame hq)).2
        exact { claim := W.claim, worker := W.worker, taken := by rw [m2]; exact Nat.le_trans W.taken hn, once := W.once, rdi := W.rdi,
                rsi := W.rsi, rdx := W.rdx, df := W.df, rsp := W.rsp, stack := W.stack, shared := fun q hq ↦ (h2 q).1 hq,
                own := fun q hq ↦ by show (M.get? q).isSome; rw [(h2 q).2 hq]; exact W.own q hq,
                here := atPt_congr W.here (fun q hq ↦ W.own q (own q hq)) fun q hq ↦ (h2 q).2 (own q hq), fact := W.fact.mono hle }
  · rw [m2] at hj
    rcases hp j hj hpj with h | ⟨r', h1, h2⟩ | ⟨u, r0, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨v, r', m4.trans h1, by simpa using h2⟩
    · obtain ⟨M, h4, -⟩ := (m5 u h1).2 r0 h2
      exact .inr ⟨u, _, h4, by simpa [h1] using h3⟩
  · cases h0 : C.thr u with
    | none =>
      unfold gfp
      rw [h0, (m5 u hu).1 h0]
      exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
    | some r0 =>
      obtain ⟨M, h1, -⟩ := (m5 u hu).2 r0 h0
      rw [gfp_some h0, gfp_some h1]
      exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- **A segment ends in the invariant.** -/
theorem advance {v left : Nat} {r : Running} (hr : C.thr v = some r) {st' : MachineState} {pt' : Pt} {v' : Nat}
    (hA : AtPt k e r.m0.regs (word r.m0.dmem (rspOf r.m0)) pt' st') (hb : WordAt st'.data.dmem e.best 8 v')
    (hs : SameOutside r.st.data.dmem st'.data.dmem fun q ↦ InRange e.best 8 q ∨ scratchRet r.m0 grindClaimStack q)
    (hk : Kept r.st.data.dmem st'.data.dmem) (hN : Nx (windowPred tmpl pos bits w) r.c.start r.c.stop (x.2 v) x.1 pt' v' left) {C' : Conf}
    (hM : C.Moved D v (some { r with left := left, st := st', once := none }) st'.data.dmem C.gh C.next C') :
    ∃ x', GInv D k data e (windowPred tmpl pos bits w) x' C' ∧ ∀ u, u ≠ v → (∀ q, (gfp e data C u).rd q → (gfp e data C' u).rd q) ∧
      ∀ q, (gfp e data C u).wr q → (gfp e data C' u).wr q := by
  have W := hI.wk v r hr
  refine moved J hI hM (Nat.le_refl _) hI.next (fun q h1 h2 ↦ ?_) hb hN.le ?_ (pt' := pt') (fun r' h ↦ ?_) fun j hj hpj ↦ ?_
  · rw [hs q fun h ↦ h.elim h2 fun h ↦ h1 (W.stk J.room h).2]
    exact W.shared q h1
  · rcases hN.val with h | ⟨-, h2, h3⟩
    · rw [h]; exact hI.val
    · exact .inr ⟨Nat.lt_of_lt_of_le h2 W.taken, h3⟩
  · obtain rfl := Option.some.inj h
    exact { claim := W.claim, worker := W.worker, taken := W.taken, once := rfl, rdi := W.rdi, rsi := W.rsi, rdx := W.rdx, df := W.df,
            rsp := W.rsp, stack := W.stack, shared := fun _ _ ↦ rfl, own := fun q hq ↦ hk q (W.own q hq), here := hA, fact := hN.fact }
  · rcases hI.done j hj hpj with h | ⟨u, r0, h1, h2⟩
    · exact .inl (Nat.le_trans hN.le h)
    · by_cases hu : u = v
      · subst hu
        obtain rfl := Option.some.inj (h1.symm.trans hr)
        exact (hN.pend j h2 hpj).imp id fun h ↦ .inl ⟨_, rfl, h⟩
      · exact .inr (.inr ⟨u, r0, hu, h1, h2⟩)

/-- A running claim, its memory at a segment's start, is a call of the closure with `best`'s value there. -/
theorem call_pre {v : Nat} {r : Running} (hr : C.thr v = some r) :
    GrindClaimPre e tmpl pos bits w x.1 r.c.start r.c.stop { r.m0 with dmem := r.st.data.dmem } := by
  have W := hI.wk v r hr
  obtain ⟨h1, h2⟩ := inv_view J hI W.shared W.own
  have hst := StackOk.mono W.stack J.room
  refine ⟨W.df, W.rsi, W.rdx, W.claim.2.1, ⟨hst.1, hst.2.1, fun i hi ↦ ?_⟩, fun p hp hj ↦ ?_, ?_, h2⟩
  · refine W.own _ (W.stk J.room ?_).2
    unfold scratchRet InRange
    have hi' : i < 2744 + 8 := hi
    have hg : grindClaimStack = 2744 := rfl
    show (rspOf r.m0 - BitVec.ofNat 64 grindClaimStack + BitVec.ofNat 64 i - (rspOf r.m0 - BitVec.ofNat 64 grindClaimStack)).toNat < _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · rw [show reg { r.m0 with dmem := r.st.data.dmem } .rdi = data from W.rdi] at hj
    exact (J.bytes p hj).1 (W.stk J.room hp).2
  · rw [show reg { r.m0 with dmem := r.st.data.dmem } .rdi = data from W.rdi]
    exact h1

omit [Host] J hI in
theorem ghost_same (v : Nat) (γ : Ghost) {d d' : DataMem} (hk : Kept d d') : GhostStep v γ γ d d' :=
  ⟨fun q _ hm ↦ hk q hm, fun _ _ ↦ rfl, fun _ hb ↦ .inl hb, fun _ ho ↦ .inl ho, fun _ hb hn ↦ absurd hb hn, fun _ hb ↦ .inl hb,
    fun _ hg ↦ .inl hg, rfl, rfl⟩

/-- **A segment**: a claim runs within its footprint to a point or to an atomic access to `best`. -/
theorem move (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hf : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kf)
    {v n : Nat} {r : Running} (hr : C.thr v = some r) (hl : r.left = n + 1) :
    Eventually (RunStepIn Host.exe D.rt (gfp e data C v).rd (gfp e data C v).wr)
      (fun st ↦ D.stop st ∨ SegEnd Host.exe (D.rt.at C.gh.rt) (D.tbs v) r.once (gfp e data C v).rd (gfp e data C v).wr
        (C.othRd (gfp e data C) v) (C.othWr (gfp e data C) v) (C.held v) (C.Shared D) st fun fr on st' ↦ ∃ γ,
          GhostStep v C.gh γ r.st.data.dmem st'.data.dmem ∧ (∀ q, fr q → γ.gone q) ∧
          ∀ C', C.Moved D v (some { r with left := n, st := st', once := on }) st'.data.dmem γ C.next C' →
            ∃ x', GInv D k data e (windowPred tmpl pos bits w) x' C' ∧ ∀ u, u ≠ v →
              (∀ q, (gfp e data C u).rd q → (gfp e data C' u).rd q) ∧
              ∀ q, (gfp e data C u).wr q → (gfp e data C' u).wr q) r.st := by
  have W := hI.wk v r hr
  rw [W.once]
  by_cases hpt : x.2 v = .out
  · -- At the return: a cut.
    refine .done _ (.inr (.inl ⟨C.gh, ghost_same v _ fun _ h ↦ h, fun _ h ↦ h.elim, fun C' hM ↦ ?_⟩))
    refine advance J hI hr W.here (inv_view J hI W.shared W.own).2 (SameOutside.refl _ _) (fun _ h ↦ h) ?_ hM
    rw [hpt]
    exact ⟨trivial, Nat.le_refl _, .inl rfl, fun _ hj _ ↦ hj.elim⟩
  -- The call whose memory is the segment's start.
  let c : Call := ⟨e, tmpl, pos, bits, w, x.1, r.c.start, r.c.stop, _, call_pre J hI hr⟩
  have hdat : c.data = data := W.rdi
  have hCW : ∀ q, CW c q → scratchRet r.m0 grindClaimStack q := fun _ h ↦ h
  have hCR : ∀ q, CR c q → scratchRet r.m0 grindClaimStack q ∨ GRd e data q := fun q h ↦ h.imp (hCW q) fun ⟨s, hs, hq⟩ ↦
    ⟨s, by rw [hdat] at hs; exact hs, hq⟩
  have hscr : ∀ q, scratch c.m0 grindClaimStack q → scratchRet r.m0 grindClaimStack q := fun q h ↦ by
    have h : InRange (rspOf r.m0 - BitVec.ofNat 64 grindClaimStack) grindClaimStack q := h
    unfold scratchRet InRange at *
    omega
  have hb : BestOk x.1 := hI.val.imp id fun h ↦ Nat.lt_of_lt_of_le h.1 hI.next
  rw [gfp_some hr]
  refine (seg_run c hp hf (tr := RunStepIn Host.exe D.rt _ (scratchRet r.m0 grindClaimStack))
    (fun s P h ↦ .inl (step1Acc_iff.mp (h.mono hCR hCW))) hpt W.claim.1 hb (left := n) (hl ▸ W.fact) rfl W.here).monoR fun st1 h ↦ .inr ?_
  rcases h with ⟨pt', h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine .inl ⟨C.gh, ghost_same v _ h3, fun _ h ↦ h.elim, fun C' hM ↦ ?_⟩
    exact advance J hI hr h1 (c.bestAt h2) ((show SameOutside r.st.data.dmem st1.data.dmem (scratch c.m0 grindClaimStack) from h2).mono
      fun q h ↦ Or.inr (hscr q h)) h3 h4 hM
  · refine .inr (.inl ⟨(e.best, 8), fun a ha ↦ ?_, fun q hq ↦ ?_, h1, .inl ⟨fun q hq ↦ ⟨?_, ?_, fun _ ho ↦ absurd ho (by simp)⟩, step1_mono h2 fun st' h ↦ ?_⟩⟩)
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨.inr (.inr (.inr rfl)), J.al⟩
    · -- `best` is a shared word that no claim writes by a plain access.
      obtain ⟨j1, j2, j3, j4, -⟩ := J.bytes q (bestJ hq)
      refine ⟨⟨j1, Mapped.isSome_of_inRange hI.best.1 hq, ?_, ?_, j4, J.fixed q hq⟩, fun ⟨u, r0, _, h0, hw⟩ ↦ ?_⟩
      · rw [hI.gh]; exact fun h ↦ j3 (.inl h)
      · rw [hI.gh]; exact id
      · rw [gfp_some h0] at hw
        exact j1 ((hI.wk u r0 h0).stk J.room hw).2
    · rintro ⟨u, r0, _, h0, hw⟩
      rw [gfp_some h0] at hw
      rcases hw with hw | hw
      · exact (J.bytes q (bestJ hq)).1 ((hI.wk u r0 h0).stk J.room hw).2
      · exact hw.off_best J.inv hq
    · rintro a ⟨u, r0, o, _, h0, ho, _⟩
      rw [(hI.wk u r0 h0).once] at ho
      cases ho
    · obtain ⟨pt', v', a1, a2, a3, a4, a5⟩ := h
      refine ⟨C.gh, ghost_same v _ a4, fun _ h ↦ h.elim, fun C' hM ↦ ?_⟩
      exact advance J hI hr a1 a2 (a3.mono fun q h ↦ h.imp id (hscr q)) a4 a5 hM

end

include J in
/-- **The end**: no claim runs, so `best` is the window's first hit, in any view of the shared memory. -/
theorem fin_post {x : Nat × (Nat → Pt)} {C : Conf} (hI : GInv D k data e (windowPred tmpl pos bits w) x C) (hn : ∀ v, C.thr v = none)
    (ht : 512 ≤ C.next) {M : DataMem} (hv : D.View C.mem M) (hid : ∀ q, D.Id q → M.get? q = D.mem.get? q) :
    LocalPost D False True (fun _ ↦ InRange e.best 8) (GQ (windowPred tmpl pos bits w) e.best) C.gh M := by
  have E := J.ent
  have hjob : D.job.tasks = 512 := by rw [J.job]; rfl
  have hbest : WordAt M e.best 8 x.1 := hI.best.of_agree fun i hi ↦ (hv _).1 (J.bytes _ (bestJ (inRange_base_add hi))).1
  have hk : Kept D.mem M := kept_view hI (fun q hq ↦ (hv q).1 hq) fun q hq ↦ (hv q).2 hq
  have hso : SameOutside D.mem M fun q ↦ D.Local q ∨ InRange e.best 8 q := fun q hq ↦ by
    rw [(hv q).1 fun h ↦ hq (.inl h)]
    exact hI.mem q (fun h ↦ hq (.inl h)) fun h ↦ hq (.inr h)
  have hoff : ∀ q, D.Local q ∨ InRange e.best 8 q → OffRt D.σ D.T D.tbs D.off D.lines q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact (E.loc q hq).1
    · obtain ⟨-, -, j3, -, j5⟩ := J.bytes q (bestJ hq)
      refine ⟨fun h ↦ j3 (.inl h), Classical.byContradiction fun h ↦ J.fixed q hq (.inr (.inr (.inr (.inr (.inr (.inl h)))))),
        fun i hi h ↦ h.elim (j5 i hi) fun h ↦ j3 (.inr (.inr ⟨i, hi, h⟩))⟩
  have hstep : RtStep D.rt D.T D.tbs D.off D.σ D.lines D.σ D.lines D.ent { D.ent with dmem := M } :=
    ProverX64V3Clmul.Runtime.rtStep_of_offRt E.rt E.tls hk hso hoff
  have hfst : findClaim (windowPred tmpl pos bits w) ⟨0, 512, 0⟩ usizeMax = x.1 := by
    refine first_hit _ _ 512 0 (Nat.le_refl _) (hI.val.imp id fun ⟨h1, h2⟩ ↦ ⟨Nat.zero_le _, ?_, h2⟩) fun j _ hj hp ↦ ?_
    · rcases hI.done j (by omega) hp with h | ⟨v, r, h, -⟩
      · exact h
      · rw [hn v] at h; cases h
    · have := hI.next; omega
  rw [hI.gh]
  refine ⟨[⟨0, 512, 0⟩], fun _ ↦ [], D.lines, ?_, fun c hc ↦ ?_, fun _ _ _ _ _ _ hb ↦ (nomatch hb), fun _ ↦ ⟨fun _ _ ↦ rfl, fun v hv q hq ↦ ?_⟩,
    hstep, fun b hb h ↦ ?_, fun q hq hn ↦ ?_, fun q _ ↦ hk q, fun _ ↦ hk, fun q hq ↦ ?_⟩
  · rw [J.first, hjob]
    exact ⟨rfl, by decide, Nat.le_refl _, J.pos, Nat.le_refl _⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact ⟨⟨rfl, ⟨rfl, rfl⟩, by rw [hfst]; exact hbest⟩, fun _ hb ↦ (nomatch hb)⟩
  · refine hso q fun h ↦ h.elim (E.cell_loc hv hq) fun h ↦ (J.bytes q (bestJ h)).2.2.2.2 v hv hq
  · obtain h | ⟨i, hi, h⟩ := h
    · exact absurd hb h
    · exact .inr ⟨i, hi, h⟩
  · have hn : (D.mem.get? q).isNone := hn
    show (M.get? q).isNone
    rw [hso q fun h ↦ ?_]
    · exact hn
    · have := h.elim (fun h ↦ (E.loc q h).2) fun h ↦ (J.bytes q (bestJ h)).2.1
      exact not_isSome hn this
  · simp only [not_or] at hq
    obtain ⟨⟨q1, q2⟩, -, -, q4⟩ := hq
    show M.get? q = D.mem.get? q
    by_cases h : D.Id q
    · exact hid q h
    · exact hso q fun h' ↦ h'.elim (fun h' ↦ h'.elim q1 fun h' ↦ h'.elim h q2) fun h' ↦ q4 ⟨_, List.mem_singleton_self _, h'⟩

include J in
/-- **The grind job is safe on the machine**, and at its end `best` holds the window's first hit, or nothing found. -/
theorem grind_safe (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hf : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kf) :
    Safe D (LocalPost D False True (fun _ ↦ InRange e.best 8) (GQ (windowPred tmpl pos bits w) e.best))
      (GInv D k data e (windowPred tmpl pos bits w)) fun _ ↦ gfp e data := by
  have E := J.ent
  have hjob : D.job.tasks = 512 := by rw [J.job]; rfl
  constructor
  case init =>
    intro C h1 h2 h3 h4
    refine ⟨(usizeMax, fun _ ↦ .out), ⟨h2, by rw [h3, J.first]; omega, fun q _ _ ↦ by rw [h1], fun q hq ↦ by rw [h1]; exact (E.loc q hq).2,
      by rw [h1]; exact J.best, .inl rfl, fun v r hr ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rw [h4 v] at hr; cases hr
    · rw [h3, J.first] at hj; omega
  case good => exact fun x C hI ↦ good J hI
  case start =>
    rintro x C c m0 hI hc0 hc hst ⟨h1, h2, h3, h4, -, -, -, -, -, h5⟩ hsp - hv
    rw [hjob] at hc
    rw [J.job] at h1
    refine ⟨1100, fun C' hM ↦ moved J hI hM (by rw [← hst]; exact Nat.le_of_lt hc.1) hc.2.1 (fun _ _ _ ↦ rfl) hI.best (Nat.le_refl _)
      (hI.val.imp id fun ⟨h, h'⟩ ↦ ⟨by have := hc.1; omega, h'⟩) (pt' := .ent) (fun r' h ↦ ?_) fun j hj hpj ↦ ?_⟩
    · obtain rfl := Option.some.inj h
      have hent : D.job.entry = Host.addrOf k := by
        rw [J.job]
        exact hp.label (j := 0) rfl
      exact { claim := hc, worker := rfl, taken := Nat.le_refl _, once := rfl, rdi := h1, rsi := h2, rdx := h3, df := h5, rsp := hsp,
              stack := h4, shared := fun q hq ↦ (hv q).1 hq, own := fun q hq ↦ (hv q).2 hq,
              here := ⟨hent, rfl, h5, rfl⟩, fact := Nat.le_refl _ }
    · by_cases h : j < C.next
      · rcases hI.done j h hpj with h | ⟨u, r0, h6, h7⟩
        · exact .inl h
        · exact .inr (.inr ⟨u, r0, fun hu ↦ (by rw [hu, hc0] at h6; cases h6), h6, h7⟩)
      · exact .inr (.inl ⟨_, rfl, by simp only [Pend]; omega⟩)
  case move => exact fun x C v r n hI hr hl ↦ move J hI hp hf hr hl
  case ret =>
    intro x C v r hI hr hl
    have W := hI.wk v r hr
    have hF := W.fact
    rw [hl] at hF
    have hpt : x.2 v = .out := by
      cases h : x.2 v with
      | out => rfl
      | _ => rw [h] at hF; simp only [PtFact] at hF; omega
    have hA := W.here
    rw [hpt] at hA
    obtain ⟨a1, a2, a3, a4⟩ := hA
    have hvT : v < D.T := W.worker ▸ W.claim.2.2
    have hcell : ∀ q, InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q → r.st.data.dmem.get? q = D.mem.get? q := fun q hq ↦ by
      have h1 := E.cell_loc hvT hq
      rw [W.shared q h1]
      exact hI.mem q h1 fun h ↦ (J.bytes q (bestJ h)).2.2.2.2 v hvT hq
    refine ⟨⟨W.once, a1, a2, a3, a4, D.lines v, scratchAt_congr (E.tls v hvT).1 hcell fun i hi ↦ ?_, by rw [hI.gh]; rfl⟩, fun C' hM ↦ ?_⟩
    · have hs := (E.tls v hvT).1
      obtain ⟨-, -, -, -, -, -, -, hm, -⟩ := hs
      exact kept_view hI W.shared W.own _ (hm i hi)
    · refine moved J hI hM (Nat.le_refl _) hI.next (fun _ _ _ ↦ rfl) hI.best (Nat.le_refl _) hI.val (pt' := .out) (fun _ h ↦ (nomatch h))
        fun j hj hpj ↦ (hI.done j hj hpj).imp id fun ⟨u, r0, h1, h2⟩ ↦ .inr ⟨u, r0, fun hu ↦ ?_, h1, h2⟩
      rw [hu, hpt] at h2
      exact h2
  case fin => exact fun x C hI hn ht M hv hid ↦ fin_post J hI hn (hjob ▸ ht) hv hid

end

end

end ProverAsm.Transcript.X64Tier.Grind
