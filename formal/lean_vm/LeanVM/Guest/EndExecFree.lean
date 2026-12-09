/-
  LeanVM.Guest.EndExecFree

  The `KECCAK` hinted values the executor takes on the reference run's pcs (`vTrace`), and its `KECCAK`s taking
  them (`freeAt_ref`).
-/

module

public import LeanVM.Guest.EndExecY
public import LeanVM.Guest.FreeMachine
public import LeanVM.Guest.Mode.KInvKeep
import LeanVM.Prover.ExecuteKeccak
import LeanVM.Prover.ExecuteHint
import LeanVM.Prover.ExecuteLinked
import LeanVM.Prover.ExecuteCompleteLog
import LeanVM.Prover.ExecuteSound
import LeanVM.Semantics.Lemmas

/-!
# The executor's hinted values on the reference run

The machine of `FreeMachine.lean` is the executor's: a hint moves its cursors and pending entry as `freeHint` does
(`runHint_freeM`, from what the state primitives keep, `Keep`), an instruction as `freeStep` does. On the reference
run, whose pcs are `refPcs`, `FreeRef` (the state's cursors and pending entry are the machine's after the run's pcs
so far, its `KECCAK` steps as many as their values) holds initially and each step keeps it (`FreeRef.init`,
`FreeRef.step`), and a `KECCAK` there takes the value of its index in `vTrace` of the reference run's pcs
(`freeAt_ref`, `Mode.FreeAt`), given that the reference run's `KECCAK`s taking hinted values find entries that give
them (`FreeHinted`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-! ## What the primitives keep -/

/-- `s'` keeps `s`'s pc, `KECCAK` steps, pending entry and step count. -/
structure Keep (s s' : St) : Prop where
  pc : s'.pc = s.pc
  keccak : s'.keccak = s.keccak
  free : s'.free = s.free
  steps : s'.steps = s.steps

theorem Keep.refl (s : St) : Keep s s := ⟨rfl, rfl, rfl, rfl⟩

theorem Keep.trans {a b c : St} (h1 : Keep a b) (h2 : Keep b c) : Keep a c :=
  ⟨h2.pc.trans h1.pc, h2.keccak.trans h1.keccak, h2.free.trans h1.free, h2.steps.trans h1.steps⟩

theorem keep_withMem {s s' : St} {f : Mem → Except Fault Mem} (h : s.withMem f = .ok s') : Keep s s' := by
  obtain ⟨m, -, rfl⟩ := St.withMem_ok h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem keep_logOr {s s' : St} {x : K} {b k : ℕ} {f : Fault} (h : s.logOr x b f = .ok (k, s')) : Keep s s' := by
  obtain ⟨D, rfl⟩ := St.logOr_dl h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem keep_allocate {s s' : St} {ptr size : ℕ} (h : allocate s ptr size = .ok s') : Keep s s' := by
  unfold allocate at h
  rw [bind_ok] at h
  obtain ⟨cell, -, h⟩ := h
  dsimp only at h
  split at h
  · cases h
  · rw [bind_ok] at h
    obtain ⟨s1, h1, h⟩ := h
    simp only [pure_ok] at h
    subst h
    have k := keep_withMem h1
    exact ⟨k.pc, k.keccak, k.free, k.steps⟩

theorem keep_heapBase {s s' : St} {c b : ℕ} {what : String} (h : heapBase s c what = .ok (b, s')) : Keep s s' := by
  unfold heapBase at h
  rw [bind_ok] at h
  obtain ⟨p, -, h⟩ := h
  exact keep_logOr h

theorem keep_bitsBase {s s' : St} {d : BitsDest} {len : ℕ} {what : String} {b : ℕ}
    (h : bitsBase s d len what = .ok (b, s')) : Keep s s' := by
  unfold bitsBase at h
  split at h
  · simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, -, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨c, -, ⟨b', s1⟩, h1, c2, -, -, rfl⟩ := h
    exact keep_heapBase h1

/-- **A pop reads the entry at its stream's cursor.** -/
theorem pop_entry {C : Ctx} {s s' : St} {name : String} {len : ℕ} {v : List E}
    (h : pop C s name len = .ok (v, s')) :
    Keep s s' ∧ ∃ es, C.streams[name]? = some es ∧ es[s.cursor.getD name 0]? = some v := by
  unfold pop at h
  split at h
  · rename_i es hes
    dsimp only at h
    split at h
    · rename_i e he
      split_ifs at h
      · cases h
      · simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, es, hes, he⟩
    · simp at h
  · simp at h

/-- **A hint other than `keccakFree` keeps the pc, the `KECCAK` steps and the pending entry.** -/
theorem runHint_keep {C : Ctx} {s s' : St} {hint : Hint} (hk : ∀ S, hint ≠ .keccakFree S)
    (h : runHint C s hint = .ok s') : Keep s s' := by
  cases hint with
  | frameAddress offset =>
    simp only [runHint, bind_ok, pure_ok] at h
    obtain ⟨c, -, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | alloc ptr size => exact keep_allocate h
  | allocDyn ptr size =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, sz, -, ⟨n, s1⟩, h1, h⟩ := h
    exact (keep_logOr h1).trans (keep_allocate h)
  | allocArm ptr sel sizes =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, x, -, ⟨k, s1⟩, h1, h⟩ := h
    split at h
    · exact (keep_logOr h1).trans (keep_allocate h)
    · simp at h
  | cellAddress ptr cell =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, p, -, h⟩ := h
    exact keep_withMem h
  | allocFrames ptr size stop startInverse tail =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, sp, -, h⟩ := h
    split_ifs at h
    · simp [bind_ok] at h
    · rw [bind_ok] at h
      obtain ⟨⟨n, s1⟩, h1, h⟩ := h
      exact (keep_logOr h1).trans (keep_allocate h)
  | witnessStack name base len =>
    simp only [runHint, bind_ok] at h
    obtain ⟨bs, -, ⟨v, s1⟩, h1, h⟩ := h
    exact (pop_entry h1).1.trans (keep_withMem h)
  | witnessHeap name ptr lo len =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, ⟨b, s1⟩, h1, bl, -, ⟨v, s2⟩, h2, h⟩ := h
    exact ((keep_heapBase h1).trans (pop_entry h2).1).trans (keep_withMem h)
  | log2Ceil bits dst nbits floor =>
    simp only [runHint, bind_ok] at h
    obtain ⟨⟨b, s1⟩, h1, d, -, h⟩ := h
    exact (keep_bitsBase h1).trans (keep_withMem h)
  | keccakFree name => exact absurd rfl (hk name)
  | bitDecompose value bits nbits =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, ⟨b, s1⟩, h1, h⟩ := h
    exact (keep_bitsBase h1).trans (keep_withMem h)
  | bitDecomposeExp value bits nbits =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, n, -, ⟨b, s1⟩, h1, h⟩ := h
    exact (keep_bitsBase h1).trans (keep_withMem h)
  | windowsExp value dest pos start width count =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, ⟨b, s1⟩, h1, h⟩ := h
    exact (keep_bitsBase h1).trans (keep_withMem h)
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, n, -, h⟩ := h
    split at h
    · simp only [bind_ok] at h
      obtain ⟨st, -, ⟨b, s1⟩, h1, h⟩ := h
      exact (keep_bitsBase h1).trans (keep_withMem h)
    · simp only [bind_ok] at h
      obtain ⟨c', -, st, -, ⟨b, s1⟩, h1, h⟩ := h
      exact (keep_bitsBase h1).trans (keep_withMem h)
  | fieldLimbs value base len =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, b, -, h⟩ := h
    exact keep_withMem h
  | inverse value dst =>
    simp only [runHint, bind_ok] at h
    obtain ⟨c, -, d, -, h⟩ := h
    exact keep_withMem h

/-- **A `keccakFree` hint leaves its stream's entry at the cursor pending.** -/
theorem runHint_keccakFree {C : Ctx} {s s' : St} {S : String} (h : runHint C s (.keccakFree S) = .ok s') :
    s'.pc = s.pc ∧ s'.keccak = s.keccak ∧ s'.steps = s.steps ∧ ∃ es e, C.streams[S]? = some es ∧
      es[s.cursor.getD S 0]? = some e ∧ s'.free = some (e.getD 0 0, e.getD 1 0) := by
  simp only [runHint, bind_ok, pure_ok] at h
  obtain ⟨⟨v, s1⟩, h1, rfl⟩ := h
  obtain ⟨hk, es, hes, he⟩ := pop_entry h1
  exact ⟨hk.pc, hk.keccak, hk.steps, es, v, hes, he, rfl⟩

/-- An instruction other than `KECCAK` keeps the pending entry. -/
theorem runOp_free {C : Ctx} {s s' : St} {op : Op} (hk : ∀ i t o m f, op ≠ .keccak i t o m f)
    (e : runOp C s op = .ok s') : s'.free = s.free := by
  cases op with
  | xor a b c =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, _, _, _, _, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    rfl
  | mul a b c =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, _, _, _, _, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    rfl
  | set o k =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, s1, hs1, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    rfl
  | deref o1 o2 o3 mode =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, p, _, e⟩ := e
    split_ifs at e
    · simp [bind_ok] at e
    simp only [bind_ok] at e
    obtain ⟨⟨a2, s2⟩, hlog, _, _, s3, hs3, e⟩ := e
    simp only [pure_ok] at e; subst e
    obtain ⟨D, rfl⟩ := St.derefCell_dl hlog
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs3
    rfl
  | jump c d f =>
    simp only [runOp, bind_ok] at e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s1, hs1, e⟩ := e
    obtain ⟨m, _, rfl⟩ := St.withMem_ok hs1
    split_ifs at e
    · simp only [pure_ok] at e; subst e; rfl
    · simp only [bind_ok, pure_ok] at e
      obtain ⟨⟨pc', s2⟩, e2, ⟨fp', s3⟩, e3, rfl⟩ := e
      obtain ⟨D2, rfl⟩ := St.logOr_dl e2
      obtain ⟨D3, rfl⟩ := St.logOr_dl e3
      rfl
  | keccak i t o m f => exact absurd rfl (hk i t o m f)

/-- A pc of the program is below `2^63`. -/
theorem pc_lt_of_op {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (hC : Ctx.of prog adv = .ok C) {pc : ℕ}
    {op : Op} (hop : C.ops[pc]? = some op) : pc < 2 ^ 63 := by
  have h1 := (Array.getElem?_eq_some_iff.mp hop).1
  rw [(ctx_of_spec hC).1] at h1
  have h2 : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  omega


/-! ## The executor against the machine -/

/-- The executor's cursors and pending entry as the machine's. -/
def freeMOf (s : St) : FreeM := (fun S ↦ s.cursor.getD S 0, s.free)

/-- A hint moves the machine's cursor of stream `S` by the entry it pops of it. -/
theorem freeHint_fst (C : Ctx) (m : FreeM) (h : Hint) (S : String) :
    (freeHint C m h).1 S = m.1 S + if popsOn S h then 1 else 0 := by
  cases h <;> simp [freeHint, freeBump, popsOn]

/-- **A hint on the machine.** -/
theorem runHint_freeM {C : Ctx} {s s' : St} {h : Hint} (e : runHint C s h = .ok s') :
    freeMOf s' = freeHint C (freeMOf s) h ∧ s'.pc = s.pc ∧ s'.keccak = s.keccak ∧ s'.steps = s.steps := by
  have hc : (fun S ↦ s'.cursor.getD S 0) = (freeHint C (freeMOf s) h).1 :=
    funext fun S ↦ (runHint_cursor e S).trans (freeHint_fst C (freeMOf s) h S).symm
  by_cases hk : ∃ S, h = .keccakFree S
  · obtain ⟨S, rfl⟩ := hk
    obtain ⟨hp, hkk, hst, es, v, hes, hv, hf⟩ := runHint_keccakFree e
    have hat : streamEntry C S (s.cursor.getD S 0) = v := by
      rw [streamEntry, hes, Option.getD_some, hv, Option.getD_some]
    refine ⟨Prod.ext hc ?_, hp, hkk, hst⟩
    simp only [freeMOf, freeHint, hf, hat]
  · have k := runHint_keep (fun S e ↦ hk ⟨S, e⟩) e
    refine ⟨Prod.ext hc ?_, k.pc, k.keccak, k.steps⟩
    show s'.free = (freeHint C (freeMOf s) h).2
    rw [k.free]
    cases h <;> first | rfl | exact absurd ⟨_, rfl⟩ hk

/-- **The hints at a pc on the machine.** -/
theorem hints_freeM {C : Ctx} : ∀ (l : List Hint) (s s' : St), l.foldlM (runHint C) s = .ok s' →
    freeMOf s' = l.foldl (freeHint C) (freeMOf s) ∧ s'.pc = s.pc ∧ s'.keccak = s.keccak ∧ s'.steps = s.steps
  | [], s, s', h => by
    simp only [List.foldlM_nil, pure_ok] at h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | x :: l, s, s', h => by
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨s1, h1, h⟩ := h
    obtain ⟨m1, p1, k1, t1⟩ := runHint_freeM h1
    obtain ⟨m2, p2, k2, t2⟩ := hints_freeM l s1 s' h
    rw [List.foldl_cons, ← m1]
    exact ⟨m2, p2.trans p1, k2.trans k1, t2.trans t1⟩


/-! ## On the reference run -/

/-- The reference run's pc at a state of it. -/
theorem refPcs_getElem? {κ n : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ} {s : St} {adv : Advice} {C : Ctx}
    {op : Op} (hC : Ctx.of prog adv = .ok C) (hop : C.ops[s.pc]? = some op) (hk : s.steps < n)
    (hrun : run prog img s.steps Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) :
    (refPcs prog img n)[s.steps]? = some s.pc := by
  simp [refPcs, hk, hrun, pcIdx_gpow (pc_lt_of_op hC hop)]

/-- **The executor's cursors, pending entry and `KECCAK` steps are the machine's** after the reference run's pcs
so far. -/
def FreeRef {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ) (C : Ctx) (s : St) : Prop :=
  freeMOf s = freeRun C FreeM.init (refPcs prog img s.steps) ∧
    (freeVals C FreeM.init (refPcs prog img s.steps)).length = s.keccak.size

theorem FreeRef.init {κ : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ} {C : Ctx} {adv : Advice} {m : Mem} :
    FreeRef prog img C (initSt C adv m) := by
  refine ⟨Prod.ext (funext fun S ↦ ?_) rfl, rfl⟩
  simp [freeMOf, initSt, refPcs, freeRun, FreeM.init]

/-- **A step on the reference run keeps `FreeRef`**: its hints, then its instruction. -/
theorem FreeRef.step {κ : ℕ} {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} {img : MemoryImage κ}
    {s s1 s' : St} {op : Op} (hC : Ctx.of prog adv = .ok C)
    (hrun : run prog img s.steps Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) (hop : C.ops[s.pc]? = some op)
    (h : FreeRef prog img C s) (e1 : (pcHints C s.pc).foldlM (runHint C) s = .ok s1) (e : runOp C s1 op = .ok s')
    (hst : s'.steps = s.steps) : FreeRef prog img C { s' with steps := s'.steps + 1 } := by
  obtain ⟨hm1, hp1, hk1, -⟩ := hints_freeM _ s s1 e1
  have htr : refPcs prog img (s.steps + 1) = refPcs prog img s.steps ++ [s.pc] := by
    rw [refPcs, List.range_succ, List.map_append, ← refPcs]
    simp [hrun, pcIdx_gpow (pc_lt_of_op hC hop)]
  have hc' : (fun S ↦ s'.cursor.getD S 0) = (fun S ↦ s1.cursor.getD S 0) := by rw [runOp_cursor e]
  show (freeMOf s' = _ ∧ _)
  rw [hst, htr, freeVals_append]
  rw [h.1] at hm1
  refine ⟨?_, ?_⟩
  · rw [show freeRun C FreeM.init (refPcs prog img s.steps ++ [s.pc]) =
        freeStep C (freeRun C FreeM.init (refPcs prog img s.steps)) s.pc by simp [freeRun, List.foldl_append]]
    unfold freeStep
    rw [hop]
    by_cases hko : ∃ ins tok out imm f, op = .keccak ins tok out imm f
    · obtain ⟨ins, tok, out, imm, f, rfl⟩ := hko
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := keccak_ok e
      show ((fun S ↦ s1.cursor.getD S 0), if f.free then none else s1.free) = _
      have h1 : (fun S ↦ s1.cursor.getD S 0) =
          (freeHintsAt C s.pc (freeRun C FreeM.init (refPcs prog img s.steps))).1 := congrArg Prod.fst hm1
      have h2 : s1.free = (freeHintsAt C s.pc (freeRun C FreeM.init (refPcs prog img s.steps))).2 :=
        congrArg Prod.snd hm1
      cases hf : f.free <;> simp only [hf, Bool.false_eq_true, ↓reduceIte, h1, h2]
    · have hk' : ∀ i t o m f, op ≠ .keccak i t o m f := fun i t o m f h ↦ hko ⟨i, t, o, m, f, h⟩
      have hm' : freeMOf s' = freeMOf s1 := Prod.ext hc' (runOp_free hk' e)
      rw [hm', hm1]
      cases op with
      | keccak i t o m f => exact absurd rfl (hk' i t o m f)
      | _ => rfl
  · rw [List.length_append, h.2]
    simp only [freeVals, freeValAt, hop, List.append_nil]
    by_cases hko : ∃ ins tok out imm f, op = .keccak ins tok out imm f
    · obtain ⟨ins, tok, out, imm, f, rfl⟩ := hko
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := keccak_ok e
      simp [hk1]
    · have hk' : ∀ i t o m f, op ≠ .keccak i t o m f := fun i t o m f h ↦ hko ⟨i, t, o, m, f, h⟩
      rw [show s'.keccak = s.keccak from (runOp_keep hk' e).1.trans hk1]
      cases op with
      | keccak i t o m f => exact absurd rfl (hk' i t o m f)
      | _ => rfl

/-- **A `KECCAK` on the reference run takes `vTrace` of the reference run's pcs at its index**, after the hints at
its pc (`Mode.FreeAt`), the reference run's free `KECCAK`s finding values (`FreeHinted`). -/
theorem freeAt_ref {κ n : ℕ} {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} {img : MemoryImage κ} {s s1 : St}
    (hC : Ctx.of prog adv = .ok C) (hk : s.steps < n)
    (hrun : run prog img s.steps Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩)
    (h : FreeRef prog img C s) (hfree : FreeHinted C (refPcs prog img n))
    (e : (pcHints C s.pc).foldlM (runHint C) s = .ok s1) : Mode.FreeAt C (vTrace C (refPcs prog img n)) s1 := by
  obtain ⟨hm1, hp1, hk1, -⟩ := hints_freeM _ s s1 e
  intro ins tok out imm flags hop
  rw [hp1] at hop
  have hget := refPcs_getElem? hC hop hk hrun
  have htake := refPcs_take prog img (Nat.le_of_lt hk)
  have hfr : s1.free = (freeHintsAt C s.pc (freeRun C FreeM.init (refPcs prog img s.steps))).2 := by
    rw [← h.1]; exact congrArg Prod.snd hm1
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have := hfree s.steps s.pc ins tok out imm flags hget hop hf
    rwa [htake, ← hfr] at this
  · have hv := vTrace_at hget hop
    rw [htake, h.2] at hv
    rw [hk1, hv, hfr]

end

end LeanVM.Guest.EndExec
