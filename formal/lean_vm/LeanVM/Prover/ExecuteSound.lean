module

public import LeanVM.Prover.ExecuteLinked
import all Init.Data.Nat.Power2.Basic
public import LeanVM.Prover.ExecuteOp
public import LeanVM.Prover.ExecuteKeccak
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Generator
import Mathlib.Tactic.NormNum

/-!
# The executor is sound

`execute_sound`: an execution the executor returns is a valid execution of the program on the public
input, whatever the program, its hints and its streams. A step's hints keep its registers and only
extend the memory, and its instruction is a step of the ISA on every final memory extending the
state after it, with hinted values giving the one it took (`step_spec`); by induction on the loop's
fuel, the run from the initial state is a walk to the final state on the final image (`loop_spec`,
`Walk`). A step's successor does not depend on the hinted values (`executeWith_free_eq`), so a walk
never returns to registers it left (`Walk.nodup`): the execution's first hinted value for a step's
registers is the one that step took (`Execution.keccakFreeAt_of_nodup`), and the run with them
reaches the final state (`Walk.run`). The memory stays sound (`step_sound`), so the final memory's
links agree and its `used` is at most `maxCells`: the image's size is the least power of two
covering `used`, between `2` and `maxCells`.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

theorem runOp_spec {C : Ctx} {s s' : St} {ins : LeanIsaInstruction} {op : Op} (hs : s.Good)
    (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size) (hop : OpOf ins op)
    (e : runOp C s op = .ok s') : OpSpec ins C.ops.size s s' := by
  cases op <;> cases ins <;> simp only [OpOf] at hop
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact xor_spec hs hfp hpc e
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact mul_spec hs hfp hpc e
  · obtain ⟨rfl, rfl⟩ := hop; exact set_spec hs hfp hpc e
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop; exact deref_spec hs hfp hpc e
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact jump_spec hs hfp hpc e
  · obtain ⟨rfl, rfl, rfl, l, rfl, hl⟩ := hop; exact keccak_spec rfl hl hs hfp hpc e

/-- What a successful step gives. -/
structure StepSpec (ins : LeanIsaInstruction) (nops : ℕ) (s s' : St) : Prop where
  good : s'.Good
  le : s.mem ≤ s'.mem
  steps : s'.steps = s.steps + 1
  pc : s'.pc ≤ nops
  fp : s'.fp < maxCells
  /-- The hinted values taken: none, or the step's, with its registers. -/
  keccakFree : s'.keccakFree = s.keccakFree ∨ ∃ v, s'.keccakFree = s.keccakFree.push (s.pc, s.fp, v)
  exec : ∀ M rd (free : Registers K → Vector UInt8 18), s'.mem ≤ M → Final M rd →
    (∀ v, s'.keccakFree = s.keccakFree.push (s.pc, s.fp, v) → free ⟨g ^ s.pc, g ^ s.fp⟩ = v) →
    executeWith rd free ⟨g ^ s.pc, g ^ s.fp⟩ ins = some ⟨g ^ s'.pc, g ^ s'.fp⟩

theorem step_spec {C : Ctx} {s s' : St} {ins : LeanIsaInstruction} (hs : s.Good)
    (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (hins : ∀ op, C.ops[s.pc]? = some op → OpOf ins op) (e : step C s = .ok s') :
    StepSpec ins C.ops.size s s' := by
  simp only [step, bind_ok] at e
  obtain ⟨s1, h1, e⟩ := e
  rw [mapError_ok] at h1
  have f1 := hints_follows _ s s1 hs h1
  split at e
  · rename_i op hop
    rw [bind_ok] at e
    obtain ⟨s2, h2, e⟩ := e
    rw [mapError_ok] at h2
    simp only [pure_ok] at e; subst e
    have o := runOp_spec f1.good (by rw [f1.fp]; exact hfp) (by rw [f1.pc]; exact hpc)
      (hins op hop) h2
    refine ⟨⟨o.good.wf, o.good.dl⟩, Mem.le_trans f1.le o.le, by rw [o.steps, f1.steps], o.pc, o.fp,
      ?_, fun M rd free hM hF hfree ↦ ?_⟩
    · rw [← f1.keccakFree, ← f1.pc, ← f1.fp]; exact o.keccakFree
    · have := o.exec M rd free hM hF (by rw [f1.keccakFree, f1.pc, f1.fp]; exact hfree)
      rw [f1.pc, f1.fp] at this
      exact this
  · simp at e

theorem gpow_lt (n : ℕ) (h : n < 2 ^ 30) : n < 2 ^ 64 - 1 :=
  lt_of_lt_of_le h (by norm_num)

/-! ## The executor's walk -/

theorem step_free_eq {κ : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ}
    {f1 f2 : Registers K → Vector UInt8 18} {r r1 r2 : Registers K}
    (h1 : LeanVM.Semantics.step prog img f1 r = some r1)
    (h2 : LeanVM.Semantics.step prog img f2 r = some r2) : r1 = r2 := by
  cases hf : prog.fetch r.pc with
  | none => rw [step_eq_none_of_fetch_eq_none hf] at h1; cases h1
  | some ins =>
    rw [step_of_fetch_eq_some hf] at h1 h2
    exact executeWith_free_eq h1 h2

/-- The executor's run on a final image: from `r`, the registers it steps from (`rs`) and the
hinted values it takes with their registers (`L`), each step one of the ISA's under hinted values
giving the one it takes, to the final state. -/
inductive Walk (prog : LeanIsaProgram) {κ : ℕ} (img : MemoryImage κ) :
    Registers K → List (Registers K) → List (Registers K × Vector UInt8 18) → Prop
  | halt : Walk prog img (Registers.final prog) [] []
  | step {r r' : Registers K} {rs : List (Registers K)} {L : List (Registers K × Vector UInt8 18)}
      (v : Option (Vector UInt8 18)) (hne : r ≠ Registers.final prog)
      (h : ∀ free : Registers K → Vector UInt8 18, (∀ x ∈ v, free r = x) →
        LeanVM.Semantics.step prog img free r = some r')
      (w : Walk prog img r' rs L) : Walk prog img r (r :: rs) (v.toList.map (r, ·) ++ L)

section Walk

variable {prog : LeanIsaProgram} {κ : ℕ} {img : MemoryImage κ}

/-- A walk is a run, under hinted values giving each step's. -/
theorem Walk.run {r : Registers K} {rs : List (Registers K)}
    {L : List (Registers K × Vector UInt8 18)} (w : Walk prog img r rs L)
    (free : Registers K → Vector UInt8 18) (hfree : ∀ x ∈ L, free x.1 = x.2) :
    LeanVM.Semantics.run prog img free rs.length r = some (Registers.final prog) := by
  induction w with
  | halt => rfl
  | @step r r' rs L v hne h w ih =>
    rw [List.length_cons, run_succ_of_ne_final hne,
      h free fun x hx ↦ hfree (r, x) (List.mem_append_left _ (by
        rw [Option.mem_def] at hx; simp [hx]))]
    exact ih fun x hx ↦ hfree x (List.mem_append_right _ hx)

/-- Two walks from the same registers take as many steps. -/
theorem Walk.length_eq {r : Registers K} {rs rs' : List (Registers K)}
    {L L' : List (Registers K × Vector UInt8 18)} (w : Walk prog img r rs L)
    (w' : Walk prog img r rs' L') : rs.length = rs'.length := by
  induction w generalizing rs' L' with
  | halt => cases w' with
    | halt => rfl
    | step _ hne _ _ => exact absurd rfl hne
  | step v hne h w ih =>
    cases w' with
    | halt => exact absurd rfl hne
    | step v' _ h' w' =>
      have e := step_free_eq (h (fun _ ↦ v.getD (Vector.replicate 18 0)) fun x hx ↦ by
          rw [Option.mem_def] at hx; simp [hx])
        (h' (fun _ ↦ v'.getD (Vector.replicate 18 0)) fun x hx ↦ by
          rw [Option.mem_def] at hx; simp [hx])
      subst e
      rw [List.length_cons, List.length_cons, ih w']

/-- A walk from each registers it steps from, no longer. -/
theorem Walk.suffix {r x : Registers K} {rs : List (Registers K)}
    {L : List (Registers K × Vector UInt8 18)} (w : Walk prog img r rs L) (hx : x ∈ rs) :
    ∃ rs' L', Walk prog img x rs' L' ∧ rs'.length ≤ rs.length := by
  induction w with
  | halt => simp at hx
  | step v hne h w ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, _, .step v hne h w, le_rfl⟩
    · obtain ⟨rs', L', w', hl⟩ := ih hx
      exact ⟨rs', L', w', by rw [List.length_cons]; omega⟩

/-- **A walk never returns to registers it left.** -/
theorem Walk.nodup {r : Registers K} {rs : List (Registers K)}
    {L : List (Registers K × Vector UInt8 18)} (w : Walk prog img r rs L) : rs.Nodup := by
  induction w with
  | halt => exact List.nodup_nil
  | @step r r' rs L v hne h w ih =>
    refine List.nodup_cons.mpr ⟨fun hr ↦ ?_, ih⟩
    obtain ⟨rs', L', w', hl⟩ := w.suffix hr
    have := w'.length_eq (.step v hne h w)
    rw [List.length_cons] at this
    omega

/-- A walk takes at most one hinted value a step, with the step's registers. -/
theorem Walk.keys {r : Registers K} {rs : List (Registers K)}
    {L : List (Registers K × Vector UInt8 18)} (w : Walk prog img r rs L) :
    (L.map (·.1)).Sublist rs := by
  induction w with
  | halt => exact List.Sublist.slnil
  | step v hne h w ih =>
    cases v with
    | none => exact ih.cons _
    | some v => exact ih.cons_cons _

end Walk

/-- A recorded hinted value as an execution's entry: its registers and the value. -/
def kEntry (x : ℕ × ℕ × Vector UInt8 18) : Registers K × Vector UInt8 18 :=
  (⟨g ^ x.1, g ^ x.2.1⟩, x.2.2)

/-- By induction on the fuel: the run from a state is a walk to the final state, on every final
memory extending the loop's last state, taking the hinted values the loop records. -/
theorem loop_spec {prog : LeanIsaProgram} {C : Ctx} (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i]) (n : ℕ) :
    ∀ (s sf : St), s.Good → s.mem.Sound → s.fp < maxCells → s.pc ≤ C.ops.size → loop C n s = .ok sf →
      sf.Good ∧ sf.mem.Sound ∧ s.mem ≤ sf.mem ∧ ∃ k, k ≤ n ∧ sf.steps = s.steps + k ∧
        ∃ ext : List (ℕ × ℕ × Vector UInt8 18), sf.keccakFree.toList = s.keccakFree.toList ++ ext ∧
        ∀ (M : Mem) {κ : ℕ} (img : MemoryImage κ), sf.mem ≤ M → Final M img.read →
          ∃ rs, rs.length = k ∧ Walk prog img ⟨g ^ s.pc, g ^ s.fp⟩ rs (ext.map kEntry) := by
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have halt : ∀ (n : ℕ) (s : St), s.Good → s.mem.Sound → s.pc = C.ops.size - 1 ∧ s.fp = 0 →
      s.Good ∧ s.mem.Sound ∧ s.mem ≤ s.mem ∧ ∃ k, k ≤ n ∧ s.steps = s.steps + k ∧
        ∃ ext : List (ℕ × ℕ × Vector UInt8 18), s.keccakFree.toList = s.keccakFree.toList ++ ext ∧
        ∀ (M : Mem) {κ : ℕ} (img : MemoryImage κ), s.mem ≤ M → Final M img.read →
          ∃ rs, rs.length = k ∧ Walk prog img ⟨g ^ s.pc, g ^ s.fp⟩ rs (ext.map kEntry) := by
    intro n s hs hS hh
    refine ⟨hs, hS, Mem.le_refl _, 0, Nat.zero_le _, rfl, [], by simp,
      fun M κ img _ _ ↦ ⟨[], rfl, ?_⟩⟩
    have hf : (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K) = Registers.final prog := by
      rw [hh.1, hh.2, hsize, pow_zero]; rfl
    rw [hf]
    exact .halt
  induction n with
  | zero =>
    intro s sf hs hS hfp hpc e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh
    · simp only [pure_ok] at e; subst e; exact halt _ s hs hS hh
  | succ n ih =>
    intro s sf hs hS hfp hpc e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh hout
    · simp only [pure_ok] at e; subst e; exact halt _ s hs hS hh
    rw [bind_ok] at e
    obtain ⟨s1, h1, e⟩ := e
    have hpc' : s.pc < C.ops.size := by
      have : 1 ≤ C.ops.size := hsize ▸ Nat.one_le_two_pow
      omega
    have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc'
    have sp := step_spec (ins := prog.instructions ⟨s.pc, hpc2⟩) hs hfp hpc' (fun op hop ↦ by
      obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
      exact hdec s.pc hpc2 h) h1
    obtain ⟨g1, S1, le1, k, hkn, hk, ext1, hext1, hwalk⟩ :=
      ih s1 sf sp.good (step_sound hs hS h1) sp.fp sp.pc e
    -- The hinted value the step took, if any.
    obtain ⟨v, hv0, hv⟩ : ∃ v : Option (Vector UInt8 18),
        s1.keccakFree.toList = s.keccakFree.toList ++ (v.toList.map fun x ↦ (s.pc, s.fp, x)) ∧
        ∀ x, s1.keccakFree = s.keccakFree.push (s.pc, s.fp, x) → x ∈ v := by
      rcases sp.keccakFree with h | ⟨x, h⟩
      · refine ⟨none, by simp [h], fun x hx ↦ ?_⟩
        have := congrArg Array.size (h.symm.trans hx)
        simp at this
      · refine ⟨some x, by simp [h], fun y hy ↦ ?_⟩
        have := congrArg (fun a ↦ a.back?) (h.symm.trans hy)
        simp only [Array.back?_push, Option.some.injEq, Prod.mk.injEq, true_and] at this
        rw [this]; rfl
    have hne : (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K) ≠ Registers.final prog := by
      intro hr
      simp only [Registers.final, LeanIsaProgram.pcFinal, Registers.mk.injEq] at hr
      refine hh ⟨?_, ?_⟩
      · rw [hsize]
        exact gpow_injOn (gpow_lt _ (lt_of_lt_of_le hpc' hsz))
          (gpow_lt _ (by rw [← hsize]; omega)) hr.1
      · exact gpow_injOn (gpow_lt _ (lt_trans hfp (by unfold maxCells; norm_num)))
          (gpow_lt 0 (by norm_num)) (hr.2.trans (pow_zero g).symm)
    refine ⟨g1, S1, Mem.le_trans sp.le le1, k + 1, by omega, by rw [hk, sp.steps]; omega,
      (v.toList.map fun x ↦ (s.pc, s.fp, x)) ++ ext1, by rw [hext1, hv0, List.append_assoc],
      fun M κ img hM hF ↦ ?_⟩
    obtain ⟨rs, hrs, w⟩ := hwalk M img hM hF
    refine ⟨⟨g ^ s.pc, g ^ s.fp⟩ :: rs, by rw [List.length_cons, hrs], ?_⟩
    have hmap : ((v.toList.map fun x ↦ (s.pc, s.fp, x)) ++ ext1).map kEntry =
        v.toList.map (⟨g ^ s.pc, g ^ s.fp⟩, ·) ++ ext1.map kEntry := by
      rw [List.map_append, List.map_map]; rfl
    rw [hmap]
    refine .step v hne (fun free hfree ↦ ?_) w
    rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute]
    exact sp.exec M img.read free (Mem.le_trans le1 hM) hF fun x hx ↦ hfree x (hv x hx)

theorem ctx_of_spec {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (h : Ctx.of prog adv = .ok C) :
    C.ops.size = 2 ^ prog.logSize ∧ ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i] := by
  simp only [Ctx.of, bind_ok, pure_ok] at h
  obtain ⟨ops, hops, rfl⟩ := h
  have hf := exMapM_ok _ _ _ hops
  have hlen : ops.length = 2 ^ prog.logSize := by rw [← hf.length_eq, List.length_finRange]
  have key : ∀ (j : Fin (2 ^ prog.logSize)) (op : Op),
      (decode (prog.instructions j)).elim (throw (j.val, Fault.badInstruction) :
        Except (ℕ × Fault) Op) pure = Except.ok op →
        OpOf (prog.instructions j) op := by
    intro j op h
    cases hd : decode (prog.instructions j) with
    | none => rw [hd] at h; simp at h
    | some op' =>
      rw [hd] at h
      simp only [Option.elim, pure_ok] at h
      subst h
      exact decode_ok hd
  refine ⟨by simp [hlen], fun i hi hi' ↦ ?_⟩
  have h1 := forall₂_getElem hf (i := i) (by simpa using hi) (by simpa [hlen] using hi)
  simp only [List.getElem_finRange, Fin.cast_mk] at h1
  simpa using key ⟨i, hi⟩ _ h1

theorem exbind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := bind_ok

theorem image_log {u : ℕ} (h2 : 2 ≤ u) (hu : u ≤ maxCells) :
    2 ^ Nat.log2 u.nextPowerOfTwo = u.nextPowerOfTwo ∧ u ≤ 2 ^ Nat.log2 u.nextPowerOfTwo ∧
      1 ≤ Nat.log2 u.nextPowerOfTwo ∧ Nat.log2 u.nextPowerOfTwo ≤ 28 := by
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo u
  have hle := Nat.le_nextPowerOfTwo u
  have hge := Nat.nextPowerOfTwo_le hu ⟨28, rfl⟩
  rw [hk, Nat.log2_two_pow]
  rw [hk] at hle hge
  refine ⟨rfl, hle, ?_, (Nat.pow_le_pow_iff_right (by norm_num)).mp hge⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hle; omega
  · exact hk

theorem log2_nextPowerOfTwo_le {u κ : ℕ} (h : u ≤ 2 ^ κ) : Nat.log2 u.nextPowerOfTwo ≤ κ := by
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo u
  have hle := Nat.nextPowerOfTwo_le h ⟨κ, rfl⟩
  rw [hk, Nat.log2_two_pow]
  rw [hk] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hle

/-- A well formed memory covering at least two cells and at most `maxCells`, its links agreeing, is
final on its own image. -/
theorem final_image {m : Mem} (hwf : m.WF) (h2 : 2 ≤ m.used) (hu : m.used ≤ maxCells)
    (hlinks : ∀ p ∈ m.links, m.peek p.1 = m.peek p.2) : Final m (MemoryImage.read m.image.snd) := by
  obtain ⟨-, hcov, -, hκ28⟩ := image_log h2 hu
  exact ⟨hwf, fun c hc ↦ MemoryImage.read_gpow
    (by change Nat.log2 m.used.nextPowerOfTwo < 64; omega) m.image.snd
    ⟨c, lt_of_lt_of_le hc hcov⟩, hlinks⟩

/-- **The executor is sound**, on its tabulated program: an execution it returns is a valid
execution of the program on the public input, no registers holding two hinted values. -/
theorem executeIn_spec {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice} {C : Ctx}
    {t : Execution prog} (hC : Ctx.of prog adv = .ok C) (h : executeIn C prog input adv = .ok t) :
    ValidExecution prog input t ∧ (t.keccakFree.map (·.1)).Nodup := by
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  unfold executeIn at h
  split_ifs at h with hmf
  · simp [bind_ok] at h
  simp only [bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  simp only [pure_ok] at h; subst h
  rw [mapError_ok, exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  have hA0 : Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ (fun _ ↦ 0) :=
    ⟨⟨⟨fun c k h ↦ by simp [Mem.cellOf] at h, fun c h ↦ by simp [Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Mem.get] at h, fun c d k h ↦ by simp [Mem.cellOf] at h,
      fun c k h ↦ by simp [Mem.cellOf] at h, rfl,
      show max adv.mainFrame 2 ≤ maxCells by unfold maxCells at hmf ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  have hS1 := hA0.self.put (by unfold maxCells; norm_num) hm1
  have hS2 := hS1.put (by unfold maxCells; norm_num) hmem
  obtain ⟨le1, -, g1⟩ := Mem.put_ok hA0.wf hm1
  obtain ⟨le2, -, g2⟩ := Mem.put_ok hS1.wf hmem
  obtain ⟨gs, hSf, les, k, hkn, hk, ext, hext, hwalk⟩ := loop_spec hsize hdec maxSteps _ s
    ⟨hS2.wf, Dlog.ok_empty.grow _⟩ hS2 (by unfold maxCells; norm_num) (Nat.zero_le _) hloop
  have hu2 : 2 ≤ s.mem.used :=
    le_trans (le_max_right _ _) (le_trans le1.used (le_trans le2.used les.used))
  obtain ⟨-, -, hκ1, hκ28⟩ := image_log hu2 hSf.used
  have hF := final_image gs.wf hu2 hSf.used fun p hp ↦ (hSf.links p hp).1
  obtain ⟨rs, hrs, w⟩ := hwalk s.mem s.mem.image.snd (Mem.le_refl _) hF
  simp only [List.nil_append] at hext
  have hL : (s.keccakFree.toList.map fun (pc, fp, v) ↦ ((⟨g ^ pc, g ^ fp⟩ : Registers K), v)) =
      ext.map kEntry := by
    rw [hext]; rfl
  have hn : ((ext.map kEntry).map (·.1)).Nodup := w.keys.nodup w.nodup
  have hinit : (Registers.initial : Registers K) = ⟨g ^ 0, g ^ 0⟩ := by rw [pow_zero]; rfl
  rw [Nat.zero_add] at hk
  refine ⟨⟨⟨hκ1, le_trans hκ28 (by decide), ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hF.get (Mem.le_trans le2 les) g1
  · exact hF.get les g2
  · show LeanVM.Semantics.run prog _ (Execution.keccakFreeAt ⟨_, _, _, _⟩) s.steps _ = _
    rw [hinit, hk, ← hrs]
    exact w.run _ fun x hx ↦ Execution.keccakFreeAt_of_nodup (prog := prog) ⟨_, s.mem.image.snd, s.steps, _⟩
      (hL ▸ hn) (hL ▸ hx)
  · show (s.keccakFree.toList.map _).length ≤ 2 ^ 30
    rw [hL]
    have := w.keys.length_le
    rw [List.length_map] at this
    rw [List.length_map] at this ⊢
    exact le_trans this (by rw [hrs]; exact le_trans hkn (by unfold maxSteps; norm_num))
  · show (List.map _ (s.keccakFree.toList.map _)).Nodup
    rw [hL]; exact hn

/-- **The executor is sound**: an execution it returns is a valid execution of the program on the
public input, for every program, hint list and stream. -/
theorem execute_sound {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice}
    {t : Execution prog} (h : execute prog input adv = .ok t) : ValidExecution prog input t := by
  simp only [execute, bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  exact (executeIn_spec hC h).1

/-- The executor's execution takes each of its hinted values at its registers' first entry. -/
theorem execute_keccakFreeAt {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice}
    {t : Execution prog} (h : execute prog input adv = .ok t) :
    ∀ x ∈ t.keccakFree, t.keccakFreeAt x.1 = x.2 := by
  simp only [execute, bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  exact fun x hx ↦ t.keccakFreeAt_of_nodup (executeIn_spec hC h).2 hx

end

end LeanVM.Prover.Exec
