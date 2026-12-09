module

public import LeanVM.Prover.ExecuteLinked
import all Init.Data.Nat.Power2.Basic
public import LeanVM.Prover.ExecuteOp
import LeanVM.Prover.ExecuteKeccak
public import LeanVM.Prover.ExecuteRows
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Generator
import Mathlib.Tactic.NormNum

/-!
# The executor is sound

`execute_sound`: an execution the executor returns is a valid execution of the program on the
public input, whatever the program, its hints and its streams. A step's hints keep its registers
and only extend the memory, and its instruction is a step of the ISA on every final memory
extending the state after it (`step_spec`); by induction on the loop's fuel, the run from the
initial state reaches the final state on the final image (`loop_spec`). The memory stays sound
(`step_sound`), so the final memory's links agree and its `used` is at most `maxCells`: the image's
size is the least power of two covering `used`, between `2` and `maxCells`.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

theorem runOp_spec {C : Ctx} {s s' : St} {ins : LeanIsaInstruction} {op : Op} (hs : s.Good)
    (hS : s.mem.Sound) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size) (hop : OpOf ins op)
    (e : runOp C s op = .ok s') : OpSpec ins C.ops.size s s' := by
  cases op <;> cases ins <;> simp only [OpOf] at hop
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact xor_spec hs hS hfp hpc e
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact mul_spec hs hS hfp hpc e
  · obtain ⟨rfl, rfl⟩ := hop; exact set_spec hs hfp hpc e
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop; exact deref_spec hs hS hfp hpc e
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact jump_spec hs hfp hpc e
  · exact keccak_spec rfl hs hS hfp hpc e

/-- What a successful step gives. -/
structure StepSpec (C : Ctx) (ins : LeanIsaInstruction) (nops : ℕ) (s s' : St) : Prop where
  good : s'.Good
  le : s.mem ≤ s'.mem
  steps : s'.steps = s.steps + 1
  pc : s'.pc ≤ nops
  fp : s'.fp < maxCells
  exec : ∀ M rd, s'.mem ≤ M → Final M rd →
    executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ ins = some ⟨g ^ s'.pc, g ^ s'.fp⟩
  /-- A `KECCAK` records its step; another instruction records none. -/
  keccak : if ins.opcode = .keccak then ∃ x : KStep, x.pc = s.pc ∧ x.fp = s.fp ∧
    s'.keccak = s.keccak.push x else s'.keccak = s.keccak
  /-- The `KECCAK` steps' invariant. -/
  kinv : ∀ outs, KInv C s outs → ∃ outs', KInv C s' outs'

theorem step_spec {C : Ctx} {s s' : St} {ins : LeanIsaInstruction} (hs : s.Good)
    (hS : s.mem.Sound) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (hins : ∀ op, C.ops[s.pc]? = some op → OpOf ins op) (e : step C s = .ok s') :
    StepSpec C ins C.ops.size s s' := by
  simp only [step, bind_ok] at e
  obtain ⟨s1, h1, e⟩ := e
  rw [mapError_ok] at h1
  have f1 := hints_follows _ s s1 hs h1
  have g1 := hints_sound _ s s1 hS h1
  split at e
  · rename_i op hop
    rw [bind_ok] at e
    obtain ⟨s2, h2, e⟩ := e
    rw [mapError_ok] at h2
    simp only [pure_ok] at e; subst e
    have hop1 := hins op hop
    have o := runOp_spec f1.good g1 (by rw [f1.fp]; exact hfp) (by rw [f1.pc]; exact hpc) hop1 h2
    refine ⟨⟨o.good.wf, o.good.dl⟩, Mem.le_trans f1.le o.le, by rw [o.steps, f1.steps], o.pc, o.fp,
      fun M rd hM hF ↦ ?_, ?_, fun outs hk ↦ ?_⟩
    · have := o.exec M rd hM hF
      rw [f1.pc, f1.fp] at this
      exact this
    · show if ins.opcode = .keccak then ∃ x : KStep, x.pc = s.pc ∧ x.fp = s.fp ∧
        s2.keccak = s.keccak.push x else s2.keccak = s.keccak
      cases op with
      | keccak i t o' m f =>
        cases ins <;> simp only [OpOf] at hop1
        obtain ⟨-, -, -, -, -, hk⟩ := keccak_mem g1 h2
        simp only [LeanIsaInstruction.opcode, ↓reduceIte]
        exact ⟨_, f1.pc, f1.fp, by rw [hk, f1.keccak]⟩
      | _ =>
        cases ins <;> simp only [OpOf] at hop1
        simp only [LeanIsaInstruction.opcode, reduceCtorEq, ↓reduceIte]
        exact (runOp_keep (fun _ _ _ _ _ h ↦ by cases h) h2).1.trans f1.keccak
    · have hk1 : KInv C s1 outs := hk.mono f1.le f1.keccak f1.live
      cases op with
      | keccak i t o' m f =>
        obtain ⟨outs', h', -⟩ := keccak_kinv hk1 g1 (by rw [f1.fp]; exact hfp)
          (by rw [f1.pc]; exact hop) h2
        exact ⟨outs', h'.mono (Mem.le_refl _) rfl rfl⟩
      | _ =>
        obtain ⟨hkk, hll⟩ := runOp_keep (fun _ _ _ _ _ h ↦ by cases h) h2
        exact ⟨outs, hk1.mono o.le hkk hll⟩
  · simp at e

theorem gpow_lt (n : ℕ) (h : n < 2 ^ 30) : n < 2 ^ 64 - 1 :=
  lt_of_lt_of_le h (by norm_num)

/-- The registers of a recorded `KECCAK` step. -/
def KStep.regs (x : KStep) : Registers K := ⟨g ^ x.pc, g ^ x.fp⟩

/-- By induction on the fuel: the run from a state reaches the final state, on every final
memory extending the loop's last state, and its `KECCAK` steps are those the loop records. -/
theorem loop_spec {prog : LeanIsaProgram} {C : Ctx} (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i]) (n : ℕ) :
    ∀ (s sf : St), s.Good → s.mem.Sound → s.fp < maxCells → s.pc ≤ C.ops.size → loop C n s = .ok sf →
      sf.Good ∧ sf.mem.Sound ∧ s.mem ≤ sf.mem ∧
        (∀ outs, KInv C s outs → ∃ outs', KInv C sf outs') ∧
        ∃ k, k ≤ n ∧ sf.steps = s.steps + k ∧ ∃ ext : List KStep, sf.keccak.toList = s.keccak.toList ++ ext ∧
        ∀ (M : Mem) {κ : ℕ} (img : MemoryImage κ), sf.mem ≤ M → Final M img.read →
          run prog img k ⟨g ^ s.pc, g ^ s.fp⟩ = some (Registers.final prog) ∧
            keccakStepsInRun prog img k ⟨g ^ s.pc, g ^ s.fp⟩ = ext.map KStep.regs := by
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have halt : ∀ (n : ℕ) (s : St), s.Good → s.mem.Sound → s.pc = C.ops.size - 1 ∧ s.fp = 0 →
      s.Good ∧ s.mem.Sound ∧ s.mem ≤ s.mem ∧ (∀ outs, KInv C s outs → ∃ outs', KInv C s outs') ∧
        ∃ k, k ≤ n ∧ s.steps = s.steps + k ∧ ∃ ext : List KStep, s.keccak.toList = s.keccak.toList ++ ext ∧
        ∀ (M : Mem) {κ : ℕ} (img : MemoryImage κ), s.mem ≤ M → Final M img.read →
          run prog img k ⟨g ^ s.pc, g ^ s.fp⟩ = some (Registers.final prog) ∧
            keccakStepsInRun prog img k ⟨g ^ s.pc, g ^ s.fp⟩ = ext.map KStep.regs := by
    intro n s hs hS hh
    refine ⟨hs, hS, Mem.le_refl _, fun outs h ↦ ⟨outs, h⟩, 0, Nat.zero_le _, rfl, [], by simp,
      fun M κ img _ _ ↦ ⟨?_, rfl⟩⟩
    rw [run_zero, hh.1, hh.2, hsize, pow_zero]
    rfl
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
    have sp := step_spec (ins := prog.instructions ⟨s.pc, hpc2⟩) hs hS hfp hpc' (fun op hop ↦ by
      obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
      exact hdec s.pc hpc2 h) h1
    obtain ⟨g1, S1, le1, kinv1, k, hkn, hk, ext1, hext1, hrun⟩ :=
      ih s1 sf sp.good (step_sound hs hS h1) sp.fp sp.pc e
    have hstep : ∃ ext0 : List KStep, s1.keccak.toList = s.keccak.toList ++ ext0 ∧
        ext0.map KStep.regs = if (prog.instructions ⟨s.pc, hpc2⟩).opcode = .keccak then
          [⟨g ^ s.pc, g ^ s.fp⟩] else [] := by
      have := sp.keccak
      split_ifs at this ⊢ with hkc
      · obtain ⟨x, hxp, hxf, hx⟩ := this
        exact ⟨[x], by rw [hx, Array.toList_push], by simp [KStep.regs, hxp, hxf]⟩
      · exact ⟨[], by rw [this, List.append_nil], rfl⟩
    obtain ⟨ext0, hext0, hmap0⟩ := hstep
    refine ⟨g1, S1, Mem.le_trans sp.le le1, fun outs h ↦ ?_, k + 1, by omega, by rw [hk, sp.steps]; omega,
      ext0 ++ ext1, by rw [hext1, hext0, List.append_assoc], fun M κ img hM hF ↦ ?_⟩
    · obtain ⟨outs1, h1'⟩ := sp.kinv outs h
      exact kinv1 outs1 h1'
    have hne : (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K) ≠ Registers.final prog := by
      intro hr
      simp only [Registers.final, LeanIsaProgram.pcFinal, Registers.mk.injEq] at hr
      refine hh ⟨?_, ?_⟩
      · rw [hsize]
        exact gpow_injOn (gpow_lt _ (lt_of_lt_of_le hpc' hsz))
          (gpow_lt _ (by rw [← hsize]; omega)) hr.1
      · exact gpow_injOn (gpow_lt _ (lt_trans hfp (by unfold maxCells; norm_num)))
          (gpow_lt 0 (by norm_num)) (hr.2.trans (pow_zero g).symm)
    have hstp : LeanVM.Semantics.step prog img ⟨g ^ s.pc, g ^ s.fp⟩ =
        some ⟨g ^ s1.pc, g ^ s1.fp⟩ := by
      rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute,
        sp.exec M img.read (Mem.le_trans le1 hM) hF]
    obtain ⟨hr1, hk1⟩ := hrun M img hM hF
    refine ⟨?_, ?_⟩
    · rw [run_succ_of_ne_final hne, hstp]
      exact hr1
    · rw [keccakStepsInRun]
      simp only [show prog.fetch (g ^ s.pc) = some (prog.instructions ⟨s.pc, hpc2⟩) from
        prog.fetch_gpow ⟨s.pc, hpc2⟩, hstp, hk1, List.map_append, hmap0]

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

theorem keccakStepsInRun_length {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ) :
    ∀ (n : ℕ) (r : Registers K), (keccakStepsInRun prog img n r).length ≤ n
  | 0, _ => by simp [keccakStepsInRun]
  | n + 1, r => by
    rw [keccakStepsInRun]
    split
    · have := keccakStepsInRun_length prog img n ‹_›
      split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    · simp

theorem toList_map_regs (ks : Array KStep) :
    ks.toList.map KStep.regs = (List.range ks.size).map (kRegs ks) :=
  List.ext_getElem (by simp) fun i h1 _ ↦ by
    simp only [List.length_map, Array.length_toList] at h1
    simp [kRegs, KStep.regs, h1]

/-- A sound memory over at least two cells, its tokens filled: an extension, final on its own
image, of the same `used`. -/
theorem fill_final {m : Mem} (hS : m.Sound) (h2 : 2 ≤ m.used) (value : ℕ → E) :
    m ≤ m.fillTokens value ∧
      Final (m.fillTokens value) (MemoryImage.read (m.fillTokens value).image.snd) ∧
      (m.fillTokens value).used = m.used := by
  have hused : (m.fillTokens value).used = m.used := by rw [fillTokens_eq]
  refine ⟨fill_le hS.toCore _, final_image (fill_wf hS.wf _) (hused ▸ h2) (hused ▸ hS.used)
    fun p hp ↦ ?_, hused⟩
  rw [fillTokens_eq] at hp
  obtain ⟨k, h1, h2⟩ := (hS.links p hp).2
  unfold Mem.peek
  rw [fill_get_cls _ h1 h2]

/-- **The executor is sound**, on its tabulated program: an execution it returns is a valid
execution of the program on the public input, its table holding exactly the run's `KECCAK` steps. -/
theorem executeIn_spec {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice} {C : Ctx}
    {t : Execution prog} (hC : Ctx.of prog adv = .ok C) (h : executeIn C prog input adv = .ok t) :
    ValidExecution prog input t ∧ t.KeccakRowsExact := by
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  unfold executeIn at h
  split_ifs at h with hmf
  · simp [bind_ok] at h
  simp only [bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  simp only [pure_ok] at h; subst h
  rw [mapError_ok, exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  have hA0 : Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2, #[]⟩ (fun _ ↦ 0) :=
    ⟨⟨⟨fun c k h ↦ by simp [Mem.cellOf] at h, fun c h ↦ by simp [Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Mem.get] at h, fun c d k h ↦ by simp [Mem.cellOf] at h,
      fun c k h ↦ by simp [Mem.cellOf] at h, rfl, rfl, fun k t h ↦ by simp at h,
      show max adv.mainFrame 2 ≤ maxCells by unfold maxCells at hmf ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  have hS1 := hA0.self.put (by unfold maxCells; norm_num) hm1
  have hS2 := hS1.put (by unfold maxCells; norm_num) hmem
  obtain ⟨le1, -, g1⟩ := Mem.put_ok hA0.wf hm1
  obtain ⟨le2, -, g2⟩ := Mem.put_ok hS1.wf hmem
  obtain ⟨gs, hSf, les, hkinv, k, hkn, hk, ext, hext, hrun⟩ := loop_spec hsize hdec maxSteps _ s
    ⟨hS2.wf, Dlog.ok_empty.grow _⟩ hS2 (by unfold maxCells; norm_num) (Nat.zero_le _) hloop
  obtain ⟨outs, hinv⟩ := hkinv (fun _ ↦ zeroState) (KInv.empty C _ rfl rfl _)
  simp only [List.nil_append] at hext
  set Mf := s.mem.fillTokens fun w ↦
    ofK (g ^ ((positionsOf s.keccak.size (keccakOrder s.keccak)).getD w 0 + 1)) with hMf
  have hu2' : 2 ≤ s.mem.used :=
    le_trans (le_max_right _ _) (le_trans le1.used (le_trans le2.used les.used))
  obtain ⟨hlf, hF, hused⟩ := fill_final hSf hu2' fun w ↦
    ofK (g ^ ((positionsOf s.keccak.size (keccakOrder s.keccak)).getD w 0 + 1))
  have hu2 : 2 ≤ Mf.used := hused ▸ hu2'
  obtain ⟨-, -, hκ1, hκ28⟩ := image_log hu2 (hused ▸ hSf.used)
  obtain ⟨hr, hks⟩ := hrun Mf _ hlf hF
  have hinit : (Registers.initial : Registers K) = ⟨g ^ 0, g ^ 0⟩ := by rw [pow_zero]; rfl
  rw [Nat.zero_add] at hk
  have hperm : (keccakStepsInRun prog Mf.image.snd s.steps Registers.initial).Perm
      (((keccakOrder s.keccak).map (kRow s.keccak)).map (·.1)) := by
    rw [List.map_map, show (Prod.fst ∘ kRow s.keccak) = kRegs s.keccak from rfl, hinit, hk, hks,
      ← hext, toList_map_regs]
    exact ((keccakOrder_perm hinv.chain).symm.map _)
  have hlen : ((keccakOrder s.keccak).map (kRow s.keccak)).length ≤ 2 ^ 30 := by
    have hl := hperm.length_eq
    rw [List.length_map] at hl
    rw [← hl]
    exact le_trans (keccakStepsInRun_length _ _ _ _)
      (le_trans (hk ▸ hkn) (by unfold maxSteps; norm_num))
  refine ⟨⟨⟨hκ1, le_trans hκ28 (by decide), ?_, ?_⟩, ?_, ⟨[], by rw [List.append_nil]; exact hperm⟩,
    hlen, keccakRows_hold hsize hdec hinv hSf hF⟩, hperm⟩
  · exact hF.get (Mem.le_trans le2 (Mem.le_trans les hlf)) g1
  · exact hF.get (Mem.le_trans les hlf) g2
  · rw [hinit, hk]
    exact hr

/-- **The executor is sound**: an execution it returns is a valid execution of the program on the
public input, for every program, hint list and stream. -/
theorem execute_sound {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice}
    {t : Execution prog} (h : execute prog input adv = .ok t) : ValidExecution prog input t := by
  simp only [execute, bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  exact (executeIn_spec hC h).1

/-- The executor's `KECCAK` table holds exactly the run's `KECCAK` steps. -/
theorem execute_exact {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice}
    {t : Execution prog} (h : execute prog input adv = .ok t) : t.KeccakRowsExact := by
  simp only [execute, bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  exact (executeIn_spec hC h).2

end

end LeanVM.Prover.Exec
