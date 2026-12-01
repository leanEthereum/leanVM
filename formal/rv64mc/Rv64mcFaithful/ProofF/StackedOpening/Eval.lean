/-
  Rv64mcFaithful.ProofF.StackedOpening.Eval

  **The basis evaluation loop of `verify_stacked_opening`** (labels 1899 to 1928 of
  `Rv64mc.GenF.Verifier.VerifyStackedOpening`, inlined from `verify_whir`): for each glued claim (80 bytes) of a
  vector in the frame, its weight evaluated at a suffix of the point (`GluedWeight::evaluate`, which allocates and may
  fail or abort), times its scale (`E::mul`), summed into `s3`, `s4`. One back edge (1928), two calls per iteration.

  **Callee hypotheses**, local `Prop`s stating safety and what the loop needs:

  * `EvalSpecT`: from the allocator in memory with the blocks in use `live`, a 24-byte result slot on the stack and
    the arguments valid (`EvalArg`, the callee's own predicate, a parameter), `evaluate` returns with the allocator in
    memory and every block of `live` still in use, writing its stack, the slot, the allocator's static and the heap
    outside `live` (`HeapW`); or aborts (`AbortStop`).
  * `MulSpecT`: `mul` returns, writing only its stack.

  **The elements**: `EOk c M`, a parameter, says the claim at `c` is valid in `M`. The region assumes it gives
  `EvalArg` at the arguments the code passes (`hEA`) and that it survives a change of memory keeping the blocks in
  use and the frame outside the result slot (`KeepE`, `hEOk`).

  ## Main definitions

  * `EvalSpecT`, `MulSpecT`, `KeepE`, `FxE`, `EHead`, `EOut`

  ## Main results

  * `allocAt_keep` (as in `BytecodeNew/Heap.lean`), `keepE_eval`, `keepE_mul`
  * `ebody_ok`, `eloop_ok`, `eval_ok`
-/

import Rv64mcFaithful.ProofF.StackedOpening.Loop
import Rv64mc.Core.AbortStop

namespace Rv64mc.ProofF.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)

/-- `evaluate`'s result slot: the 24 bytes at `a0`. -/
def EvalOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24

/-- **`evaluate`'s precondition**: the allocator in memory, the result slot on the stack, the arguments valid. -/
def EvalPre (env : EnvH) (EvalArg : Word → Word → Word → MachineState → Prop) (live : List Hole)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  (∃ h, AllocAt env.alloc m h live) ∧ env.stackLimit.toNat ≤ (regs .x10).toNat ∧
    (regs .x10).toNat + 24 ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 ∧ EvalArg (regs .x11) (regs .x12) (regs .x13) m

/-- **`evaluate`'s postcondition**: the allocator in memory, every block in use at entry still in use. -/
def EvalPost (env : EnvH) (live : List Hole) (_regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ∃ h live', AllocAt env.alloc m' h live' ∧ ∀ b ∈ live, b ∈ live'

/-- **`GluedWeight::evaluate`'s total contract** (a local hypothesis). -/
def EvalSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat)
    (EvalArg : Word → Word → Word → MachineState → Prop) : Prop :=
  ∀ live, HoldsTH env p i need (EvalPre env EvalArg live) (EvalPost env live) (HeapW env live [] EvalOut) AbortStop

/-- **`E::mul`'s total contract** (a local hypothesis): it returns, writing only its stack. -/
def MulSpecT (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) (fun _ _ _ _ => True) (fun regs _ => StackW env (regs .x2) fun _ => False)

/-- The words a claim's validity may read: the blocks in use, and the frame from `sp` but `evaluate`'s slot. -/
def KeepE (lv : List Hole) (sp : Word) (m m' : MachineState) : Prop :=
  ∀ a : Word, (Prot lv [] a.toNat ∨ (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x2c0) ∨
    (sp.toNat + 0x2d8 ≤ a.toNat ∧ a.toNat < 0xc0000000)) → m'.getMem a = m.getMem a

/-- The region's fixed facts. -/
structure FxE (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needE needM : Nat) (sp : Word)
    (M0 : MachineState) (EvalArg : Word → Word → Word → MachineState → Prop) (EOk : Word → MachineState → Prop)
    (v9 v18 : Word) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hE : EvalSpecT env p L.evaluate.idx needE EvalArg
  hM : MulSpecT env p L.mul.idx needM
  roomE : env.stackLimit.toNat + needE ≤ sp.toNat
  roomM : env.stackLimit.toNat + needM ≤ sp.toNat
  al : sp.toNat % 16 = 0
  win : WindowsH env sp M0
  frame : sp.toNat + 0x380 ≤ 0xc0000000
  hEA : ∀ c m, EOk c m → EvalArg c (v9 + (m.getMem (c + 72#64) <<< 4)) (v18 - m.getMem (c + 72#64)) m
  hEOk : ∀ c m m' lv, EOk c m → KeepE lv sp m m' → EOk c m'

/-! ## The allocator kept by a frame (as `BytecodeNew/Heap.lean`'s) -/

theorem holesAt_congr' {mem mem' : Nat → Nat} {so no : Nat} :
    ∀ {f : Nat} {hs : List Hole}, HolesAt mem so no f hs → mem' f = mem f →
      (∀ h ∈ hs, mem' (h.addr + so) = mem (h.addr + so) ∧ mem' (h.addr + no) = mem (h.addr + no)) →
      HolesAt mem' so no f hs
  | _, [], h, hf, _ => by simp only [HolesAt] at h ⊢; rw [hf, h]
  | _, g :: t, h, hf, hk => by
    obtain ⟨ha, hs, ht⟩ := h
    have hg := hk g (by simp)
    refine ⟨by rw [hf, ha], by rw [hg.1, hs], holesAt_congr' ht (by rw [hg.2]) fun x hx => hk x (by simp [hx])⟩

/-- **The allocator in memory is kept by a write set missing its static and the heap.** -/
theorem allocAt_keep {env : EnvH} {W : Word → Prop} {m m' : MachineState} {h : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m h live) (hf : FrameW W m m')
    (hW : ∀ a : Word, W a → ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top)) :
    AllocAt env.alloc m' h live := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6⟩ := hA
  have hF := env.alloc_fields
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hl := env.layout
  have hsl' := env.staticLo.isLt
  have hin : ∀ x, x < 2 ^ 64 → (env.alloc.heap ≤ x ∧ x < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ x ∧ x < env.alloc.top) → memNat m' x = memNat m x := fun x hx hr => by
    unfold memNat
    refine congrArg BitVec.toNat (hf _ fun hw => ?_)
    have := hW _ hw
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    omega
  obtain ⟨-, -, hfo, -, -, -, -, -, -⟩ := hF
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
      env.alloc.pendingOff, env.alloc.usedOff], memNat m' (env.alloc.heap + o) = memNat m (env.alloc.heap + o) :=
    fun o ho => hin _ (by have := hfo o ho; omega) (.inl (by have := hfo o ho; omega))
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [fo _ (by simp)]; exact h5
  · have hsz := env.alloc_fields.2.2.2.2.2.2.1
    have hnz := env.alloc_fields.2.2.2.2.2.2.2.1
    refine holesAt_congr' h6 (fo _ (by simp)) fun g hgm => ?_
    have hk := hg.2.2.1.hole g hgm
    have hb := hg.1
    have ht := hg.2.1
    simp only [Hole.stop, minSize] at hk
    exact ⟨hin _ (by omega) (.inr (by omega)), hin _ (by omega) (.inr (by omega))⟩

variable {env : EnvH}

/-- `evaluate`'s frame, called at `sp` with its slot at `sp + 0x2c0`, keeps what a claim's validity reads. -/
theorem keepE_eval {lv : List Hole} {regs : Reg → Word} {sp : Word} {m m' : MachineState}
    (h2 : regs .x2 = sp) (h10 : (regs .x10).toNat = sp.toNat + 0x2c0)
    (hf : ∀ a, ¬ HeapW env lv [] EvalOut regs m a → m'.getMem a = m.getMem a) (hs : env.stackLimit.toNat ≤ sp.toNat)
    (hblk : ∀ b ∈ lv, b.stop ≤ env.alloc.top ∧ env.alloc.bottom ≤ b.addr) : KeepE lv sp m m' := by
  intro a ha
  refine hf a ?_
  have hl := env.layout
  have ho := env.alloc_ok
  unfold AllocEnv.Ok at ho
  have hsz := stat_ge (env := env)
  rcases ha with ⟨b, hbl, -, hb1, hb2⟩ | ha | ha
  · have := hblk b hbl
    rintro (h | h | h | ⟨-, -, h⟩)
    · rw [h2] at h; unfold Hole.stop at *; omega
    · unfold EvalOut at h; unfold Hole.stop at *; omega
    · unfold Hole.stop at *; omega
    · exact h ⟨b, hbl, by simp, hb1, hb2⟩
  all_goals
    rintro (h | h | h | ⟨-, h, -⟩)
    · rw [h2] at h; omega
    · unfold EvalOut at h; omega
    · omega
    · omega

/-- `mul`'s frame keeps what a claim's validity reads. -/
theorem keepE_mul {lv : List Hole} {regs : Reg → Word} {sp : Word} {m m' : MachineState}
    (h2 : regs .x2 = sp) (hf : ∀ a, ¬ StackW env (regs .x2) (fun _ => False) a → m'.getMem a = m.getMem a)
    (hblk : ∀ b ∈ lv, b.stop ≤ env.alloc.top ∧ env.alloc.bottom ≤ b.addr) : KeepE lv sp m m' := by
  intro a ha
  refine hf a ?_
  have hl := env.layout
  rintro (h | h)
  · rw [h2] at h
    rcases ha with ⟨b, hbl, -, hb1, hb2⟩ | ha | ha
    · have := hblk b hbl; unfold Hole.stop at *; omega
    · omega
    · omega
  · exact h

/-- The blocks in use end in the heap. -/
theorem blk_top {M : MachineState} {h : LHeap} {lv : List Hole} (hat : AllocAt env.alloc M h lv) :
    ∀ b ∈ lv, b.stop ≤ env.alloc.top ∧ env.alloc.bottom ≤ b.addr := fun _ hb =>
  ⟨(block_in hat hb).2.1, (block_in hat hb).1⟩

/-- The region's write set: `Wr`'s, and `evaluate`'s result slot. -/
def WrE (env : EnvH) (sp a : Word) : Prop :=
  Wr env sp a ∨ (sp.toNat + 0x2c0 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x2d8)

/-- What every state keeps: `sp`, the point in `s1` (pointer) and `s2` (length), the allocator in memory, the
static data, the code, the frame outside `WrE` since `M0`. -/
def EKeep (env : EnvH) (sp : Word) (M0 : MachineState) (v9 v18 : Word) (r : Reg → Word) (M : MachineState) :
    Prop :=
  r .x2 = sp ∧ r .x9 = v9 ∧ r .x18 = v18 ∧ (∃ h lv, AllocAt env.alloc M h lv) ∧ env.Static M ∧
    M.code = M0.code ∧ FrameW (WrE env sp) M0 M

/-- The loop's head (label 1905), `k` claims left from `s5`, `s7` their bytes. -/
def EHead (env : EnvH) (sp : Word) (M0 : MachineState) (EOk : Word → MachineState → Prop) (v9 v18 : Word)
    (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  EKeep env sp M0 v9 v18 r M ∧ r .x23 = BitVec.ofNat 64 (80 * k) ∧ 0 < k ∧
    env.alloc.bottom ≤ (r .x21).toNat ∧ (r .x21).toNat + 80 * k ≤ env.alloc.top ∧ (r .x21).toNat % 8 = 0 ∧
    ∀ j < k, EOk (r .x21 + BitVec.ofNat 64 (80 * j)) M

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE needM : Nat} {sp : Word} {M0 : MachineState}
  {EvalArg : Word → Word → Word → MachineState → Prop} {EOk : Word → MachineState → Prop} {v9 v18 : Word}
  {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}

/-- `evaluate`'s write set, called at `sp` with its slot at `sp + 0x2c0`, is in the region's. -/
theorem evalW_sub {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word} (h2 : regs .x2 = sp)
    (h10 : (regs .x10).toNat = sp.toNat + 0x2c0) (ha : HeapW env lv [] EvalOut regs M a) : WrE env sp a := by
  rcases ha with ha | ha | ha | ⟨ha1, ha2, -⟩
  · exact Or.inl (Or.inl (h2 ▸ ha))
  · unfold EvalOut at ha; exact Or.inr (by omega)
  · exact Or.inl (Or.inr (Or.inl ha))
  · exact Or.inl (Or.inr (Or.inr ⟨ha1, ha2⟩))

/-- A frame slot is in a window. -/
theorem slot_winE (F : FxE env p i L needE needM sp M0 EvalArg EOk v9 v18) {o : Nat} (ho : o + 8 ≤ 0x380) :
    inWindow (sp + BitVec.ofNat 64 o) 8 = true := by
  have := F.roomE; have := F.frame
  exact F.win.stackObj (by rw [slot_toNat F.frame (by omega)]; omega) (by rw [slot_toNat F.frame (by omega)]; omega)

/-- The count of bytes left, one claim less. -/
theorem x23_step (k : Nat) :
    BitVec.ofNat 64 (80 * (k + 1)) + 18446744073709551536#64 = BitVec.ofNat 64 (80 * k) := by
  rw [ofNat_80, BitVec.add_comm 80#64, BitVec.add_assoc,
    show (80#64 : Word) + 18446744073709551536#64 = 0#64 from by decide, BitVec.add_zero]

/-- The next claim's address. -/
theorem cursor_step (c : Word) (j : Nat) :
    c + 80#64 + BitVec.ofNat 64 (80 * j) = c + BitVec.ofNat 64 (80 * (j + 1)) := by
  rw [ofNat_80, BitVec.add_assoc]

/-- **After `evaluate` and `mul`**: what every state keeps, and every claim's validity. -/
theorem ekeep_step (F : FxE env p i L needE needM sp M0 EvalArg EOk v9 v18) {lv : List Hole} {h : LHeap}
    {regs : Reg → Word} {M m1 m2 : MachineState} (hat : AllocAt env.alloc M h lv)
    (hf : FrameW (WrE env sp) M0 M) (h2 : regs .x2 = sp) (h10 : (regs .x10).toNat = sp.toNat + 0x2c0)
    (hf1 : ∀ a, ¬ HeapW env lv [] EvalOut regs M a → m1.getMem a = M.getMem a)
    (hp1 : ∃ h live', AllocAt env.alloc m1 h live' ∧ ∀ b ∈ lv, b ∈ live')
    (hf2 : ∀ a, ¬ StackW env sp (fun _ => False) a → m2.getMem a = m1.getMem a)
    (hS2 : env.Static m2) (hc2 : m2.code = M0.code) :
    ((∃ h lv, AllocAt env.alloc m2 h lv) ∧ env.Static m2 ∧ m2.code = M0.code ∧ FrameW (WrE env sp) M0 m2) ∧
      ∀ c, EOk c M → EOk c m2 := by
  have hs := F.roomE
  obtain ⟨h1, lv1, hat1, -⟩ := hp1
  refine ⟨⟨⟨h1, lv1, allocAt_keep hat1 hf2 fun a ha => ?_⟩, hS2, hc2, ?_⟩,
    fun c hc => F.hEOk c m1 m2 lv1 (F.hEOk c M m1 lv hc (keepE_eval h2 h10 hf1 (by omega) (blk_top hat)))
      (keepE_mul (regs := fun _ => sp) rfl hf2 (blk_top hat1))⟩
  · have := env.stat_le_stack; have := env.layout
    rcases ha with ha | ha
    · omega
    · exact ha.elim
  · refine FrameW.trans (FrameW.trans hf hf1 fun a ha => evalW_sub h2 h10 ha) hf2 fun a ha => ?_
    rcases ha with ha | ha
    · exact Or.inl (Or.inl ha)
    · exact ha.elim

set_option rv_sym.heap true in
/-- **One iteration** (labels 1905 to 1928): the claim's offset checked against the point (else the bounds panic's
path, label 2086), its weight evaluated (an error: label 1996), times its scale, then the back edge or the exit
(label 1929). -/
theorem ebody_ok (F : FxE env p i L needE needM sp M0 EvalArg EOk v9 v18) {k : Nat}
    (hstop : ∀ fr st r' m', AbortStop r' m' r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hb : ∀ r M, EHead env sp M0 EOk v9 v18 (k - 1) r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3810, ret, top⟩ :: rest, r, M⟩)
    (hx : ∀ pc ∈ [3858, 3992, 4172], ∀ r M, EKeep env sp M0 v9 v18 r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩)
    {r : Reg → Word} {M : MachineState} (hI : EHead env sp M0 EOk v9 v18 k r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3810, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h9, h18, ⟨hh, lv, hat⟩, hS, hcode, hf⟩, h23, hk, hcl, hch, hc8, hok⟩ := hI
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.roomE
  have hroomM := F.roomM
  have hfr := F.frame
  have hE := F.hE lv
  have hM := F.hM
  have hw : ∀ o : Nat, o ≤ 80 → (r .x21 + BitVec.ofNat 64 o).toNat = (r .x21).toNat + o := fun o ho =>
    add_toNat (env := env) (by omega) (by omega)
  have e56 := hw 56 (by omega); have e64 := hw 64 (by omega); have e72 := hw 72 (by omega)
  have h0 : EOk (r .x21) M := by simpa using hok 0 (by omega)
  have hR := And.intro h2 (And.intro h9 (And.intro h18 h23))
  rv_introT hR
  rv_symT hp stop [3810, 3858, 3992, 4172] with [hL, hW.top_le, hW.heap_ge, hW.heapEnd_le, hW.alloc_ge,
    env.stat_le_stack, env.layout, F.roomE, F.roomM, F.frame, F.al] using [hE, hM]
  all_goals try first
    | exact hW.heap (by rw [e56]; omega) (by rw [e56]; omega)
    | exact hW.heap (by rw [e64]; omega) (by rw [e64]; omega)
    | exact hW.heap (by rw [e72]; omega) (by rw [e72]; omega)
    | exact slot_winE F (by omega)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact F.hEA _ _ h0
    | exact hW.after (by assumption)
  · -- the claim's offset past the point: the bounds panic's path
    refine hx 4172 (by simp) _ _ ?_
    exact ⟨rfl, rfl, rfl, ⟨hh, lv, hat⟩, hS, hcode, hf⟩
  · -- `evaluate`'s error
    obtain ⟨h1, lv1, hat1, -⟩ := id hret1_16
    refine hx 3992 (by simp) _ _ ?_
    exact ⟨rfl, rfl, rfl, ⟨h1, lv1, hat1⟩, hret1_15, by rw [hret1_17, hcode],
      FrameW.trans hf hret1_14 fun a ha => evalW_sub (by rfl)
        (by exact slot_toNat F.frame (o := 0x2c0) (by omega)) ha⟩
  all_goals
    obtain ⟨hK, hO⟩ := ekeep_step F hat hf (by rfl) (by exact slot_toNat F.frame (o := 0x2c0) (by omega)) hret1_14
      hret1_16 hret2_14 hret2_15 (by rw [hret2_16, hret1_17, hcode])
    rw [x23_step] at hc
  · -- the back edge
    cases k with
    | zero => exact absurd (by simp) hc
    | succ k =>
      clear hc
      have h80 : (r .x21 + 80#64).toNat = (r .x21).toNat + 80 := hw 80 (by omega)
      refine hb _ _ ⟨?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
      · exact ⟨rfl, rfl, rfl, hK⟩
      · show BitVec.ofNat 64 (80 * (k + 1 + 1)) + 18446744073709551536#64 = _
        rw [x23_step]; rfl
      · show env.alloc.bottom ≤ (r .x21 + 80#64).toNat; omega
      · show (r .x21 + 80#64).toNat + _ ≤ _; rw [h80]; simp only [Nat.add_sub_cancel]; omega
      · show (r .x21 + 80#64).toNat % 8 = 0; omega
      · intro j hj
        show EOk (r .x21 + 80#64 + BitVec.ofNat 64 (80 * j)) m2
        rw [cursor_step]; exact hO _ (hok (j + 1) (by omega))
  · -- the last claim: the exit
    refine hx 3858 (by simp) _ _ ?_
    exact ⟨rfl, rfl, rfl, hK⟩

/-- **The loop**, by `Total.loop` with the claims left as the measure. -/
theorem eloop_ok (F : FxE env p i L needE needM sp M0 EvalArg EOk v9 v18)
    (hstop : ∀ fr st r' m', AbortStop r' m' r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ pc ∈ [3858, 3992, 4172], ∀ r M, EKeep env sp M0 v9 v18 r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩) :
    ∀ k r M, EHead env sp M0 EOk v9 v18 k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3810, ret, top⟩ :: rest, r, M⟩ :=
  Total.loop (I := rvIsa) (EHead env sp M0 EOk v9 v18) fun k _ _ hH ih =>
    ebody_ok F hstop (fun r' M' h => ih (k - 1) r' M' (by have := hH.2.2.1; omega) h) hx hH

set_option rv_sym.heap true in
/-- **The basis evaluation loop of `verify_stacked_opening`** (label 1899): the claims' length and buffer read from
the frame, nothing for no claims, else the loop. Every exit (the sum done, label 1929; `evaluate`'s error, label
1996; the bounds panic's path, label 2086) is the caller's continuation, `evaluate`'s abort the caller's stop. -/
theorem eval_ok (F : FxE env p i L needE needM sp M0 EvalArg EOk v9 v18)
    (hstop : ∀ fr st r' m', AbortStop r' m' r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ pc ∈ [3858, 3992, 4172], ∀ r M, EKeep env sp M0 v9 v18 r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩)
    {r : Reg → Word} {M : MachineState} (hK : EKeep env sp M0 v9 v18 r M)
    (hlo : env.alloc.bottom ≤ (M.getMem (sp + 0x280#64)).toNat)
    (hhi : (M.getMem (sp + 0x280#64)).toNat + 80 * (M.getMem (sp + 0x288#64)).toNat ≤ env.alloc.top)
    (hal : (M.getMem (sp + 0x280#64)).toNat % 8 = 0)
    (hok : ∀ j < (M.getMem (sp + 0x288#64)).toNat,
      EOk (M.getMem (sp + 0x280#64) + BitVec.ofNat 64 (80 * j)) M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 3798, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h9, h18, hA, hS, hcode, hf⟩ := hK
  have hp := F.hp
  have hW := F.win.after hcode
  have hroom := F.roomE
  have hfr := F.frame
  have hR := And.intro h2 (And.intro h9 h18)
  rv_introT hR
  rv_symT hp stop [3810, 3858] with [hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.roomE, F.frame]
  · exact slot_winE F (o := 648) (by omega)
  · -- no claims: the exit
    refine hx 3858 (by simp) _ _ ?_
    exact ⟨rfl, rfl, rfl, hA, hS, hcode, hf⟩
  · exact slot_winE F (o := 640) (by omega)
  · -- the loop
    have hk : 0 < (M.getMem (sp + 0x288#64)).toNat := by
      rcases Nat.eq_zero_or_pos (M.getMem (sp + 0x288#64)).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hc
      · exact h
    clear hc
    refine eloop_ok F hstop hx _ _ _ ⟨⟨rfl, rfl, rfl, hA, hS, hcode, hf⟩, ?_, hk, hlo, hhi, hal, hok⟩
    show (M.getMem (sp + 0x288#64) <<< 6) + (M.getMem (sp + 0x288#64) <<< 4) = _
    rw [shl_80]

end Rv64mc.ProofF.StackedOpening

/-- info: 'Rv64mc.ProofF.StackedOpening.eval_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.StackedOpening.eval_ok
