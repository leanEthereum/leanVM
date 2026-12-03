/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm

  **`drop_glue::<Vec<Vec<Form>>>` is total** (`DropSpecT`, `DropGlueVecVecFormDefs.lean`) over any program holding
  its template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis. The proof is of the generic
  template `G.tmplG L k` (`DropGlueVecVecForm/Tmpl.lean`), whose outer elements are `os k` bytes apart (`totalG`,
  `DropSpecG`), so that `drop_glue::<Vec<BusBlock>>` (`k = 4`) shares it; `total` is `k = 3`.

  The proof: the prologue (labels 0 to 23) into the outer loop (`outer_loop`, `Outer.lean`) or, for an empty vector,
  straight to the outer buffer's free (label 93, `hfin`); then the epilogue (label 107, `hepi`), whose return gives
  `HeapPost` by `hs_post`. The prologue's stores lie in the frame (`pro`, `Slots`), above every block in use, so the
  heap's state at the entry is `hs_init`'s.

  ## Main definitions

  * `pro`, `Slots`, `ovB`, `ovOk`, `DropSpecG`

  ## Main results

  * `allocAt_above`, `hs_init`, `site_step0`, `hdr_kept`
  * `totalG`, `total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Outer

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.GenF.Core.Ptr.DropGlueVecVecForm (Link tmpl)
open Rv64mc.ProofF.Shared (allocA Wr HS hs_read hs_post hs_block freePre_intro free_contract le_alignSize)

/-- A load or store of a word in the drop's frame, below the stack top: in a window. -/
macro "dg_stk " h:term : tactic => `(tactic|
  (refine ($h).stack ?_ ?_ <;> (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

theorem getMem_setMem_lt {M : MachineState} {a b v : Word} (h : a.toNat < b.toNat) :
    (M.setMem b v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne fun e => by rw [e] at h; omega

theorem ne_of_toNat_ne {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (by rw [e])

/-- A store into the drop's frame hits no code. -/
macro "dg_nc " h:term : tactic => `(tactic|
  (refine (($h).after (by simp only [MachineState.code_setMem])).noCodeAt ?_ (by decide); dg_stk $h))

/-- **An outer vector's blocks**, `os k`-byte elements each a `Vec<Form>` at its offset 0, in the order the drop
frees them: `vvB` for `k = 3`, `bbB` for `k = 4`. -/
def ovB (k : Nat) (m : MachineState) (a : Nat) : List Hole := vecB (os k) (formsB m) m a

/-- The outer vector: its length at most its capacity, each element's `Vec<Form>` as `formsOk` says. -/
def ovOk (k : Nat) (m : MachineState) (a : Nat) : Prop :=
  hlen m a ≤ hcap m a ∧ ∀ j < hlen m a, formsOk m (hptr m a + os k * j)

/-- **The generic drop's contract**: `DropSpecT` for `ovB k` and `ovOk k`. -/
def DropSpecG (env : EnvH) (p : Lprog (Op Reg) Reg) (i k need : Nat) : Prop :=
  ∀ live own τ, HoldsTH env p i need
    (fun regs m => (HdrAt live (ovB k m (regs .x10).toNat) (regs .x2) (regs .x10).toNat ∧
      ovOk k m (regs .x10).toNat ∧
      (ovB k m (regs .x10).toNat).Nodup ∧ ∀ b ∈ ovB k m (regs .x10).toNat, b ∈ own) ∧
      HeapPre env.alloc live own τ m)
    (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (ovB k m (regs .x10).toNat)) m')
    (HeapW env live own fun _ _ _ => False)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {k : Nat} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole}

/-- **`site_step` without `s2`**: the outer buffer's free, entered from a state that never set it. -/
theorem site_step0 (F : Fx env p i L k needD top m0) {r regsC r1 : Reg → Word} {M m1 : MachineState} {h : LHeap}
    {lv : List Hole} {b : Hole} {rem fin : List Hole} (hst : St0 env top live own m0 M1 r M)
    (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own)
    (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hC2 : regsC .x2 = top + 0xffffffffffffff80#64) (h10 : regsC .x10 = 0xa0002010#64)
    (h11 : (regsC .x11).toNat = b.addr) (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = top + 0xffffffffffffff80#64 → r' .x21 = 0xa0002008#64 →
      St0 env top live own m0 M1 r' (m1.setMem allocA (m1.getMem allocA - r1 .x11))) ∧
      HS env live own m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin := by
  obtain ⟨h2, h21, hfr, hF, hS, hcode⟩ := hst
  obtain ⟨hst', hHS⟩ := site_step (r := fun x => if x = .x18 then 0xa0002010#64 else r x) F
    ⟨h2, h21, rfl, hfr, hF, hS, hcode⟩ hat hn hin hd hlo hkp hC2 h10 h11 h13 hf hpost hS1 hc1
  refine ⟨fun r' h2' h21' => ?_, hHS⟩
  obtain ⟨-, -, -, hfr', hF', hS', hc'⟩ := hst' (fun x => if x = .x18 then 0xa0002010#64 else r' x) h2' h21' rfl
  exact ⟨h2', h21', hfr', hF', hS', hc'⟩

/-- **The header's words are kept** by the drop: on the caller's stack, or in a block in use it does not free. -/
theorem hdr_kept {m M : MachineState} {top : Word} {lv rem B : List Hole} (hlive : live.Nodup)
    {a : Word} (hhdr : HdrAt live B top a.toNat) (hF : FrameW (Wr env top live own) m M)
    (hd : lv.diff rem = live.diff B) (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a)
    (hlim : env.alloc.top ≤ top.toNat) (hst : env.alloc.heap + env.alloc.statSize ≤ top.toNat) :
    M.getMem a = m.getMem a := by
  rcases hhdr.2 with ⟨h1, -⟩ | ⟨b, hb, hbB, h1, h2⟩
  · exact hF a fun hw => by rcases hw with h | h | h | h <;> first | exact h | omega
  · have hb' : b ∈ lv.diff rem := by rw [hd]; exact (hlive.mem_sdiff_iff).2 ⟨hb, hbB⟩
    exact hkp b (List.diff_subset _ _ hb') a ⟨h1, by simp only [Hole.stop] at h2 ⊢; omega⟩

/-- **The allocator in memory is kept by writes at or above `stackLimit`** (`Heap/Step.lean`'s `allocAt_keep`, for
a frame given as the words below `stackLimit` kept). -/
theorem allocAt_above {m M : MachineState} {h : LHeap} {lv : List Hole} (hA : AllocAt env.alloc m h lv)
    (hf : ∀ a : Word, a.toNat < env.stackLimit.toNat → M.getMem a = m.getMem a) : AllocAt env.alloc M h lv := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6⟩ := hA
  have hF := env.alloc_fields
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hlay := env.layout
  have hin : ∀ x, x < env.stackLimit.toNat → memNat M x = memNat m x := fun x hx => by
    have e : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
    unfold memNat; rw [hf _ (by rw [e]; exact hx)]
  obtain ⟨-, -, hfo, -⟩ := hF
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
      env.alloc.pendingOff, env.alloc.usedOff], memNat M (env.alloc.heap + o) = memNat m (env.alloc.heap + o) :=
    fun o ho => hin _ (by have := hfo o ho; omega)
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [fo _ (by simp)]; exact h5
  · refine holesAt_congr h6 (fo _ (by simp)) fun g hgm => ?_
    have hk := hg.2.2.1.hole g hgm
    have hb := hg.1
    have ht := hg.2.1
    have := env.alloc_fields.2.2.2.2
    simp only [Hole.stop, minSize] at hk
    exact ⟨hin _ (by omega), hin _ (by omega)⟩

/-- **The heap's state at the entry**: nothing freed yet, the prologue's stores above `stackLimit`. -/
theorem hs_init {m M : MachineState} {h : LHeap} (hat : AllocAt env.alloc m h live) (hown : ∀ b ∈ own, b ∈ live)
    {B rem : List Hole} (hR : rem = B) (hn : B.Nodup) (hB : ∀ b ∈ B, b ∈ own)
    (hf : ∀ a : Word, a.toNat < env.stackLimit.toNat → M.getMem a = m.getMem a) :
    HS env live own m M rem (live.diff B) := by
  subst hR
  have hlay := env.layout
  refine ⟨h, live, allocAt_above hat hf, hn, fun b hb => ⟨hown b (hB b hb), hB b hb⟩, rfl, fun c hc _ => hc,
    fun c hc a ha => hf a ?_⟩
  have hk := hat.1.2.2.1.block c hc
  have := hat.1.2.1
  simp only [Hole.Mem, Hole.stop] at ha hk
  omega

/-- The memory after the prologue: the saved registers, the vector's address and its buffer's pointer. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
    (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)).setMem (top + 18446744073709551496#64)
    (regs .x10)).setMem (top + 18446744073709551504#64) (m.getMem (regs .x10 + 8#64))

/-- The frame's words after the prologue: the thirteen saved registers, the vector's address, its buffer. -/
def Slots (top : Word) (regs : Reg → Word) (P : Nat) (M1 : MachineState) : Prop :=
  M1.getMem (top + 18446744073709551608#64) = regs .x1 ∧ M1.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M1.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M1.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M1.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M1.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M1.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M1.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M1.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M1.getMem (top + 18446744073709551536#64) = regs .x24 ∧
    M1.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M1.getMem (top + 18446744073709551520#64) = regs .x26 ∧
    M1.getMem (top + 18446744073709551512#64) = regs .x27 ∧ M1.getMem (top + 18446744073709551496#64) = regs .x10 ∧
    (M1.getMem (top + 18446744073709551504#64)).toNat = P

set_option maxHeartbeats 350000 in -- the four levels' parts composed with their frees
set_option rv_sym.heap true in
/-- **The drop of an outer vector of `os k`-byte elements, each a `Vec<Form>` at its offset 0, is total**
(`DropSpecG`), over any program holding `G.tmplG L k`, on the image's allocator, from `deallocate`'s contract with
`needD` bytes of stack. -/
theorem totalG (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (G.tmplG L k)) (hkk : k = 3 ∨ k = 4)
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hD : DeallocSpecTC env p L.deallocate.idx needD) : DropSpecG env p i k (128 + needD) := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have F : Fx env p i L k needD top m := ⟨hp, hkk, hL, hD, hae, by omega, hal, hW⟩
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hHd : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      (0x20000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0x78000000) := by
    rcases hP.1.2 with h | ⟨b, hb, -, h1, h2⟩
    · rw [hsp] at h; exact .inl h
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inr ⟨by omega, by omega⟩
  have hepi : ∀ M1 r M, Slots top regs (hptr m (regs .x10).toNat) M1 →
      St0 env top live own m M1 r M → HS env live own m M [] (live.diff (ovB k m (regs .x10).toNat)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 214, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨h2, h21, hfr, hF, hS, hcode⟩ := hX
    have hR := And.intro h2 h21
    rv_introT hR
    rv_symT hp
    · exact fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha)
    · exact hS
    · exact hs_post hlive hHS
  have hfin : ∀ M1 r M, Slots top regs (hptr m (regs .x10).toNat) M1 →
      X1 env top live own m M1 (oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) (os k))
        (live.diff (ovB k m (regs .x10).toNat)) r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 186, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX
    obtain ⟨⟨h2, h21, hfr, hF, hS, hcode⟩, hHS⟩ := hX
    obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
    have hR := And.intro h2 h21
    rv_introT hR
    rv_symT hp stop [214] with [hL] using [free_contract hae hD h lv
      ⟨hptr m (regs .x10).toNat, alignSize (os k * hcap m (regs .x10).toNat)⟩]
    all_goals
      have hsl' := hsl
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s10, s16⟩ := hsl'
      have hkeep : M.getMem (regs .x10) = m.getMem (regs .x10) :=
        hdr_kept hlive (by rw [← hsp]; exact hP.1) hF hd hkp
          (by rw [hae] at hlay ⊢; simp only [AllocEnv.image]; omega) (by omega)
      have hcapw : hcap m (regs .x10).toNat = (m.getMem (regs .x10)).toNat := by
        show (m.getMem (BitVec.ofNat 64 _)).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · -- no buffer
      have hz : hcap m (regs .x10).toNat = 0 := by
        rw [hcapw, ← hkeep, ← s10, hc]; rfl
      rw [show oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) (os k) = [] by simp [oldBlocks, hz]]
        at hHS
      exact hepi M1 _ _ hsl ⟨rfl, rfl, hfr, hF, hS, hcode⟩ hHS
    · exact hS
    all_goals
      have hz : hcap m (regs .x10).toNat ≠ 0 := fun h => hc (by
        rw [s10, hkeep]; apply BitVec.eq_of_toNat_eq; rw [← hcapw, h]; rfl)
      rw [show oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) (os k) =
        [⟨hptr m (regs .x10).toNat, alignSize (os k * hcap m (regs .x10).toNat)⟩] by simp [oldBlocks, hz]]
        at hn hin hd
      have hbl := (hin _ (List.mem_cons_self ..)).1
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (os k * hcap m (regs .x10).toNat)
      have hle := le_os_mul (n := hcap m (regs .x10).toNat) F.hk
      have h13 : alignSize (M.getMem (M1.getMem (top + 18446744073709551496#64)) <<< (BitVec.ofNat 64 (k + 1)).toNat +
          M.getMem (M1.getMem (top + 18446744073709551496#64)) <<< (BitVec.ofNat 64 k).toNat).toNat =
          alignSize (os k * hcap m (regs .x10).toNat) := by
        rw [s10, hkeep, shK F.hk (by rw [← hcapw]; omega), ← hcapw]
    · exact freePre_intro hat hbl rfl s16 rfl h13
    · exact (F.win.callee (top' := top + 18446744073709551488#64)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
    · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
    · obtain ⟨hSt, hHS'⟩ := site_step0 F ⟨h2, h21, hfr, hF, hS, hcode⟩ hat hn hin hd hlo hkp
        (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact s16)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      exact hepi M1 _ _ hsl (hSt _ rfl rfl) hHS'
  -- the prologue's memory
  have h8 : regs .x10 + 8#64 = BitVec.ofNat 64 ((regs .x10).toNat + 8) := word_eq (toNat_addc rfl (by omega))
  have h16 : regs .x10 + 16#64 = BitVec.ofNat 64 ((regs .x10).toNat + 16) := word_eq (toNat_addc rfl (by omega))
  have hSl : True → Slots top regs (hptr m (regs .x10).toNat) (pro m top ret regs) := fun _ => by
    unfold pro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, hra, h8]
    rfl
  have hFr : True → FrameW (Wr env top live own) m (pro m top ret regs) := fun _ a ha => by
    have hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h => ha (Or.inl h)
    unfold pro
    simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
      [MachineState.getMem_setMem_ne]
  have hcd : True → (pro m top ret regs).code = m.code := fun _ => by simp only [pro, MachineState.code_setMem]
  have hbelow : True → ∀ a : Word, a.toNat < env.stackLimit.toNat → (pro m top ret regs).getMem a = m.getMem a :=
    fun _ a ha => by
      unfold pro
      simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [getMem_setMem_lt]
  have hSt : True → env.Static (pro m top ret regs) := fun _ =>
    env.static_frame m _ (fun a _ h2 => hbelow trivial a (by omega)) hst
  have hR := And.intro hsp hra
  have hH' : True → HeapPre env.alloc live own τ m := fun _ => hH
  clear hH
  rv_introT hR
  rv_symT hp stop [52, 186] with [hL, hA]
  repeat (on_goal 1 => dg_nc hW)
  all_goals obtain ⟨h0, hat, hown, -⟩ := hH' trivial
  · -- an empty vector: its buffer, then the epilogue
    have hl0 : hlen m (regs .x10).toNat = 0 := by
      show (m.getMem (BitVec.ofNat 64 ((regs .x10).toNat + 16))).toNat = 0; rw [← h16, hc]; rfl
    have hB0 : ovB k m (regs .x10).toNat = oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) (os k) := by
      simp [ovB, vecB, hl0, seqB]
    exact hfin (pro m top ret regs) _ _ (hSl trivial) ⟨⟨rfl, hA, fun _ _ _ => rfl, hFr trivial, hSt trivial,
      hcd trivial⟩, hs_init hat hown hB0.symm hP.2.2.1 hP.2.2.2 (hbelow trivial)⟩
  · -- the outer loop
    have hn0 : 0 < hlen m (regs .x10).toNat := by
      have : m.getMem (BitVec.ofNat 64 ((regs .x10).toNat + 16)) ≠ 0#64 := by rw [← h16]; exact hc
      exact Nat.pos_of_ne_zero fun h => this (BitVec.eq_of_toNat_eq h)
    clear hc
    have hok := hP.2.1
    have eOB : oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) (os k) =
        [⟨hptr m (regs .x10).toNat, alignSize (os k * hcap m (regs .x10).toNat)⟩] := by
      simp [oldBlocks, show hcap m (regs .x10).toNat ≠ 0 by have := hok.1; omega]
    have hHS := hs_init (rem := seqB (formsB m) (hptr m (regs .x10).toNat) (os k) (hlen m (regs .x10).toNat) ++
        [⟨hptr m (regs .x10).toNat, alignSize (os k * hcap m (regs .x10).toNat)⟩]) hat hown
      (by rw [← eOB]; rfl) hP.2.2.1 hP.2.2.2 (hbelow trivial)
    have hOB := hs_block hae hHS (b := ⟨hptr m (regs .x10).toNat, alignSize (os k * hcap m (regs .x10).toNat)⟩)
      (by simp)
    simp only at hOB
    have hal := le_alignSize (os k * hcap m (regs .x10).toNat)
    have hok1 := hok.1
    have hmono : os k * hlen m (regs .x10).toNat ≤ os k * hcap m (regs .x10).toNat := Nat.mul_le_mul_left _ hok.1
    refine outer_loop F (M1 := pro m top ret regs)
      (B := ⟨hptr m (regs .x10).toNat, alignSize (os k * hcap m (regs .x10).toNat)⟩)
      (hSl trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _
      ⟨⟨rfl, hA, by rw [hA]; rfl, fun _ _ _ => rfl, hFr trivial, hSt trivial, hcd trivial⟩,
        ⟨?_, ?_, ?_, List.mem_singleton_self _, le_refl _, by simp only [Hole.stop]; omega, hok.2⟩,
        hn0, hHS⟩ fun r' M' hX => hfin _ r' M' (hSl trivial) (by rw [eOB]; exact hX)
    · show _ + os k * (0#64 : Word).toNat = _; simp
    · show (0#64 : Word).toNat + _ = (m.getMem (regs .x10 + 16#64)).toNat
      rw [h16]; simp; rfl
    · show hptr m (regs .x10).toNat % 8 = 0; omega

/-- **`drop_glue::<Vec<Vec<Form>>>` is total**, over any program holding its template, on the image's allocator,
from `deallocate`'s contract with `needD` bytes of stack: `totalG` at `k = 3`. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hD : DeallocSpecTC env p L.deallocate.idx needD) :
    DropSpecT env p i (128 + needD) :=
  totalG (k := 3) hae hp (.inl rfl) hL hA hD

end Rv64mc.ProofF.Drop.VecVecForm

/--
info: 'Rv64mc.ProofF.Drop.VecVecForm.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecVecForm.total
