/-
  Rv64mcFaithful.ProofF.Drop.DropGlueClaim

  **`drop_glue::<keccak::Claim>` is total** (`ClaimDropT`, `DropGlueClaimDefs.lean`) over any program holding its
  template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis.

  The template has no loop: a prologue (labels 0 to 7), then three free sites, one per `Vec<E>` of the claim (`mu`
  at label 5, `point` at label 18, `weights` at label 29): each reads the capacity, skips a zero one, and otherwise
  calls `deallocate(ALLOCATOR + 8, ptr, 8, cap << 4)` and subtracts the size returned from `used`; then the epilogue
  (label 40). The heap's state between the sites is `Drop.VecVecForm.HS` (the blocks still to free, the words of the
  blocks in use as at the entry); a site closes with `site_gen`, `VecVecForm.site_step` for any frame size. The
  claim's header is read where `HdrAtN` puts it, and is kept by the frees (`hdr_keptN`).

  ## Main definitions

  * `Fx`, `St`, `Slots`

  ## Main results

  * `site_gen`, `hdr_keptN`, `vec_site`: the facts a free site of a `Vec<E>` needs
  * `total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueClaim
import Rv64mcFaithful.ProofF.BytecodeNew.Front.Valid

namespace Rv64mc.ProofF.Drop.Claim

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.BytecodeNew.Front (toNat_ofNat_lt)
open Rv64mc.ProofF.Drop.VecVecForm (Wr HS hs_next hs_read hs_post free_step FreePre freePre_intro free_contract
  allocA hs_init allocAt_above le_alignSize hs_block toNat_addc word_eq ne_of_toNat_ne getMem_setMem_lt)
open Rv64mc.ProofF.Shared (KeccakClaimAtH EVecAtH PVecAtH BufH VecAtH PVecAtH.blocks VecAtH.header)

variable {env : EnvH} {live own : List Hole} {m0 : MachineState}

/-- **A drop site's free closes a part**, for a frame of `k` bytes below `top` (`VecVecForm.site_step` without its
loop registers): after the call and the `used` update, the frame's words, the write set, the static data, the code
and the heap's state without the freed block. -/
theorem site_gen (hae : env.alloc = AllocEnv.image) {k needD : Nat} {top : Word}
    (hroom : env.stackLimit.toNat + k + needD ≤ top.toNat) {M1 M m1 : MachineState} {h : LHeap}
    {lv : List Hole} {b : Hole} {rem fin : List Hole} {regsC r1 : Reg → Word}
    (hfr : ∀ a : Word, top.toNat - k ≤ a.toNat → a.toNat < top.toNat → M.getMem a = M1.getMem a)
    (hF : FrameW (Wr env top live own) m0 M) (hcode : M.code = m0.code)
    (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own)
    (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hC2 : (regsC .x2).toNat = top.toNat - k) (h10 : regsC .x10 = 0xa0002010#64)
    (h11 : (regsC .x11).toNat = b.addr) (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ a : Word, top.toNat - k ≤ a.toNat → a.toNat < top.toNat →
        (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M1.getMem a) ∧
      FrameW (Wr env top live own) m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = m0.code ∧
      HS env live own m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin := by
  have hb : b ∈ lv := (hin b (by simp)).1
  obtain ⟨hA, hw⟩ := free_step hae hat hb h10 h11 h13 hf hpost
  obtain ⟨hHS, hWr⟩ := hs_next (sp := regsC .x2) (top := top) (by omega) hat hn hin hd hlo hkp hA hw
  have hsl := env.stat_le_stack
  have hok := env.alloc_ok
  have hlay := env.layout
  unfold AllocEnv.Ok at hok
  rw [hae] at hsl hok hlay
  simp only [AllocEnv.image] at hsl hok hlay
  refine ⟨fun a h1 h2 => ?_, FrameW.trans hF hWr fun _ h => h, ?_, ?_, hHS⟩
  · rw [← hfr a h1 h2]
    by_contra hne
    have := hw a hne
    rw [hae] at this; simp only [AllocEnv.image] at this
    rcases this with h | h | h <;> omega
  · refine env.static_setMem hS1 ?_
    have : allocA.toNat = 2684362760 := rfl
    rw [this]; omega
  · rw [MachineState.code_setMem, hc1, hcode]

/-- **A word of a value where `HdrAtN` puts it is kept by the drop**: on the caller's stack, or in a block in use it
does not free. -/
theorem hdr_keptN {m M : MachineState} {top : Word} {lv rem B : List Hole} (hlive : live.Nodup) {a n : Nat}
    (hhdr : HdrAtN live B top a n) (hF : FrameW (Wr env top live own) m M)
    (hd : lv.diff rem = live.diff B) (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a)
    (hlim : env.alloc.top ≤ top.toNat) (hst : env.alloc.heap + env.alloc.statSize ≤ top.toNat) {w : Word}
    (hw1 : a ≤ w.toNat) (hw2 : w.toNat + 8 ≤ a + n) : M.getMem w = m.getMem w := by
  rcases hhdr.2 with ⟨h1, -⟩ | ⟨b, hb, hbB, h1, h2⟩
  · exact hF w fun hw => by rcases hw with h | h | h | h <;> first | exact h | omega
  · have hb' : b ∈ lv.diff rem := by rw [hd]; exact (hlive.mem_sdiff_iff).2 ⟨hb, hbB⟩
    exact hkp b (List.diff_subset _ _ hb') w ⟨by omega, by simp only [Hole.stop] at h2 ⊢; omega⟩

/-- **A `Vec<E>`'s header and blocks**, as a free site reads them: the capacity word, the pointer, and the blocks
`bs` either none (capacity zero) or the one buffer of `alignSize (16 cap)` bytes at the pointer, `16 cap` below
`2^64`. -/
theorem vec_site {M : MachineState} {v : Word} {xs : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M v xs bs) : ∃ (cap : Nat) (ptr : Word),
      M.getMem (v + 0#64) = BitVec.ofNat 64 cap ∧ M.getMem (v + 8#64) = ptr ∧ cap < 2 ^ 64 ∧
      ptr.toNat + 16 * cap < 2 ^ 64 ∧ ((cap = 0 ∧ bs = []) ∨
        (cap ≠ 0 ∧ bs = [⟨ptr.toNat, alignSize (16 * cap)⟩])) := by
  have h' := h
  unfold EVecAtH PVecAtH at h'
  obtain ⟨cap, -, hc, -, hlt, hov, -, -⟩ := VecAtH.header h'
  obtain ⟨buf, hbuf, rfl⟩ := PVecAtH.blocks h
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf
  refine ⟨cap, _, hc, rfl, hlt, hov, ?_⟩
  rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, ha, hs⟩
  · exact .inl ⟨by simp only [GenF.Layouts.E.byteSize] at h0; omega, rfl⟩
  · refine .inr ⟨by simp only [GenF.Layouts.E.byteSize] at hpos; omega, ?_⟩
    cases b; simp only at ha hs; subst ha hs; rfl

/-- A capacity's byte size, `cap << 4`, below `2^64`. -/
theorem shl4 {w : Word} {n : Nat} (hw : w.toNat = n) (h : 16 * n < 2 ^ 64) : (w <<< 4).toNat = 16 * n := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hw]; omega

/-- The drop's fixed facts: the template, its links, `deallocate`'s contract, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : GenF.Core.Ptr.DropGlueClaim.Link)
    (needD : Nat) (top : Word) (m0 : MachineState) : Prop where
  hp : p[i]? = some (GenF.Core.Ptr.DropGlueClaim.tmpl L)
  hL : L.WF p
  hD : DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + 32 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The state between the sites: `sp`, the claim's address in `s0`, the allocator's static in `s1`, the other
callee-saved registers as at the entry, the frame's
words as after the prologue (`M1`), the memory outside the write set as at the entry, the static data, the code. -/
def St (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (regs : Reg → Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  (r .x2 = top + 0xffffffffffffffe0#64 ∧ r .x8 = regs .x10 ∧ r .x9 = 0xa0002008#64 ∧ r .x18 = regs .x18 ∧
    r .x19 = regs .x19 ∧ r .x20 = regs .x20 ∧ r .x21 = regs .x21 ∧ r .x22 = regs .x22 ∧ r .x23 = regs .x23 ∧
    r .x24 = regs .x24 ∧ r .x25 = regs .x25 ∧ r .x26 = regs .x26 ∧ r .x27 = regs .x27) ∧
    (∀ w : Word, top.toNat - 32 ≤ w.toNat → w.toNat < top.toNat → M.getMem w = M1.getMem w) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- The frame's words after the prologue: the return address and the two saved registers. -/
def Slots (top ret : Word) (regs : Reg → Word) (M1 : MachineState) : Prop :=
  M1.getMem (top + 0xfffffffffffffff8#64) = ret ∧ M1.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
    M1.getMem (top + 0xffffffffffffffe8#64) = regs .x9

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Core.Ptr.DropGlueClaim.Link} {needD : Nat}

set_option rv_sym.heap true in
/-- **`drop_glue::<keccak::Claim>` is total**, over any program holding its template, on the image's allocator,
from `deallocate`'s contract with `needD` bytes of stack. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (GenF.Core.Ptr.DropGlueClaim.tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hD : DeallocSpecTC env p L.deallocate.idx needD) : ClaimDropT env p i (32 + needD) := by
  intro c bs live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hepi : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M [] (live.diff bs) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    rv_introT hR
    rv_symT hp
    · exact fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha)
    · exact hS
    · exact hs_post hlive hHS
  obtain ⟨hR0, hhdr, hnd, hown⟩ := hP
  obtain ⟨bm, bp, bw, -, hvm, hvp, hvw, rfl⟩ := hR0
  have hroom : env.stackLimit.toNat + 32 + needD ≤ top.toNat := by omega
  have hsp32 : (top + 0xffffffffffffffe0#64).toNat = top.toNat - 32 := toNat_neg (by decide) (by omega)
  rw [hsp] at hhdr
  replace hhdr : HdrAtN live (bm ++ bp ++ bw) top (regs .x10).toNat 88 := hhdr
  -- the claim's 88 bytes in a window
  have hloc : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 88 ≤ 0x78000000 := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inl h.1
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e2 := hat.1.2.1
      rw [hae] at e2
      simp only [AllocEnv.image, Hole.stop] at e2 hk h2
      exact .inr (by omega)
  have hHd : (0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 88 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 88 ≤ 0xc0000000) := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inr ⟨by omega, h.2⟩
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inl ⟨by omega, by omega⟩
  have hwin : ∀ o, o + 8 ≤ 88 → inWindow (regs .x10 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_addc rfl (by omega)]; omega
  -- the claim's words are kept by the frees
  have hkept : ∀ (M : MachineState) (lv rem : List Hole), FrameW (Wr env top live own) m M →
      lv.diff rem = live.diff (bm ++ bp ++ bw) → (∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a) →
      ∀ o, o + 8 ≤ 88 → M.getMem (regs .x10 + BitVec.ofNat 64 o) = m.getMem (regs .x10 + BitVec.ofNat 64 o) :=
    fun M lv rem hF hd hkp o ho => by
      have hlim' : env.alloc.top ≤ top.toNat := by omega
      exact hdr_keptN hlive hhdr hF hd hkp hlim' (by omega) (by rw [toNat_addc rfl (by omega)]; omega)
        (by rw [toNat_addc rfl (by omega)]; omega)
  have hs3 : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M bw (live.diff (bm ++ bp ++ bw)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
    obtain ⟨cw, pw, hcw, hpw, hcwl, hovw, hbw⟩ := vec_site hvw
    have hc48 : M.getMem (regs .x10 + 48#64) = BitVec.ofNat 64 cw := by
      rw [hkept M lv bw hF hd hkp 48 (by omega), ← hcw, BitVec.add_zero]
    have hp56 : M.getMem (regs .x10 + 56#64) = pw := by
      rw [hkept M lv bw hF hd hkp 56 (by omega)]
      rw [← hpw, BitVec.add_assoc]; rfl
    rv_introT hR
    rv_symT hp stop [80] with [hL, hA] using [free_contract hae hD h lv ⟨pw.toNat, alignSize (16 * cw)⟩]
    · -- no buffer
      have h0 : cw = 0 := by
        rw [hc48] at hc
        have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcwl] at this
        simpa using this
      have hb0 : bw = [] := by rcases hbw with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
      subst hb0
      exact hepi M1 _ M hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩
        hHS
    · exact hS
    all_goals
      have hne : cw ≠ 0 := fun h0 => hc (by rw [hc48, h0])
      have hb1 : bw = [⟨pw.toNat, alignSize (16 * cw)⟩] := by
        rcases hbw with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
      subst hb1
      have hbl := (hin _ (List.mem_cons_self ..)).1
      have h13 : alignSize (M.getMem (regs .x10 + 48#64) <<< 4).toNat = alignSize (16 * cw) := by
        rw [shl4 (n := cw) (by rw [hc48, toNat_ofNat_lt hcwl]) (by omega)]
      have h11 : (M.getMem (regs .x10 + 56#64)).toNat = pw.toNat := by rw [hp56]
    · exact freePre_intro hat hbl rfl h11 rfl h13
    · exact (hW.callee (top' := top + 0xffffffffffffffe0#64)
        (by rw [hsp32]; omega)).after hcode
    · exact (hW.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
    · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen hae hroom hfr hF hcode hat hn hin hd hlo hkp
        (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp32)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      exact hepi M1 _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
        hHS'
  have hs2 : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M (bp ++ bw) (live.diff (bm ++ bp ++ bw)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
    obtain ⟨cp, pq, hcp, hpq, hcpl, hovp, hbp⟩ := vec_site hvp
    have hc24 : M.getMem (regs .x10 + 24#64) = BitVec.ofNat 64 cp := by
      rw [hkept M lv (bp ++ bw) hF hd hkp 24 (by omega), ← hcp, BitVec.add_zero]
    have hp32 : M.getMem (regs .x10 + 32#64) = pq := by
      rw [hkept M lv (bp ++ bw) hF hd hkp 32 (by omega)]
      rw [← hpq, BitVec.add_assoc]; rfl
    rv_introT hR
    rv_symT hp stop [58] with [hL, hA] using [free_contract hae hD h lv ⟨pq.toNat, alignSize (16 * cp)⟩]
    · -- no buffer
      have h0 : cp = 0 := by
        rw [hc24] at hc
        have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcpl] at this
        simpa using this
      have hb0 : bp = [] := by rcases hbp with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
      subst hb0
      exact hs3 M1 _ M hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩
        hHS
    · exact hS
    all_goals
      have hne : cp ≠ 0 := fun h0 => hc (by rw [hc24, h0])
      have hb1 : bp = [⟨pq.toNat, alignSize (16 * cp)⟩] := by
        rcases hbp with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
      subst hb1
      simp only [List.singleton_append] at hn hin hd
      have hbl := (hin _ (List.mem_cons_self ..)).1
      have h13 : alignSize (M.getMem (regs .x10 + 24#64) <<< 4).toNat = alignSize (16 * cp) := by
        rw [shl4 (n := cp) (by rw [hc24, toNat_ofNat_lt hcpl]) (by omega)]
      have h11 : (M.getMem (regs .x10 + 32#64)).toNat = pq.toNat := by rw [hp32]
    · exact freePre_intro hat hbl rfl h11 rfl h13
    · exact (hW.callee (top' := top + 0xffffffffffffffe0#64)
        (by rw [hsp32]; omega)).after hcode
    · exact (hW.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
    · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen hae hroom hfr hF hcode hat hn hin hd hlo hkp
        (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp32)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      exact hs3 M1 _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
        hHS'
  -- the prologue and the first site
  obtain ⟨h, hat, hown', -⟩ := hH
  obtain ⟨cm, pm, hcm, hpm, hcml, hovm, hbm⟩ := vec_site hvm
  have hsp8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg (by decide) (by omega)
  have hsp16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg (by decide) (by omega)
  have hsp24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg (by decide) (by omega)
  have hpro : ∀ w : Word, (top.toNat ≤ w.toNat ∨ w.toNat < top.toNat - 32) →
      (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem w = m.getMem w := fun w hw => by
    rw [MachineState.getMem_setMem_ne (ne_of_toNat_ne (by rw [hsp24]; omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat_ne (by rw [hsp16]; omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat_ne (by rw [hsp8]; omega))]
  have hsl : Slots top ret regs (((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := (apply ne_of_toNat_ne; simp only [hsp8, hsp16, hsp24]; omega)) only
      [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
  have hFr : FrameW (Wr env top live own) m (((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) :=
    fun w hw => hpro w (by
      by_contra hc
      exact hw (Or.inl ⟨by omega, by omega⟩))
  have hbelow : ∀ w : Word, w.toNat < env.stackLimit.toNat →
      (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem w = m.getMem w :=
    fun w hw => hpro w (.inr (by omega))
  have hSt : env.Static (((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) :=
    env.static_frame m _ (fun w _ h2 => hbelow w (by omega)) hst
  have hat' := allocAt_above hat hbelow
  have hcd : (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
      (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).code = m.code := by
    simp only [MachineState.code_setMem]
  have hkp0 : ∀ c ∈ live, ∀ a : Word, c.Mem a.toNat →
      (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem a = m.getMem a := fun c hc a ha => by
    have hk := hat.1.2.2.1.block c hc
    have := hat.1.2.1
    simp only [Hole.Mem, Hole.stop] at ha hk
    exact hbelow a (by omega)
  have hin0 : ∀ c ∈ bm ++ (bp ++ bw), c ∈ live ∧ c ∈ own := fun c hc =>
    ⟨hown' c (hown c (by simpa using hc)), hown c (by simpa using hc)⟩
  have hnd' : (bm ++ (bp ++ bw)).Nodup := by simpa using hnd
  have hcm' : m.getMem (regs .x10) = BitVec.ofNat 64 cm := by rw [← hcm]; simp
  have hpm' : m.getMem (regs .x10 + 8#64) = pm := by rw [← hpm]; simp
  have hR := And.intro hsp hra
  rv_introT hR
  rv_symT hp stop [36] with [hL, hA] using [free_contract hae hD h live ⟨pm.toNat, alignSize (16 * cm)⟩]
  repeat (on_goal 1 => dg_nc hW)
  · -- no buffer
    have h0 : cm = 0 := by
      rw [hcm'] at hc
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcml] at this
      simpa using this
    have hb0 : bm = [] := by rcases hbm with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
    subst hb0
    exact hs2 _ _ _ hsl ⟨⟨rfl, rfl, hA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr,
      hSt, hcd⟩ ⟨h, live, hat', by simpa using hnd', by simpa using hin0, by simp, fun c hc _ => hc, hkp0⟩
  · exact hSt
  all_goals
    have hne : cm ≠ 0 := fun h0 => hc (by rw [hcm', h0])
    have hb1 : bm = [⟨pm.toNat, alignSize (16 * cm)⟩] := by
      rcases hbm with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
    subst hb1
    have hbl : (⟨pm.toNat, alignSize (16 * cm)⟩ : Hole) ∈ live := hown' _ (hown _ (by simp))
    have h13 : alignSize (m.getMem (regs .x10) <<< 4).toNat = alignSize (16 * cm) := by
      rw [shl4 (n := cm) (by rw [hcm', toNat_ofNat_lt hcml]) (by omega)]
    have h11 : (m.getMem (regs .x10 + 8#64)).toNat = pm.toNat := by rw [hpm']
  · exact freePre_intro hat' hbl (by rw [hA]; rfl) h11 rfl h13
  · exact (hW.callee (top' := top + 0xffffffffffffffe0#64) (by rw [hsp32]; omega)).after hcd
  · rw [hA]; exact (hW.after (by rw [‹m1.code = _›, hcd])).noCodeAt (by decide) (by decide)
  · simp only [List.singleton_append] at hin0 hnd'
    obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen hae hroom (M1 := (((m.setMem (top + 18446744073709551608#64)
        ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)))
        (fun _ _ _ => rfl) hFr hcd hat' hnd' hin0 rfl (fun c hc _ => hc) hkp0
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp32)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [hA]; rfl)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    rw [hA]
    exact hs2 _ _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩ hHS'
end Rv64mc.ProofF.Drop.Claim

/-- info: 'Rv64mc.ProofF.Drop.Claim.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Drop.Claim.total
