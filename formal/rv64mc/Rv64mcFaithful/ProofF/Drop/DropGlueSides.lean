/-
  Rv64mcFaithful.ProofF.Drop.DropGlueSides

  **`drop_glue::<Enumerate<array::IntoIter<Side, 3>>>` is total** (`DropSidesC`, `DropGlueBusDefs.lean`) over any
  program holding its template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis.

  The template reads `alive.start` and `alive.end`; where they are equal it returns at once, with no frame and no
  free. Otherwise it saves five registers (a 48-byte frame) and runs a loop tested at the bottom over the remaining
  80-byte tuples (labels 23 to 36; the cursor `s1` is the tuple's address plus 8, `s3` the end), each freeing its
  `Vec<E>`'s buffer where its capacity is not zero, then the epilogue (label 37). `sd_free` steps one tuple from
  label 25 to label 23, `sd_next` the cursor from label 23 to label 25 or out to label 37, `sd_loop` is the loop by
  induction on the tuples left. The tuples lie in the iterator, where `HdrAtN` puts it, so their words are kept by
  the frees (`Claim.hdr_keptN`).

  ## Main definitions

  * `Fx`, `G`, `St`, `sdB`, `Cur`, `H`, `N`, `pro`, `Slots`

  ## Main results

  * `sd_free`, `sd_next`, `sd_loop`, `total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueClaim
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueEnumerateIntoIteHf1b15719

namespace Rv64mc.ProofF.Drop.Sides

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.GenF.Core.Ptr.DropGlueEnumerateIntoIteHf1b15719 (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (hcap hptr seqB seqB_pos hs_init toNat_addc word_eq ne_of_toNat_ne)
open Rv64mc.ProofF.Drop.Bus (sidesB sideStart sideEnd DropSidesC)
open Rv64mc.ProofF.Drop.Claim (site_gen hdr_keptN)
open Rv64mc.ProofF.Shared (Wr HS hs_post freePre_intro free_contract le_alignSize)

/-- The drop's fixed facts: the template, its links, `deallocate`'s contract, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needD : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hD : DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + 48 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The iterator at `A`: the live set distinct, the iterator where `HdrAtN` says, in a window. -/
structure G (live : List Hole) (top : Word) (m0 : MachineState) (A : Nat) : Prop where
  hlive : live.Nodup
  hhdr : Claim.HdrAtN live (sidesB m0 A) top A 256
  hwin : (0x10000000 ≤ A ∧ A + 256 ≤ 0x78000000) ∨ (0xa0000000 ≤ A ∧ A + 256 ≤ 0xc0000000)

/-- The loop's state: `sp`, the allocator's `HoleList` in `s0` and its static in `s2`, the callee-saved registers
the drop does not touch as at the entry, the frame's words as after the prologue (`M1`), the memory outside the
write set as at the entry, the static data, the code. -/
def St (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (R0 : Reg → Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  (r .x2 = top + 0xffffffffffffffd0#64 ∧ r .x8 = 0xa0002010#64 ∧ r .x18 = 0xa0002008#64 ∧ r .x20 = R0 .x20 ∧
    r .x21 = R0 .x21 ∧ r .x22 = R0 .x22 ∧ r .x23 = R0 .x23 ∧ r .x24 = R0 .x24 ∧ r .x25 = R0 .x25 ∧
    r .x26 = R0 .x26 ∧ r .x27 = R0 .x27) ∧
    (∀ w : Word, top.toNat - 48 ≤ w.toNat → w.toNat < top.toNat → M.getMem w = M1.getMem w) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- A tuple's `Vec<E>` buffer. -/
def sdB (m : MachineState) (c : Nat) : List Hole := oldBlocks (hcap m c) (hptr m c) 16

/-- The tuples' cursor: `cnt` tuples left from `c`, inside the iterator at `A`. -/
def Cur (A c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x9).toNat = c + 8 ∧ (r .x19).toNat = c + 8 + 80 * cnt ∧ c % 8 = 0 ∧ A + 16 ≤ c ∧
    c + 80 * cnt ≤ A + 256

/-- The loop at label 25: the tuple at `c` and `cnt - 1` after it left. -/
def H (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (R0 : Reg → Word) (A c cnt : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 R0 r M ∧ Cur A c cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (sdB m0) c 80 cnt) (live.diff (sidesB m0 A))

/-- The tuple at `c` freed, label 23. -/
def N (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (R0 : Reg → Word) (A c cnt : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 R0 r M ∧ Cur A c cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (sdB m0) (c + 80) 80 (cnt - 1)) (live.diff (sidesB m0 A))

/-- The state at `pc` of the drop, with registers `r` and memory `M`. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

theorem sh64 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 6 + w <<< 4).toNat = 80 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
  {R0 : Reg → Word} {A : Nat}

/-- **A word of the iterator reads as at the entry.** -/
theorem kept (F : Fx env p i L needD top m0) (Gs : G live top m0 A) {M : MachineState} {rem : List Hole}
    (hF : FrameW (Wr env top live own) m0 M) (hH : HS env live own m0 M rem (live.diff (sidesB m0 A))) {w : Nat}
    (h1 : A ≤ w) (h2 : w + 8 ≤ A + 256) : M.getMem (BitVec.ofNat 64 w) = m0.getMem (BitVec.ofNat 64 w) := by
  obtain ⟨h, lv, -, -, -, hd, -, hkp⟩ := hH
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hae := F.hae
  have hb := Gs.hwin
  exact hdr_keptN Gs.hlive Gs.hhdr hF hd hkp (by rw [hae] at hlay ⊢; simp only [AllocEnv.image]; omega) (by omega)
    (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)

set_option rv_sym.heap true in
/-- **One tuple** (label 25 to 23): its buffer freed where its capacity is not zero. -/
theorem sd_free (F : Fx env p i L needD top m0) (Gs : G live top m0 A) {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : H env top live own m0 M1 R0 A c cnt r M)
    (hk : ∀ r' M', N env top live own m0 M1 R0 A c cnt r' M' → At p i Q ret top rest 46 r' M') :
    At p i Q ret top rest 50 r M := by
  obtain ⟨⟨hRs, hfr, hF, hS, hcode⟩, ⟨h9, h19, hc8, hca, hcb⟩, hcnt, hHS⟩ := hH
  obtain ⟨h2, h8, h18, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hRs
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hL := F.hL
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hal := F.al
  have hp := F.hp
  have hw := Gs.hwin
  have he0 : True → r .x9 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h9, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x9 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h9, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = m0.getMem (BitVec.ofNat 64 c) := fun _ =>
    kept F Gs hF hHS (by omega) (by omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = m0.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    kept F Gs hF hHS (by omega) (by omega)
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h21 (And.intro h22 (And.intro h23
    (And.intro h24 (And.intro h25 (And.intro h26 h27)))))))))
  unfold At
  rv_introT hR
  rv_symT hp stop [46] with [hL] using [free_contract F.hae F.hD h lv
    ⟨(m0.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · -- no buffer: nothing freed
    have hz : m0.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : sdB m0 c = [] := by simp [sdB, oldBlocks, hcap, memNat, hz]
    rw [seqB_pos hcnt, hu, List.nil_append] at hHS
    refine hk _ _ ?_
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩,
      ⟨h9, h19, hc8, hca, hcb⟩, hcnt, hHS⟩
  · exact hS
  all_goals
    have hz : m0.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : sdB m0 c = [⟨(m0.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (m0.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [sdB, oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat)
    have hsh : (m0.getMem (BitVec.ofNat 64 c) <<< 4).toNat = 16 * (m0.getMem (BitVec.ofNat 64 c)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x9)).toNat = (m0.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x9 + 0xfffffffffffffff8#64) <<< 4).toNat =
        alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (F.win.callee (top' := top + 0xffffffffffffffd0#64)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen (k := 48) F.hae hroom hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    refine hk _ _ ?_
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩,
      ⟨h9, h19, hc8, hca, hcb⟩, hcnt, hHS'⟩

/-- **The tuples' cursor** (label 23): to the next tuple (label 25) or out (label 37). -/
theorem sd_next (F : Fx env p i L needD top m0) {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hN : N env top live own m0 M1 R0 A c cnt r M)
    (hb : ∀ r' M', H env top live own m0 M1 R0 A (c + 80) (cnt - 1) r' M' → At p i Q ret top rest 50 r' M')
    (hx : ∀ r' M', St env top live own m0 M1 R0 r' M' →
      HS env live own m0 M' [] (live.diff (sidesB m0 A)) → At p i Q ret top rest 74 r' M') :
    At p i Q ret top rest 46 r M := by
  obtain ⟨⟨hRs, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  obtain ⟨h2, h8, h18, h20, h21, h22, h23, h24, h25, h26, h27⟩ := hRs
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h20 (And.intro h21 (And.intro h22 (And.intro h23
    (And.intro h24 (And.intro h25 (And.intro h26 h27)))))))))
  have hC' : True → Cur A c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x9 + 80#64).toNat = c + 80 + 8 := fun _ => by
    obtain ⟨h9, h19, -⟩ := hC
    have := (r .x19).isLt
    rw [BitVec.toNat_add, h9, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symT hp stop [50, 74]
  · -- the last tuple: out
    obtain ⟨h9, h19, hc8, hca, hcb⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h19] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB] at hHS
    refine hx _ _ ?_ hHS
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩
  · -- the next tuple
    obtain ⟨h9, h19, hc8, hca, hcb⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h19, h1]))
    clear hc
    refine hb _ _ ?_
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x19).toNat = _; rw [h19]; omega, by omega, by omega, by omega⟩, by omega, hHS⟩

/-- **The loop**: from label 25 with `cnt` tuples left, every buffer freed, out at label 37. -/
theorem sd_loop (F : Fx env p i L needD top m0) (Gs : G live top m0 A) :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H env top live own m0 M1 R0 A c cnt r M →
      (∀ r' M', St env top live own m0 M1 R0 r' M' →
        HS env live own m0 M' [] (live.diff (sidesB m0 A)) → At p i Q ret top rest 74 r' M') →
      At p i Q ret top rest 50 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    sd_free F Gs hH fun r₁ M₁ hN => sd_next F hN
      (fun r₂ M₂ hH₂ => sd_loop F Gs cnt (c + 80) r₂ M₂ hH₂ hx) hx

/-- The memory after the prologue: the return address and the four saved registers. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)

/-- The frame's words after the prologue. -/
def Slots (top ret : Word) (regs : Reg → Word) (M1 : MachineState) : Prop :=
  M1.getMem (top + 18446744073709551608#64) = ret ∧ M1.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M1.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M1.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M1.getMem (top + 18446744073709551576#64) = regs .x19

set_option rv_sym.heap true in
/-- **`drop_glue::<Enumerate<IntoIter<Side, 3>>>` is total**, over any program holding its template, on the image's
allocator, from `deallocate`'s contract with `needD` bytes of stack. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hD : DeallocSpecTC env p L.deallocate.idx needD) :
    DropSidesC env p i (48 + needD) := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have F : Fx env p i L needD top m := ⟨hp, hL, hD, hae, by omega, hal, hW⟩
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hroom : env.stackLimit.toNat + 48 + needD ≤ top.toNat := by omega
  have hsp48 : (top + 0xffffffffffffffd0#64).toNat = top.toNat - 48 := toNat_neg (by decide) (by omega)
  obtain ⟨hhdr, hse, he3, hnd, hown⟩ := hP
  rw [hsp] at hhdr
  replace hhdr : Claim.HdrAtN live (sidesB m (regs .x10).toNat) top (regs .x10).toNat 256 := hhdr
  have hHd : (0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 256 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 256 ≤ 0xc0000000) := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inr ⟨by omega, h.2⟩
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inl ⟨by omega, by omega⟩
  have Gs : G live top m (regs .x10).toNat := ⟨hlive, hhdr, hHd⟩
  have hwin : ∀ o, o + 8 ≤ 256 → inWindow (regs .x10 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_addc rfl (by omega)]; omega
  have hsw : sideStart m (regs .x10).toNat = (m.getMem (regs .x10)).toNat := by
    show (m.getMem (BitVec.ofNat 64 _)).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hew : sideEnd m (regs .x10).toNat = (m.getMem (regs .x10 + 8#64)).toNat := by
    show (m.getMem (BitVec.ofNat 64 (_ + 8))).toNat = _; rw [← word_eq (toNat_addc rfl (by omega))]
  have hepi : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M [] (live.diff (sidesB m (regs .x10).toNat)) → At p i Q ret top rest 74 r M := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    unfold At
    rv_introT hR
    obtain ⟨s1, s2, s3, s4, s5⟩ := hsl
    rv_symT hp
    exact ⟨⟨⟨rfl, s2, s3, s4, s5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha), hS, hs_post hlive hHS⟩, hcode⟩
  -- the prologue's memory
  have hpro : ∀ w : Word, (top.toNat ≤ w.toNat ∨ w.toNat < top.toNat - 48) →
      (pro m top ret regs).getMem w = m.getMem w := fun w hw => by
    unfold pro
    simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
      [MachineState.getMem_setMem_ne]
  have hSl : True → Slots top ret regs (pro m top ret regs) := fun _ => by
    unfold pro
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
  have hFr : True → FrameW (Wr env top live own) m (pro m top ret regs) := fun _ a ha => by
    have hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h => ha (Or.inl h)
    exact hpro a (by omega)
  have hcd : True → (pro m top ret regs).code = m.code := fun _ => by simp only [pro, MachineState.code_setMem]
  have hbelow : True → ∀ a : Word, a.toNat < env.stackLimit.toNat → (pro m top ret regs).getMem a = m.getMem a :=
    fun _ a ha => hpro a (.inr (by omega))
  have hSt : True → env.Static (pro m top ret regs) := fun _ =>
    env.static_frame m _ (fun a _ h2 => hbelow trivial a (by omega)) hst
  have hR := And.intro hsp hra
  have hH' : True → HeapPre env.alloc live own τ m := fun _ => hH
  clear hH
  rv_introT hR
  rv_symT hp stop [50] with [hL, hA]
  · exact hst
  · -- nothing left: no frame, no free
    obtain ⟨h0, hat, hown', -⟩ := hH' trivial
    have hse' : sideEnd m (regs .x10).toNat = sideStart m (regs .x10).toNat := by
      rw [hew, hsw]; exact congrArg BitVec.toNat hc
    have hB : sidesB m (regs .x10).toNat = [] := by simp only [sidesB, hse', Nat.sub_self, seqB]
    exact hs_post hlive (hs_init hat hown' hB.symm hnd hown (fun _ _ => rfl))
  repeat (on_goal 1 => dg_nc hW)
  -- the loop
  obtain ⟨h0, hat, hown', -⟩ := hH' trivial
  have hne : sideEnd m (regs .x10).toNat ≠ sideStart m (regs .x10).toNat := fun e => hc (by
    apply BitVec.eq_of_toNat_eq; rw [← hew, ← hsw]; exact e)
  clear hc
  have hHS := hs_init (M := pro m top ret regs) (rem := seqB (sdB m)
    ((regs .x10).toNat + 16 + 80 * sideStart m (regs .x10).toNat) 80
    (sideEnd m (regs .x10).toNat - sideStart m (regs .x10).toNat)) hat hown' rfl hnd hown (hbelow trivial)
  have hal8 := hhdr.1
  refine sd_loop F Gs (sideEnd m (regs .x10).toNat - sideStart m (regs .x10).toNat)
    ((regs .x10).toNat + 16 + 80 * sideStart m (regs .x10).toNat) _ _
    ⟨⟨⟨rfl, by rw [hA]; rfl, hA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr trivial,
      hSt trivial, hcd trivial⟩, ⟨?_, ?_, by omega, by omega, by omega⟩, by omega, hHS⟩
    fun r' M' hX hHS' => hepi _ r' M' (hSl trivial) hX hHS'
  · simp only [Tactic.rf_get_x9]
    rw [BitVec.toNat_add, BitVec.toNat_add, sh64 (by rw [← hsw]; omega), ← hsw, BitVec.toNat_ofNat]
    omega
  · simp only [Tactic.rf_get_x19]
    rw [BitVec.toNat_add, BitVec.toNat_add, sh64 (by rw [← hew]; omega), ← hew, BitVec.toNat_ofNat]
    omega

end Rv64mc.ProofF.Drop.Sides

/-- info: 'Rv64mc.ProofF.Drop.Sides.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Drop.Sides.total
