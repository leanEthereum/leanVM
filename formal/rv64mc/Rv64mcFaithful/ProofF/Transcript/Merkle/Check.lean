/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Check

  **`merkle`'s roots' check** (part 4): from `Chk' k` (label 83, the root in registers, stored to `0x30`) or `Chk k`
  (label 306, the root at `0x30`), `memcmp` against the root; on a match the path loop's head (labels 95 to 97) goes
  to `PathAt (k + 1)` or, after the last path, reloads the phase's header (345 to 347) to `Coll`; on a mismatch the
  `Err` with code `7` (313 to 318) to the epilogue (`RetS`, the Model's `none`).

  ## Main definitions

  * `Nxt`, `E7`: the internal cuts at labels 95 and 313

  ## Main results

  * `run_some`, `run_none7`, `errCode7`, `errSlot7`, `Fx.norm`, `next_ok`, `err7_ok`, `check_reg`, `check_mem`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Phase
import Rv64mc.Proof.Transcript.MerkleP.Roots

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-! ## The Model -/

/-- **The Model's `Ok`** once the phase is accepted and, checked, every root matched. -/
theorem run_some (hPh : Ph X) (hr : X.t.checked = true → X.paths.all (·.root == X.root) = true) :
    (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = some (X.paths.map (·.leaf), X.t1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hPh
  simp only [Ctx.paths] at h3 h4 hr ⊢
  simp only [StateT.run, Model.TM.merkle, h1, h2, h3, h4, ↓reduceIte]
  split
  · rfl
  · rename_i hne
    cases hc : X.t.checked
    · exact absurd (by simp [hc]) hne
    · exact absurd (by simp [hr hc]) hne

/-- **The Model's `none` on a root mismatch** (code `7`): the phase accepted, checked, path `k`'s root not the
root. -/
theorem run_none7 (hPh : Ph X) (hc : X.t.checked = true) {k : Nat} (hk : k < X.n) (hne : (X.P k).root ≠ X.root) :
    (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none := by
  obtain ⟨h1, h2, h3, h4⟩ := hPh
  have hall : X.paths.all (·.root == X.root) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.1 h (X.P k) (by unfold Ctx.P; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
    exact hne (by simpa using this)
  simp only [Ctx.paths] at h3 h4 hall ⊢
  simp only [StateT.run, Model.TM.merkle, h1, h2, h3, h4, ↓reduceIte, hc, hall]
  rfl

/-- `errCode` on a root mismatch: `7`. -/
theorem errCode7 (hPh : Ph X) : errCode X = 7 := by
  obtain ⟨h1, h2, h3, h4⟩ := hPh
  unfold errCode
  simp [h1, h2, h3, h4]

/-- **The root mismatch's `ErrSlot`** (rule 18): its stores and `errCode X = 7`. -/
theorem errSlot7 (hPh : Ph X) {M : MachineState} (h : ErrAt X 7 M) : ErrSlot X M :=
  errSlot_of_errAt h (errCode7 hPh)

/-! ## The cuts' registers -/

/-- `Fr` reads the registers only through `sp`. -/
theorem Fr.regs {r r' : Reg → Word} {M : MachineState} (F : Fr X r M) (h2 : r' .x2 = X.sp) : Fr X r' M :=
  ⟨F.1, F.2.1, h2, F.2.2.2⟩

theorem Fr.frame {r : Reg → Word} {M : MachineState} (F : Fr X r M) : FrameW X.Wr X.m M :=
  F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Fr.static {r : Reg → Word} {M : MachineState} (F : Fr X r M) : X.env.Static M :=
  F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Fr.code {r : Reg → Word} {M : MachineState} (F : Fr X r M) : M.code = X.m.code :=
  F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem Loop.regs {k : Nat} {r r' : Reg → Word} {M : MachineState} (h : Loop X k r M) (h2 : r' .x2 = X.sp) :
    Loop X k r' M :=
  ⟨h.1.regs h2, h.2⟩

/-- **The fixed words as the executor reads them** (`top` plus a constant). -/
theorem Fx.norm {M : MachineState} (h : Fx X M) :
    M.getMem (X.top + 18446744073709551232#64) = X.hdr ∧ M.getMem (X.top + 18446744073709551240#64) = X.regs .x10 ∧
      M.getMem (X.top + 18446744073709551248#64) = X.pp + BitVec.ofNat 64 (56 * X.n) ∧
      M.getMem (X.top + 18446744073709551256#64) = X.regs .x12 ∧
      M.getMem (X.top + 18446744073709551272#64) = 0x8000000000000000#64 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h0 h1 h2 h3 h4
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **A callee's frame below `sp`** is a change of scratch words. -/
theorem scr_of_stack {M M' : MachineState}
    (h : FrameW (StackW X.env (X.top + 18446744073709551232#64) fun _ => False) M M') : FrameW (Scr X) M M' :=
  fun a ha => h a fun hs => ha (by
    rcases hs with ⟨h1, h2⟩ | h
    · exact ⟨h1, .inl h2⟩
    · exact h.elim)

/-- `memcmp`'s word on two digests: zero exactly when they agree. -/
theorem memcmp_digests {M : MachineState} {a b : Word} {d e : List (BitVec 8)} (ha : DigestAtH M a d)
    (hb : DigestAtH M b e) :
    (UnOp.sext Width.b4).eval (Spec.Runtime.memcmpVal (Spec.Runtime.bytesFrom M a (32#64).toNat)
      (Spec.Runtime.bytesFrom M b (32#64).toNat)) = 0#64 ↔ d = e := by
  have h1 := Proof.Transcript.MerkleP.bytesFrom_of ha.2
  have h2 := Proof.Transcript.MerkleP.bytesFrom_of hb.2
  rw [ha.1] at h1
  rw [hb.1] at h2
  rw [show (32#64 : Word).toNat = Layouts.Digest.byteSize from rfl, h1, h2]
  exact Proof.Transcript.MerkleP.sext_memcmp (by rw [ha.1, hb.1])

theorem add_ne_add {t c c' : Word} (h : c ≠ c') : t + c ≠ t + c' := fun e => h (BitVec.eq_of_toNat_eq (by
  have := congrArg BitVec.toNat e; simp only [BitVec.toNat_add] at this; have := c.isLt; have := c'.isLt; omega))

/-- **Four doublewords stored from an aligned `a`**: byte `k` is byte `k % 8` of word `k / 8`. -/
theorem getByte_four {M : MachineState} {a a1 a2 a3 w0 w1 w2 w3 : Word} (ha : a.toNat % 8 = 0)
    (hw : a.toNat + 32 < 2 ^ 64) (h1 : a1 = a + 8#64) (h2 : a2 = a + 16#64) (h3 : a3 = a + 24#64) {k : Nat}
    (hk : k < 32) :
    ((((M.setMem a w0).setMem a1 w1).setMem a2 w2).setMem a3 w3).getByte (a + BitVec.ofNat 64 k) =
      extractByte ([w0, w1, w2, w3][k / 8]'(by simp; omega)) (k % 8) := by
  subst h1 h2 h3
  have e : ∀ j : Nat, j < 4 → a + BitVec.ofNat 64 k = (a + BitVec.ofNat 64 (8 * j)) + BitVec.ofNat 64 (k % 8) ∨
      k / 8 ≠ j := fun j hj => by
    by_cases hj' : k / 8 = j
    · refine .inl (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_lt (by omega), toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
      omega
    · exact .inr hj'
  have hal : ∀ j : Nat, j < 4 → (a + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := fun j hj => by
    rw [toNat_add_lt (by omega)]; omega
  have hne : ∀ j : Nat, j < 4 → k / 8 ≠ j → a + BitVec.ofNat 64 (8 * j) ≠ alignToDword (a + BitVec.ofNat 64 k) :=
    fun j hj hkj h => by
      have := congrArg BitVec.toNat h
      rw [toNat_alignToDword, toNat_add_lt (by omega), toNat_add_lt (by omega)] at this
      omega
  have hk8 : k % 8 < 8 := Nat.mod_lt _ (by omega)
  have e1 : (a + 8#64) = a + BitVec.ofNat 64 (8 * 1) := rfl
  have e2 : (a + 16#64) = a + BitVec.ofNat 64 (8 * 2) := rfl
  have e3 : (a + 24#64) = a + BitVec.ofNat 64 (8 * 3) := rfl
  rw [e1, e2, e3]
  rcases (by omega : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3) with h | h | h | h
  · have he : a + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k % 8) := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_lt (by omega), toNat_add_lt (by omega)]; omega
    rw [getByte_setMem_ne (hne 3 (by omega) (by omega)), getByte_setMem_ne (hne 2 (by omega) (by omega)),
      getByte_setMem_ne (hne 1 (by omega) (by omega)), he, getByte_setMem_aligned ha hk8]
    simp [h]
  · rcases e 1 (by omega) with he | he
    · rw [getByte_setMem_ne (hne 3 (by omega) (by omega)), getByte_setMem_ne (hne 2 (by omega) (by omega)), he,
        getByte_setMem_aligned (hal 1 (by omega)) hk8]
      simp [h]
    · exact absurd h he
  · rcases e 2 (by omega) with he | he
    · rw [getByte_setMem_ne (hne 3 (by omega) (by omega)), he, getByte_setMem_aligned (hal 2 (by omega)) hk8]
      simp [h]
    · exact absurd h he
  · rcases e 3 (by omega) with he | he
    · rw [he, getByte_setMem_aligned (hal 3 (by omega)) hk8]
      simp [h]
    · exact absurd h he

/-- **A digest's four words stored from an aligned `a`** read back as the digest. -/
theorem digest_four {M : MachineState} {a a1 a2 a3 : Word} {d : List (BitVec 8)} (hd : d.length = 32)
    (ha : a.toNat % 8 = 0) (hw : a.toNat + 32 < 2 ^ 64) (h1 : a1 = a + 8#64) (h2 : a2 = a + 16#64)
    (h3 : a3 = a + 24#64) :
    DigestAtH ((((M.setMem a ((Model.digestWordsRust d).getD 0 0)).setMem a1
      ((Model.digestWordsRust d).getD 1 0)).setMem a2 ((Model.digestWordsRust d).getD 2 0)).setMem a3
      ((Model.digestWordsRust d).getD 3 0)) a d := by
  refine ⟨hd, by rw [hd]; exact hw, fun k hk => ?_⟩
  rw [hd] at hk
  rw [getByte_four ha hw h1 h2 h3 hk]
  have hw8 : ∀ j, j < 4 → (Model.digestWordsRust d).getD j 0 = Model.fromLeBytes ((d.drop (8 * j)).take 8) :=
    fun j hj => by simp [Model.digestWordsRust, List.getD_eq_getElem?_getD, hj]
  have hl8 : ((d.drop (8 * (k / 8))).take 8).length = 8 := by simp; omega
  have hsel : [(Model.digestWordsRust d).getD 0 0, (Model.digestWordsRust d).getD 1 0,
      (Model.digestWordsRust d).getD 2 0, (Model.digestWordsRust d).getD 3 0][k / 8]'(by simp; omega) =
      (Model.digestWordsRust d).getD (k / 8) 0 := by
    rcases (by omega : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3) with h | h | h | h <;> simp [h]
  rw [hsel, hw8 _ (by omega), Rv64mc.Proof.Hash.DigestWords.fromLeBytes_eq_packBytes hl8,
    extractByte_packBytes _ _ (Nat.mod_lt _ (by omega)) (by rw [hl8]; exact Nat.mod_lt _ (by omega))]
  simp only [List.getElem_take, List.getElem_drop]
  congr 1
  omega

/-! ## The path loop's head -/

/-- **The path loop's head** (label 95): path `k`'s root matched, `s2` its address. -/
def Nxt (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ r .x18 = X.path k ∧ (X.P k).root = X.root

theorem Ck.succ {k : Nat} (h : Ck X k) (hk : k + 1 < X.n) (hr : (X.P k).root = X.root) : Ck X (k + 1) := by
  obtain ⟨hc, hkn, ht⟩ := h
  refine ⟨hc, hk, ?_⟩
  have e : X.paths.take (k + 1) = X.paths.take k ++ [X.P k] := by
    unfold Ctx.P; rw [List.getD_eq_getElem _ _ hkn, List.take_add_one, List.getElem?_eq_getElem hkn]; rfl
  rw [e, List.all_append, ht]
  simp [hr]

theorem Ck.all {k : Nat} (h : Ck X k) (hk : k + 1 = X.n) (hr : (X.P k).root = X.root) :
    X.paths.all (·.root == X.root) = true := by
  obtain ⟨hc, hkn, ht⟩ := h
  have e : X.paths.take (k + 1) = X.paths := List.take_of_length_le (by have : X.n = X.paths.length := rfl; omega)
  have e2 : X.paths.take (k + 1) = X.paths.take k ++ [X.P k] := by
    unfold Ctx.P; rw [List.getD_eq_getElem _ _ hkn, List.take_add_one, List.getElem?_eq_getElem hkn]; rfl
  rw [← e, e2, List.all_append, ht]
  simp [hr]

set_option rv_sym.heap true in
/-- **The path loop's head** (labels 95 to 97, 345 to 347): the next path, or after the last the phase's header
reloaded, to `Coll`. -/
theorem next_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hPa : ∀ R M, PathAt X (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hCo : ∀ R M, Coll X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hN : Nxt X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨F, H, T, hPh, hFx, hCk, hR⟩, hx18, hrt⟩ := hN
  have C := Ctx.cx O F H
  obtain ⟨hpp, hn16, hnw, h8, hb, ht⟩ := hdr_keep O C F hPh.2.1
  obtain ⟨f0, -, f10, -, -⟩ := hFx.norm
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hkn := hCk.2.1
  have hpk : (X.path k).toNat = X.pp.toNat + 56 * k := by
    unfold Ctx.path; rw [toNat_add_lt (by omega)]
  have hp56 : ∀ j, j ≤ X.n → (X.pp + BitVec.ofNat 64 (56 * j)).toNat = X.pp.toNat + 56 * j := fun j hj =>
    toNat_add_lt (by have : 56 * j ≤ 56 * X.n := Nat.mul_le_mul_left _ hj; omega)
  have hnx : (X.path k + 56#64).toNat = X.pp.toNat + 56 * (k + 1) := by
    rw [show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, toNat_add_lt (by omega), hpk]; ring
  rv_introT hx2
  rv_symTH hp stop [196, 696]
  -- the last path: the phase's header reloaded, to `Coll`
  · rw [f10, hx18] at hc
    have hk1 : k + 1 = X.n := by
      have := congrArg BitVec.toNat hc
      rw [hnx, hp56 _ le_rfl] at this
      omega
    refine hCo _ _ ⟨F.regs rfl, H, T, hFx.2.1, ?_, ?_, ?_, run_some hPh fun _ => hCk.all hk1 hrt⟩
    · show M.getMem (M.getMem (X.top + 18446744073709551232#64) + 8#64) = X.pp
      rw [f0, hpp]
    · show M.getMem (M.getMem (X.top + 18446744073709551232#64) + 16#64) = _
      rw [f0, hn16]
    · have := congrArg List.length hPh.2.2.2
      simpa [Ctx.n] using this
  -- the next path
  · rw [f10, hx18] at hc
    have hk1 : k + 1 < X.n := by
      refine lt_of_le_of_ne hkn fun he => hc ?_
      apply BitVec.eq_of_toNat_eq
      rw [hnx, hp56 _ le_rfl, he]
    refine hPa _ _ ⟨⟨F.regs rfl, H, T, hPh, hFx, hCk.succ hk1 hrt, hR⟩, ?_⟩
    show R .x18 + 56#64 = X.path (k + 1)
    rw [hx18]
    apply BitVec.eq_of_toNat_eq
    rw [hnx]
    unfold Ctx.path
    rw [hp56 _ hk1.le]

/-! ## The `Err` exits -/

/-- **An `Err` exit's two stores** at the slot: the niche, then the code `c`. -/
abbrev errMem (X : Ctx) (M : MachineState) (c : Nat) : MachineState :=
  (M.setMem (X.regs .x10) 18446744073709551615#64).setMem (X.regs .x10 + 8#64) (BitVec.ofNat 64 c)

/-- **An `Err` exit's epilogue state** (`RetS` and the stores `ErrAt`): the slot written, the allocator and every
block as at the cut, where the Model fails, for a code naming a variant. -/
theorem err_retS (O : X.Ok need) {r r' : Reg → Word} {M : MachineState} (F : Fr X r M) (H : Hp X M)
    (hn : (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none) {c : Nat} (hc : c < errVariants)
    (h2 : r' .x2 = X.sp) : RetS X r' (errMem X M c) ∧ ErrAt X c (errMem X M c) := by
  have C := Ctx.cx O F H
  obtain ⟨h, hA, hhi⟩ := H
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hroom := O.room'
  have hSw := C.sw
  have hSs := C.sst
  have e8 : (X.regs .x10 + 8#64).toNat = (X.regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have hk : ∀ y : Word, ¬ ((X.regs .x10).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x10).toNat + 24) →
      (errMem X M c).getMem y = M.getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hFW : FrameW (fun y => (X.regs .x10).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x10).toNat + 24) M
      (errMem X M c) := hk
  have hcode : (errMem X M c).code = M.code := by simp only [MachineState.code_setMem]
  have hE : ErrAt X c (errMem X M c) := ⟨by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq],
    MachineState.getMem_setMem_eq⟩
  have hks : ∀ y : Word, (X.regs .x10).toNat ≤ y.toNat → y.toNat < (X.regs .x10).toNat + 24 →
      Auto.KeepA X.env h y :=
    fun y h1 h2 => Runtime.FromElemOpt.keepA_of_unw hA.1 (fun b hb => hb) (C.uS y h1 h2)
  have hAf : AllocAt X.env.alloc (errMem X M c) h X.live :=
    Auto.allocAt_setMem (Auto.allocAt_setMem hA (hks _ le_rfl (by omega))) (hks _ (by omega) (by omega))
  obtain ⟨hP, hx2, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hs : ∀ o, 0x118 ≤ o → o < 0x180 → (errMem X M c).getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o h1 h2 => hk _ (by rw [O.at_toNat (by omega)]; omega)
  refine ⟨⟨⟨hP, hx2, h2, (hs _ (by omega) (by omega)).trans s1, (hs _ (by omega) (by omega)).trans s2,
    (hs _ (by omega) (by omega)).trans s3, (hs _ (by omega) (by omega)).trans s4,
    (hs _ (by omega) (by omega)).trans s5, (hs _ (by omega) (by omega)).trans s6,
    (hs _ (by omega) (by omega)).trans s7, (hs _ (by omega) (by omega)).trans s8,
    (hs _ (by omega) (by omega)).trans s9, (hs _ (by omega) (by omega)).trans s10,
    (hs _ (by omega) (by omega)).trans s11, (hs _ (by omega) (by omega)).trans s12,
    (hs _ (by omega) (by omega)).trans s13, fun y hy => (hk y fun h => hy (HeapW.out (.inl h))).trans (hFr y hy),
    X.env.static_frameW hSt hFW fun a ha => by omega, hcode.trans hcd⟩,
    h, X.live, hAf, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩, hE⟩
  show match (Model.TM.merkle X.root (X.regs .x13) X.qs (X.regs .x16).toNat).run X.t with
    | some (rows, t') => _ | none => _
  rw [show (X.regs .x16).toNat = X.w from rfl, hn]
  refine ⟨List.Perm.refl _, ?_, hE.errWordOk hc⟩
  rw [show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset = X.regs .x10 from by simp]
  exact hE.1

/-- **The root mismatch** (label 313): path `k`'s root not the root, the transcript checked. -/
def E7 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ (X.P k).root ≠ X.root

set_option rv_sym.heap true in
/-- **The root mismatch's `Err`** (labels 313 to 318): the niche and `7` at the slot, to the epilogue. -/
theorem err7_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hE : E7 X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 626, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨F, H, T, hPh, hFx, hCk, hR⟩, hne⟩ := hE
  have C := Ctx.cx O F H
  obtain ⟨-, f8, -, -, -⟩ := hFx.norm
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hSw := C.sw
  have hS8 := C.s8
  have hSs := C.sst
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [650]
  rw [f8]
  exact hRet _ _ (err_retS O F H (run_none7 hPh hCk.1 hCk.2.1 hne) (c := 7) (by decide) rfl).1

set_option rv_sym.heap true in
/-- **The check of a path without siblings** (labels 306 to 312): `memcmp` of the root at `0x30` against the root,
to the path loop's head or the mismatch. -/
theorem check_mem {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hmc : MemcmpH X.env p L.memcmp.idx 0) {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hNx : ∀ R M, Nxt X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hE7 : ∀ R M, E7 X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 626, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hC : Chk X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, hx18, hD⟩ := hC
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  obtain ⟨-, -, -, f18, -⟩ := hFx.norm
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hR' := hR
  rw [show X.regs .x12 = M.getMem (X.top + 18446744073709551256#64) from f18.symm] at hR'
  have hD' : DigestAtH M (X.top + 18446744073709551280#64) (X.P k).root := by
    simpa only [Ctx.at_eq, BitVec.reduceAdd] using hD
  have hRd : ReadOk X.env X.top (X.regs .x12) 32 := F.2.1 ▸ F.1.2.2.2.1.1
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hs30 : (X.top + 18446744073709551280#64).toNat = X.top.toNat - 0x150 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hw := O.win.winFacts
  unfold WinFacts at hw
  rv_introT hx2
  rv_symTH hp stop [190, 626] with [hL] using [hmc]
  · exact F.static
  · refine .inr ⟨?_, .inr ?_⟩
    · rw [inWindow_iff, show (32#64 : Word).toNat = 32 from rfl, hs30, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hsp, hs30]; omega
  · rw [f18]
    exact (hRd.of_sp_le (by rw [hsp]; omega))
  -- the root matches
  · rw [memcmp_digests hD' hR'] at hc
    exact hNx _ _ ⟨hLp.scr O (scr_of_stack hret1_14) hret1_17 rfl, hx18, hc⟩
  -- the root differs
  · rw [memcmp_digests hD' hR'] at hc
    exact hE7 _ _ ⟨hLp.scr O (scr_of_stack hret1_14) hret1_17 rfl, hc⟩

set_option rv_sym.heap true in
/-- **The check after the siblings** (labels 83 to 94): the root in registers stored to `0x30`, `memcmp` against the
root, to the path loop's head or the mismatch. -/
theorem check_reg {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hmc : MemcmpH X.env p L.memcmp.idx 0) {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hNx : ∀ R M, Nxt X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hE7 : ∀ R M, E7 X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 626, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hC : Chk' X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, h20, hN⟩ := hC
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  obtain ⟨-, -, -, f18, -⟩ := hFx.norm
  obtain ⟨n0, n1, n2, n3⟩ := hN
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h20
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hR' := hR
  rw [show X.regs .x12 = M.getMem (X.top + 18446744073709551256#64) from f18.symm] at hR'
  have hRd : ReadOk X.env X.top (X.regs .x12) 32 := F.2.1 ▸ F.1.2.2.2.1.1
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hs30 : (X.top + 18446744073709551280#64).toNat = X.top.toNat - 0x150 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hrl : (X.P k).root.length = 32 := by
    rw [← Proof.Merkle.RootP.climbTo_length]; exact Proof.Merkle.RootP.length_climbTo _ _
  have hSt := F.static
  have hs : ∀ c : Word, 2 ^ 64 - 0x150 ≤ c.toNat → c.toNat ≤ 2 ^ 64 - 0x138 → Scr X (X.top + c) := fun c h1 h2 => by
    have e : (X.top + c).toNat = X.top.toNat - (2 ^ 64 - c.toNat) := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    unfold Scr; rw [e, O.sp_toNat]; omega
  have hF2 : FrameW (Scr X) M ((((M.setMem (X.top + 18446744073709551280#64) (R .x26)).setMem
      (X.top + 18446744073709551288#64) (R .x27)).setMem (X.top + 18446744073709551296#64) (R .x8)).setMem
      (X.top + 18446744073709551304#64) (R .x18)) :=
    ((((FrameW.refl _ M).setMem (hs _ (by decide) (by decide))).setMem (hs _ (by decide) (by decide))).setMem
      (hs _ (by decide) (by decide))).setMem (hs _ (by decide) (by decide))
  have hD2 : DigestAtH ((((M.setMem (X.top + 18446744073709551280#64) (R .x26)).setMem
      (X.top + 18446744073709551288#64) (R .x27)).setMem (X.top + 18446744073709551296#64) (R .x8)).setMem
      (X.top + 18446744073709551304#64) (R .x18)) (X.top + 18446744073709551280#64) (X.P k).root := by
    rw [n0, n1, n2, n3]
    exact digest_four hrl (by rw [hs30]; omega) (by rw [hs30]; omega) (by rw [BitVec.add_assoc]; rfl)
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
  have hL2 := hLp.scr O hF2 (by simp only [MachineState.code_setMem]) (r' := R) F.2.2.1
  have hR2 := root_scr O F hR hF2
  rw [show X.regs .x12 = M.getMem (X.top + 18446744073709551256#64) from f18.symm] at hR2
  have h20' : ((((M.setMem (X.top + 18446744073709551280#64) (R .x26)).setMem
      (X.top + 18446744073709551288#64) (R .x27)).setMem (X.top + 18446744073709551296#64) (R .x8)).setMem
      (X.top + 18446744073709551304#64) (R .x18)).getMem (X.top + 18446744073709551264#64) = X.path k := by
    rw [MachineState.getMem_setMem_ne (add_ne_add (by decide)),
      MachineState.getMem_setMem_ne (add_ne_add (by decide)),
      MachineState.getMem_setMem_ne (add_ne_add (by decide)),
      MachineState.getMem_setMem_ne (add_ne_add (by decide))]
    exact h20
  have h160 : (X.top + 18446744073709551264#64).toNat = X.top.toNat - 0x160 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  rv_introT hx2
  rv_symTH hp stop [190, 626] with [hL] using [hmc]
  · refine .inr ⟨?_, .inr ?_⟩
    · rw [inWindow_iff, show (32#64 : Word).toNat = 32 from rfl, hs30, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hsp, hs30]; omega
  · rw [f18]
    exact (hRd.of_sp_le (by rw [hsp]; omega))
  all_goals
    have hk1 : FrameW (Scr X) _ m1 := scr_of_stack hret1_14
    have hx18 : m1.getMem (X.top + 18446744073709551264#64) = X.path k := by
      rw [hret1_14 _ fun h => h.elim (fun h => by rw [h160, hsp] at h; omega) fun f => f.elim]
      exact h20'
    rw [memcmp_digests hD2 hR2] at hc
  -- the root differs
  · refine hE7 _ _ ⟨hL2.scr O hk1 (hret1_17.trans (by simp only [MachineState.code_setMem])) ?_, hc⟩
    rfl
  -- the root matches
  · refine hNx _ _ ⟨hL2.scr O hk1 (hret1_17.trans (by simp only [MachineState.code_setMem])) ?_, ?_, hc⟩
    · rfl
    · exact hx18

/-! ## Part 4 -/

/-- **Part 4 from `Chk' k`** (label 83): to `PathAt (k + 1)`, `Coll`, or the epilogue with code `7`. -/
theorem chk'_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hmc : MemcmpH X.env p L.memcmp.idx 0) {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hPa : ∀ R M, PathAt X (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hCo : ∀ R M, Coll X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hC : Chk' X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, X.regs .x1, X.top⟩ :: rest, R, M⟩ :=
  check_reg hp hL O hmc (fun _ _ h => next_ok hp O hPa hCo h) (fun _ _ h => err7_ok hp O hRet h) hC

/-- **Part 4 from `Chk k`** (label 306): to `PathAt (k + 1)`, `Coll`, or the epilogue with code `7`. -/
theorem chk_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hmc : MemcmpH X.env p L.memcmp.idx 0) {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hPa : ∀ R M, PathAt X (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hCo : ∀ R M, Coll X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 696, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hRet : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hC : Chk X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, X.regs .x1, X.top⟩ :: rest, R, M⟩ :=
  check_mem hp hL O hmc (fun _ _ h => next_ok hp O hPa hCo h) (fun _ _ h => err7_ok hp O hRet h) hC

end Rv64mc.ProofF.Transcript.Merkle
