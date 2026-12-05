/-
  Rv64mcFaithful.ProofF.Main.P2Head

  **The bytecode moved and the public input read** (labels 38 to 71): from `M1`, `Bytecode::new`'s `Err` returns
  `REJECT` (99, `ret_ok`); its `Ok` is copied from `sp + 0xe8` to `sp + 0x58` (41 to 58), the public input's four
  words read and stored at `sp + 0x98` (60 to 70), to the boundary `X72` before the stream's count. A short input
  halts at 59 or 71 (`InputStop`).

  ## Main definitions

  * `X72`, `K72`

  ## Main results

  * `bytecode_move`, `piAt_of_words`
  * `seg38`: `K38` from `K72`
-/

import Rv64mcFaithful.ProofF.Main.P2Defs
import Rv64mcFaithful.ProofF.Main.Ret
import Rv64mc.Proof.MainW.Bytes

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

/-! ## Moving the bytecode, storing the public input -/

/-- **A byte read through a copy**: where the doubleword holding byte `o` past `a'` equals the one past `a`, both
8-aligned, the byte is the same. -/
theorem getByte_shift {M : MachineState} {a a' : Word} {o : Nat} (ha : a.toNat % 8 = 0) (ha' : a'.toNat % 8 = 0)
    (hn : a.toNat + o < 2 ^ 64) (hn' : a'.toNat + o < 2 ^ 64)
    (hw : M.getMem (a' + BitVec.ofNat 64 (8 * (o / 8))) = M.getMem (a + BitVec.ofNat 64 (8 * (o / 8)))) :
    M.getByte (a' + BitVec.ofNat 64 o) = M.getByte (a + BitVec.ofNat 64 o) := by
  have e : ∀ x : Word, x + BitVec.ofNat 64 o = x + BitVec.ofNat 64 (8 * (o / 8)) + BitVec.ofNat 64 (o % 8) :=
    fun x => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  rw [e a', e a, Rv64mc.getByte_aligned (by rw [toNat_add_ofNat (by omega)]; omega) (Nat.mod_lt _ (by decide)),
    Rv64mc.getByte_aligned (by rw [toNat_add_ofNat (by omega)]; omega) (Nat.mod_lt _ (by decide)), hw]

/-- **The bytecode moved**: its header's eight doublewords copied from `a` to `a'` (both 8-aligned). -/
theorem bytecode_move {M : MachineState} {a a' : Word} {b : Model.BytecodeRust} {bbs : List Hole}
    (h : BytecodeNew.BytecodeAtH M a b bbs) (ha : a.toNat % 8 = 0) (ha' : a'.toNat % 8 = 0)
    (hn : a.toNat + 64 < 2 ^ 64) (hn' : a'.toNat + 64 < 2 ^ 64)
    (hw : ∀ c < 8, M.getMem (a' + BitVec.ofNat 64 (8 * c)) = M.getMem (a + BitVec.ofNat 64 (8 * c))) :
    BytecodeNew.BytecodeAtH M a' b bbs := by
  obtain ⟨hlen, ⟨hl, hb, hiv⟩, hcap, hnl, hbl, hnd⟩ := h
  have w0 := hw 0 (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at w0
  have w1 : M.getMem (a' + 8#64) = M.getMem (a + 8#64) := hw 1 (by decide)
  have e32 : ∀ x : Word, ∀ k, x + 32#64 + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (32 + k) := fun x k => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨(hw 3 (by decide) : M.getMem (a' + 24#64) = M.getMem (a + 24#64)).trans hlen, ⟨hl, ?_, ?_⟩,
    w0.trans hcap, (hw 2 (by decide) : M.getMem (a' + 16#64) = M.getMem (a + 16#64)).trans hnl, ?_, hnd⟩
  · rw [hl]; simp only [Layouts.Digest.byteSize] at hl ⊢
    rw [toNat_add_ofNat (by omega)]; omega
  · intro k hk
    rw [hl] at hk
    simp only [Layouts.Digest.byteSize] at hk
    rw [e32, getByte_shift ha ha' (by omega) (by omega) (hw _ (by omega)), ← e32]
    exact hiv k (by rw [hl]; simp only [Layouts.Digest.byteSize]; omega)
  · rw [w1]; exact hbl

/-- **The public input stored**: four words at an 8-aligned `a`, as the digest `digestOf` reads them. -/
theorem piAt_of_words {M : MachineState} {a w0 w1 w2 w3 : Word} (ha : a.toNat % 8 = 0) (hn : a.toNat + 32 < 2 ^ 64)
    (h0 : M.getMem a = w0) (h1 : M.getMem (a + 8#64) = w1) (h2 : M.getMem (a + 16#64) = w2)
    (h3 : M.getMem (a + 24#64) = w3) : DigestAtH M a (Model.digestBits (digestOf w0 w1 w2 w3)) := by
  have hw : ∀ j (hj : j < 4), M.getMem (a + BitVec.ofNat 64 (8 * j)) = [w0, w1, w2, w3][j]'(by simp; omega) := by
    intro j hj
    interval_cases j
    · simpa using h0
    · exact h1
    · exact h2
    · exact h3
  refine Rv64mc.Proof.MainW.digestAt_digestOf hn fun k hk => ?_
  have e : a + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 * (k / 8) + k % 8) := by rw [Nat.div_add_mod]
  rw [e, Rv64mc.ProofF.Walk.byte_word ha hn (by omega) (Nat.mod_lt _ (by decide))]
  rw [hw _ (by omega)]

/-- **`Bytecode::new`'s `Err` is not accepted**: on the bytecode's words as `M1` reads them. -/
theorem not_acc_of_none {words : List Word} {n : Word} (hn0 : words[0]? = some n)
    (hT : Tracks words (.code n.toNat) (words.drop 1))
    (e : Model.newRust ((words.drop 1).take (words.getD 0 0).toNat) = none) : ¬ MainAcc words := by
  rintro ⟨bc, pi, pf, hd, hv⟩
  have hle := hT.code_le (by rw [hd]; simp)
  have hT2 := hT.next (s' := .pub (((words.drop 1).take n.toNat).map BF64.ofBitVec))
    (r' := words.drop 1 |>.drop n.toNat)
    (by simp [MainDecode.step]; simpa using hle)
  have hag : bc = ((words.drop 1).take n.toNat).map BF64.ofBitVec := hT2.agrees hd
  have hg : words.getD 0 0 = n := by simp [List.getD_eq_getElem?_getD, hn0]
  rw [hag, Rv64mc.Proof.MainW.toBitVec_map_ofBitVec] at hv
  rw [hg, List.drop_one] at e
  simp [Model.mainVerdictRust, e] at hv

/-! ## The boundary at 72 -/

section
variable (env : EnvH) (words : List Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
  (regs : Reg → Word) (m : MachineState)

/-- **Label 72, the public input read**: the frame, the bytecode at `0x58` and the public input at `0x98` (`Hd`), the
reader at the public input's first word (`s1`, `s2` the words left from it, at least five), the decoder at the
stream's count past the four words, the heap at `Bytecode::new`'s share. -/
structure X72 (bc : List K) (pi : Digest) (b : Model.BytecodeRust) (bbs : List Hole) : Prop where
  hd : Hd env words R0 m0 regs m bc pi b bbs
  reader : ∃ pos, regs .x9 = inputBase + BitVec.ofNat 64 (8 * pos) ∧
    regs .x18 = BitVec.ofNat 64 (words.length - pos) ∧ pos + 5 ≤ words.length ∧
    Tracks words (.streamCount bc pi) (words.drop (pos + 4))
  heap : HeapM env live m bbs (newSpent bc.length)

end

/-- `X72`, label 72. -/
def K72 (V : Ent) : Prop :=
  ∀ bc pi b bbs, From V (fun lv r M => X72 V.env V.words V.R0 V.m0 lv r M bc pi b bbs) 144

variable {V : Ent} {L : Link} {need : Nat}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The `Err` arm** (labels 38 to 40, 99): `REJECT` returned. -/
theorem rej38 (hO : Ok V L need) {r : Reg → Word} {M : MachineState} (hfr : Fr V.env V.words V.R0 V.m0 r M)
    (hE : M.getMem (V.sp + 232#64) = errW) (hna : ¬ MainAcc V.words) : At V 76 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 : r .x2 = V.sp := hfr.sp
  have hR := And.intro h2 hE
  unfold At
  rv_introT hR
  have hfrn := hO.frn
  have e232 : (V.sp + 232#64).toNat = V.sp.toNat + 232 := hO.sl_toNat (by decide)
  rv_symTH hp stop [200, 82] with [hL]
  all_goals first
    | (rw [hE] at hc; exact (hc rfl).elim)
    | (rw [inWindow_iff, e232]; omega)
    | (rw [e232]; have := hO.sp_al; omega)
    | skip
  refine ret_ok hO (hO.fr_keep hfr (FrameW.refl _ _) rfl ?_ ?_) (.inr ?_) ?_
  · rw [Tactic.rf_get_x2, h2]
  · rw [Tactic.rf_get_x20]
  · rw [Tactic.rf_get_x10]
  rw [Tactic.rf_get_x10]
  exact ⟨fun h => absurd h (by decide), fun h => absurd h hna⟩

/-- Fewer than four words: the public input's read aborts. -/
theorem pub_abort {bc : List K} {r : List Word} (h : r.length < 4) : MainDecode.step (.pub bc) r = .abort := by
  match r, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl

/-- **The bytecode read**: from the count `n` to the public input, past the bytecode's `n` words. -/
theorem tracks_pub {words : List Word} {n : Word} (hT : Tracks words (.code n.toNat) (words.drop 1))
    (hnle : n.toNat ≤ words.length - 1) :
    Tracks words (.pub (((words.drop 1).take n.toNat).map BF64.ofBitVec)) (words.drop (1 + n.toNat)) := by
  have h := hT.next (s' := .pub (((words.drop 1).take n.toNat).map BF64.ofBitVec))
    (r' := (words.drop 1).drop n.toNat) (by simp [MainDecode.step]; simpa using hnle)
  rwa [List.drop_drop] at h

/-- **A frame slot read past a frame slot store**: the stored value at the same offset, else the old one. -/
theorem Ok.getMem_sl (hO : Ok V L need) {M : MachineState} {o o' : Nat} {v : Word} (ho : o < 0x1a0)
    (ho' : o' < 0x1a0) : (M.setMem (V.sp + BitVec.ofNat 64 o) v).getMem (V.sp + BitVec.ofNat 64 o') =
      if o = o' then v else M.getMem (V.sp + BitVec.ofNat 64 o') := by
  split
  · subst o'; exact MachineState.getMem_setMem_eq
  · exact MachineState.getMem_setMem_ne (hO.sl_ne ho' ho (Ne.symm ‹_›))

/-- **An input word read past a frame slot store** is the old one. -/
theorem Ok.getMem_in (hO : Ok V L need) {M : MachineState} {o i : Nat} {v : Word} (ho : o < 0x1a0)
    (hi : i < 2 ^ 25) : (M.setMem (V.sp + BitVec.ofNat 64 o) v).getMem (inputBase + BitVec.ofNat 64 (8 * i)) =
      M.getMem (inputBase + BitVec.ofNat 64 (8 * i)) := by
  refine MachineState.getMem_setMem_ne fun h => ?_
  have := congrArg BitVec.toNat h
  have hfrn := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have e1 : (inputBase + BitVec.ofNat 64 (8 * i)).toNat = 0x10000000 + 8 * i := by
    rw [toNat_add_ofNat (by unfold inputBase; simp; omega)]; rfl
  rw [e1, hO.sl_toNat ho] at this
  omega

/-- **Label 72 reached**: the frame kept by stores into `sp + 0x58 .. 0xb8`, the bytecode's header copied from
`0xe8` to `0x58` and the public input's words from the input to `0x98`, the reader past the bytecode. -/
theorem x72_of (hO : Ok V L need) (hX : K72 V) {lv : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {n : Word} {b : Model.BytecodeRust} {bbs : List Hole} (hfr : Fr V.env V.words V.R0 V.m0 r M)
    (hnle : n.toNat ≤ V.words.length - 1)
    (hT1 : Tracks V.words (.pub (((V.words.drop 1).take n.toNat).map BF64.ofBitVec)) (V.words.drop (1 + n.toNat)))
    (h5 : 4 < V.words.length - (1 + n.toNat)) (e : Model.newRust ((V.words.drop 1).take n.toNat) = some b)
    (hbc : BytecodeNew.BytecodeAtH M (V.sp + 232#64) b bbs) (hheap : HeapM V.env lv M bbs (newSpent n.toNat))
    (hfS : FrameW (fun a : Word => V.sp.toNat + 88 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 184) M M')
    (hcode : M'.code = M.code)
    (hcp : ∀ c < 8, M'.getMem (V.sp + BitVec.ofNat 64 (88 + 8 * c)) = M.getMem (V.sp + BitVec.ofNat 64 (232 + 8 * c)))
    (hp0 : M'.getMem (V.sp + 152#64) = M.getMem (inputBase + BitVec.ofNat 64 (8 * (1 + n.toNat))))
    (hp1 : M'.getMem (V.sp + 160#64) = M.getMem (inputBase + BitVec.ofNat 64 (8 * (1 + n.toNat + 1))))
    (hp2 : M'.getMem (V.sp + 168#64) = M.getMem (inputBase + BitVec.ofNat 64 (8 * (1 + n.toNat + 2))))
    (hp3 : M'.getMem (V.sp + 176#64) = M.getMem (inputBase + BitVec.ofNat 64 (8 * (1 + n.toNat + 3))))
    (h2' : r' .x2 = V.sp) (h20' : r' .x20 = r .x20)
    (h9' : r' .x9 = inputBase + BitVec.ofNat 64 (8 * (1 + n.toNat)))
    (h18' : r' .x18 = BitVec.ofNat 64 (V.words.length - (1 + n.toNat))) : At V 144 r' M' := by
  have hfrn := hO.frn
  have hal := hO.sp_al
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  obtain ⟨hw0, -, -⟩ := hO.input hfr (i := 1 + n.toNat) (by omega)
  obtain ⟨hw1, -, -⟩ := hO.input hfr (i := 1 + n.toNat + 1) (by omega)
  obtain ⟨hw2, -, -⟩ := hO.input hfr (i := 1 + n.toNat + 2) (by omega)
  obtain ⟨hw3, -, -⟩ := hO.input hfr (i := 1 + n.toNat + 3) (by omega)
  have hbl : (((V.words.drop 1).take n.toNat).map BF64.ofBitVec).length = n.toNat := by simp; omega
  have hbb : ∀ x ∈ bbs, InHeapB V.env x := hheap.heap
  have e232 : (V.sp + 232#64).toNat = V.sp.toNat + 232 := hO.sl_toNat (by decide)
  rw [drop_cons (i := 1 + n.toNat) (by omega), drop_cons (i := 1 + n.toNat + 1) (by omega),
    drop_cons (i := 1 + n.toNat + 1 + 1) (by omega), drop_cons (i := 1 + n.toNat + 1 + 1 + 1) (by omega)] at hT1
  refine hX _ _ b bbs lv r' M' ⟨⟨hO.fr_keep hfr (hfS.mono fun a ha => .inl ⟨by omega, by omega⟩) hcode
    (h2'.trans hfr.sp.symm) h20', ⟨?nw, ?bca⟩, ?pia⟩, ⟨1 + n.toNat, h9', h18', by omega, hT1.next rfl⟩, ?hp⟩
  case nw =>
    show Model.newRust (List.map BF64.toBitVec (List.map BF64.ofBitVec _)) = some b
    rw [Rv64mc.Proof.MainW.toBitVec_map_ofBitVec]; exact e
  case bca =>
    refine bytecode_move (Rv64mc.ProofF.Walk.bytecode_keep hbc (by omega)
      (fun x hx => by have := hbb x hx; unfold InHeapB at this; omega) fun y hy => hfS y fun ⟨h1, h3⟩ => ?_)
      (by rw [e232]; omega) (by rw [hO.sl_toNat (by decide)]; omega) (by omega)
      (by rw [hO.sl_toNat (by decide)]; omega) fun c hc => ?_
    · rcases hy with hy | ⟨x, hx, hm⟩
      · omega
      · have := hbb x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega
    · have ea : V.sp + 232#64 + BitVec.ofNat 64 (8 * c) = V.sp + BitVec.ofNat 64 (232 + 8 * c) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have eb : Cut.sl V.R0 0x58 + BitVec.ofNat 64 (8 * c) = V.sp + BitVec.ofNat 64 (88 + 8 * c) := by
        rw [Cut.sl, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ea, eb, hcp c hc, hfS (V.sp + BitVec.ofNat 64 (232 + 8 * c)) fun ⟨h1, h3⟩ => by
        rw [hO.sl_toNat (o := 232 + 8 * c) (by omega)] at h1 h3; omega]
  case pia =>
    refine piAt_of_words (by rw [hO.sl_toNat (by decide)]; omega) (by rw [hO.sl_toNat (by decide)]; omega)
      (hp0.trans hw0) ?_ ?_ ?_
    · rw [show Cut.sl V.R0 152 + 8#64 = V.sp + 160#64 by rw [Cut.sl, BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hp1.trans hw1
    · rw [show Cut.sl V.R0 152 + 16#64 = V.sp + 168#64 by rw [Cut.sl, BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hp2.trans hw2
    · rw [show Cut.sl V.R0 152 + 24#64 = V.sp + 176#64 by rw [Cut.sl, BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact hp3.trans hw3
  case hp =>
    rw [hbl]
    exact Rv64mc.ProofF.Main.HeapM.keep hheap hfS fun a ha => ⟨.inr (by omega), .inl (.inr (by omega))⟩


set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
set_option rv_sym.heap true in
/-- **The `Ok` arm** (labels 38 to 71): the bytecode moved to `0x58`, the public input stored at `0x98`, to `X72`. -/
theorem ok38 (hO : Ok V L need) (hX : K72 V) {lv : List Hole} {r : Reg → Word} {M : MachineState} {n : Word}
    {b : Model.BytecodeRust} {bbs : List Hole} (hfr : Fr V.env V.words V.R0 V.m0 r M) (h8 : r .x8 = n)
    (hnle : n.toNat ≤ V.words.length - 1) (h9 : r .x9 = inputBase + 8#64)
    (h18 : r .x18 = BitVec.ofNat 64 (V.words.length - 1)) (hT : Tracks V.words (.code n.toNat) (V.words.drop 1))
    (e : Model.newRust ((V.words.drop 1).take n.toNat) = some b)
    (hbc : BytecodeNew.BytecodeAtH M (V.sp + 232#64) b bbs) (hheap : HeapM V.env lv M bbs (newSpent n.toNat)) :
    At V 76 r M := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hH := hO.callees.halt
  have h2 : r .x2 = V.sp := hfr.sp
  have hfrn := hO.frn
  have hal := hO.sp_al
  have hw := hO.win
  unfold WinFacts at hw
  have hi := hO.img
  unfold ImgFacts at hi
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hT1 := tracks_pub hT hnle
  -- the bytecode's block count is small
  have hcap := hbc.cap
  have hnb : b.blocks.length < 2 ^ 60 := by
    obtain ⟨o, bb, -, hos, -, hbs⟩ := hbc.blocks
    have ho := hheap.heap o (by rw [hbs]; simp)
    unfold InHeapB at ho
    have := le_alignSize (24 * b.blocks.length)
    omega
  -- the reader's words
  have hn64 : n.toNat < 2 ^ 24 := by omega
  have esh : n <<< 3 = BitVec.ofNat 64 (8 * n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have es1 : n <<< 3 + (inputBase + 8#64) = inputBase + BitVec.ofNat 64 (8 * (1 + n.toNat)) := by
    rw [esh, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 + 8 * n.toNat = 8 * (1 + n.toNat) by omega]
  have ej : ∀ i j c, c = 8 * j →
      inputBase + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 c = inputBase + BitVec.ofNat 64 (8 * (i + j)) := by
    intro i j c hc; subst hc; exact inputAddr_add i j
  have eIn : ∀ i, i < 2 ^ 25 → (inputBase + BitVec.ofNat 64 (8 * i)).toNat = 0x10000000 + 8 * i :=
    fun i hi => by rw [toNat_add_ofNat (by unfold inputBase; simp; omega)]; rfl
  have es2 : BitVec.ofNat 64 (V.words.length - 1) - n = BitVec.ofNat 64 (V.words.length - (1 + n.toNat)) := by
    have e1 : BitVec.ofNat 64 (V.words.length - 1) = BitVec.ofNat 64 (V.words.length - (1 + n.toNat)) + n := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := V.words.length - 1) (by omega),
        Nat.mod_eq_of_lt (a := V.words.length - (1 + n.toNat)) (by omega),
        Nat.mod_eq_of_lt (a := V.words.length - (1 + n.toNat) + n.toNat) (by omega)]
      omega
    rw [e1, BitVec.add_sub_cancel]
  have ks : (BitVec.ofNat 64 (V.words.length - 1) - n).toNat = V.words.length - (1 + n.toNat) := by
    rw [es2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hR := And.intro h2 (And.intro h8 (And.intro h9 h18))
  unfold At
  rv_introT hR
  rv_symTH hp stop [198, 144] with [hL] using [hH]
  -- the `Err` test: the block count is not `errW`
  · exact absurd (ofNat_inj (by omega) (by decide) (hcap.symm.trans hc)) (by omega)
  all_goals first
    | (refine EnvH.static_setMem_stack ?_ (by rw [hO.sl_toNat (by decide)]; omega)
       repeat (refine EnvH.static_setMem_stack ?_ (by rw [hO.sl_toNat (by decide)]; omega))
       exact hfr.static)
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       refine WindowsH.noCodeAt_of_code hO.fx.win
         (by first | exact hfr.code | (simp only [code_setMem']; exact hfr.code))
         (by rw [inWindow_iff, hO.sl_toNat (by decide)]; omega) (by decide))
    | (with_reducible show WindowsH _ _ _
       exact (hO.fx.win.after (by first | exact hfr.code | (simp only [code_setMem']; exact hfr.code))).callee
         (by omega))
    | (rw [es1]; (try rw [ej _ 1 8 rfl]); (try rw [ej _ 2 16 rfl]); (try rw [ej _ 3 24 rfl])
       first | (rw [inWindow_iff, eIn _ (by omega)]; omega) | (rw [eIn _ (by omega)]; omega))
    | skip
  · -- 59: fewer than four words after the bytecode
    intro fr st r' m' h10 hacc
    have h3 : (BitVec.ofNat 64 (V.words.length - 1) - n).toNat ≤ 3 := BitVec.le_def.1 hc
    rw [ks] at h3
    exact hO.stop_abort hT1 (pub_abort (by simp only [List.length_drop]; omega)) h10 hacc
  · -- 71: exactly the four words of the public input
    intro fr st r' m' h10 hacc
    have h4 : V.words.length - (1 + n.toNat) = 4 := by rw [← ks, hc]; rfl
    rw [drop_cons (i := 1 + n.toNat) (by omega), drop_cons (i := 1 + n.toNat + 1) (by omega),
      drop_cons (i := 1 + n.toNat + 1 + 1) (by omega), drop_cons (i := 1 + n.toNat + 1 + 1 + 1) (by omega),
      List.drop_eq_nil_of_le (show V.words.length ≤ 1 + n.toNat + 1 + 1 + 1 + 1 by omega)] at hT1
    exact hO.stop_abort (hT1.next rfl) rfl h10 hacc
  · -- 72
    have h5 : 4 < V.words.length - (1 + n.toNat) := by
      have h3 : 3 < (BitVec.ofNat 64 (V.words.length - 1) - n).toNat := BitVec.lt_def.1 hc_2
      have h4 : V.words.length - (1 + n.toNat) ≠ 4 := fun h => hc (by rw [es2, h])
      rw [ks] at h3
      omega
    have hne : ∀ i o, i < 2 ^ 25 → o < 0x1a0 → inputBase + BitVec.ofNat 64 (8 * i) ≠ V.sp + BitVec.ofNat 64 o :=
      fun i o hi ho h => by have := congrArg BitVec.toNat h; rw [eIn i hi, hO.sl_toNat ho] at this; omega
    refine x72_of hO hX hfr hnle hT1 h5 e hbc hheap ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · repeat' first | (with_reducible exact FrameW.refl _ _) | refine FrameW.setMem ?_ ?_
      all_goals exact ⟨by rw [hO.sl_toNat (by decide)] <;> omega,
        by rw [hO.sl_toNat (by decide)] <;> omega⟩
    · simp only [code_setMem']
    · intro c hc
      interval_cases c <;>
        simp (disch := decide) only [Nat.reduceMul, Nat.reduceAdd, hO.getMem_sl,
          Nat.reduceEqDiff, ↓reduceIte]
    all_goals first
      | (rw [Tactic.rf_get_x2]; try exact h2)
      | (rw [Tactic.rf_get_x20])
      | (rw [Tactic.rf_get_x9, es1])
      | (rw [Tactic.rf_get_x18, es2])
      | skip
    all_goals
      have ej1 := ej (1 + n.toNat) 1 8 rfl
      have ej2 := ej (1 + n.toNat) 2 16 rfl
      have ej3 := ej (1 + n.toNat) 3 24 rfl
      simp (disch := first | decide | omega) only [es1, ej1, ej2, ej3, hO.getMem_sl,
        hO.getMem_in, Nat.reduceEqDiff, ↓reduceIte]

/-- **Labels 38 to 71** from `M1`: `REJECT` on `Bytecode::new`'s `Err`, else on to `X72`. -/
theorem seg38 (hO : Ok V L need) (hX : K72 V) : K38 V := by
  intro lv r M hC
  obtain ⟨hfr, ⟨n, hn0, h8, hnle, h9, h18, hT⟩, hres⟩ := hC
  have hg : V.words.getD 0 0 = n := by simp [List.getD_eq_getElem?_getD, hn0]
  simp only [hg] at hres
  cases e : Model.newRust ((V.words.drop 1).take n.toNat) with
  | none =>
    simp only [e] at hres
    exact rej38 hO hfr hres.1 (not_acc_of_none hn0 hT (by rw [hg]; exact e))
  | some b =>
    simp only [e] at hres
    obtain ⟨bbs, hbc, hheap⟩ := hres
    exact ok38 hO hX hfr h8 hnle h9 h18 hT e hbc hheap

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg38

end Rv64mc.ProofF.Main
