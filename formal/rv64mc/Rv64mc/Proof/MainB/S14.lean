/-
  Rv64mc.Proof.MainB.S14

  `main`'s part `S14B` (labels 14 to 27) with no abort, on an input that decodes: `MainT.S14`'s run, cut at label 25
  (`I25B`) as it is, with the decoder read through the input's first word `n` and the `n` bytecode words
  (`DecodeAt.read_count`, `read_code`). Both `halt` branches (no input word, fewer than `n` words after it) are the
  decoder's aborts, so they are refuted (`DecodeAt.abort`). `Bytecode::new` is called by its no-abort and functional
  contracts together (`newBF`): its heap use from `NEXT = heapStart` within `nbMax` (`nb_le`) pays for `Tb`, and its
  result is the error niche or a Model bytecode with `BPos` (`BcW`).

  ## Main definitions

  * `I25B`

  ## Main results

  * `newBF`, `s14_dec`, `s14aB`, `s14bB`, `s14B`
-/

import Rv64mc.Proof.MainB.Callees
import Rv64mc.Proof.MainT.S14

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp I25 readerB_of newPre)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`Bytecode::new`'s two contracts as one**, for some slice: no abort under `Fits nbBudget`, with its heap use, and
    the result `Model.newRust ws`. -/
theorem newBF {p : Lprog (Op Reg) Reg} {j needN needF X : Nat} (hB : NewB env p j needN) (hF : NewF env p j needF)
    (hN : needN ≤ X) (hF' : needF ≤ X) :
    HoldsT env p j X
      (fun r m => ∃ ws, Bytecode.BytecodeNewB.PreB env ws r m ∧ Bytecode.BytecodeNewW.PreF env ws r m)
      (fun r m r' m' => ∃ ws, (Bytecode.BytecodeNewB.PreB env ws r m ∧ Bytecode.BytecodeNewW.PreF env ws r m) ∧
        ((Bytecode.BytecodeNewB.PostB env r m r' m' ∧
          (env.next m').toNat ≤ (env.next m).toNat + Bytecode.BytecodeNewB.nbBudget r m) ∧
          Bytecode.BytecodeNewW.PostF env ws r m r' m'))
      (Spec.Whir.SretOut 64) :=
  HoldsT.exists_ghost fun ws => ((hB ws).mono_need hN).and_both ((hF ws).mono_need hF')

theorem s14_e1 (w : Word) : w <<< 3 + 268435464#64 = inputBase + 8#64 + BitVec.ofNat 64 (8 * w.toNat) := by
  have hI : inputBase.toNat = 268435456 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_add, hI, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem s14_e2 {x10 w : Word} {n : Nat} (h10 : x10 = BitVec.ofNat 64 n) (hcap : n ≤ 2 ^ 25)
    (hn : w.toNat ≤ n - 1) (hL : 0 < n) : x10 + 18446744073709551615#64 - w = x10 - 1#64 - BitVec.ofNat 64 w.toNat := by
  have b1 : (x10 + 18446744073709551615#64 - w).toNat = n - 1 - w.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, h10, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have b2 : (x10 - 1#64 - BitVec.ofNat 64 w.toNat).toNat = n - 1 - w.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, h10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  exact BitVec.eq_of_toNat_eq (b1.trans b2.symm)

/-- The decoder past the input's first word `w` and the `w` words after it, at the reader `main` stores. -/
theorem s14_dec {words : List Word} {x10 w : Word} (h0 : DecodeAt words .count 0 inputBase x10)
    (h10 : x10 = BitVec.ofNat 64 words.length) (hcap : words.length ≤ 2 ^ 25) (hL : 0 < words.length)
    (hw : w = words[0]) (hn : w.toNat ≤ words.length - 1) :
    ∃ bc, DecodeAt words (.pub bc) (w.toNat + 1) (w <<< 3 + 268435464#64) (x10 + 18446744073709551615#64 - w) := by
  have D := (h0.read_count hL).read_code (n := words[0].toNat) (by rw [← hw]; omega)
  rw [← hw] at D
  rw [s14_e1 w, s14_e2 h10 hcap hn hL, show w.toNat + 1 = 0 + 1 + w.toNat by omega]
  exact ⟨_, D⟩

/-- No input word: the decoder's first read aborts. -/
theorem s14_abort0 {words : List Word} {x10 : Word} (h0 : DecodeAt words .count 0 inputBase x10) (hz : x10 = 0#64) :
    decodeInput words = none :=
  h0.abort (by rw [h0.len_eq_zero.1 hz]; rfl)

/-- Fewer than `w` words after the input's first `w`: the decoder's read of the bytecode aborts. -/
theorem s14_abort1 {words : List Word} {x10 w : Word} (h0 : DecodeAt words .count 0 inputBase x10)
    (h10 : x10 = BitVec.ofNat 64 words.length) (hcap : words.length ≤ 2 ^ 25) (hL : 0 < words.length)
    (hw : w = words[0]) (hlt : (x10 + 18446744073709551615#64).toNat < w.toNat) : decodeInput words = none := by
  have D := h0.read_count hL
  rw [← hw] at D
  have hle : (x10 + 18446744073709551615#64).toNat = words.length - 1 := by
    rw [h10, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine D.abort ?_
  simp only [MainDecode.step, List.length_drop, show ¬ (w.toNat ≤ words.length - (0 + 1)) by omega, ↓reduceIte]

/-- Label 25 (pc 50), the reader stored: `MainT.I25`, `NEXT` as at the entry, the bytecode's length below `2^16`,
    the decoder at the public input at the reader in memory. -/
def I25B (words : List Word) : Inv := fun env ret top regs m R M =>
  I25 env ret top regs m R M ∧ env.next M = env.next m ∧ (R .x12).toNat < 2 ^ 16 ∧
    ∃ bc pos, DecodeAt words (.pub bc) pos (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64))

/-- **`S14B` to label 25**: the input's first word, its check, the reader's stores; both `halt`s refuted. -/
theorem s14aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (words : List Word) :
    MPartB env words p i need 28 (I14B words) [(50, I25B words)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g25 : Goes env p i Q ret top rest regs m 50 (I25B words) := houts (50, I25B words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hpre, hwl, hd, hend⟩ := hC
  obtain ⟨⟨hR, hR10, hM⟩, hNx⟩ := hI
  have hRR : R .x2 = top + 18446744073709551200#64 ∧ R .x10 = regs .x10 := ⟨hR, hR10⟩
  clear hR hR10 houts
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hkept := input_kept hpre hM
  have hD0 := DecodeAt.start hpre
  obtain ⟨h10, hcap, -, hnx⟩ := hpre
  have hcap' : words.length ≤ 2 ^ 25 := hcap
  rv_introT hRR
  rv_symT hp stop [50, 554] with [hlim]
  · exact absurd (s14_abort0 hD0 hc) hd
  all_goals
    have hL0 : 0 < words.length := Nat.pos_of_ne_zero fun h0 => hc_1 (by rw [h10, h0])
    have hw0 : M.getMem 268435456#64 = words[0] := by simpa [inputBase] using hkept 0 hL0
  · exact absurd (s14_abort1 hD0 h10 hcap' hL0 hw0 (BitVec.lt_def.1 hc)) hd
  have hLe : (regs .x10 + 18446744073709551615#64).toNat = words.length - 1 := by
    rw [h10, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hn : (M.getMem 268435456#64).toNat ≤ words.length - 1 := by rw [← hLe]; exact BitVec.le_def.1 hc
  obtain ⟨bc, hD⟩ := s14_dec hD0 h10 hcap' hL0 hw0 hn
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 := by rw [BitVec.add_assoc]; rfl
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := Tactic.ne_of_toNat (by omega)
  obtain ⟨hM1, hn1⟩ := hM.slot slots (F := 416) (a := top + 18446744073709551272#64)
    (v := M.getMem 268435456#64 <<< 3 + 268435464#64) hlim (by omega) (by omega)
  obtain ⟨hM2, hn2⟩ := hM1.slot slots (F := 416) (a := top + 18446744073709551280#64)
    (v := regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64) hlim (by omega) (by omega)
  have hq : (M.getMem 268435456#64 <<< 3 + 268435464#64).toNat = (M.getMem 268435456#64).toNat * 8 + 268435464 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have hl : (regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64).toNat =
      words.length - 1 - (M.getMem 268435456#64).toNat := by
    rw [BitVec.toNat_sub, hLe]; omega
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hnx]; rfl
  have hnM := hM.1.1
  have r1 : ((M.setMem (top + 18446744073709551272#64) (M.getMem 268435456#64 <<< 3 + 268435464#64)).setMem
      (top + 18446744073709551280#64) (regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64)).getMem
      (top + 18446744073709551272#64) = M.getMem 268435456#64 <<< 3 + 268435464#64 := by
    rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
  have r2 : ((M.setMem (top + 18446744073709551272#64) (M.getMem 268435456#64 <<< 3 + 268435464#64)).setMem
      (top + 18446744073709551280#64) (regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64)).getMem
      (top + 18446744073709551280#64) = regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64 :=
    MachineState.getMem_setMem_eq
  refine g25 _ _ ⟨⟨rfl, rfl, by rw [Tactic.rf_get_x12]; omega, hM2, readerB_of (by omega) (by omega) (by omega)
    (by rw [r1]) (by rw [e8, r2]) (by omega) (by omega) (by omega) (by rw [hend]; decide),
    by rw [hn2, hn1]; omega⟩, by rw [hn2, hn1, hNx], ?_, bc, _, by rw [r1, r2]; exact hD⟩
  rw [Tactic.rf_get_x12]
  have := hwl; unfold maxInputWords at this; omega

/-- `Bytecode::new`'s two preconditions at `main`'s call, for the `n` words after the input's first: `Fits` of its
    budget from `NEXT = heapStart` for `n < 2^16`. -/
theorem s14_newPre {top n : Word} {R : Reg → Word} {M : MachineState} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (h2 : R .x2 = top + 18446744073709551200#64)
    (h10 : R .x10 = top + 18446744073709551432#64) (h11 : R .x11 = 268435464#64) (h12 : R .x12 = n)
    (hn : n.toNat < 2 ^ 16) (hNM : (env.next M).toNat = 0x20000000) (hE : env.heapEnd.toNat = 0x78000000) :
    ∃ ws, Bytecode.BytecodeNewB.PreB env ws R M ∧ Bytecode.BytecodeNewW.PreF env ws R M := by
  obtain ⟨ws, hws⟩ := newPre (M := M) hlim htop hal h2 h10 h11 h12 (by omega) (by omega)
  refine ⟨ws, ⟨hws, ?_⟩, hws, ?_⟩
  · have := nb_le hn
    unfold nbMax at this
    unfold Fits Bytecode.BytecodeNewB.nbBudget
    rw [h12, hNM, hE]
    omega
  · rw [h2, h10, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- `Bytecode::new`'s heap from `NEXT = heapStart`, and fewer than `2^16` words left, within `Tb`. -/
theorem s14_bud {a b L pos : Nat} {r : Reg → Word} {M : MachineState}
    (ha : a ≤ b + Bytecode.BytecodeNewB.nbBudget r M) (hb : b = 0x20000000) (hn : (r .x12).toNat < 2 ^ 16)
    (hL : L < 2 ^ 16) : a + 64 * (L - pos) ≤ Tb + 0 := by
  have h1 := nb_le hn
  unfold nbMax at h1
  unfold Bytecode.BytecodeNewB.nbBudget at ha
  rw [Tb_val]
  omega

/-- **`Bytecode::new`'s result as `I28B` reads it**: the error niche, or `BcW` (the Model bytecode, its `BPos` from
    `NEXT` at the call, at least `heapStart`). -/
theorem s14_bcw {ws : List Word} {a x12 : Word} {M m1 : MachineState}
    (hB : m1.getMem a = 18446744073709551615#64 ∨
      (Bytecode.BytecodeNewB.BPos env (env.next M).toNat (min x12.toNat (2 ^ 14)) m1 (vecPtr m1 a)
        (vecLen m1 a).toNat ∧ m1.getMem (a + 24#64) = x12))
    (hF : Spec.Bytecode.New.ResultBytecodeAt env m1 a (Model.newRust ws)) (hnx : 0x20000000 ≤ (env.next M).toNat) :
    m1.getMem a = 18446744073709551615#64 ∨ BcW env m1 a := by
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  cases e : Model.newRust ws with
  | none =>
    rw [e] at hF
    simp only [Spec.Bytecode.New.ResultBytecodeAt, e0] at hF
    exact .inl hF
  | some bc =>
    rw [e] at hF
    simp only [Spec.Bytecode.New.ResultBytecodeAt, e0] at hF
    obtain ⟨hpos, hlen⟩ := hB.resolve_left hF.1
    refine .inr ⟨⟨bc, hF.2⟩, ?_⟩
    rw [hlen]
    exact hpos.mono_lo hnx

/-- **`S14B` from label 25**: `Bytecode::new` with no abort, then `I28B`. -/
theorem s14bB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF : Nat} (hnN : 416 + needN ≤ need) (hnF : 416 + needF ≤ need)
    (hnb : NewB env p L.new.idx needN) (hnf : NewF env p L.new.idx needF) (words : List Word) :
    MPartB env words p i need 50 (I25B words) [(56, I28B words)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g28 : Goes env p i Q ret top rest regs m 56 (I28B words) := houts (56, I28B words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hnew' := newBF hnb hnf (Nat.le_max_left needN needF) (Nat.le_max_right needN needF)
  have hnX : 416 + max needN needF ≤ need := by
    rcases Nat.le_total needN needF with h | h
    · rw [Nat.max_eq_right h]; exact hnF
    · rw [Nat.max_eq_left h]; exact hnN
  generalize max needN needF = X at hnew' hnX
  obtain ⟨hnx0, hwl, -, hend⟩ := hC
  obtain ⟨⟨hR, h11, h12, hM, hRB, hnx⟩, hNx, h12b, bc, pos, hD⟩ := hI
  have hRR : R .x2 = top + 18446744073709551200#64 ∧ R .x11 = 268435464#64 := ⟨hR, h11⟩
  clear hR h11 houts hnb hnf
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have hNM : (env.next M).toNat = 0x20000000 := by rw [hNx, hnx0.2.2.2]; rfl
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  rv_introT hRR
  rv_symT hp stop [56] with [hL, hlim] using [hnew']
  · exact s14_newPre hlim htop hal rfl rfl rfl rfl h12b hNM hE
  · obtain ⟨ws, -, ⟨hPB, hbud⟩, hPF⟩ := hret1_16
    have hout : ∀ a : Word, Spec.Whir.SretOut 64 (Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64)
        (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551432#64) (268435464#64)
        (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
        (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) M a →
        top.toNat - 184 ≤ a.toNat ∧ a.toNat < top.toNat - 120 := fun a ha => by
      unfold Spec.Whir.SretOut InRange at ha
      rw [Tactic.rf_get_x10, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
      omega
    obtain ⟨hM3, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hret1_14
      (fun a ha => by have := hout a ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_17 hret1_15
    have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
    have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
      simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
    have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have k272 : m1.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) :=
      rd _ (by omega) fun ho => by have := hout _ ho; omega
    have k280 : m1.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) :=
      rd _ (by omega) fun ho => by have := hout _ ho; omega
    have hRB3 := hRB.of_eq (m := M) (M := m1) (by rw [e1]; exact k272) (by rw [e2]; exact k280)
    have hlen := hD.len_toNat
    have hwl' : words.length < 2 ^ 16 := hwl
    refine g28 _ _ ⟨⟨rfl, hM3, hRB3, hPB.1.imp id fun h => ⟨h.1, h.2.1⟩⟩,
      ⟨bc, pos, by rw [k272, k280]; exact hD, s14_bud hbud hNM h12b hwl'⟩,
      s14_bcw hPB.2 hPF.2 (by omega)⟩

/-- **`S14B`**: from `I14B`, the bytecode's words, `Bytecode::new` with no abort, then `I28B`. -/
theorem s14B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF : Nat} (hnN : 416 + needN ≤ need) (hnF : 416 + needF ≤ need)
    (hnb : NewB env p L.new.idx needN) (hnf : NewF env p L.new.idx needF) (words : List Word) :
    S14B env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts
  exact s14aB p i L hp (by omega) words hstk hal hW h2 hC fun o ho => by
    simp only [List.mem_singleton] at ho
    subst ho
    exact s14bB p i L hp hL hnN hnF hnb hnf words hstk hal hW h2 hC houts

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.s14B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.s14B
