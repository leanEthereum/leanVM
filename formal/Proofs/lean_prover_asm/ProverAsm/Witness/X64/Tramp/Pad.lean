module

public import ProverAsm.Witness.X64.Tramp.PadSlot
public meta import ProverAsm.Witness.X64.Tramp.PadWalks
public meta import ProverAsm.Heavy
import Mathlib.Tactic.Ring

/-!
# A task past the inputs (`PadSpec`)

`witness::run`'s trampoline, for a task `t` past the inputs (`.LBB213_81`, directive `749`), copies
the padding block's lanes into block `t` of every slot of the column: for each slot `s`, the `4096`
bytes of the padding lanes from word `512·s` to the column's words from `s·n + 512·t`
(`slot_step`), then returns to the task loop (`.LBB213_3`, directive `34`).

- `Done x m s d`: by the head of slot `s`, slots `0` to `s - 1` copied, memory written only in their
  blocks and in the frame's words the task uses (`WR`);
- `slots_loop`: from the head of slot `s`, the machine reaches the task's end with every slot
  copied, or a stop entry;
- `pad_spec`: `PadSpec k S` from `memcpy`'s contract.
-/

namespace ProverAsm.Witness.X64.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Runtime (WordAt wordOf MemcpySpec AtStop stopEntries)

/-- What a padding task writes besides the column: `memcpy`'s scratch, the return slot and the
frame's words up to `88`; the frame's words `160` to `224`. -/
@[expose] public def WR (x : PadCtx) (p : BitVec 64) : Prop :=
  x.F.toNat - x.S ≤ p.toNat ∧ p.toNat < x.F.toNat + 96 ∨
    x.F.toNat + 168 ≤ p.toNat ∧ p.toNat < x.F.toNat + 240

section
variable [Kraken.Labels]

/-- **By the head of slot `s`**: slots `0` to `s - 1` copied from the padding lanes as they were
at `m`; memory written only in their blocks and in `WR`, kept mapped; RSP, RBP, the direction
flag. -/
public structure Done (x : PadCtx) (m : MachineData) (s : Nat) (d : MachineData) : Prop where
  copied : ∀ s' < s, Copied m.dmem d.dmem (x.D s') (x.P s') 4096
  same : SameOutside m.dmem d.dmem (fun p ↦ (∃ s' < s, InRange (x.D s') 4096 p) ∨ WR x p)
  kept : Kept m.dmem d.dmem
  rsp : rspOf d = x.f
  rbp : reg d .rbp = reg m .rbp
  df : d.df = false

end

public section
variable [Kraken.Labels] {x : PadCtx}

/-- Slot `s`'s block in the column. -/
theorem D_bounds (hx : PadOk x) {s : Nat} (hs : s < x.slots) :
    (x.D s).toNat = x.col.toNat + 8 * (s * x.n + 512 * x.t) ∧
      (x.D s).toNat + 4096 ≤ x.col.toNat + 8 * (x.slots * x.n) := by
  have hsn : s * x.n + x.n ≤ x.slots * x.n := (Nat.succ_mul s x.n) ▸ Nat.mul_le_mul_right x.n hs
  have := hx.tn; have := hx.colN
  have hd : (x.D s).toNat = x.col.toNat + 8 * (s * x.n + 512 * x.t) := by
    unfold PadCtx.D; rw [toNat_add_ofNat_of (by omega)]
  exact ⟨hd, by omega⟩

/-- Blocks of two slots are apart. -/
theorem D_apart (hx : PadOk x) {s s' : Nat} (hs : s < x.slots) (hlt : s' < s) :
    (x.D s').toNat + 4096 ≤ (x.D s).toNat := by
  have h1 := (D_bounds hx hs).1
  have h2 := (D_bounds hx (Nat.lt_trans hlt hs)).1
  have hsn : s' * x.n + x.n ≤ s * x.n := (Nat.succ_mul s' x.n) ▸ Nat.mul_le_mul_right x.n hlt
  have := hx.tn
  omega

/-- A block's bytes miss the stack's. -/
theorem D_stack (hx : PadOk x) {s : Nat} (hs : s < x.slots) {i : Nat} (hi : i < 4096) :
    (x.D s + BitVec.ofNat 64 i).toNat = (x.D s).toNat + i ∧
      ((x.D s).toNat + i < x.F.toNat - x.S ∨ x.F.toNat + 1320 ≤ (x.D s).toNat + i) := by
  obtain ⟨h1, h2⟩ := D_bounds hx hs
  have hcs := hx.colStk (by omega); have := hx.colN; have hsk := stk_toNat hx; have hF := F_toNat hx
  have := hx.fS; have := hx.fN
  have hsn : 0 < x.slots * x.n := Nat.mul_pos (by omega) (by have := hx.tn; omega)
  unfold Apart at hcs
  exact ⟨toNat_add_ofNat_of (by omega), by omega⟩

/-- **A slot's step keeps what is done**: after slot `s`, slots `0` to `s` are done. -/
theorem done_step (hx : PadOk x) {m d d' : MachineData} {s : Nat} (hs : s < x.slots)
    (hD : Done x m s d) (hS : SlotStep x s d d') : Done x m (s + 1) d' := by
  have N := slotNums hx hs hS.padOk
  -- Slot `s`'s padding lanes are as they were at `m`.
  have hP : ∀ i < 4096, ¬ ((∃ s' < s, InRange (x.D s') 4096 (x.P s + BitVec.ofNat 64 i)) ∨
      WR x (x.P s + BitVec.ofNat 64 i)) := by
    intro i hi
    have := N.pB; have := N.pN; have hps := hx.padStk N.padPos; have := hx.padN
    have hcp := hx.colPad; have := hx.colN
    have hsk := stk_toNat hx; have hF := F_toNat hx; have := hx.fS
    unfold Apart at hps hcp
    have e : (x.P s + BitVec.ofNat 64 i).toNat = (x.P s).toNat + i := toNat_add_ofNat_of (by omega)
    rintro (⟨s', hs', hin⟩ | hin)
    · obtain ⟨h1, h2⟩ := D_bounds hx (Nat.lt_trans hs' hs)
      rw [inRange_iff (by omega), e] at hin
      omega
    · unfold WR at hin; rw [e] at hin; omega
  -- Earlier slots' blocks miss slot `s`'s writes.
  have hold : ∀ s' < s, ∀ i < 4096,
      ¬ (InRange (x.D s) 4096 (x.D s' + BitVec.ofNat 64 i) ∨ x.Fr (x.D s' + BitVec.ofNat 64 i)) := by
    intro s' hs' i hi
    have ha := D_apart hx hs hs'
    obtain ⟨e, hst⟩ := D_stack hx (Nat.lt_trans hs' hs) hi
    obtain ⟨h1, h2⟩ := D_bounds hx hs
    have := hx.colN
    rintro (hin | hin)
    · rw [inRange_iff (by omega), e] at hin; omega
    · unfold PadCtx.Fr at hin; rw [e] at hin; omega
  refine ⟨fun s' hs' ↦ ?_, (hD.same.trans hS.same).mono fun p hp ↦ ?_, hD.kept.trans hS.kept,
    hS.rsp, hS.rbp.trans hD.rbp, hS.df⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hlt | rfl
    · exact (hD.copied s' hlt).post hS.same (hold s' hlt)
    · exact Copied.pre hD.same hS.copied hP
  · rcases hp with (⟨s', hs', h⟩ | h) | h | h
    · exact .inl ⟨s', Nat.lt_succ_of_lt hs', h⟩
    · exact .inr h
    · exact .inl ⟨s, Nat.lt_succ_self s, h⟩
    · right; unfold PadCtx.Fr at h; unfold WR; omega

end

/-! ## Words, bytes and ranges -/

public section

theorem wordOf_lt8 (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append]
  have h : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  simp only [Nat.reducePow] at *
  omega

/-- A word's value as a 64-bit vector. -/
theorem wordAt_bv {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    WordAt d a 8 (BitVec.ofNat 64 v).toNat := by
  rw [toNat_ofNat_lt (h.2 ▸ wordOf_lt8 d a)]; exact h

theorem wordAt_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 :=
  h.2 ▸ wordOf_lt8 d a

/-- Two mapped ranges in a row are one. -/
theorem Mapped.append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h1 : Mapped d a n)
    (h2 : Mapped d (a + BitVec.ofNat 64 n) n') : Mapped d a (n + n') := fun i hi ↦ by
  by_cases hin : i < n
  · exact h1 i hin
  · have := h2 (i - n) (by omega)
    rwa [add_ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- Ranges that share no byte, neither empty nor wrapping, are apart. -/
theorem apart_of_disjoint {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ p, InRange b n' p → ¬ InRange a n p) : Apart a n b n' := by
  unfold NoWrap at ha hb; unfold Apart
  by_contra hc
  by_cases hab : a.toNat ≤ b.toNat
  · exact h b (by rw [inRange_iff hb]; omega) (by rw [inRange_iff ha]; omega)
  · exact h a (by rw [inRange_iff hb]; omega) (by rw [inRange_iff ha]; omega)

/-- A copy's word. -/
theorem Copied.wordAt {d d' : DataMem} {X Y : BitVec 64} {n : Nat} (h : Copied d d' X Y n)
    (hm : Mapped d' X n) {i : Nat} (hi : 8 * i + 8 ≤ n) :
    WordAt d' (X + BitVec.ofNat 64 (8 * i)) 8 (wordOf d (Y + BitVec.ofNat 64 (8 * i)) 8) := by
  refine ⟨fun j hj ↦ by rw [add_ofNat_add]; exact hm _ (by omega), ?_⟩
  unfold wordOf
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  rw [add_ofNat_add, add_ofNat_add, h _ (by omega)]

theorem ofNat_mod (a : Nat) : BitVec.ofNat 64 (a % 2 ^ 64) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat_negMod (a : Nat) :
    BitVec.ofNat 64 ((2 ^ 64 - a % 2 ^ 64) % 2 ^ 64) = -BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem shr9 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a >>> 9 = BitVec.ofNat 64 (a / 512) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt ha, toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow]

end

/-! ## The task's start (`749 → 785`) -/

theorem wP0_S1 : wP0.S1.reg .rsp = some (.ptr 0 8) ∧ wP0.S1.reg .rbp = some (.reg .rbp) ∧
    writesWithin wP0.S1 [(0, 24, 96)] = true := by
  heavy_decide

theorem wP0_S2 : wP0.S2.reg .rsp = some (.ptr 0 8) ∧ wP0.S2.reg .rbp = some (.reg .rbp) ∧
    wP0.S2.reg .rax = some (.lit 0) ∧
    wP0.S2.reg .rcx = some (.bin .add .W64 (.load 2 0 8) (.bin .sub .W64 (.load 0 104 8) (.load 3 0 8))) ∧
    wP0.S2.reg .r14 = some (.bin .add .W64 (.load 0 96 8) (.load 3 0 8)) ∧
    writesWithin wP0.S2 [(0, 24, 96)] = true ∧
    (∀ i < 8, findWrite 0 (24 + i) wP0.S2.mem = some (.load 2 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) wP0.S2.mem = some (.load 2 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (40 + i) wP0.S2.mem = some (.load 3 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (48 + i) wP0.S2.mem = some (.bin .shr .W64 (.load 2 8 8) (.lit 9), i)) ∧
    (∀ i < 8, findWrite 0 (56 + i) wP0.S2.mem =
      some (.bin .sub .W64 (.lit 4096) (.bin .mul .W64 (.load 3 8 8) (.lit 8)), i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) wP0.S2.mem = some (.bin .mul .W64 (.load 3 8 8) (.lit 8), i)) ∧
    (∀ i < 8, findWrite 0 (72 + i) wP0.S2.mem =
      some (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.load 0 120 8) (.lit 12)), i)) ∧
    (∀ i < 8, findWrite 0 (88 + i) wP0.S2.mem = some (.load 3 16 8, i)) := by
  heavy_decide

theorem wP0_shape : ∃ c0 c1 c2, run code (jumpTable code) [785, 34] 749 p0T.S = some
    [⟨c0, wP0.S0, .call "_RNvNtCskADBYZwJmSU_4core6option13expect_failed" 896⟩,
      ⟨c1, wP0.S1, .at 34⟩, ⟨c2, wP0.S2, .at 785⟩] ∧
    c1.head? = some (.cmp .eq .W64 (.bin .and .W64 (.load 3 16 8) (.load 3 16 8)) (.lit 0), true) ∧
    c2.head? = some (.cmp .eq .W64 (.bin .and .W64 (.load 3 16 8) (.load 3 16 8)) (.lit 0), false) :=
  ⟨_, _, _, wP0, rfl, rfl⟩

/-! ## From the precondition -/

public section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem sub_toNat {f : BitVec 64} {a : Nat} (h : a ≤ f.toNat) :
    (f - BitVec.ofNat 64 a).toNat = f.toNat - a := by
  have := f.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [toNat_ofNat_lt (by omega)]; omega)),
    toNat_ofNat_lt (by omega)]

omit [Kraken.Labels] in
theorem stk_noWrap {f : BitVec 64} {S : Nat} (h1 : S + 8 ≤ f.toNat) (h2 : NoWrap f 1312) :
    NoWrap (f - BitVec.ofNat 64 (S + 8)) (S + 8 + 1312) := by
  unfold NoWrap at *
  rw [sub_toNat h1, show f.toNat - (S + 8) + (S + 8 + 1312) = f.toNat + 1312 by omega]
  exact h2

/-- **The task's values satisfy `PadOk`.** -/
theorem padOk_of {m : MachineData} {S pad col padLen n slots : Nat}
    (hfr : FrameOk m) (hbelow : BelowOk m (padStack S)) (htn : 512 * (frameWord m 112 + 1) ≤ n)
    (hcolN : NoWrap (BitVec.ofNat 64 col) (8 * (slots * n)))
    (hpadN : NoWrap (BitVec.ofNat 64 pad) (8 * padLen))
    (hcp : Apart (BitVec.ofNat 64 col) (8 * (slots * n)) (BitVec.ofNat 64 pad) (8 * padLen))
    (hfab : ∀ p, FrameAndBelow m (padStack S) p → ¬ InRange (BitVec.ofNat 64 col) (8 * (slots * n)) p ∧
      ¬ InRange (BitVec.ofNat 64 pad) (8 * padLen) p)
    (hgot : GotAt m (padStack S) [(BitVec.ofNat 64 col, 8 * (slots * n)),
      (BitVec.ofNat 64 pad, 8 * padLen), (rspOf m, frameBytes)] ["memcpy"])
    (hlen : padLen < 2 ^ 64) (hn : n < 2 ^ 64) (hsl : slots < 2 ^ 64) :
    PadOk ⟨rspOf m, BitVec.ofNat 64 pad, BitVec.ofNat 64 col, padLen, n, slots, frameWord m 112, S⟩ := by
  obtain ⟨hb, hgn, hgs, hga⟩ := hgot.1 "memcpy" (List.mem_singleton_self _)
  have hgc := hga (BitVec.ofNat 64 col, 8 * (slots * n)) (by simp)
  have hgp := hga (BitVec.ofNat 64 pad, 8 * padLen) (by simp)
  have hgf := hga (rspOf m, frameBytes) (by simp)
  have hfS : S + 8 ≤ (rspOf m).toNat := hbelow.1
  have hfN : (rspOf m).toNat + 1312 ≤ 2 ^ 64 := by
    have := hfr.2.2; unfold NoWrap frameBytes at this; omega
  have hst := stk_noWrap hfS hfr.2.2
  have hfab' : ∀ p, InRange (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 8 + 1312) p →
      ¬ InRange (BitVec.ofNat 64 col) (8 * (slots * n)) p ∧ ¬ InRange (BitVec.ofNat 64 pad) (8 * padLen) p :=
    hfab
  refine ⟨hfS, hfN, htn, hcolN, hpadN, hcp, fun hs ↦ apart_of_disjoint hcolN hst
    (Nat.mul_pos (by decide) (Nat.mul_pos hs (show 0 < n by omega))) (Nat.succ_pos _)
      fun p hp ↦ (hfab' p hp).1,
    fun hl ↦ apart_of_disjoint hpadN hst (Nat.mul_pos (by decide) hl) (Nat.succ_pos _)
      fun p hp ↦ (hfab' p hp).2,
    hgn, ?_, hgc, hgp, hlen, hn, hsl, wordOf_lt8 _ _⟩
  show Apart (gotAddr "memcpy") 8 (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 8 + 1312)
  unfold Apart at hgs hgf ⊢
  unfold padStack at hgs
  unfold frameBytes at hgf
  dsimp only at hgf
  rw [sub_toNat hfS] at hgs ⊢
  omega

end

/-! ## The start's environment -/

/-- The start's regions: the frame from the return slot, the closure's words `40` and `48`,
`&padding`'s two words and `&column`'s three. -/
@[expose] public def r0 (x : PadCtx) (c pd cp : Nat) : List (BitVec 64 × Nat) :=
  [(x.F, 1320), (BitVec.ofNat 64 c + 40#64, 16), (BitVec.ofNat 64 pd, 16), (BitVec.ofNat 64 cp, 24)]

public section
variable [Kraken.Labels] {x : PadCtx}

omit [Kraken.Labels] in
theorem r0_base {d : MachineData} {t : Tpl} {vars : Nat → BitVec 64} {ret : BitVec 64} {c pd cp : Nat} :
    (t.env d (r0 x c pd cp) vars ret).base 0 = x.F ∧
    (t.env d (r0 x c pd cp) vars ret).base 1 = BitVec.ofNat 64 c + 40#64 ∧
    (t.env d (r0 x c pd cp) vars ret).base 2 = BitVec.ofNat 64 pd ∧
    (t.env d (r0 x c pd cp) vars ret).base 3 = BitVec.ofNat 64 cp := by
  simp only [Tpl.env, Env.base, Env.ofMachine, r0, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.map_some, Option.getD_some, and_self]

omit [Kraken.Labels] in
theorem addr8 (a : BitVec 64) (o : Nat) : a + BitVec.ofNat 64 o + BitVec.ofNat 64 8 = a + BitVec.ofNat 64 (o + 8) :=
  add_ofNat_add a o 8

omit [Kraken.Labels] in
/-- Frame word `o` from `F`. -/
theorem F_word {o : Nat} : x.F + BitVec.ofNat 64 (o + 8) = x.f + BitVec.ofNat 64 o := by
  unfold PadCtx.F
  rw [BitVec.ofNat_add, show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl]
  ring

/-- **The start's environment is well formed.** -/
theorem r0_wf (hx : PadOk x) {d : MachineData} {c pd cp : Nat}
    (hstk : Mapped d.dmem (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312))
    (m1 : Mapped d.dmem (BitVec.ofNat 64 c + 40#64) 16) (m2 : Mapped d.dmem (BitVec.ofNat 64 pd) 16)
    (m3 : Mapped d.dmem (BitVec.ofNat 64 cp) 24) (nw1 : NoWrap (BitVec.ofNat 64 c + 40#64) 16)
    (nw2 : NoWrap (BitVec.ofNat 64 pd) 16) (nw3 : NoWrap (BitVec.ofNat 64 cp) 24)
    (ap1 : Apart (BitVec.ofNat 64 c + 40#64) 16 x.F 1320) (ap2 : Apart (BitVec.ofNat 64 pd) 16 x.F 1320)
    (ap3 : Apart (BitVec.ofNat 64 cp) 24 x.F 1320) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (p0T.env d (r0 x c pd cp) vars ret).WFRo := by
  have hF := F_toNat hx; have := hx.fS; have := hx.fN
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hr hne hb hb' ↦ ?_)
  · simp only [r0, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨frame_mapped hx hstk, show x.F.toNat + 1320 ≤ 2 ^ 64 by omega⟩
    · exact ⟨m1, nw1⟩
    · exact ⟨m2, nw2⟩
    · exact ⟨m3, nw3⟩
  · rcases r with _ | r
    · simp only [r0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rcases r' with _ | _ | _ | _ | r'
      · exact absurd rfl hne
      all_goals simp only [r0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb'
      · obtain ⟨rfl, rfl⟩ := hb'; unfold Apart at *; omega
      · obtain ⟨rfl, rfl⟩ := hb'; unfold Apart at *; omega
      · obtain ⟨rfl, rfl⟩ := hb'; unfold Apart at *; omega
    · exact absurd (by rcases r with _ | _ | _ | r <;> simp_all [p0T, r0]) hr

end

/-! ## The task's start and end -/

/-- A padding task's values from the machine state at its start. -/
@[expose] public def ctx (m : MachineData) (S pad col padLen n slots : Nat) : PadCtx :=
  ⟨rspOf m, BitVec.ofNat 64 pad, BitVec.ofNat 64 col, padLen, n, slots, frameWord m 112, S⟩

public section
variable [Kraken.Labels] {x : PadCtx}

/-- **Nothing done yet**: the start's walk, writing only the frame's words `16` to `88`. -/
theorem done0 {m d : MachineData} {c pd cp : Nat} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S' : SState} (hwf : (p0T.env m (r0 x c pd cp) vars ret).WFRo)
    (hm : Match (p0T.env m (r0 x c pd cp) vars ret) S' d) (hw : writesWithin S' [(0, 24, 96)] = true)
    (hr : S'.reg .rsp = some (.ptr 0 8)) (hb : S'.reg .rbp = some (.reg .rbp)) (hdf : m.df = false) :
    Done x m 0 d where
  copied _ h := absurd h (Nat.not_lt_zero _)
  same := (hm.sameOutside_within hwf hw).mono fun a ha ↦ by
    obtain ⟨q, hq, h1, h2⟩ := within_frame (x := x) rfl (by simp) ha
    simp only [List.mem_singleton] at hq
    subst hq
    right; left
    simp only at h1 h2
    exact ⟨by omega, h2⟩
  kept := hm.kept_ro hwf
  rsp := (hm.regs _ _ hr).trans (show x.F + 8#64 = x.f from F_add_8)
  rbp := hm.regs _ _ hb
  df := hm.df.trans hdf

/-- A byte of a slot's block is outside the stack. -/
theorem block_out (hx : PadOk x) {s : Nat} (hs : s < x.slots) {p : BitVec 64}
    (hp : InRange (x.D s) 4096 p) :
    p.toNat < x.f.toNat - (x.S + 8) ∨ x.f.toNat + 1312 ≤ p.toNat := by
  obtain ⟨h1, h2⟩ := D_bounds hx hs
  have hcs := hx.colStk (by omega); have := hx.colN; have hsk := stk_toNat hx; have := hx.fS
  have := hx.fN
  unfold Apart at hcs
  rw [inRange_iff (by omega)] at hp
  omega

/-- `WR` is in the stack's range. -/
theorem wr_stack (hx : PadOk x) {p : BitVec 64} (h : WR x p) :
    InRange (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312) p := by
  have hF := F_toNat hx; have := hx.fS; have := hx.fN
  have hn := stk_noWrap hx.fS (show NoWrap x.f 1312 by unfold NoWrap; omega)
  rw [inRange_iff hn, sub_toNat hx.fS]
  unfold WR at h
  omega

/-- **Every slot done is `PadPost`.** -/
theorem post_of_done {m d : MachineData} {S c pd pad padLen cp col n slots : Nat}
    (hx : PadOk (ctx m S pad col padLen n slots))
    (hrsi : reg m .rsi = BitVec.ofNat 64 c) (wpd : WordAt m.dmem (BitVec.ofNat 64 c + 48#64) 8 pd)
    (wpad : WordAt m.dmem (BitVec.ofNat 64 pd) 8 pad)
    (wlen : WordAt m.dmem (BitVec.ofNat 64 pd + 8#64) 8 padLen)
    (wcp : WordAt m.dmem (BitVec.ofNat 64 c + 40#64) 8 cp) (wcol : WordAt m.dmem (BitVec.ofNat 64 cp) 8 col)
    (wn : WordAt m.dmem (BitVec.ofNat 64 cp + 8#64) 8 n)
    (wslots : WordAt m.dmem (BitVec.ofNat 64 cp + 16#64) 8 slots)
    (hcolM : Mapped m.dmem (BitVec.ofNat 64 col) (8 * (slots * n)))
    (hD : Done (ctx m S pad col padLen n slots) m slots d) : PadPost S m d := by
  intro c' pd' pad' padLen' cp' col' n' slots' t hrsi' wpd' wpad' wlen' wcp' wcol' wn' wslots'
  have ec : BitVec.ofNat 64 c' = BitVec.ofNat 64 c := hrsi'.symm.trans hrsi
  rw [ec] at wpd' wcp'
  obtain rfl : pd = pd' := wpd.2.symm.trans wpd'.2
  obtain rfl : cp = cp' := wcp.2.symm.trans wcp'.2
  obtain rfl : pad = pad' := wpad.2.symm.trans wpad'.2
  obtain rfl : padLen = padLen' := wlen.2.symm.trans wlen'.2
  obtain rfl : col = col' := wcol.2.symm.trans wcol'.2
  obtain rfl : n = n' := wn.2.symm.trans wn'.2
  obtain rfl : slots = slots' := wslots.2.symm.trans wslots'.2
  set x := ctx m S pad col padLen n slots with hxd
  have hxf : x.f = rspOf m := rfl
  have hF := F_toNat hx; have := hx.fS; have := hx.fN; have hsk := stk_toNat hx
  refine ⟨hD.rsp, hD.rbp, hD.df, fun s hs i hi ↦ ?_, fun o ho ↦ ?_,
    hD.same.mono fun p hp ↦ hp.imp (fun ⟨s', hs', h⟩ ↦ ⟨s', hs', h⟩) fun h ↦ ?_, hD.kept⟩
  · have hsn : s * n + n ≤ slots * n := (Nat.succ_mul s n) ▸ Nat.mul_le_mul_right n hs
    have htn : 512 * (frameWord m 112 + 1) ≤ n := hx.tn
    have hmap : Mapped d.dmem (x.D s) 4096 :=
      (hcolM.shift (o := 8 * (s * n + 512 * frameWord m 112)) (n' := 4096) (by omega)).of_kept hD.kept
    have hw := (hD.copied s hs).wordAt hmap (i := i) (by omega)
    have e1 : x.D s + BitVec.ofNat 64 (8 * i) =
        BitVec.ofNat 64 col + BitVec.ofNat 64 (8 * (s * n + 512 * frameWord m 112 + i)) := by
      show BitVec.ofNat 64 col + BitVec.ofNat 64 (8 * (s * n + 512 * frameWord m 112)) +
        BitVec.ofNat 64 (8 * i) = _
      rw [add_ofNat_add, Nat.mul_add 8 (s * n + 512 * frameWord m 112) i]
    have e2 : x.P s + BitVec.ofNat 64 (8 * i) =
        BitVec.ofNat 64 pad + BitVec.ofNat 64 (8 * (512 * s + i)) := by
      show BitVec.ofNat 64 pad + BitVec.ofNat 64 (4096 * s) + BitVec.ofNat 64 (8 * i) = _
      rw [add_ofNat_add, show 4096 * s + 8 * i = 8 * (512 * s + i) by ring]
    rw [e1, e2] at hw
    exact hw
  · have ho' : 88 ≤ o ∧ o ≤ 152 := by
      simp only [loopOffsets, List.mem_cons, List.not_mem_nil, or_false] at ho
      omega
    show wordOf d.dmem (rspOf d + BitVec.ofNat 64 o) 8 = wordOf m.dmem (rspOf m + BitVec.ofNat 64 o) 8
    rw [hD.rsp]
    refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ hD.same _ ?_
    have e : (x.f + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = x.f.toNat + o + i := by
      rw [add_ofNat_add, toNat_add_ofNat_of (by omega)]; omega
    rintro (⟨s', hs', h⟩ | h)
    · have := block_out hx hs' h; rw [e] at this; omega
    · unfold WR at h; rw [e] at h; omega
  · exact wr_stack hx h

end

/-! ## The start's loads -/

public section
variable [Kraken.Labels] {x : PadCtx}

omit [Kraken.Labels] in
theorem shl12 (t : Nat) : BitVec.ofNat 64 t <<< 12 = BitVec.ofNat 64 (4096 * t) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

/-- A word at a region's base, loaded. -/
theorem load0_of {env : Env} {r : Nat} {a : BitVec 64} {v : Nat} (hb : env.base r = a)
    (h : WordAt env.mem0 a 8 v) : env.load r 0 8 = BitVec.ofNat 64 v := by
  refine load_of_wordAt ?_
  rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact wordAt_bv h

/-- A word at a region's base plus `o`, loaded. -/
theorem loadO_of {env : Env} {r o : Nat} {a : BitVec 64} {v : Nat} (hb : env.base r + BitVec.ofNat 64 o = a)
    (h : WordAt env.mem0 a 8 v) : env.load r o 8 = BitVec.ofNat 64 v :=
  load_of_wordAt (by rw [hb]; exact wordAt_bv h)

/-- A frame word, loaded from the start's frame region. -/
theorem frame_load {m : MachineData} (hf : rspOf m = x.f) (hfm : Mapped m.dmem x.f 1312)
    {c pd cp : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ 1312) :
    (p0T.env m (r0 x c pd cp) vars ret).load 0 (o + 8) 8 = BitVec.ofNat 64 (frameWord m o) := by
  refine loadO_of (a := x.f + BitVec.ofNat 64 o) (by rw [r0_base.1, F_word]) ⟨?_, ?_⟩
  · exact hfm.shift ho
  · show wordOf m.dmem (x.f + BitVec.ofNat 64 o) 8 = wordOf m.dmem (rspOf m + BitVec.ofNat 64 o) 8
    rw [hf]

end

section
variable [Host] {k : Nat} {x : PadCtx}

/-- **The slot loop**: from the head of slot `s` with slots `0` to `s - 1` done, the machine reaches
the task's end with every slot done, or a stop entry. -/
public theorem slots_loop (hp : Placed code k) (hmc : MemcpySpec x.S) (hx : PadOk x)
    {m : MachineData} : ∀ (j s : Nat) {d : MachineData}, x.slots - s = j + 1 → SlotHead x s d →
      Done x m s d → Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨
        (st.pc = Host.addrOf (k + taskEnd) ∧ Done x m x.slots st.data))
        ⟨d, Host.addrOf (k + slotAt)⟩ := by
  intro j
  induction j with
  | zero =>
    intro s d hj h hD
    refine (slot_step hp hmc hx h).mono fun st hst ↦ ?_
    rcases hst with hs | ⟨hS, ⟨hlt, -⟩ | ⟨heq, hpc⟩⟩
    · exact .inl hs
    · omega
    · exact .inr ⟨hpc, heq ▸ done_step hx h.slot hD hS⟩
  | succ j ih =>
    intro s d hj h hD
    refine (slot_step hp hmc hx h).bind fun st hst ↦ ?_
    rcases hst with hs | ⟨hS, ⟨-, hpc, h'⟩ | ⟨heq, -⟩⟩
    · exact .done _ (.inl hs)
    · obtain ⟨d', pc'⟩ := st
      simp only at hpc
      subst hpc
      exact ih (s + 1) (by omega) h' (done_step hx h.slot hD hS)
    · omega

/-- **A task past the inputs** (item 4): from `.LBB213_81` with `PadPre`, the machine reaches
`.LBB213_3` with `PadPost`, or a stop entry. -/
public theorem pad_spec (hp : Placed code k) {S : Nat} (hmc : MemcpySpec S) : PadSpec k S := by
  intro m hpre
  obtain ⟨c, pd, pad, padLen, cp, col, n, slots, hrsi, wpd, wpad, wlen, wcp, wcol, wn, wslots, hfr,
    hbelow, h88, h96, htn, hcolM, hcolN, hpadM, hpadN, hcp, hfab, hgot, nw1, nw2, nw3, ap1, ap2, ap3,
    hdf⟩ := hpre
  set x := ctx m S pad col padLen n slots with hxd
  have hx : PadOk x := padOk_of hfr hbelow htn hcolN hpadN hcp hfab hgot (wordAt_lt wlen) (wordAt_lt wn) (wordAt_lt wslots)
  have hF := F_toNat hx; have := hx.fS; have := hx.fN
  have hxf : x.f = rspOf m := rfl
  have hfm : Mapped m.dmem x.f 1312 := hfr.2.1
  -- The start's environment.
  have hstk : Mapped m.dmem (x.f - BitVec.ofNat 64 (x.S + 8)) (x.S + 8 + 1312) := by
    refine Mapped.append (n := x.S + 8) hbelow.2 ?_
    rw [BitVec.sub_add_cancel]
    exact hfm
  have e48 : BitVec.ofNat 64 c + 40#64 + BitVec.ofNat 64 8 = BitVec.ofNat 64 c + 48#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : BitVec.ofNat 64 cp + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = BitVec.ofNat 64 cp + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have m1 : Mapped m.dmem (BitVec.ofNat 64 c + 40#64) 16 := Mapped.append (n := 8) wcp.1 (e48 ▸ wpd.1)
  have m2 : Mapped m.dmem (BitVec.ofNat 64 pd) 16 := Mapped.append (n := 8) wpad.1 wlen.1
  have m3 : Mapped m.dmem (BitVec.ofNat 64 cp) 24 :=
    Mapped.append (n := 16) (Mapped.append (n := 8) wcol.1 wn.1) (by
      rw [show BitVec.ofNat 64 cp + BitVec.ofNat 64 16 = BitVec.ofNat 64 cp + 16#64 from rfl]
      exact wslots.1)
  have hFe : x.F = rspOf m - 8#64 := rfl
  set env := p0T.env m (r0 x c pd cp) (fun _ ↦ 0) (Host.addrOf (k + 896)).toBitVec with henv
  have hwf : env.WFRo := r0_wf hx hstk m1 m2 m3 nw1 nw2 nw3 (hFe ▸ ap1) (hFe ▸ ap2) (hFe ▸ ap3)
  obtain ⟨b0, b1, b2, b3⟩ := r0_base (x := x) (d := m) (t := p0T) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + 896)).toBitVec) (c := c) (pd := pd) (cp := cp)
  have lpd : env.load 1 8 8 = BitVec.ofNat 64 pd := loadO_of (by rw [b1]; exact e48) wpd
  have lcp : env.load 1 0 8 = BitVec.ofNat 64 cp := load0_of b1 wcp
  have lpad : env.load 2 0 8 = BitVec.ofNat 64 pad := load0_of b2 wpad
  have llen : env.load 2 8 8 = BitVec.ofNat 64 padLen := loadO_of (by rw [b2]) wlen
  have lcol : env.load 3 0 8 = BitVec.ofNat 64 col := load0_of b3 wcol
  have ln : env.load 3 8 8 = BitVec.ofNat 64 n := loadO_of (by rw [b3]) wn
  have lsl : env.load 3 16 8 = BitVec.ofNat 64 slots := loadO_of (by rw [b3]) wslots
  have l96 : env.load 0 96 8 = BitVec.ofNat 64 (4096 * x.t + 63) := by
    rw [frame_load (o := 88) rfl hfm (by decide), h88, ofNat_mod]; rfl
  have l104 : env.load 0 104 8 = -BitVec.ofNat 64 (4096 * x.t) := by
    rw [frame_load (o := 96) rfl hfm (by decide), h96, ofNat_negMod]; rfl
  have l120 : env.load 0 120 8 = BitVec.ofNat 64 x.t := frame_load (o := 112) rfl hfm (by decide)
  have hm0 : Match env p0T.S m := by
    refine Tpl.match_of (by simp [RegionsOk, r0, p0T]) (fun q hq ↦ ?_) (fun q hq ↦ by simp [p0T] at hq)
      (fun q hq ↦ by simp [p0T] at hq) (fun q hq ↦ ?_) (fun w hw ↦ by simp [p0T] at hw)
      (fun q hq ↦ by simp [p0T] at hq)
    · simp only [p0T, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show rspOf m = env.base 0 + BitVec.ofInt 64 8
        rw [b0, show BitVec.ofInt 64 8 = 8#64 from rfl, F_add_8]; rfl
      · show reg m .rsi = env.base 1 + BitVec.ofInt 64 (-40)
        rw [b1, hrsi, BitVec.add_assoc, show 40#64 + BitVec.ofInt 64 (-40) = 0#64 from rfl, BitVec.add_zero]
    · simp only [p0T, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show env.load 1 8 8 = env.base 2 + BitVec.ofInt 64 0
        rw [lpd, b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      · show env.load 1 0 8 = env.base 3 + BitVec.ofInt 64 0
        rw [lcp, b3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- The GOT slot and the column, the padding: as they were.
  have hgb := (hgot.1 "memcpy" (List.mem_singleton_self _)).1
  have hslots : slots < 2 ^ 64 := (wordAt_lt wslots)
  have hsl : (BitVec.ofNat 64 slots &&& BitVec.ofNat 64 slots == BitVec.ofNat 64 0) = decide (slots = 0) := by
    rw [BitVec.and_self]
    by_cases h0 : slots = 0
    · subst h0; simp
    · simp only [h0, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      rw [toNat_ofNat_lt hslots] at this
      exact h0 (by simpa using this)
  have hpost : ∀ {d : MachineData}, Done x m slots d → PadPost S m d := fun hD ↦
    post_of_done hx hrsi wpd wpad wlen wcp wcol wn wslots hcolM hD
  refine walk_then hp wP0 hwf ⟨rfl, trivial, trivial, trivial⟩ rfl hm0
    ⟨fun st hl ↦ .done _ (.inr ⟨_, by simp [stopEntries], hl.2.2.1⟩), fun st hl ↦ ?_, fun st hl ↦ ?_,
      trivial⟩
  · -- No slots: the task's end at once.
    obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨S1a, S1b, S1c⟩ := wP0_S1
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hc1
    rw [lsl, hsl] at hc1
    have h0 : slots = 0 := by simpa using hc1
    have D0 := done0 (x := x) hwf hm S1c S1a S1b hdf
    exact .done _ (.inl ⟨hpc, hpost (h0 ▸ D0)⟩)
  · -- The slot loop.
    obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨Q1, Q2, Q3, Q4, Q5, Q6, W24, W32, W40, W48, W56, W64, W72, W88⟩ := wP0_S2
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hc1
    rw [lsl, hsl] at hc1
    have h0 : 0 < slots := Nat.pos_of_ne_zero (by simpa using hc1)
    have D0 := done0 (x := x) hwf hm Q6 Q1 Q2 hdf
    have hk := hm.kept_ro hwf
    have hso := (hm.sameOutside_within hwf Q6)
    have wr : ∀ {o : Nat} {v : Sym} {w : BitVec 64}, o + 8 ≤ 1320 →
        (∀ i < 8, findWrite 0 (o + i) wP0.S2.mem = some (v, i)) → v.eval env = w →
        WordAt st.data.dmem (x.F + BitVec.ofNat 64 o) 8 w.toNat := fun ho hw he ↦ by
      have := wordAt_of_write hm (b := x.F) (sz := 1320) rfl ho hw
      rwa [he] at this
    have hgot' : BytesAt st.data.dmem (gotAddr "memcpy")
        (Int.toBytes 8 (Kraken.Labels.label! "memcpy").toBitVec.toInt) := fun i hi ↦ by
      refine (hso _ fun ha ↦ ?_).trans (hgb i hi)
      obtain ⟨q, hq, h1, h2⟩ := within_frame (x := x) rfl (by simp) ha
      simp only [List.mem_singleton] at hq
      subst hq
      have hgs := hx.gotStk; have hgn := hx.gotN; have hsk := stk_toNat hx
      unfold Apart at hgs; unfold NoWrap at hgn
      have hi' : i < 8 := by simpa [Int.toBytes_length] using hi
      rw [toNat_add_ofNat_of (by omega)] at h1 h2
      simp only at h1 h2
      omega
    have h0' : SlotHead x 0 st.data := by
      refine ⟨(hm.regs _ _ Q1).trans (show x.F + BitVec.ofInt 64 8 = x.f from F_add_8),
        hm.df.trans hdf, hm.regs _ _ Q3, ?_, ?_, ?_, h0, Nat.zero_le _,
        fun i hi ↦ hk _ (hstk i hi), fun i hi ↦ hk _ (hcolM i hi), fun i hi ↦ hk _ (hpadM i hi), hgot'⟩
      · refine (hm.regs _ _ Q5).trans ?_
        show BinOp.apply .add .W64 (env.load 0 96 8) (env.load 3 0 8) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [l96, lcol]
        show _ = BitVec.ofNat 64 col + BitVec.ofNat 64 (8 * (0 * n + 512 * x.t)) + 63#64
        rw [show 8 * (0 * n + 512 * x.t) = 4096 * x.t by ring, BitVec.ofNat_add]
        ring
      · refine (hm.regs _ _ Q4).trans ?_
        show BinOp.apply .add .W64 (env.load 2 0 8) (BinOp.apply .sub .W64 (env.load 0 104 8) (env.load 3 0 8)) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [lpad, l104, lcol]
        show _ = BitVec.ofNat 64 pad + BitVec.ofNat 64 (4096 * 0) -
          (BitVec.ofNat 64 col + BitVec.ofNat 64 (8 * (0 * n + 512 * x.t)))
        rw [show 8 * (0 * n + 512 * x.t) = 4096 * x.t by ring]
        rw [Nat.mul_zero]
        ring_nf
        exact (BitVec.add_zero _).symm
      · simp only [PadCtx.heads, List.mem_cons, List.not_mem_nil, or_false, hxd, ctx]
        rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact wr (by simp) W24 llen
        · exact wr (by simp) W32 lpad
        · exact wr (by simp) W40 ln
        · refine wr (by simp) W48 ?_
          show BinOp.apply .shr .W64 (env.load 2 8 8) (BitVec.ofNat 64 9) = _
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [llen, show shiftCount .W64 (BitVec.ofNat 64 9) = 9 by decide]
          exact shr9 (wordAt_lt wlen)
        · refine wr (by simp) W56 ?_
          show BinOp.apply .sub .W64 (BitVec.ofNat 64 4096) (BinOp.apply .mul .W64 (env.load 3 8 8) (BitVec.ofNat 64 8)) = _
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [ln, BitVec.ofNat_mul]
          ring
        · refine wr (by simp) W64 ?_
          show BinOp.apply .mul .W64 (env.load 3 8 8) (BitVec.ofNat 64 8) = _
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [ln, BitVec.ofNat_mul]
          ring
        · refine wr (by simp) W72 ?_
          show BinOp.apply .add .W64 (env.load 3 0 8) (BinOp.apply .shl .W64 (env.load 0 120 8) (BitVec.ofNat 64 12)) = _
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [lcol, l120, show shiftCount .W64 (BitVec.ofNat 64 12) = 12 by decide, shl12]; rfl
        · exact wr (by simp) W88 lsl
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine (slots_loop hp hmc hx (m := m) (slots - 1) 0 (by show slots - 0 = _; omega) h0' D0).mono
      fun st h ↦ ?_
    rcases h with hs | ⟨hpc, hD⟩
    · exact .inr hs
    · exact .inl ⟨hpc, hpost hD⟩

end

end ProverAsm.Witness.X64.Tramp
