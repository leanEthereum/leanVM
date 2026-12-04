/-
  Rv64mcFaithful.ProofF.Whir.NovelEval.P5Lemmas

  **`extend`'s pieces** (labels 388 to 430): the copy's cut `Mid` (label 394, after the reserve or without it), the
  pass' capacity and charges, the basis after the pass.

  ## Main definitions

  * `Mid`, `Keeps`, `Cp`

  ## Main results

  * `capK_succ_ge`, `capK_succ_of_le`, `spentP_succ`, `spentP_keep`, `spentP_grow`, `basW_succ`, `passed_succ`
  * `sl0_keep`, `mks_keep`, `ps_keep`: the slots kept outside the header
  * `mid_keep`, `mid_grow`, `grow_room`: the copy's cut without and with the reserve, the reserve's stop
  * `kbuf_copy`, `mid_geo`, `cp_post`, `fin_post`: the copy and the free
  * `cur_iff`, `cur_succ`, `pow_dbl`, `bB_eq`, `bv_sub`
-/

import Rv64mcFaithful.ProofF.Whir.NovelEval.Store
import Rv64mcFaithful.ProofF.Auto.SiteGrow
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Whir.NovelEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Auto Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps (Copied growLive)

/-- **`extend`'s copy** (label 394) in pass `k`: the passes' frame with the basis' header at capacity `capK (k + 1)`
and length `2^k`, owning `bB`, the products done; the lengths in `x19`, `x20`, the masks in `x25`, `x27`. -/
def Mid (X : Ctx) (k : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Mks X M ∧ Passed X.count X.what k ∧ k < X.what.length ∧
    M.getMem (X.at_ 0x128) = BitVec.ofNat 64 (capK (k + 1)) ∧ M.getMem (X.at_ 0x138) = BitVec.ofNat 64 (2 ^ k) ∧
    KBuf M (M.getMem (X.at_ 0x130)) (capK (k + 1)) (basW X k) (2 ^ k) bB ∧ PS X k (2 ^ k) bD M ∧
    Hp X M (bB ++ bD) (spentP (k + 1)) ∧
    r .x19 = BitVec.ofNat 64 (2 ^ k) ∧ r .x20 = BitVec.ofNat 64 (2 ^ k) ∧ r .x25 = 0x000000000000ff00#64 ∧
    r .x27 = 0x4444444444444444#64

theorem capK_succ_ge (k : Nat) : 2 * 2 ^ k ≤ capK (k + 1) := by
  have := pow_le_capK k
  simp only [capK, stepCap]
  split <;> omega

theorem capK_succ_of_le {k : Nat} (h : 2 * 2 ^ k ≤ capK k) : capK (k + 1) = capK k := by
  simp only [capK, stepCap, show ¬ capK k < 2 * 2 ^ k by omega, ↓reduceIte]

theorem spentP_succ (k : Nat) : spentP (k + 1) = spentP k + passP (2 ^ k) (capK k) := by
  simp only [spentP, growP]; omega

theorem basW_succ (X : Ctx) (k : Nat) : basW X (k + 1) = basW X k ++ dblW X k := by
  simp only [basW, dblW, basK, List.map_append]

variable {X : Ctx} {need : Nat} {ret top : Word}

/-- **The slots kept** but the basis' header. -/
def Keeps (X : Ctx) (M M' : MachineState) : Prop :=
  ∀ o, o < 0x1c0 → o ≠ 0x128 → o ≠ 0x130 → o ≠ 0x138 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)

theorem sl0_keep {M M' : MachineState} (h : Sl0 X M) (hs : Keeps X M M') : Sl0 X M' := by
  obtain ⟨s8, s20, s28⟩ := h
  exact ⟨(hs _ (by omega) (by omega) (by omega) (by omega)).trans s8,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans s20,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans s28⟩

theorem mks_keep {M M' : MachineState} (h : Mks X M) (hs : Keeps X M M') : Mks X M' := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := h
  exact ⟨(hs _ (by omega) (by omega) (by omega) (by omega)).trans m1,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m2,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m3,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m4,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m5,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m6,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m7,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m8,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m9,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m10,
    (hs _ (by omega) (by omega) (by omega) (by omega)).trans m11⟩

/-- **A pass' slots kept**, the products' words kept. -/
theorem ps_keep {k t : Nat} {bD : List Hole} {M M' : MachineState} (h : PS X k t bD M) (hs : Keeps X M M')
    (hk : ∀ a : Word, (M.getMem (X.at_ 0x38)).toNat ≤ a.toNat →
      a.toNat < (M.getMem (X.at_ 0x38)).toNat + 8 * 2 ^ k → M'.getMem a = M.getMem a) : PS X k t bD M' := by
  obtain ⟨hc, hK, p40, p48, p50, p58, p60, p68, p70, p78, p80, p88, p100, p108, p110⟩ := h
  have sl : ∀ o, o < 0x1c0 → o < 0x128 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hs o h1 (by omega) (by omega) (by omega)
  refine ⟨hc, ?_, (sl _ (by omega) (by omega)).trans p40, (sl _ (by omega) (by omega)).trans p48,
    (sl _ (by omega) (by omega)).trans p50, ?_, (sl _ (by omega) (by omega)).trans p60,
    (sl _ (by omega) (by omega)).trans p68, (sl _ (by omega) (by omega)).trans p70,
    (sl _ (by omega) (by omega)).trans p78, (sl _ (by omega) (by omega)).trans p80,
    (sl _ (by omega) (by omega)).trans p88, (sl _ (by omega) (by omega)).trans p100,
    (sl _ (by omega) (by omega)).trans p108, (sl _ (by omega) (by omega)).trans p110⟩
  · rw [sl _ (by omega) (by omega)]
    exact kbuf_keep hK hk
  · rw [sl _ (by omega) (by omega), sl _ (by omega) (by omega)]; exact p58

theorem passed_succ {c : Nat} {w : List Word} {k : Nat} (hP : Passed c w k) (hk : k < w.length) (hc : 2 ^ k < c) :
    Passed c w (k + 1) :=
  ⟨by omega, fun j hj => if h : j < k then hP.2 j h else by rw [show j = k by omega]; exact hc⟩

/-- **The basis after the copy**: its first `2^k` words kept, the next `2^k` the products'. -/
theorem kbuf_copy {M m1 : MachineState} {pB pD : Word} {k c : Nat} {bs bD : List Hole}
    (hB : KBuf M pB c (basW X k) (2 ^ k) bs) (hD : KBuf M pD (2 ^ k) (dblW X k) (2 ^ k) bD) (hc : 2 * 2 ^ k ≤ c)
    (hkeep : ∀ a : Word, pB.toNat ≤ a.toNat → a.toNat < pB.toNat + 8 * 2 ^ k → m1.getMem a = M.getMem a)
    (hby : ∀ j < 8 * 2 ^ k,
      m1.getByte (pB + BitVec.ofNat 64 (8 * 2 ^ k) + BitVec.ofNat 64 j) = M.getByte (pD + BitVec.ofNat 64 j))
    (hal : pB.toNat % 8 = 0) (hald : pD.toNat % 8 = 0) : KBuf m1 pB c (basW X (k + 1)) (2 ^ (k + 1)) bs := by
  obtain ⟨hb, hlt, -, hw⟩ := hB
  obtain ⟨-, hltD, -, hwD⟩ := hD
  simp only [kb8] at hlt hw hltD hwD ⊢
  have hlen := basW_length X k
  have hlenD := dblW_length X k
  have hp := pow_succ 2 k
  refine ⟨hb, by simp only [kb8]; exact hlt, by rw [basW_length]; omega, fun j hj hjt => ?_⟩
  simp only [kb8]
  have ed : (pB + BitVec.ofNat 64 (8 * 2 ^ k)).toNat = pB.toNat + 8 * 2 ^ k := add_toNat (by omega)
  have ej : (pB + BitVec.ofNat 64 (8 * j)).toNat = pB.toNat + 8 * j := add_toNat (by omega)
  by_cases hjk : j < 2 ^ k
  · rw [hkeep _ (by omega) (by omega), hw j (by rw [hlen]; exact hjk) hjk]
    simp only [basW_succ, List.getElem_append, hlen, hjk, ↓reduceDIte]
  · have e : pB + BitVec.ofNat 64 (8 * j) =
        pB + BitVec.ofNat 64 (8 * 2 ^ k) + BitVec.ofNat 64 (8 * (j - 2 ^ k)) := by
      rw [addK_addK]; congr 2; omega
    rw [e, word_of_bytes (n := 8 * 2 ^ k) (by rw [ed]; omega) hald (by rw [ed]; omega) (by omega) (by omega)
      (by omega) hby, hwD (j - 2 ^ k) (by rw [hlenD]; omega) (by omega)]
    simp only [basW_succ, List.getElem_append, hlen, hjk, ↓reduceDIte]

/-- **After the copy** (label 403) in pass `k`: `Mid`'s memory with the basis of `2^(k + 1)` words, the products'
size in `x8`, their pointer in `x9`, the basis' in `x26`. -/
def Cp (X : Ctx) (k : Nat) (bB bD : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ar X M ∧ Sl0 X M ∧ Mks X M ∧ Passed X.count X.what (k + 1) ∧ k < X.what.length ∧
    M.getMem (X.at_ 0x128) = BitVec.ofNat 64 (capK (k + 1)) ∧ M.getMem (X.at_ 0x138) = BitVec.ofNat 64 (2 ^ k) ∧
    KBuf M (M.getMem (X.at_ 0x130)) (capK (k + 1)) (basW X (k + 1)) (2 ^ (k + 1)) bB ∧ PS X k (2 ^ k) bD M ∧
    Hp X M (bB ++ bD) (spentP (k + 1)) ∧
    r .x8 = M.getMem (X.at_ 0x40) ∧ r .x9 = M.getMem (X.at_ 0x38) ∧ r .x19 = BitVec.ofNat 64 (2 ^ k) ∧
    r .x20 = BitVec.ofNat 64 (2 ^ k) ∧ r .x25 = 0x000000000000ff00#64 ∧ r .x26 = M.getMem (X.at_ 0x130) ∧
    r .x27 = 0x4444444444444444#64

/-- **The blocks at the copy**: the basis' and the products', apart, in the heap. -/
theorem mid_geo {k : Nat} {bB bD : List Hole} {r : Reg → Word} {M : MachineState} (h : Mid X k bB bD r M) :
    ∃ cB cD, bB = [cB] ∧ bD = [cD] ∧ (M.getMem (X.at_ 0x130)).toNat = cB.addr ∧
      cB.addr + 8 * capK (k + 1) ≤ cB.stop ∧ (M.getMem (X.at_ 0x38)).toNat = cD.addr ∧
      cD.addr + 8 * 2 ^ k ≤ cD.stop ∧ Disj cB cD ∧
      X.env.alloc.bottom ≤ cB.addr ∧ cB.stop ≤ X.env.alloc.top ∧ 8 ∣ cB.addr ∧
      X.env.alloc.bottom ≤ cD.addr ∧ cD.stop ≤ X.env.alloc.top ∧ 8 ∣ cD.addr ∧
      (M.getMem (X.at_ 0x40)).toNat = 8 * 2 ^ k := by
  obtain ⟨-, -, -, -, -, -, -, -, hKB, hPS, hHp, -⟩ := h
  have hc := capK_succ_ge k
  have hp1 := Nat.one_le_two_pow (n := k)
  obtain ⟨cB, rfl, hB1, hB2⟩ := kbuf_in hKB (by omega)
  obtain ⟨cD, rfl, hD1, hD2⟩ := kbuf_in hPS.2.1 hp1
  obtain ⟨g, lv, hA, hsub, -⟩ := hHp.own
  obtain ⟨b1, b2, b3⟩ := block_heap hA (hsub cB (by simp))
  obtain ⟨d1, d2, d3⟩ := block_heap hA (hsub cD (by simp))
  have := X.env.layout
  have := X.env.staticLo.isLt
  refine ⟨cB, cD, rfl, rfl, hB1, by omega, hD1, by omega, own_apart hHp (by simp) (by simp), b1, b2, b3, d1, d2,
    d3, ?_⟩
  rw [hPS.2.2.1, BitVec.toNat_ofNat, kb8, Nat.mod_eq_of_lt (by omega)]

/-- **What the copy leaves** (label 403): `memcpy` of the products' `8 * 2^k` bytes past the basis' first `2^k`
words, its write set in the basis' block. -/
theorem cp_post (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    {k : Nat} {bB bD : List Hole} {r r1 : Reg → Word} {M m1 : MachineState} (h : Mid X k bB bD r M)
    (hf : ∀ a, ¬ StackW X.env X.sp (fun a =>
      (M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (2 ^ k) <<< 3).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (2 ^ k) <<< 3).toNat + (M.getMem (X.at_ 0x40)).toNat) a →
      m1.getMem a = M.getMem a)
    (hS1 : X.env.Static m1)
    (hby : ∀ j < (M.getMem (X.at_ 0x40)).toNat,
      m1.getByte (M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (2 ^ k) <<< 3 + BitVec.ofNat 64 j) =
        M.getByte (M.getMem (X.at_ 0x38) + BitVec.ofNat 64 j))
    (hc : m1.code = M.code) (h2 : r1 .x2 = X.sp) (h8 : r1 .x8 = M.getMem (X.at_ 0x40))
    (h9 : r1 .x9 = M.getMem (X.at_ 0x38)) (h19 : r1 .x19 = BitVec.ofNat 64 (2 ^ k))
    (h20 : r1 .x20 = BitVec.ofNat 64 (2 ^ k)) (h25 : r1 .x25 = 0x000000000000ff00#64)
    (h26 : r1 .x26 = M.getMem (X.at_ 0x130)) (h27 : r1 .x27 = 0x4444444444444444#64) :
    Cp X k bB bD r1 m1 := by
  obtain ⟨cB, cD, rfl, rfl, hB1, hB2, hD1, hD2, hdj, hBl, hBt, hB8, hDl, hDt, hD8, e40⟩ := mid_geo h
  obtain ⟨hFr, hAr, hSl, hMk, hP, hk, h128, h138, hKB, hPS, hHp, -, -, -, -⟩ := h
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hhs := X.env.alloc_ok.2.2.1
  have hc2 := capK_succ_ge k
  have hp1 := Nat.one_le_two_pow (n := k)
  have e0 := sp_toNat (X := X) (by omega)
  unfold Disj at hdj
  simp only [Hole.stop] at hB2 hD2 hdj hBt hDt
  have ed : (M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (2 ^ k) <<< 3).toNat = cB.addr + 8 * 2 ^ k := by
    rw [shl3, add_toNat (by omega)]; omega
  rw [ed, e40] at hf
  rw [shl3, e40] at hby
  have kp : ∀ a : Word, (X.sp.toNat ≤ a.toNat ∨ (a.toNat < X.env.stackLimit.toNat ∧
      (a.toNat < cB.addr + 8 * 2 ^ k ∨ cB.addr + 16 * 2 ^ k ≤ a.toNat))) → m1.getMem a = M.getMem a :=
    fun a ha => hf a (by rintro (h | h) <;> omega)
  have sl : ∀ o, o < 0x1c0 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    kp _ (.inl (by rw [Ctx.at_, fr_toNat (by omega) ho]; omega))
  have hks : Keeps X M m1 := fun o ho _ _ _ => sl o ho
  have hHp' := hHp
  obtain ⟨g, lv, hA, hperm, hfr, hhi⟩ := hHp
  have hcB : cB ∈ lv := hperm.mem_iff.2 (by simp)
  have hW : FrameW X.Wr M m1 := fun a ha => hf a fun hs => ha (by
    rcases hs with hs | hs
    · exact .inl ⟨hs.1, by omega⟩
    · exact own_wr hHp' (b := cB) (by simp) (by simp only [Hole.Mem, Hole.stop]; omega))
  refine ⟨fr_keep hFr hW (fun o _ ho => sl o ho) hS1 hc h2, ar_keep hE hAr hW, sl0_keep hSl hks,
    mks_keep hMk hks, passed_succ hP hk hPS.1, hk, (sl _ (by omega)).trans h128, (sl _ (by omega)).trans h138, ?_,
    ps_keep hPS hks ?_, ⟨g, lv, allocAt_frame hA hf ?_, hperm, hfr, hhi⟩, ?_, ?_, h19, h20, h25, ?_, h27⟩
  · rw [sl _ (by omega)]
    exact kbuf_copy hKB hPS.2.1 hc2 (fun a h1 h2' => kp a (.inr ⟨by omega, .inl (by omega)⟩)) hby (by omega)
      (by omega)
  · exact fun a h1 h2' => kp a (.inr ⟨by omega, by omega⟩)
  · intro a ha
    rcases ha with ha | ha
    · exact keepA_out hA.1 ⟨by omega, by omega⟩
    · exact keepA_live hA.1 (by omega) hcB (by simp only [Hole.Mem, Hole.stop]; omega)
  · rw [h8, sl _ (by omega)]
  · rw [h9, sl _ (by omega)]
  · rw [h26, sl _ (by omega)]

/-- **What the products' free leaves** (labels 404 to 415): the length doubled at `0x138`, `deallocate` of the
products' block, `used -= size` at the allocator's static: the frame, the basis after pass `k + 1`, `Hp` with the
basis' block alone. -/
theorem fin_post (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    {k : Nat} {bB : List Hole} {cD : Hole} {r r' : Reg → Word} {M1 m2 M3 : MachineState} {g : LHeap}
    {lv : List Hole} {l' : HoleList} {w v : Word} (hC : Cp X k bB [cD] r M1) (hA : AllocAt X.env.alloc M1 g lv)
    (hperm : lv.Perm ((bB ++ [cD]) ++ X.live)) (hfr : ∀ b ∈ bB ++ [cD], b ∉ X.live)
    (hhi : g.list.hi ≤ X.τ + spentP (k + 1)) (hd : g.list.deallocate cD.addr cD.size = some l')
    (hM3 : M3 = m2.setMem (BitVec.ofNat 64 X.env.alloc.heap) v)
    (hA2 : AllocAt X.env.alloc M3 ⟨l', g.used - cD.size⟩ (lv.erase cD))
    (hf2 : ∀ a, ¬ StepW X.env (lv.erase cD) X.sp a → m2.getMem a = (M1.setMem (X.at_ 0x138) w).getMem a)
    (hw : w = BitVec.ofNat 64 (2 ^ (k + 1))) (hS2 : X.env.Static m2) (hc2 : m2.code = M1.code)
    (h2 : r' .x2 = X.sp) :
    Fr X r' M3 ∧ Ar X M3 ∧ Sl0 X M3 ∧ Mks X M3 ∧ BasAt X M3 (k + 1) bB ∧ Hp X M3 bB (spentP (k + 1)) ∧
      Keeps X M1 M3 ∧ M3.getMem (X.at_ 0x130) = M1.getMem (X.at_ 0x130) := by
  subst hM3
  obtain ⟨hFr, hAr, hSl, hMk, -, -, h128, -, hKB, hPS, hHp, -⟩ := hC
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hfs := (X.env.alloc_fields.2.2.1 X.env.alloc.firstSizeOff (by simp)).2
  have hSL := X.env.stackLimit.isLt
  have e0 := sp_toNat (X := X) (by omega)
  have hH8 : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; omega
  have hcap := capK_succ_ge k
  have hp1 := Nat.one_le_two_pow (n := k)
  obtain ⟨cB, rfl, hB1, hB2⟩ := kbuf_in hKB (by omega)
  have hcB : cB ∈ lv := hperm.mem_iff.2 (by simp)
  have hcD : cD ∈ lv := hperm.mem_iff.2 (by simp)
  have hdj : Disj cB cD := own_apart hHp (by simp) (by simp)
  obtain ⟨b1, b2, b3⟩ := block_heap hA hcB
  unfold Disj at hdj
  simp only [Hole.stop] at hB2 hdj b2
  have hne : cB ≠ cD := fun e => by subst e; omega
  have hcB' : cB ∈ lv.erase cD := (List.mem_erase_of_ne hne).2 hcB
  have sl : ∀ o, o < 0x1c0 → (m2.setMem (BitVec.ofNat 64 X.env.alloc.heap) v).getMem (X.at_ o) =
      (M1.setMem (X.at_ 0x138) w).getMem (X.at_ o) := fun o ho => by
    rw [sm_heap hsl (by rw [hH8]; omega) ho]; exact callee_at hsl hf2 ho
  have so : ∀ o, o < 0x1c0 → o ≠ 0x138 → (M1.setMem (X.at_ 0x138) w).getMem (X.at_ o) = M1.getMem (X.at_ o) :=
    fun o ho h3 => sm_off (by omega) (by omega) h3
  have hks : Keeps X M1 (m2.setMem (BitVec.ofNat 64 X.env.alloc.heap) v) := fun o ho _ _ h3 => by
    rw [sl o ho]; exact so o ho h3
  have kb : ∀ a : Word, cB.addr ≤ a.toNat → a.toNat < cB.addr + cB.size →
      (m2.setMem (BitVec.ofNat 64 X.env.alloc.heap) v).getMem a = M1.getMem a := fun a h1 h3 => by
    have hs : ¬ StepW X.env (lv.erase cD) X.sp a := by
      rintro (h | h | h | ⟨-, -, h6⟩)
      · omega
      · exact h
      · omega
      · exact h6 ⟨cB, hcB', List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
    have hn : a ≠ X.at_ 0x138 := fun e => by
      have := congrArg BitVec.toNat e
      rw [Ctx.at_, fr_toNat (by omega) (by omega)] at this
      omega
    rw [MachineState.getMem_setMem_ne (fun e => by subst e; rw [hH8] at h1 h3; omega), hf2 a hs,
      MachineState.getMem_setMem_ne hn]
  have hperm' : (lv.erase cD).Perm ([cB] ++ X.live) := by
    have e : (([cB] ++ [cD]) ++ X.live).erase cD = [cB] ++ X.live := by
      simp only [List.cons_append, List.nil_append]
      rw [List.erase_cons_tail (by simpa using hne), List.erase_cons_head]
    exact e ▸ hperm.erase cD
  have hW : FrameW X.Wr M1 (m2.setMem (BitVec.ofNat 64 X.env.alloc.heap) v) :=
    (((FrameW.refl _ _).setMem (wr_at hsl (by omega))).trans hf2 fun a h => step_wr hsl hperm' h).setMem
      (.inr (.inr (.inl ⟨by rw [hH8], by rw [hH8]; omega⟩)))
  have hS3 : X.env.Static (m2.setMem (BitVec.ofNat 64 X.env.alloc.heap) v) :=
    EnvH.static_setMem hS2 (by rw [hH8]; omega)
  refine ⟨fr_keep hFr hW (fun o h1 h3 => hks o h3 (by omega) (by omega) (by omega)) hS3
      ((MachineState.code_setMem ..).trans hc2) h2, ar_keep hE hAr hW, sl0_keep hSl hks, mks_keep hMk hks,
    ⟨(sl _ (by omega)).trans ((so _ (by omega) (by omega)).trans h128), ?_, ?_⟩,
    ⟨_, _, hA2, hperm', fun b hb => hfr b (by simp at hb; simp [hb]), (free_hi hA.1 hcD hd).trans hhi⟩, hks,
    (sl _ (by omega)).trans (so _ (by omega) (by omega))⟩
  · rw [sl _ (by omega)]; simp only [Ctx.at_]; rw [MachineState.getMem_setMem_eq, hw]
  · rw [sl _ (by omega), so _ (by omega) (by omega)]
    exact kbuf_keep hKB fun a h1 h3 => kb a (by omega) (by omega)

/-- **`what`'s cursor one further** reaches its end exactly after its last value. -/
theorem cur_iff (hE : Entry X need ret top) {k : Nat} (hk : k < X.what.length) :
    X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) + 8#64 =
      X.regs .x12 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * X.what.length) ↔ k + 1 = X.what.length := by
  have := what_lt hE
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, kb8] at this
    omega
  · intro h
    rw [← h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, kb8]
    omega

theorem cur_succ (a : Word) (k : Nat) : a + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * k) + 8#64 =
    a + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, kb8]
  omega

theorem pow_dbl (k : Nat) : BitVec.ofNat 64 (2 ^ k) + BitVec.ofNat 64 (2 ^ k) = BitVec.ofNat 64 (2 ^ (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, pow_succ]
  omega

/-! ## The reserve -/

/-- The pass' charges without the reserve: the products' buffer alone. -/
theorem spentP_keep {k : Nat} (h : 2 * 2 ^ k ≤ capK k) :
    spentP (k + 1) = spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k) := by
  rw [spentP_succ]; simp only [passP, show ¬ capK k < 2 * 2 ^ k by omega, ↓reduceIte]; omega

/-- The pass' charges with the reserve: the products' buffer and the basis' new buffer. -/
theorem spentP_grow {k : Nat} (h : capK k < 2 * 2 ^ k) :
    spentP (k + 1) = spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k) + alignSize (8 * capK (k + 1)) := by
  have hc := capK_succ_ge k
  have hp := Nat.one_le_two_pow (n := k)
  rw [spentP_succ, show capK (k + 1) = stepCap (2 ^ k) (capK k) from rfl]
  simp only [passP, h, ↓reduceIte, allocP, kb8, show 8 * stepCap (2 ^ k) (capK k) ≠ 0 by
    simp only [capK] at hc; omega]
  omega

/-- **The reserve's stop leaves no `Room` at `novelP`**: the new buffer's charge is within pass `k`'s. -/
theorem grow_room {ae : AllocEnv} {τ c : Nat} {w : List Word} {k : Nat} (hP : Passed c w (k + 1))
    (hlt : capK k < 2 * 2 ^ k)
    (hnr : ¬ Room ae (τ + (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k))) (alignSize (8 * capK (k + 1)))) :
    ¬ Room ae τ (novelP c w) := fun hr => hnr (by
  have := novelP_split hP
  have := spentP_grow hlt
  unfold Room at *
  omega)

/-- **The basis' block**, as the reserve frees it. -/
theorem bB_eq {k : Nat} {bB : List Hole} {M : MachineState} (h : BasAt X M k bB) :
    bB = [⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩] := by
  have := pow_le_capK k
  have := Nat.one_le_two_pow (n := k)
  obtain ⟨hB, -⟩ := h.2.2
  rcases hB with ⟨h0, -⟩ | ⟨-, ⟨a, sz⟩, rfl, ha, hs⟩
  · simp only [kb8] at h0; omega
  · simp only at ha hs; rw [ha, hs]

/-- **`Mid` without the reserve** (labels 393 to 394): the basis' capacity already `capK (k + 1)`. -/
theorem mid_keep {k : Nat} {bB bD : List Hole} {r r' : Reg → Word} {M : MachineState} (hN : N4At X k bB bD r M)
    (h2c : 2 * 2 ^ k ≤ capK k) (h2 : r' .x2 = X.sp) (h19 : r' .x19 = BitVec.ofNat 64 (2 ^ k))
    (h20 : r' .x20 = BitVec.ofNat 64 (2 ^ k)) (h25 : r' .x25 = 0x000000000000ff00#64)
    (h27 : r' .x27 = 0x4444444444444444#64) : Mid X k bB bD r' M := by
  obtain ⟨⟨hFr, hAr, hSl, hMk, hP, hk, h128, h138, hKB⟩, hPS, -, hHp⟩ := hN
  rw [← capK_succ_of_le h2c] at h128 hKB
  rw [← spentP_keep h2c] at hHp
  exact ⟨fr_keep hFr (FrameW.refl _ _) (fun _ _ _ => rfl) hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl h2, hAr, hSl, hMk,
    hP, hk, h128, h138, hKB, hPS, hHp, h19, h20, h25, h27⟩

/-- **`Mid` after the reserve** (labels 423 to 430): the basis moved to a block of `capK (k + 1)` words at `q`, its
words copied, the header's two words written, every other word of the frame and the blocks in use kept. -/
theorem mid_grow (hE : Entry X need ret top) (hsl : X.env.stackLimit.toNat + 0x1c0 ≤ (X.regs .x2).toNat)
    {k : Nat} {bB bD : List Hole} {r r' Rg : Reg → Word} {M m1 : MachineState} {g g' : LHeap} {lv : List Hole}
    {q : Nat} (hN : N4At X k bB bD r M) (hlt : capK k < 2 * 2 ^ k) (hA : AllocAt X.env.alloc M g lv)
    (hperm : lv.Perm ((bB ++ bD) ++ X.live)) (hfr : ∀ b ∈ bB ++ bD, b ∉ X.live)
    (hG : GrowNew X.env g lv (X.τ + (spentP k + allocP (GenF.Layouts.K.byteSize * 2 ^ k))) (capK k)
      (M.getMem (X.at_ 0x130)).toNat (capK (k + 1)) 8 8 q g' m1)
    (hc1 : memNat m1 (X.sp + 296#64).toNat = capK (k + 1)) (hq1 : memNat m1 ((X.sp + 296#64).toNat + 8) = q)
    (hcp : Copied M m1 (M.getMem (X.at_ 0x130)).toNat q (8 * capK k))
    (hf : ∀ x, ¬ GrowHdrW X.env lv bB (X.sp + 296#64) Rg M x → m1.getMem x = M.getMem x) (hRg : Rg .x2 = X.sp)
    (hS1 : X.env.Static m1) (hc : m1.code = M.code) (h2 : r' .x2 = X.sp) (h19 : r' .x19 = BitVec.ofNat 64 (2 ^ k))
    (h20 : r' .x20 = m1.getMem (X.at_ 0x138)) (h25 : r' .x25 = 0x000000000000ff00#64)
    (h27 : r' .x27 = 0x4444444444444444#64) : Mid X k [⟨q, alignSize (8 * capK (k + 1))⟩] bD r' m1 := by
  have hbB := bB_eq hN.1.2.2.2.2.2.2
  obtain ⟨⟨hFr, hAr, hSl, hMk, hP, hk, h128, h138, hKB⟩, hPS, -, hHp⟩ := hN
  subst hbB
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hSL := X.env.stackLimit.isLt
  have e0 := sp_toNat (X := X) (by omega)
  have hpk := pow_le_capK k
  have hp1 := Nat.one_le_two_pow (n := k)
  have hcs := capK_succ_ge k
  obtain ⟨cD, rfl, hD1, hD2⟩ := kbuf_in hPS.2.1 hp1
  have hcB : (⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩ : Hole) ∈ lv := hperm.mem_iff.2 (by simp)
  have hcD : cD ∈ lv := hperm.mem_iff.2 (by simp)
  have hdj := own_apart hHp (b1 := ⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩) (b2 := cD) (by simp)
    (by simp)
  obtain ⟨b1, b2, b3⟩ := block_heap hA hcB
  obtain ⟨d1, d2, d3⟩ := block_heap hA hcD
  have hal := le_alignSize (8 * capK k)
  unfold Disj at hdj
  simp only [Hole.stop] at hD2 hdj b2 d2
  simp only at b1 b3
  have hne : cD ∉ [(⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩ : Hole)] := by
    rintro h; rw [List.mem_singleton] at h; subst h; simp only at hdj; omega
  have e296 : (X.sp + 296#64).toNat = X.sp.toNat + 296 := fr_toNat (o := 296) (by omega) (by omega) |>.trans
    (by omega)
  have e8 : (X.sp + 296#64 + 8).toNat = X.sp.toNat + 304 := by
    rw [BitVec.toNat_add, e296, show (8 : Word).toNat = 8 from rfl]; omega
  -- what the reserve keeps
  have kp : ∀ x : Word, (X.sp.toNat ≤ x.toNat ∧ x.toNat ≠ X.sp.toNat + 296 ∧ x.toNat ≠ X.sp.toNat + 304) ∨
      (∃ c ∈ lv, c ∉ [(⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩ : Hole)] ∧
        c.Mem x.toNat) →
      m1.getMem x = M.getMem x := fun x hx => hf x fun hw => by
    unfold GrowHdrW HeapW MayWriteH at hw
    rw [hRg] at hw
    rcases hx with ⟨h1, h3, h4⟩ | ⟨c, hc, hcn, hm⟩
    · rcases hw with h | h | h | ⟨-, h5, -⟩
      · omega
      · rcases h with rfl | rfl
        · omega
        · omega
      · omega
      · omega
    · obtain ⟨c1, c2, -⟩ := block_heap hA hc
      simp only [Hole.Mem, Hole.stop] at hm c2
      rcases hw with h | h | h | ⟨-, -, hp⟩
      · omega
      · rcases h with rfl | rfl
        · omega
        · omega
      · omega
      · exact hp ⟨c, hc, hcn, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have sl : ∀ o, o < 0x1c0 → o ≠ 0x128 → o ≠ 0x130 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h3 h4 =>
    kp _ (.inl (by rw [Ctx.at_, fr_toNat (by omega) ho]; omega))
  have hks : Keeps X M m1 := fun o h1 h3 h4 _ => sl o h1 h3 h4
  have hW : FrameW X.Wr M m1 := fun x hx => hf x fun hw => hx (by
    unfold GrowHdrW HeapW MayWriteH at hw
    rw [hRg] at hw
    rcases hw with h | h | h | ⟨h1, h3, hp⟩
    · exact .inl ⟨h.1, by omega⟩
    · rcases h with rfl | rfl
      · exact .inl ⟨by omega, by omega⟩
      · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨c, hc, _, hm⟩ => hp ⟨c,
        hperm.mem_iff.2 (List.mem_append_right _ hc),
        fun hcb => hfr c (List.mem_append_left _ hcb) hc, hm⟩⟩)))
  have hq := hG.hi
  have hq8 := hG.al8
  have hqa := le_alignSize (8 * capK (k + 1))
  have hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have e128 : m1.getMem (X.at_ 0x128) = BitVec.ofNat 64 (capK (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    change (m1.getMem (X.sp + 296#64)).toNat = _
    rw [← memNat_word (x := (X.sp + 296#64).toNat) rfl, hc1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e130 : m1.getMem (X.at_ 0x130) = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    rw [← memNat_word (a := X.at_ 0x130) (x := (X.sp + 296#64).toNat + 8)
      (by rw [Ctx.at_, fr_toNat (by omega) (by omega), e296]; omega), hq1,
      hqn]
  have hgrow := spentP_grow hlt
  refine ⟨fr_keep hFr hW (fun o h1 h3 => sl o h3 (by omega) (by omega)) hS1 hc h2, ar_keep hE hAr hW,
    sl0_keep hSl hks, mks_keep hMk hks, hP, hk, e128, (sl _ (by omega) (by omega) (by omega)).trans h138, ?_,
    ps_keep hPS hks fun x h1 h3 => kp x (.inr ⟨cD, hcD, hne, by simp only [Hole.Mem, Hole.stop]; omega⟩),
    ⟨g', _, hG.mem, ?_, ?_, ?_⟩, h19, h20.trans ((sl _ (by omega) (by omega) (by omega)).trans h138), h25, h27⟩
  · rw [e130]
    obtain ⟨-, -, -, hw⟩ := hKB
    refine ⟨.inr ⟨by simp only [kb8]; omega, _, rfl, hqn.symm, rfl⟩, by simp only [kb8]; omega,
      by rw [basW_length]; omega, fun j hj hjt => ?_⟩
    simp only [kb8] at hw ⊢
    have h := word_of_bytes_nat (d := q) (s := (M.getMem (X.at_ 0x130)).toNat) (o := 8 * j) hq8 (by omega)
      (by omega) (by omega) (by omega) (by omega) hcp
    have ea : BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (q + 8 * j) :=
      BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega), hqn, BitVec.toNat_ofNat]; omega)
    have eb : M.getMem (X.at_ 0x130) + BitVec.ofNat 64 (8 * j) =
        BitVec.ofNat 64 ((M.getMem (X.at_ 0x130)).toNat + 8 * j) :=
      BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega), BitVec.toNat_ofNat]; omega)
    rw [ea, h, ← eb]
    exact hw j hj hjt
  · have e : (⟨q, alignSize (8 * capK (k + 1))⟩ :: lv).erase ⟨(M.getMem (X.at_ 0x130)).toNat,
        alignSize (8 * capK k)⟩ = ⟨q, alignSize (8 * capK (k + 1))⟩ ::
          lv.erase ⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩ :=
      List.erase_cons_tail (by intro h; simp only [beq_iff_eq] at h; exact hG.fresh (by rw [h]; exact hcB))
    have e2 : ((([(⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩ : Hole)] ++ [cD]) ++ X.live).erase
        ⟨(M.getMem (X.at_ 0x130)).toNat, alignSize (8 * capK k)⟩) = [cD] ++ X.live := by
      simp only [List.cons_append, List.nil_append]
      rw [List.erase_cons_head]
    unfold growLive
    simp only [show ¬ capK k = 0 by omega, ↓reduceIte]
    rw [e]
    exact ((e2 ▸ hperm.erase _).cons _)
  · intro b hb
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact fun h => hG.fresh (hperm.mem_iff.2 (List.mem_append_right _ h))
    · exact hfr _ (by simp)
  · have := hG.top
    omega

theorem bv_sub {c l : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c - BitVec.ofNat 64 l).toNat = c - l := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end Rv64mc.ProofF.Whir.NovelEval
