/-
  Rv64mc.Proof.Bus.BusBalW.Head.Bl

  From the prologue (instruction 14) of `verify_bus_balance` to the depth's check (instruction 52), with values:
  `BusBalT.bl_ok`'s steps over `bus_layout`'s functional contract (`bl_sealedF`), to `AF` (`AInv`, the transcript at
  the entry's state, `push`'s depth in `x10`, the run from there `r1`) or, when the depth is `64` or more, to the
  error with the mirror failing (`XInvF 130`).

  ## Main definitions

  * `AF`

  ## Main results

  * `blk_of`, `tr_step`, `bl_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.BlCall

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime Rv64mc.Spec.Bus
open Rv64mc.Proof.Bus.BusBalT (BaseM BlPre BlPost Ctx EInv AInv FInv XInv frs slot_post keep_low keep_lay lay_vec
  bs_slot slot_al blOk_keep fk_blk err_ok)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Proof.Bus.BusLayoutW (Ent fwW)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.Proof.Runtime.MemsetT (InWin)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **A side's blocks as `bus_layout` reads them**, from the `Layout`'s `BlocksAt` and the heap below `NEXT` kept:
    their count, their `log_rows` below `2^64` and at word `3` of each block. -/
theorem blk_of {A : Word} {bs : List BusBlock} (hB : BlocksAt env m A bs)
    (hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b) :
    bs.length = (vecLen m A).toNat ∧ (∀ b ∈ bs, b.logRows < 2 ^ 64) ∧
      ∀ j (h : j < bs.length),
        M.getMem (vecPtr m A + BitVec.ofNat 64 (48 * j + 24)) = BitVec.ofNat 64 bs[j].logRows := by
  obtain ⟨ptr, cap, hV, hL⟩ := hB
  have hlen := hV.len_eq
  have hle := hV.len_le
  have hcap := hV.cap_lt
  rw [hV.ptr_eq]
  refine ⟨by rw [hlen, BitVec.toNat_ofNat]; omega, fun b hb => ?_, fun j hj => ?_⟩
  · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hb
    exact (hV.elems k hk').2.2.1
  · have he := (hV.elems j hj).2.1
    unfold Env.Live at hL
    simp only [Layouts.BusBlock.byteSize] at hL
    have hlt := (env.next m).isLt
    have e : ptr + BitVec.ofNat 64 (Layouts.BusBlock.byteSize * j) + BitVec.ofNat 64 Layouts.BusBlock.log_rows =
        ptr + BitVec.ofNat 64 (48 * j + 24) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at he
    rw [hk _ ?_, he]
    rw [toNat_add_ofNat (by omega)]
    omega

/-- **The transcript carried by `TrK`** from a memory with `BaseM`: its words at or above `top`, its proof the
    entry's, allocated or at or above `top` (`PreR`'s `ProofSafe`). -/
theorem tr_step {a : Arg} {X Y : MachineState} {tj : Model.TState} (hA : PreA env a regs m) (h2 : regs .x2 = top)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m X)
    (hT : TranscriptAt env X (regs .x12) tj) (hk : TrK env top X Y) : TranscriptAt env Y (regs .x12) tj := by
  have hl := hC.lts hlim
  have hq := hA.1.2.1
  rw [h2] at hq
  have hpa : proofAddr X (regs .x12) = proofAddr m (regs .x12) := hB.2.2.2
  have hn := hB.1.1.1
  refine tr_keep hT hC.hT (by simp only [Layouts.Transcript.byteSize]; omega) ?_ hk
  rw [hpa]
  unfold ProofSafe at hq
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq ⊢; omega)
  · exact .inr hq

/-- **The framework's three log-rows** at `sp + 0x108`, as `bus_layout` reads them. -/
theorem fw_words {X : MachineState} (l : Model.LayoutRust) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (h0 : X.getMem (top + 18446744073709550728#64) = 0#64)
    (h1 : X.getMem (top + 18446744073709550736#64) = BitVec.ofNat 64 l.logMemory)
    (h2 : X.getMem (top + 18446744073709550744#64) = BitVec.ofNat 64 l.logBytecode) :
    WordsAt X (top + 18446744073709550728#64) (fwW (fwLog l)) := by
  have := top.isLt
  refine ⟨by simp only [fwW, fwLog, List.length_map, List.length_cons, List.length_nil]; tn, fun k hk => ?_⟩
  simp only [fwW, fwLog, List.length_map, List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simpa using h0
  · simp only [fwW, fwLog, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    exact h1
  · simp only [fwW, fwLog, List.map_cons, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    exact h2

/-- **`Ent` at a call with the framework's log-rows**: the sizes at `sp + 0x108` (`a1`, three of them, `a2`), the
    blocks' pointer and length (`a3`, `a4`) with `blk_of`'s facts. -/
theorem ent_fw {X : MachineState} {r : Reg → Word} {l : Model.LayoutRust} {bs : List BusBlock}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (e2 : r .x2 = top + 18446744073709550464#64) (e11 : r .x11 = top + 18446744073709550728#64)
    (e12 : r .x12 = 3#64) (hw : WordsAt X (top + 18446744073709550728#64) (fwW (fwLog l)))
    (hlm : l.logMemory < 2 ^ 64) (hlb : l.logBytecode < 2 ^ 64)
    (hb : bs.length = (r .x14).toNat ∧ (∀ b ∈ bs, b.logRows < 2 ^ 64) ∧
      ∀ j (h : j < bs.length), X.getMem (r .x13 + BitVec.ofNat 64 (48 * j + 24)) = BitVec.ofNat 64 bs[j].logRows) :
    Ent env X r (fwLog l) bs := by
  refine ⟨by rw [e12]; rfl, .inr ⟨by rw [e11]; exact slot_al h16 (by decide), .inl (by rw [e2, e11]; tn)⟩,
    by rw [e11]; exact hw, fun x hx => ?_, hb⟩
  simp only [fwLog, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · decide
  · exact hlm
  · exact hlb

/-- **`Ent` at `count`'s call**: no framework sizes (`a2 = 0`), the blocks with `blk_of`'s facts. -/
theorem ent_count {X : MachineState} {r : Reg → Word} {bs : List BusBlock} (e12 : r .x12 = 0#64)
    (hb : bs.length = (r .x14).toNat ∧ (∀ b ∈ bs, b.logRows < 2 ^ 64) ∧
      ∀ j (h : j < bs.length), X.getMem (r .x13 + BitVec.ofNat 64 (48 * j + 24)) = BitVec.ofNat 64 bs[j].logRows) :
    Ent env X r [] bs :=
  ⟨by rw [e12]; rfl, .inl rfl, ⟨by have := (r .x11).isLt; simpa using this, fun k hk => absurd hk (by simp)⟩,
    fun x hx => absurd hx (by simp), hb⟩

/-- **A side's blocks at a call**: `blk_of` at the `Layout`'s side `off` (`24`, `48`, `72`), its pointer and length
    words read in `Y` and the blocks in `X`, both with `BaseM`. -/
theorem side_blk {X Y : MachineState} {bs : List BusBlock} {off : Nat} (hoff : off + 24 ≤ 192)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) (hBX : BaseM env ret top regs m X)
    (hBY : BaseM env ret top regs m Y) (hS : BlocksAt env m (regs .x11 + BitVec.ofNat 64 off) bs) :
    bs.length = (Y.getMem (regs .x11 + BitVec.ofNat 64 (off + 16))).toNat ∧ (∀ b ∈ bs, b.logRows < 2 ^ 64) ∧
      ∀ j (h : j < bs.length), X.getMem (Y.getMem (regs .x11 + BitVec.ofNat 64 (off + 8)) +
        BitVec.ofNat 64 (48 * j + 24)) = BitVec.ofNat 64 bs[j].logRows := by
  have h := blk_of hS fun b hb => keep_low hC hlim hBX hb
  rw [keep_lay hC hlim hBY (k := off + 16) (by omega), keep_lay hC hlim hBY (k := off + 8) (by omega)]
  have e8 : regs .x11 + BitVec.ofNat 64 (off + 8) = regs .x11 + BitVec.ofNat 64 off + 8#64 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have e16 : regs .x11 + BitVec.ofNat 64 (off + 16) = regs .x11 + BitVec.ofNat 64 off + 16#64 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [e8, e16]
  exact h

/-- **At the depth's check with values** (instruction 52): `AInv`, the transcript at the entry's state, `push`'s
    depth in `x10`, the run from there. -/
def AF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  AInv env ret top regs m R M ∧ TrF env a regs M a.t ∧ R .x10 = BitVec.ofNat 64 (pl a.l).depth ∧
    a.G = (r1 a.l a.bc).run a.t

/-- **`TrK` across a store into the frame** at `top + c`. -/
theorem trK_slot {X Y : MachineState} (h : TrK env top X Y) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    {c v : Word} (hc1 : 18446744073709550464 ≤ c.toNat)
    (hnY : (env.next Y).toNat ≤ env.heapEnd.toNat) : TrK env top X (Y.setMem (top + c) v) := by
  have hcl := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  exact h.set (by omega) (by omega) hnY (BusBalT.next_slot hlim hc1)

/-- **The depth's word** decides the mirror's check: `x10 = depth` and `x10 < 64` iff `depth < 64`. -/
theorem depth_lt {l : Model.LayoutRust} {x : Word} (hx : x = BitVec.ofNat 64 (pl l).depth) :
    x.toNat < 64 ↔ (pl l).depth < 64 := by
  have : (pl l).depth ≤ 64 := depth_le _ _
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option rv_sym.heap true in
/-- **From the prologue to the depth's check, with values**: the three `bus_layout`s, then `AF` or the error with
    the mirror failing. -/
theorem bl_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 1152 + needB ≤ need)
    (hbl : BusLayoutW.SpecF env p L.busLayout.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, AF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, E14F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  rintro R M ⟨⟨h2, h10, h11, h12, hB⟩, hTr⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hbl' := bl_sealedF (ret := ret) hbl hC.tO hlim hW.top_le a.l L.base
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 := ⟨h2, h10, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hX := PLift.up hB
  have hCX := PLift.up hC
  have hAX := PLift.up hA
  have hTX := PLift.up hTr
  clear hB h2 h10 h11 h12 hC hA hTr
  rv_introT hR
  rv_symT hp stop [104, 130] with [hL, hlim, hwL, haL] using [hbl']
  · have hb := lay_vec hCX.down (by omega) hX.down (c := 24) (by omega) hCX.down.lay.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    have hBS := bs_slot hCX.down.tO hlim (c := 18446744073709550744#64) (v := M.getMem (regs .x11 + 160#64))
      (by decide) (by decide) (bs_slot hCX.down.tO hlim (c := 18446744073709550736#64)
        (v := M.getMem (regs .x11 + 152#64)) (by decide) (by decide)
        (bs_slot hCX.down.tO hlim (c := 18446744073709550728#64) (v := 0#64) (by decide) (by decide) hX.down))
    unfold BlPreF
    refine ⟨?_, ?_⟩
    · unfold BlPre
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), ?_, ?_, hBS⟩
      · refine .inr ⟨?_, .inr (by tn), .inr ?_⟩
        · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
            (by tn)).1.inWindow hW
        · have := env.layout; have := env.heapEnd.isLt; tn
      · rw [hb.1, hb.2.1]
        refine hb.2.2.mono ?_
        rw [BusBalT.next_slot hlim (by decide), BusBalT.next_slot hlim (by decide),
          BusBalT.next_slot hlim (by decide)]
    · show Ent env _ _ (selB a.l L.base (L.base + 124#64)).1 (selB a.l L.base (L.base + 124#64)).2
      rw [selB_0]
      have hLa := hAX.down.1.1.2.1
      refine ent_fw hlim h16 rfl rfl rfl (fw_words a.l hlim (by rdf) ?_ ?_) hLa.logMemory_lt hLa.logBytecode_lt
        (side_blk (off := 24) (by omega) hCX.down (by omega) hBS hX.down hLa.push)
      · rdf; rw [keep_lay hCX.down (by omega) hX.down (k := 152) (by decide)]; exact hLa.logMemory
      · rdf; rw [keep_lay hCX.down (by omega) hX.down (k := 160) (by decide)]; exact hLa.logBytecode
  · unfold BlPostF BlPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hret1_16
    have hb := lay_vec hCX.down (by omega) hret1_16.1.1 (c := 48) (by omega) hCX.down.lay.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    unfold BlPreF
    refine ⟨?_, ?_⟩
    · unfold BlPre
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), .inr ⟨?_, .inr (by tn), .inr ?_⟩, ?_,
        hret1_16.1.1⟩
      · exact (frs hCX.down.tO hX.down hlim hW.top_le (a := top + 18446744073709550728#64) (n := 24) (by tn)
          (by tn)).1.inWindow hW
      · have := env.layout; have := env.heapEnd.isLt; tn
      · rw [hb.1, hb.2.1]; exact hb.2.2
    · show Ent env _ _ (selB a.l L.base (L.base + 160#64)).1 (selB a.l L.base (L.base + 160#64)).2
      rw [selB_1]
      have hLa := hAX.down.1.1.2.1
      have hF1 := hret1_16.1.2.1
      refine ent_fw hlim h16 rfl rfl rfl (fw_words a.l hlim ?_ ?_ ?_) hLa.logMemory_lt hLa.logBytecode_lt
        (side_blk (off := 48) (by omega) hCX.down (by omega) hret1_16.1.1 hret1_16.1.1 hLa.pull)
      · rw [hF1 _ (by tn) (by tn) (.inl (by tn))]; rdf
      · rw [hF1 _ (by tn) (by tn) (.inl (by tn))]; rdf
        rw [keep_lay hCX.down (by omega) hX.down (k := 152) (by decide)]; exact hLa.logMemory
      · rw [hF1 _ (by tn) (by tn) (.inl (by tn))]; rdf
        rw [keep_lay hCX.down (by omega) hX.down (k := 160) (by decide)]; exact hLa.logBytecode
  · unfold BlPostF BlPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false] at hret2_16
    have hb := lay_vec hCX.down (by omega) hret2_16.1.1 (c := 72) (by omega) hCX.down.lay.2.2.2.2.2.2.1.1
    simp only [Nat.reduceAdd] at hb
    unfold BlPreF
    refine ⟨?_, ?_⟩
    · unfold BlPre
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12,
        Tactic.rf_get_x13, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      refine ⟨trivial, by tn, by tn, slot_al h16 (by decide), .inl rfl, ?_, hret2_16.1.1⟩
      rw [hb.1, hb.2.1]; exact hb.2.2
    · show Ent env _ _ (selB a.l L.base (L.base + 196#64)).1 (selB a.l L.base (L.base + 196#64)).2
      rw [selB_2]
      exact ent_count rfl (side_blk (off := 72) (by omega) hCX.down (by omega) hret2_16.1.1 hret2_16.1.1
        hAX.down.1.1.2.1.count)
  · unfold BlPostF BlPost at hret1_16 hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      at hret1_16 hret3_16
    have hdep : m1.getMem (top + 18446744073709550800#64) = BitVec.ofNat 64 (pl a.l).depth := by
      have h := hret1_16.2.1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
      rw [h]
      show BitVec.ofNat 64 (Model.busLayoutRust (selB a.l L.base (L.base + 124#64)).1
        (selB a.l L.base (L.base + 124#64)).2).depth = _
      rw [selB_0]
    have hd : ¬ (pl a.l).depth < 64 := fun h => by
      have := (depth_lt hdep).2 h
      have := BitVec.le_def.1 hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine herr 130 (by unfold ErrPc; decide) _ _ ⟨⟨rfl, rfl, hret3_16.1.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
    rw [g_eq]
    simp only [hd, ↓reduceIte]
  · unfold BlPostF BlPost at hret1_16 hret2_16 hret3_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x14, reduceCtorEq, ite_false]
      at hret1_16 hret2_16 hret3_16
    have hdep : m1.getMem (top + 18446744073709550800#64) = BitVec.ofNat 64 (pl a.l).depth := by
      have h := hret1_16.2.1
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
      rw [h]
      show BitVec.ofNat 64 (Model.busLayoutRust (selB a.l L.base (L.base + 124#64)).1
        (selB a.l L.base (L.base + 124#64)).2).depth = _
      rw [selB_0]
    have hd : (pl a.l).depth < 64 := (depth_lt hdep).1 (BitVec.lt_def.1 hc)
    obtain ⟨⟨hB1, -, -, hL1⟩, -, hK1⟩ := hret1_16
    obtain ⟨⟨hB2, hF2, -, hL2⟩, -, hK2⟩ := hret2_16
    obtain ⟨⟨hB3, hF3, -, hL3⟩, -, hK3⟩ := hret3_16
    have hC := hCX.down
    have k := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hX.down hk
    have k1 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB1 hk
    have k2 := fun {k : Nat} (hk : k < 192) => keep_lay hC (by omega) hB2 hk
    have hK0 : TrK env top M (((M.setMem (top + 18446744073709550728#64) 0#64).setMem
        (top + 18446744073709550736#64) (M.getMem (regs .x11 + 152#64))).setMem (top + 18446744073709550744#64)
        (M.getMem (regs .x11 + 160#64))) :=
      trK_slot (trK_slot (trK_slot TrK.refl hlim (by decide) hnM) hlim (by decide)
        (by rw [BusBalT.next_slot hlim (by decide)]; exact hnM)) hlim (by decide)
        (by rw [BusBalT.next_slot hlim (by decide), BusBalT.next_slot hlim (by decide)]; exact hnM)
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, k (by decide), k (by decide), k (by decide), k (by decide),
      k1 (by decide), k1 (by decide), k2 (by decide), k2 (by decide),
      by rw [Tactic.rf_get_x10]; exact BitVec.lt_def.1 hc, hB3, ?_, ?_, ?_⟩,
      ⟨tr_step hAX.down hx2 hC (by omega) hX.down hTX.down.1 ((hK0.trans hK1).trans hK2 |>.trans hK3), rfl⟩,
      by rw [Tactic.rf_get_x10]; exact hdep, ?_⟩
    · rw [← k (k := 40) (by decide)]
      exact blOk_keep (blOk_keep hL1 hret2_14.1 (fk_blk hF2 (by tn) (by tn) (.inl (by tn)))) hret3_14.1
        (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k1 (k := 64) (by decide)]
      exact blOk_keep hL2 hret3_14.1 (fk_blk hF3 (by tn) (by tn) (.inl (by tn)))
    · rw [← k2 (k := 88) (by decide)]
      exact hL3
    · rw [g_eq]
      simp only [hd, ↓reduceIte]

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.bl_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.bl_okF
