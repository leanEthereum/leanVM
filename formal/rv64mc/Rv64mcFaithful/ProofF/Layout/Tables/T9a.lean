/-
  Rv64mcFaithful.ProofF.Layout.Tables.T9a

  **T9a of `tables`** (`GT9a`, labels 1036 to 1092): side 0's prefix dropped after `counted`: `constant(GEN)`'s
  term 0 monomial and terms' buffer (capacity one), then the address's terms' loop (each monomial freed where its
  capacity is not zero, `T9b`'s `loop_gen`) and its terms' buffer, to `HV`. Also the lemmas T11 shares.

  ## Main definitions

  * `Keep`: the cell's facts at its cut that `HV` reads back
  * `SA`: the state from label 1036 to the address's loop

  ## Main results

  * `hv_of`, `one_term`, `sl_used`: shared with T11
  * `gT9a`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T9b

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

/-- **T9a's state from label 1036 to the address's loop**: the blocks `B`, the registers the rest reads, the
constant's terms' buffer in `s6`, the words kept against `Ms`. -/
def SA (V : Ent) (D c : Nat) (Ms : MachineState) (B : List Hole) (kp : Word) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ Alc r ∧ r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧
    r .x25 = 8#64 ∧ r .x27 = sl V.sp 0x520 ∧ r .x22 = kp ∧ Kp V lv Ms M

variable {V : Ent} {L : Link} {need : Nat}

/-- **The cell's facts at its cut that `HV` reads back** through `Kp`. -/
def Keep (V : Ent) (s c : Nat) (Ms : MachineState) (bF bv : List Hole) : Prop :=
  s < 2 ∧ c < keccakCellsRust ∧ FlushesAtH Ms (sl V.sp 0x4c0) (kfCell s (c + 1)) bF ∧ SideSlots V.sp Ms s ∧
    LaneTabs V.sp Ms ∧ (∀ t, s < t → t < 2 → SideTup V.sp Ms t) ∧ Vals V.sp Ms s c bv

/-- **`HV` from the blocks left and the words kept.** -/
theorem hv_of {D s c : Nat} {Ms : MachineState} {bF bv : List Hole} (hk : Keep V s c Ms bF bv)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv) R M g lv) (hK : Kp V lv Ms M) (hLR : LoopRegs V.sp R)
    (h19 : R .x19 = BitVec.ofNat 64 c) : V.on HV D s c R M g lv := by
  obtain ⟨hs, hc, hF, hSS, hLT, hST, b0, b1, h0, h1, rfl⟩ := hk
  have hm : ∀ b ∈ bF ++ (b0 ++ b1), b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  exact ⟨b0 ++ b1, ⟨hs, hc, bF, hB, hLR.1, hLR.2.1, h19,
    hK.flushes (by decide) hF fun b hb => hm b (by simp [hb]), hK.sideSlots hSS, hK.laneTabs hLT,
    fun t h1 h2 => hK.sideTup h2 (hST t h1 h2)⟩, hLR, b0, b1,
    hK.form (by decide) h0 fun b hb => hm b (by simp [hb]), hK.form (by decide) h1 fun b hb => hm b (by simp [hb]),
    rfl⟩

/-- **A one-term `Form` of capacity one**: its terms' buffer's block, then its monomial's buffer's. -/
theorem one_term {M : MachineState} {a : Word} {f : Form} {t : List Nat × LeanVM.Parameters.E} {bs : List Hole}
    (hf : FormAtH M a f bs) (ht : f.terms = [t]) (h1 : M.getMem a = 1#64) :
    ∃ p tc tp mb, M.getMem (a + 8#64) = p ∧ bs = ⟨p.toNat, alignSize 40⟩ :: mb ∧
      M.getMem p = BitVec.ofNat 64 tc ∧ M.getMem (p + 8#64) = tp ∧ tp.toNat + 8 * tc < 2 ^ 64 ∧
      BufH tp (8 * tc) mb := by
  obtain ⟨cap, p, buf, ebs, hc, hp, -, -, hcap, -, hbuf, hlen, hT, rfl⟩ := hf
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero,
    GenF.Layouts.VecUsizeE.byteSize] at hc hp hbuf hT
  obtain rfl : cap = 1 := (ofNat_eq hcap (by decide)).1 (hc.symm.trans h1)
  obtain rfl := buf_blk hbuf (by decide) (by decide)
  rw [ht] at hlen hT
  obtain ⟨mb, rfl⟩ : ∃ mb, ebs = [mb] := List.length_eq_one_iff.1 (by simpa using hlen)
  obtain ⟨tc, tp, h0c, h8p, -, htw, htb⟩ := pvec_buf (hT 0 (by simp) (by simp)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, Nat.mul_zero,
    BitVec.add_zero] at h0c h8p
  exact ⟨p, tc, tp, mb, hp, by simp, h0c, h8p, htw, htb⟩

/-- **The `used` update after a free misses every frame slot.** -/
theorem sl_used (hO : Ok V L need) (M : MachineState) (v : Word) {o : Nat} (ho : o < 0x600) :
    M.getMem (sl V.sp o) = (M.setMem 2684362760#64 v).getMem (sl V.sp o) := by
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.hae] at hss; simp only [AllocEnv.image] at hss
  have hs := sl_toNat hO ho
  refine (MachineState.getMem_setMem_ne fun h => ?_).symm
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h'
  omega

set_option rv_sym.heap true in
/-- **Labels 1036 to 1046**: the constant's term 0 monomial freed where its capacity is not zero. -/
theorem a1 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P Q mb : List Hole} {kp tp : Word} {tc : Nat}
    (hk1 : 0x20000000 ≤ kp.toNat) (hk2 : kp.toNat + 16 ≤ 0x78000000) (hk3 : kp.toNat % 8 = 0)
    (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SA V D c Ms (P ++ mb ++ Q) kp r M g lv) (h0 : M.getMem kp = BitVec.ofNat 64 tc)
    (h8 : M.getMem (kp + 8#64) = tp)
    (k : ∀ r M g lv, SA V D c Ms (P ++ Q) kp r M g lv → At V 2094 r M) : At V 2072 r M := by
  obtain ⟨hB, ⟨h9, h8'⟩, h18, h19, h25, h27, rfl, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2094] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (h0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h25, h27, rfl, hK⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [h0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x22) <<< 3).toNat = 8 * tc := by
      rw [h0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h18, h19, h25, h27, rfl, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 1047 to 1065**: the constant's terms' buffer freed; the address's terms' loop entered, or skipped. -/
theorem a2 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {P : List Hole} {kp ptr : Word} {cap n : Nat}
    {buf : List Hole} {ebs : List (List Hole)} (hpp : Ms.getMem (sl V.sp 0x558) = ptr)
    (hl : Ms.getMem (sl V.sp 0x560) = BitVec.ofNat 64 n) (hn : n ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) (hlen : ebs.length = n)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SA V D c Ms (P ++ ⟨kp.toNat, alignSize 40⟩ :: (buf ++ ebs.flatten)) kp r M g lv)
    (kJ : ∀ r M g lv, LJ V D c Ms P [] ptr buf ebs n 0 r M g lv → At V 2136 r M)
    (kX : ∀ r M g lv, LX V D c Ms P [] ptr buf r M g lv → At V 2160 r M) : At V 2094 r M := by
  obtain ⟨hB, ⟨h9, h8'⟩, h18, h19, h25, h27, rfl, hK⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨(r .x22).toNat, alignSize 40⟩
  have hbl : (⟨(r .x22).toNat, alignSize 40⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2136, 2160] with [hL, hnD] using [hFree]
  · exact hB.static
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl
  all_goals
    obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨(r .x22).toNat, alignSize 40⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15
      hret1_17
    have hB3 := base_perm hB2 (erase_mid.trans (by rw [List.append_nil]))
      (B' := P ++ (buf ++ ebs.flatten) ++ [])
    have e1 : MachineState.getMem m1 (V.sp + 1368#64) = ptr :=
      (sl_used hO m1 _ (by decide)).trans ((hK2.1 0x558 (by decide)).trans hpp)
    have e2 : MachineState.getMem m1 (V.sp + 1376#64) = BitVec.ofNat 64 n :=
      (sl_used hO m1 _ (by decide)).trans ((hK2.1 0x560 (by decide)).trans hl)
  · obtain rfl : n = 0 := (ofNat_eq (by omega) (by decide)).1 (e2.symm.trans hc)
    exact kX _ _ _ _ (ent1x hlen rfl { hB3 with hsp := rfl } hK2 ⟨⟨rfl, rfl⟩, h18, rfl, h25, h27⟩ h19 e1)
  · exact kJ _ _ _ _ (ent1 hO hn hw hbuf rfl { hB3 with hsp := rfl } hK2 (fun e => hc (by rw [e2, e]))
      ⟨⟨rfl, rfl⟩, h18, rfl, h25, h27⟩ h19 e1 e2 rfl rfl rfl)

set_option rv_sym.heap true in
/-- **Labels 1068 to 1079**: the address's term `j`'s monomial freed where its capacity is not zero. -/
theorem termA (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word} {cap : Nat}
    {buf : List Hole} {ts : List (List Nat × LeanVM.Parameters.E)} {ebs : List (List Hole)}
    (hcap : ts.length ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    (hlen : ebs.length = ts.length)
    (hT : ∀ k (h : k < ts.length) (h' : k < ebs.length), TermAtH Ms (ptr + BitVec.ofNat 64 (40 * k)) ts[k] ebs[k])
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hJ : LJ V D c Ms bF rest ptr buf ebs ts.length j r M g lv)
    (kN : ∀ r M g lv, LN V D c Ms bF rest ptr buf ebs ts.length j r M g lv → At V 2132 r M) : At V 2136 r M := by
  obtain ⟨hB, hLR, h19, h21, h20, h22, hj, hK⟩ := hJ
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨tc, tp, h0c, h8p, htc, htw, htb⟩ := pvec_buf (hT j hj (by omega)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, addN, Nat.add_zero] at h0c h8p
  obtain ⟨he0, he8, hp1, hp2, hp3, hm0, hm8⟩ := term_rd hO (by omega) hw hbuf hB hK (by omega) h20
  rw [← hm0] at h0c
  rw [← hm8] at h8p
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hsplit := drop_split (ebs := ebs) (j := j) (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2136, 2160] with [hL, hnD] using [hFree]
  · -- no buffer: nothing freed
    rw [he0, h0c] at hc
    obtain rfl : tc = 0 := by have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [htb.zero, List.nil_append] at hsplit
    rw [hsplit] at hB
    exact kN _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, h20, h22, hj, hK⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [he0, h0c, e])
    obtain ⟨-, bt, hbt, hbta, hbts⟩ := (htb.resolve_left fun h => htc0 (by
      have := h.1; simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at this; omega))
    obtain ⟨ba, bsz⟩ := bt
    simp only at hbta hbts
    subst hbta hbts
    rw [hbt] at hsplit
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by rw [hsplit]; simp)
    have h11 : (M.getMem (r .x20)).toNat = tp.toNat := by rw [he8, h8p]
    have hsh : (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [he0, h0c, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at htw; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.fx.hae) hat hbl
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh])
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.fx.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.fx.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    have hb : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ bF ++ (ebs.drop j).flatten ++ buf ++ rest := by
      rw [hsplit]; simp
    have hB2 := base_free hO hB hb hd hA4 hF4 hS2 (by rw [MachineState.code_setMem, hret1_17])
      (r' := fun _ => V.sp) rfl
    rw [hsplit, show bF ++ ([(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ (ebs.drop (j + 1)).flatten) ++ buf ++
      rest = bF ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: ((ebs.drop (j + 1)).flatten ++ buf ++ rest) by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    exact kN _ _ _ _ ⟨{ base_perm hB3 (by simp only [List.append_assoc]; rfl) with hsp := rfl },
      ⟨⟨rfl, rfl⟩, hLR.2⟩,
      h19, h21, h20, h22, hj, hK.step hO hat (fun c hc => List.mem_of_mem_erase hc) hF4⟩

set_option rv_sym.heap true in
/-- **Labels 1066 and 1067**: the address's terms' loop's back-edge. -/
theorem nextA (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n : Nat} (hlen : ebs.length = n) (_hw : ptr.toNat + 40 * n < 2 ^ 64)
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hN : LN V D c Ms bF rest ptr buf ebs n j r M g lv)
    (kJ : ∀ r M g lv, LJ V D c Ms bF rest ptr buf ebs n (j + 1) r M g lv → At V 2136 r M)
    (kX : ∀ r M g lv, LX V D c Ms bF rest ptr buf r M g lv → At V 2160 r M) : At V 2132 r M := by
  obtain ⟨hB, hLR, h19, h21, h20, h22, hj, hK⟩ := hN
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have he : (r .x20 + 40#64).toNat = ptr.toNat + 40 * (j + 1) + 8 := by
    rw [BitVec.toNat_add, h20]; simp only [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2136, 2160]
  · have e := congrArg BitVec.toNat hc
    rw [he, h22] at e
    have hd : ebs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.flatten_nil, List.append_nil] at hB
    exact kX _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, hK⟩
  · have hne : j + 1 ≠ n := fun e => hc (BitVec.eq_of_toNat_eq (by rw [he, h22, e]))
    exact kJ _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, he, h22, by omega, hK⟩

set_option rv_sym.heap true in
/-- **Labels 1080 to 1092**: the address's terms' buffer freed where its capacity is not zero, to `HV`. -/
theorem a3 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF bv : List Hole} (hk : Keep V 0 c Ms bF bv)
    {ptr : Word} {cap : Nat} {buf : List Hole} (hc1 : Ms.getMem (sl V.sp 0x550) = BitVec.ofNat 64 cap)
    (hcap : cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hX : LX V D c Ms (bF ++ bv) [] ptr buf r M g lv) (k : From V (V.on HV D 0 c) 2186) : At V 2160 r M := by
  obtain ⟨hB, hLR, h19, h21, hK⟩ := hX
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have hm0 : M.getMem (V.sp + 1360#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans hc1
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2186] with [hL, hnD] using [hFree]
  · obtain rfl : cap = 0 := (ofNat_eq hcap (by decide)).1 (hm0.symm.trans hc)
    rw [show buf = [] from BufH.zero (by simpa using hbuf), List.append_nil, List.append_nil] at hB
    exact k _ _ _ _ (hv_of hk { hB with hsp := rfl } hK ⟨⟨rfl, rfl⟩, hLR.2⟩ h19)
  · exact hB.static
  all_goals
    have hc0' : cap ≠ 0 := fun e => hc (by rw [hm0, e])
    have hbb := buf_blk hbuf (by decide) hc0'
    subst hbb
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1360#64) <<< 5 + M.getMem (V.sp + 1360#64) <<< 3).toNat = 40 * cap := by
      rw [hm0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show bF ++ bv ++ [(⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole)] ++ [] =
      (bF ++ bv) ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: [] by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    rw [List.append_nil] at hB3
    generalize m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11) = M2 at hB3 hK2 ⊢
    exact k _ _ _ _ (hv_of hk { hB3 with hsp := rfl } hK2 ⟨⟨rfl, rfl⟩, hLR.2⟩ h19)

theorem gT9a : GT9a := by
  intro V L need hO D c k r M g lv hC
  obtain ⟨bv, bk, ba, ⟨hs, hcc, bF, hB, hAlc, h18, h19, hF, hSS, hLT, hST⟩, h25, h27, hV, hk, hk1, h22, ha⟩ := hC
  obtain ⟨kp, tc, tp, mb, hkp, rfl, h0c, h8p, htw, htb⟩ := one_term hk rfl hk1
  rw [sl_add8] at hkp
  obtain ⟨cap, ptr, buf, ebs, hc, hpp, hl, hn, hcap, hw, hbuf, hlen, hT, rfl⟩ := ha
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addN,
    Nat.add_zero, Nat.reduceAdd] at hc hpp hl
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hw hbuf hT
  generalize (keccakAddressRust c).terms = ts at hl hn hlen hT
  have hkl : (⟨kp.toNat, alignSize 40⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨b1, b2, -, b4⟩ := blk_bd hO hB.heap.1 hkl
  simp only at b1 b2 b4
  have hal := le_alignSize' 40
  have hK : Keep V 0 c M bF bv := ⟨hs, hcc, hF, hSS, hLT, hST, hV⟩
  have kC : ∀ r' M' g' lv', LX V D c M (bF ++ bv) [] ptr buf r' M' g' lv' → At V 2160 r' M' :=
    fun r' M' g' lv' hX => a3 hO hK hc hcap hbuf hX k
  have kL : ∀ r' M' g' lv', LJ V D c M (bF ++ bv) [] ptr buf ebs ts.length 0 r' M' g' lv' → At V 2136 r' M' :=
    fun r' M' g' lv' hJ => loop_gen (bk := 2132)
      (fun j r M g lv hJ kN => termA hO hn hw hbuf hlen hT hJ kN)
      (fun j r M g lv hN kJ kX => nextA (n := ts.length) hO hlen (by omega) hN kJ kX) kC ts.length 0 r' M' g' lv'
      (by omega) hJ
  refine a1 hO b1 (by omega) b4 htw htb ⟨base_perm hB ?_, hAlc, h18, h19, h25, h27, h22.trans hkp, Kp.refl _ _⟩ h0c h8p
    fun r' M' g' lv' hS => a2 hO hpp hl hn hw hbuf hlen hS kL kC
  simp only [List.append_assoc, List.cons_append]
  exact (List.perm_middle.symm.append_left _).append_left _

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT9a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT9a
