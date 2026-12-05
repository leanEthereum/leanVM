/-
  Rv64mcFaithful.ProofF.Walk.P7Head

  **The tables' loop head** (labels 639 to 660): from `C6` at table `t`, its row read and `t` stored at `0xc0`;
  to the reserve (`R700`) when its values do not fit the claims' capacity, to the next table (`T632`) when it has
  none, or else to value `0`'s clone (`S674`) (`seg639`). The exit past the rows (label 709) is refuted: `t < 6`.

  ## Main definitions

  * `R700`: the state at the reserve

  ## Main results

  * `Cut.C6.cl7`: `C6`'s claims as a buffer at `capT`, below `2 ^ 64`
  * `Cut.C6.row7`, `Cut.C6.st7`, `seg639`
  * `tableClaimsCap_le7`
-/

import Rv64mcFaithful.ProofF.Walk.P7Clone

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)
open LeanVM.Parameters
open LeanVM.Protocol.Verifier (ColumnClaim)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`tableClaimsCap` bounded** by its start, twice the final length, or `4`. -/
theorem tableClaimsCap_le7 : ∀ (evs : List (List E × List E)) (cap len : Nat),
    tableClaimsCap evs cap len ≤ max cap (max (2 * (len + (evs.map fun e => e.2.length).sum)) 4)
  | [], cap, len => by simp only [tableClaimsCap]; omega
  | (pt, vs) :: rest, cap, len => by
    simp only [tableClaimsCap, List.map_cons, List.sum_cons]
    have := tableClaimsCap_le7 rest
      (if len + vs.length ≤ cap then cap else max (max (2 * cap) (len + vs.length)) 4) (len + vs.length)
    by_cases h : len + vs.length ≤ cap
    · simp only [h, ↓reduceIte] at this ⊢; omega
    · simp only [h, ↓reduceIte] at this ⊢; omega

/-- **`C6`'s claims as a buffer**: at the capacity `capT` (below `2 ^ 64`), the length word `lenT`, within it. -/
theorem Cut.C6.cl7 {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C6 lv r M v k t) :
    Cut.ClaimBuf M (M.getMem (Cut.sl V.R0 0x330)) (Cut.capT v.bus (v.evs.take t))
      (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t)) k.bC ∧
    M.getMem (Cut.sl V.R0 0x338) = BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take t)) ∧
    Cut.lenT v.bus (v.evs.take t) ≤ Cut.capT v.bus (v.evs.take t) ∧ Cut.capT v.bus (v.evs.take t) < 2 ^ 64 := by
  obtain ⟨c, hc, hcw, hlw, hB⟩ := Cut.ClaimBuf.of_vec7 hC.claims.1
  have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  have e16 : Cut.sl V.R0 0x328 + 16#64 = Cut.sl V.R0 0x338 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  rw [e8] at hB
  rw [e16, Cut.claims_length7 v (by rw [hC.model.evsLen]) t] at hlw
  have hle : Cut.lenT v.bus (v.evs.take t) ≤ c ∧ 48 * c < 2 ^ 64 := by
    obtain ⟨-, -, hle, -, hpl, -⟩ := hB
    rw [Cut.claims_length7 v (by rw [hC.model.evsLen]) t] at hle
    simp only [GenF.Layouts.ColumnClaim.byteSize] at hpl
    omega
  have hcap := tableClaimsCap_le7 (v.evs.take t) 4 v.bus.claims.length
  have hlt : Cut.capT v.bus (v.evs.take t) < 2 ^ 64 := by
    unfold Cut.capT; unfold Cut.lenT at hle; omega
  have ec : c = Cut.capT v.bus (v.evs.take t) := by
    have h := congrArg BitVec.toNat (hcw.symm.trans hC.claims.2)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hlt] at h
  subst ec
  exact ⟨hB, hlw, hle.1, hlt⟩

/-- **Table `t`'s row as the head reads it** (labels 646 and 647): its words in a window and aligned, the values'
length word `nv`. -/
theorem Cut.C6.row7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C6 lv r M v k t) :
    (∀ o, o < 48 → o % 8 = 0 →
      inWindow (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o) 8 = true ∧
      (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o).toNat % 8 = 0) ∧
    M.getMem (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 40#64) = BitVec.ofNat 64 (nv v t) ∧
    nv v t < 2 ^ 64 := by
  have ht := hC.idx.1
  have hev6 := hC.model.evsLen
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hC.md.fr.code
  have hinE : ∀ b ∈ k.bE, InHeapB V.env b := fun b hb =>
    (hC.heap.fresh b (List.mem_append_left _ (List.mem_append_right _ hb))).2
  have hrows := hC.md.evs.1
  have e318 : Cut.sl V.R0 0x310 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = Cut.sl V.R0 792 := by
    rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  obtain ⟨bR, hbR, eb, heb, hrow, hbRa, hbRs, hlt⟩ := Rv64mc.ProofF.Transcript.Merkle.VecAtH.elemBlk hrows
    (k := t) (by omega) (by decide)
  rw [e318] at hrow hbRa hbRs hlt
  simp only [GenF.Layouts.VecEVecE.byteSize] at hrow hbRs hlt
  rw [hev6] at hlt
  rw [← List.getD_eq_getElem _ ([], []) (by omega)] at hrow
  unfold nv
  have hiR := hinE bR hbR
  unfold InHeapB at hiR
  generalize M.getMem (Cut.sl V.R0 792) = P0 at *
  generalize v.evs.getD t ([], []) = row at *
  obtain ⟨pt, vs⟩ := row
  simp only
  have eX : ∀ o, o < 48 → (P0 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o).toNat = P0.toNat + 48 * t + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  refine ⟨fun o ho h8 => heapWin7 hWs (hinE bR hbR) (by rw [eX o ho]; omega) (by rw [eX o ho]; omega)
    (by rw [eX o ho]; omega), ?_⟩
  obtain ⟨b1, b2, -, hvs, rfl⟩ := hrow
  simp only [GenF.Layouts.VecEVecE.f1] at hvs
  obtain ⟨c2, p2, f2, es2, -, -, hl2, hle2, hlt2, -⟩ := hvs
  simp only [GenF.Layouts.Vec.len, List.length_map, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hl2
  have ea : ∀ o : Nat, P0 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o = P0 + BitVec.ofNat 64 (48 * t + o) :=
    fun o => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, ea]
  exact ⟨hl2, by simp at hle2; omega⟩

/-- **`C6` after the index's store** at `0xc0` (label 650): `Fix7` at any registers on the stack pointer, the blocks
kept, the other frame slots, the heap. -/
theorem Cut.C6.st7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C6 lv r M v k t) :
    (∀ r' : Reg → Word, r' .x2 = V.sp → Fix7 V v k r' (M.setMem (V.sp + 192#64) (BitVec.ofNat 64 t))) ∧
      BK M (M.setMem (V.sp + 192#64) (BitVec.ofNat 64 t)) (k.toM ++ k.bC) ∧
      (∀ o, o < 0x620 → o ≠ 0xc0 → (M.setMem (V.sp + 192#64) (BitVec.ofNat 64 t)).getMem
        (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o)) ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv (M.setMem (V.sp + 192#64) (BitVec.ofNat 64 t)) (k.toM ++ k.bC) 8
        (Cut.ocTables v.bus v.evs t 0) := by
  have hfrn := hO.frn
  have e0 := hO.sl_toNat (o := 0xc0) (by decide)
  have hO7 : O7 V.sp (V.sp + 192#64) := by unfold O7; rw [e0]; omega
  have hfw : FrameW (WS V lv (O7 V.sp)) M (M.setMem (V.sp + 192#64) (BitVec.ofNat 64 t)) :=
    (FrameW.refl _ M).setMem (.inr (.inl hO7))
  have hst := hC.md.fr.static
  have hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lv := fun b hb => hC.heap.perm.symm.subset (by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ hb)
  have hfw0 : FrameW (· = V.sp + 192#64) M (M.setMem (V.sp + 192#64) (BitVec.ofNat 64 t)) :=
    (FrameW.refl _ M).setMem rfl
  refine ⟨fun r' h2 => hO.fix7_keep (⟨hC.md, hC.root, hC.model, hC.bases, hC.ood, hC.transcript⟩ : Fix7 V v k r M)
    hC.heap (fun b hb => List.mem_append_left _ hb) hfw hlvp h2
    (V.env.static_frameW hst ((FrameW.refl _ M).setMem rfl) fun a ha => by
      subst ha; have := V.env.layout; have := V.env.alloc_ok; unfold AllocEnv.Ok at this; rw [e0]; omega)
    (by simp only [MachineState.code_setMem]),
    bk_stk hC.heap hfw0 (fun a ha => by subst ha; rw [e0]; omega),
    fun o ho hne => by rw [hO.sl_eq]; exact MachineState.getMem_setMem_ne (hO.sl_ne ho (by decide) hne),
    heapAt_stk hC.heap hfw0 fun a ha => by subst ha; rw [e0]; omega⟩

/-- **Label 700**: table `t`'s values do not fit the claims' capacity: the claims as a `Vec` at `0x328` (the bus's
and the first `t` tables'), `s8` their count, `s9` the values, `s1` their pointer, `s2` the column base, `s5` the
row, `t` at `0xc0`. -/
structure R700 (V : Ent) (v : Cut.V) (k : Cut.Bk) (t : Nat) (lv : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop where
  fix : Fix7 V v k r M
  idx : t < 6 ∧ M.getMem (Cut.sl V.R0 0xc0) = BitVec.ofNat 64 t ∧
    r .x21 = M.getMem (Cut.sl V.R0 0x318) + BitVec.ofNat 64 (48 * t)
  claims : ColumnClaimsAtH M (Cut.sl V.R0 0x328) (v.bus.claims ++ Model.tableClaimsRust (v.evs.take t)) k.bC ∧
    M.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (Cut.capT v.bus (v.evs.take t))
  room : Cut.capT v.bus (v.evs.take t) < Cut.lenT v.bus (v.evs.take t) + nv v t ∧
    Cut.capT v.bus (v.evs.take t) < 2 ^ 64 ∧ nv v t < 2 ^ 64
  rg : r .x24 = BitVec.ofNat 64 (Cut.lenT v.bus (v.evs.take t)) ∧ r .x25 = BitVec.ofNat 64 (nv v t) ∧
    r .x9 = M.getMem (r .x21 + 0x20#64) ∧ r .x18 = BitVec.ofNat 64 (Model.globalColumnBasesRust.getD t 0)
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (k.toM ++ k.bC) 8 (Cut.ocTables v.bus v.evs t 0)

/-- **Labels 639 to 660**: from `C6` at table `t` to the reserve, the next table or value `0`'s clone. -/
theorem seg639 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hC : V.on Cut.C6 lv r M v k t)
    (k674 : ∀ r' M', S674 V v k t 0 lv r' M' → At V 1348 r' M')
    (k632 : ∀ r' M', T632 V v k t lv r' M' → nv v t = 0 → At V 1264 r' M')
    (k700 : ∀ r' M', R700 V v k t lv r' M' → At V 1400 r' M') : At V 1278 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfr := hC.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  obtain ⟨wR, hnvW, hnv⟩ := hC.row7 hO
  have w32 := wR 32 (by decide) (by decide)
  have w40 := wR 40 (by decide) (by decide)
  obtain ⟨ht, h16, h21⟩ := hC.idx
  have hb8 := hC.md.evs.2.2.2
  rw [hC.model.evsLen, hO.sl_eq] at hb8
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hsl := hO.fx.ctx.win.alloc_ge
  have ew : V.sp + 1080#64 + BitVec.ofNat 64 t <<< 3 = V.sp + BitVec.ofNat 64 (1080 + 8 * t) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have eo := hO.sl_toNat (o := 1080 + 8 * t) (by omega)
  have wB : inWindow (V.sp + 1080#64 + BitVec.ofNat 64 t <<< 3) 8 = true ∧
      (V.sp + 1080#64 + BitVec.ofNat 64 t <<< 3).toNat % 8 = 0 := by
    have := hO.sw_sl (o := 1080 + 8 * t) (by omega)
    rw [ew]; unfold inWindow; rw [eo]; rw [eo] at this
    refine ⟨?_, by omega⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h16 h21)
  rv_introT hR
  rv_symTH hp stop [1264, 1308, 1348, 1400]
  all_goals try (with_reducible exact w32.1)
  all_goals try (with_reducible exact w40.1)
  · -- past the rows (label 709): `s5` is table `t`'s row, `t < 6`
    exfalso
    rw [hb8] at hc
    have h := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp hc)
    simp only [BitVec.toNat_ofNat] at h
    omega
  all_goals obtain ⟨hFa, hB, hk', hH⟩ := hC.st7 hO
  all_goals obtain ⟨hcl, hlw, hle, hlt⟩ := hC.cl7
  all_goals have ht' : t < v.evs.length := by rw [hC.model.evsLen]; exact ht
  all_goals have h808 : M.getMem (V.sp + 808#64) = BitVec.ofNat 64 (Cut.capT v.bus (v.evs.take t)) :=
    (hO.sl_eq 0x328) ▸ hC.claims.2
  all_goals rw [hO.sl_eq] at hlw
  · -- the values do not fit (label 700): the reserve
    have hroom : Cut.capT v.bus (v.evs.take t) < Cut.lenT v.bus (v.evs.take t) + nv v t := by
      rw [hnvW, h808, hlw] at hc; bv_omega
    have e318 : Cut.sl V.R0 0x310 + 8#64 = Cut.sl V.R0 792 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
    have e8 : Cut.sl V.R0 0x328 + 8#64 = Cut.sl V.R0 0x330 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
    have e16 : Cut.sl V.R0 0x328 + 16#64 = Cut.sl V.R0 0x338 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
    have hIn := rowIn7 (o := 32) hC.md.evs.1 (t := t) ht' (by decide)
    rw [e318] at hIn
    obtain ⟨b, hb, hm⟩ := hIn
    have hIn' : InBlocks (k.toM ++ k.bC) (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 32#64) :=
      ⟨b, by simp only [Cut.Bk.toM, List.mem_append]; exact .inl (.inr hb), hm⟩
    refine k700 _ _ ⟨hFa _ (Tactic.rf_get_x2 ..), ⟨ht, by rw [hO.sl_eq, MachineState.getMem_setMem_eq], ?_⟩,
      ⟨?_, ?_⟩, ⟨hroom, hlt, hnv⟩, ⟨(Tactic.rf_get_x24 ..).trans hlw, (Tactic.rf_get_x25 ..).trans hnvW, ?_, ?_⟩, hH⟩
    · refine (Tactic.rf_get_x21 ..).trans ?_
      rw [hk' 792 (by decide) (by decide)]
    · refine (hcl.keep7 hB.right).to_vec7 ?_ ?_ ?_
      · rw [hk' 0x328 (by decide) (by decide)]; exact hC.claims.2
      · rw [e8, hk' 0x330 (by decide) (by decide)]
      · rw [e16, hk' 0x338 (by decide) (by decide), Cut.claims_length7 v (by rw [hC.model.evsLen]) t, hO.sl_eq]
        exact hlw
    · rw [hk' 0x328 (by decide) (by decide)]; exact hC.claims.2
    · exact (Tactic.rf_get_x9 ..).trans (by rw [Tactic.rf_get_x21, hB _ hIn'])
    · refine (Tactic.rf_get_x18 ..).trans ?_
      have hb := hC.bases t ht
      rw [hO.sl_eq] at hb
      rw [ew]; exact hb
  · -- no values (label 632): table `t` done
    have hn0 : nv v t = 0 := by
      rw [hnvW] at hc; have h := congrArg BitVec.toNat hc; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv] at h
    obtain ⟨ecap, elen⟩ := Cut.capT_succ7 v ht'
    have ecI : Cut.capIn v t = Cut.capT v.bus (v.evs.take t) := by
      unfold Cut.capIn; unfold nv at hn0; simp only [hn0, Nat.add_zero, hle, ↓reduceIte]
    have er0 : Cut.rowClaims v t (nv v t) = [] := by rw [hn0]; simp [Cut.rowClaims]
    rw [ecI] at ecap
    rw [hn0, Nat.add_zero] at elen
    refine k632 _ _ ⟨hFa _ (Tactic.rf_get_x2 ..), ht, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ hn0
    · rw [hO.sl_eq, MachineState.getMem_setMem_eq]
    · refine (Tactic.rf_get_x21 ..).trans ?_
      rw [hk' 792 (by decide) (by decide)]
    · rw [ecap, Cut.tableClaims_succ7 v ht ht', er0, List.append_nil, hk' 0x330 (by decide) (by decide)]
      exact hcl.keep7 hB.right
    · rw [ecap, hk' 0x328 (by decide) (by decide)]; exact hC.claims.2
    · rw [elen]; exact (Tactic.rf_get_x24 ..).trans hlw
    · exact heapAt_oc7 hH (Cut.ocTables_mono _ _ (Nat.le_succ t))
        (Cut.ocTables_le hC.model (t := t + 1) (j := 0) (by omega) (Nat.zero_le _))
  · -- the values fit (labels 653 to 660): value `0`'s clone
    rv_symTH hp stop [1348] through [1308]
    have hn0 : nv v t ≠ 0 := fun h => hc (by rw [hnvW, h])
    have hfit : Cut.lenT v.bus (v.evs.take t) + nv v t ≤ Cut.capT v.bus (v.evs.take t) := by
      rw [hnvW, h808, hlw] at hc_2; bv_omega
    have ecI : Cut.capIn v t = Cut.capT v.bus (v.evs.take t) := by
      unfold Cut.capIn; unfold nv at hfit; simp only [hfit, ↓reduceIte]
    have er0 : Cut.rowClaims v t 0 = [] := by simp [Cut.rowClaims]
    have e48 : ∀ x : Word, x <<< 5 + x <<< 4 = x * 48#64 := fun x => BitVec.eq_of_toNat_eq (by
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega)
    have e318 : Cut.sl V.R0 0x310 + 8#64 = Cut.sl V.R0 792 := by rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
    have hIn := rowIn7 (o := 32) hC.md.evs.1 (t := t) ht' (by decide)
    rw [e318] at hIn
    obtain ⟨b, hb, hm⟩ := hIn
    have hIn' : InBlocks (k.toM ++ k.bC) (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 32#64) :=
      ⟨b, by simp only [Cut.Bk.toM, List.mem_append]; exact .inl (.inr hb), hm⟩
    have h1 := ocTables_oc7 v t 0
    have hl1 := Cut.ocTables_le hC.model (t := t) (j := 1) (by omega) (by unfold nv at hn0; omega)
    simp only [Nat.zero_add] at h1
    refine k674 _ _ ⟨hFa _ (Tactic.rf_get_x2 ..), ⟨ht, by rw [hO.sl_eq, MachineState.getMem_setMem_eq], ?_,
      Nat.pos_of_ne_zero hn0⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine (Tactic.rf_get_x21 ..).trans ?_
      rw [hk' 792 (by decide) (by decide)]
    · rw [ecI, er0, List.append_nil, hk' 0x330 (by decide) (by decide)]
      exact hcl.keep7 hB.right
    · rw [ecI, hk' 0x328 (by decide) (by decide)]; exact hC.claims.2
    · rw [Nat.add_zero]; exact (Tactic.rf_get_x24 ..).trans hlw
    · refine (Tactic.rf_get_x19 ..).trans ?_
      rw [hk' 0x330 (by decide) (by decide), hO.sl_eq, hlw, e48, BitVec.add_assoc]
      refine congrArg (M.getMem (V.sp + 816#64) + ·) ?_
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    · refine (Tactic.rf_get_x18 ..).trans ?_
      have hb := hC.bases t ht
      rw [hO.sl_eq] at hb
      rw [ew, Nat.add_zero]; exact hb
    · exact (Tactic.rf_get_x25 ..).trans (hnvW.trans (by rw [Nat.sub_zero]))
    · refine (Tactic.rf_get_x9 ..).trans ?_
      rw [Tactic.rf_get_x21, hB _ hIn']
    · exact heapAt_oc7 hH (by unfold oc7; omega) (by omega)

/-- info: 'Rv64mc.ProofF.Walk.tableClaimsCap_le7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.tableClaimsCap_le7

/-- info: 'Rv64mc.ProofF.Walk.Cut.C6.cl7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.C6.cl7

/-- info: 'Rv64mc.ProofF.Walk.Cut.C6.row7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.C6.row7

/-- info: 'Rv64mc.ProofF.Walk.Cut.C6.st7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.C6.st7

/-- info: 'Rv64mc.ProofF.Walk.seg639' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg639

end Rv64mc.ProofF.Walk
