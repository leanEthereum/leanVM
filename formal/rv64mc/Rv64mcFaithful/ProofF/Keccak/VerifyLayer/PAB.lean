/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAB

  **V-AB of `verify_layer`, the layer's check** (`GAB`, labels 1351 to 1443): `kappa = E::sum(mu)` as a sixteen-term
  xor of the instance weights' limbs kept in the frame and in callee-saved registers (`kappaSlots`, `kappaRegs`),
  `t`'s three scalars read from their buffer, `at_local · (kappa t[0] + (kappa + t[1]) t[2])` by three `E::mul`
  calls, compared with the second `sumcheck`'s value word by word: equal to `sample`'s call (1589), else to
  `KeccakLayer` (1444). The transcript is kept across the callees by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main results

  * `kappa_limbs`, `chk_limbs`, `check2_ok`, `check2_bad`, `ebuf_rd`, `bufs_keep`, `ab_keep`
  * `gAB_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PZ

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-! ## The Model's side -/

/-- **`kappa`'s limbs**: the xor of the sixteen instance weights' limbs. -/
theorem kappa_limbs (s : E) : Model.limbs (Model.sumRust (Model.instanceWeightsRust s)) =
    (wLimb s (0, false) ^^^ wLimb s (1, false) ^^^ wLimb s (2, false) ^^^ wLimb s (3, false) ^^^ wLimb s (4, false) ^^^
      wLimb s (5, false) ^^^ wLimb s (6, false) ^^^ wLimb s (7, false) ^^^ wLimb s (8, false) ^^^
      wLimb s (9, false) ^^^ wLimb s (10, false) ^^^ wLimb s (11, false) ^^^ wLimb s (12, false) ^^^
      wLimb s (13, false) ^^^ wLimb s (14, false) ^^^ wLimb s (15, false),
     wLimb s (0, true) ^^^ wLimb s (1, true) ^^^ wLimb s (2, true) ^^^ wLimb s (3, true) ^^^ wLimb s (4, true) ^^^
      wLimb s (5, true) ^^^ wLimb s (6, true) ^^^ wLimb s (7, true) ^^^ wLimb s (8, true) ^^^
      wLimb s (9, true) ^^^ wLimb s (10, true) ^^^ wLimb s (11, true) ^^^ wLimb s (12, true) ^^^
      wLimb s (13, true) ^^^ wLimb s (14, true) ^^^ wLimb s (15, true)) := by
  have h := weights_length s
  simp only [wLimb, ite_true, ite_false, Bool.false_eq_true]
  generalize Model.instanceWeightsRust s = ws at h ⊢
  match ws, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    simp only [Model.sumRust, Model.limbs_ofLimbsW, Model.eSum, Model.eZero, List.map, List.foldl, Model.eAdd,
      List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_xor]

/-- **The check's product on limbs**, in the order the code computes it. -/
theorem chk_limbs (al K T0 T1 T2 : E) : Model.limbs (al * (K * T0 + (K + T1) * T2)) =
    Model.eMul ((Model.limbs al).1, (Model.limbs al).2)
      ((Model.eMul ((Model.limbs T1).1 ^^^ (Model.limbs K).1, (Model.limbs T1).2 ^^^ (Model.limbs K).2)
          ((Model.limbs T2).1, (Model.limbs T2).2)).1 ^^^
        (Model.eMul ((Model.limbs K).1, (Model.limbs K).2) ((Model.limbs T0).1, (Model.limbs T0).2)).1,
       (Model.eMul ((Model.limbs T1).1 ^^^ (Model.limbs K).1, (Model.limbs T1).2 ^^^ (Model.limbs K).2)
          ((Model.limbs T2).1, (Model.limbs T2).2)).2 ^^^
        (Model.eMul ((Model.limbs K).1, (Model.limbs K).2) ((Model.limbs T0).1, (Model.limbs T0).2)).2) := by
  rw [← Model.eMul_eq, ← Model.eAdd_eq, ← Model.eMul_eq, ← Model.eMul_eq, ← Model.eAdd_eq]
  simp only [Model.eAdd, Prod.mk.eta]
  rw [BitVec.xor_comm (Model.limbs T1).1, BitVec.xor_comm (Model.limbs T1).2,
    BitVec.xor_comm (Model.eMul (Model.limbs K) (Model.limbs T0)).1,
    BitVec.xor_comm (Model.eMul (Model.limbs K) (Model.limbs T0)).2]

/-- **The layer's check passes** on a checked transcript where the product equals the value. -/
theorem check2_ok {t : Model.TState} (hck : t.checked = true) {o : Option E} {al X v : E} (ho : o = some al)
    (heq : al * X = v) :
    (Model.TM.whenChecked (do
      let atLocal ← Model.TM.ofOption o
      Model.TM.require (atLocal * X = v))).run t = some ((), t) := by
  subst ho
  change (if t.checked = true then Model.TM.require (al * X = v) else pure ()) t = _
  simp [hck, Model.TM.require, heq]

/-- **The layer's check fails** on a checked transcript where the product differs from the value. -/
theorem check2_bad {t : Model.TState} (hck : t.checked = true) {o : Option E} {al X v : E} (ho : o = some al)
    (hne : al * X ≠ v) :
    (Model.TM.whenChecked (do
      let atLocal ← Model.TM.ofOption o
      Model.TM.require (atLocal * X = v))).run t = none := by
  subst ho
  change (if t.checked = true then Model.TM.require (al * X = v) else pure ()) t = _
  simp [hck, Model.TM.require, hne]

/-! ## The memory's side -/

/-- **Element `k` of a buffer of `E`s** in a block the call owns: its two limbs, in a window, 8-aligned, in the
heap. -/
theorem ebuf_rd {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {ptr : Word} {cap : Nat}
    {xs : List E} {b : List Hole} (hE : EBuf M ptr cap xs b) (hb : ∀ c ∈ b, c ∈ bs) {k : Nat}
    (hk : k < xs.length) :
    M.getMem (ptr + BitVec.ofNat 64 (16 * k)) = (Model.limbs (xs.getD k 0)).1 ∧
      M.getMem (ptr + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (xs.getD k 0)).2 ∧
      inWindow (ptr + BitVec.ofNat 64 (16 * k)) 8 = true ∧ inWindow (ptr + BitVec.ofNat 64 (16 * k + 8)) 8 = true ∧
      (ptr + BitVec.ofNat 64 (16 * k)).toNat % 8 = 0 ∧ (ptr + BitVec.ofNat 64 (16 * k + 8)).toNat % 8 = 0 ∧
      (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k ∧
      (ptr + BitVec.ofNat 64 (16 * k + 8)).toNat = ptr.toNat + 16 * k + 8 ∧
      0x20000000 ≤ ptr.toNat ∧ ptr.toNat + 16 * xs.length ≤ 0x78000000 := by
  obtain ⟨hbuf, hle, hlt, hel⟩ := hE
  simp only [GenF.Layouts.E.byteSize] at hbuf hlt
  obtain ⟨c, rfl, hca, hcs⟩ : ∃ c, b = [c] ∧ c.addr = ptr.toNat ∧ c.size = alignSize (16 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, c, h1, h2, h3⟩
    · omega
    · exact ⟨c, h1, h2, h3⟩
  have hcb := own_block hO hH (hb c (by simp))
  have hal := Shared.le_alignSize (16 * cap)
  have hk' : k < (xs.map Model.limbs).length := by simp; omega
  obtain ⟨h1, h2⟩ := hel.2 k hk'
  have e0 : ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      ptr + BitVec.ofNat 64 (16 * k) := by simp [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0]
  have e1 : ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c1 =
      ptr + BitVec.ofNat 64 (16 * k + 8) := by
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add]
  rw [e0] at h1
  rw [e1] at h2
  have q0 : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
  have q8 : (ptr + BitVec.ofNat 64 (16 * k + 8)).toNat = ptr.toNat + 16 * k + 8 := toNat_add_ofNat (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, q0, q8, by omega, by omega⟩
  · rw [h1]; simp [List.getElem?_eq_getElem (show k < xs.length by omega)]
  · rw [h2]; simp [List.getElem?_eq_getElem (show k < xs.length by omega)]
  · rw [inWindow_iff, q0]; omega
  · rw [inWindow_iff, q8]; omega
  · rw [q0]; omega
  · rw [q8]; omega

/-- **The layer's buffers are kept** where only the stack below `top` changed and their frame slots are kept. -/
theorem bufs_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M M' : MachineState} (hH : Heap V bs spent M) (hK : KeepHi V M M')
    {point lp tt : List E} {v2 : E} {cpt : Nat} {bPt bL bT bZ bN : List Hole} {r r' : Reg → Word}
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M) (hsub : ∀ c ∈ bPt ++ bL ++ bT ++ bZ ++ bN, c ∈ bs)
    (hsk : ∀ off, 0x140 ≤ off → off ≤ 0x278 → off ≠ 0x210 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r' M' := by
  obtain ⟨⟨pp, s170, s168, hEP⟩, ⟨cl, lptr, s178, s180, hEL⟩, s160, ⟨ct, s158, hET⟩, h24', hEZ,
    ⟨cn, nptr, s148, s150, s140, hEN⟩⟩ := hBf
  have m : ∀ {c}, c ∈ bPt ∨ c ∈ bL ∨ c ∈ bT ∨ c ∈ bZ ∨ c ∈ bN → c ∈ bs := fun h => hsub _ (by
    simp only [List.mem_append]; rcases h with h | h | h | h | h <;> simp [h])
  refine ⟨⟨pp, (hsk _ (by decide) (by decide) (by decide)).trans s170, (hsk _ (by decide) (by decide)
    (by decide)).trans s168, ebuf_keep hO hH hK hEP fun c hc => m (.inl hc)⟩, ⟨cl, lptr, (hsk _ (by decide)
    (by decide) (by decide)).trans s178, (hsk _ (by decide) (by decide) (by decide)).trans s180,
    ebuf_keep hO hH hK hEL fun c hc => m (.inr (.inl hc))⟩, (hsk _ (by decide) (by decide) (by decide)).trans s160,
    ⟨ct, (hsk _ (by decide) (by decide) (by decide)).trans s158, by
      rw [h25]; exact ebuf_keep hO hH hK hET fun c hc => m (.inr (.inr (.inl hc)))⟩, h24.trans h24', ?_,
    ⟨cn, nptr, (hsk _ (by decide) (by decide) (by decide)).trans s148, (hsk _ (by decide) (by decide)
    (by decide)).trans s150, (hsk _ (by decide) (by decide) (by decide)).trans s140,
    ebuf_keep hO hH hK hEN fun c hc => m (.inr (.inr (.inr (.inr hc))))⟩⟩
  have hsl := hO.pre.2.stackLimit_ge
  have t0 : (V.sl 616).toNat = V.top.toNat - 0x4e0 + 616 := sl_toNat hO (by decide)
  have t8 : (V.sl 624).toNat = V.top.toNat - 0x4e0 + 624 := sl_toNat hO (by decide)
  have t16 : (V.sl 632).toNat = V.top.toNat - 0x4e0 + 632 := sl_toNat hO (by decide)
  have e8 : V.sl 616 + BitVec.ofNat 64 8 = V.sl 624 := by simp only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have e16 : V.sl 616 + BitVec.ofNat 64 16 = V.sl 632 := by
    simp only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine EVecAtH.keep hEZ (W := fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) ∧
    a ≠ V.sl 616 ∧ a ≠ V.sl 624 ∧ a ≠ V.sl 632) (fun a ha => ?_) ⟨?_, ?_, ?_⟩ fun c hc x h1 h2 hw => ?_
  · by_cases hs : V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat
    · have : a = V.sl 616 ∨ a = V.sl 624 ∨ a = V.sl 632 := by
        by_contra hn
        exact ha ⟨hs, fun e => hn (.inl e), fun e => hn (.inr (.inl e)), fun e => hn (.inr (.inr e))⟩
      rcases this with rfl | rfl | rfl
      · exact hsk _ (by decide) (by decide) (by decide)
      · exact hsk _ (by decide) (by decide) (by decide)
      · exact hsk _ (by decide) (by decide) (by decide)
    · exact hK a hs
  · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]; exact fun h => h.2.1 rfl
  · simp only [GenF.Layouts.Vec.ptr]; rw [e8]; exact fun h => h.2.2.1 rfl
  · simp only [GenF.Layouts.Vec.len]; rw [e16]; exact fun h => h.2.2.2 rfl
  · have := own_block hO hH (m (.inr (.inr (.inr (.inl hc)))))
    omega

/-- **What V-AB keeps**: label 1351's state past the two spills (`0x130`, `0x138`) and the three `E::mul`s. -/
theorem ab_keep (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point lp tt : List E}
    {v2 : E} {t5 : Model.TState} {cpt : Nat} {bPt bL bT bZ bN : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M)
    (s210 : M.getMem (V.sl 0x210) = eptr)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M)
    (s238 : M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length)
    (s128 : M.getMem (V.sl 0x128) = (Model.limbs v2).2)
    (hK : KeepHi V M M')
    (hsk : ∀ off, off < 0x4e0 → off ≠ 0x130 → off ≠ 0x138 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hS : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) :
    Mid V product t1 pcap pptr bP s t2 mptr bM M' ∧ M'.getMem (V.sl 0x210) = eptr ∧
      Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r' M' ∧
      Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M' ∧
      Bufs V point lp tt v2 cpt bPt bL bT bZ bN r' M' ∧
      M'.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧ M'.getMem (V.sl 0x128) = (Model.limbs v2).2 := by
  have hH := hB.2.2.2.2.2
  have hsl := hO.pre.2.stackLimit_ge
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hblk : ∀ d ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN, ∀ a : Word, d.Mem a.toNat →
      M'.getMem a = M.getMem a := fun d hd a ha => by
    have := own_block hO hH hd
    simp only [Hole.Mem, Hole.stop] at ha
    exact hK a fun h => by omega
  refine ⟨mid_keep hMid (fun off ho => hsk off (by omega) (by omega) (by omega)) fun d hd => hblk d (by
      simp only [List.mem_append] at hd ⊢; tauto),
    (hsk _ (by decide) (by decide) (by decide)).trans s210, base_keep hO hB hK hS hc hsv h2, tr_keep hTK hO hTr hK,
    bufs_keep hO hH hK hBf (fun c hc => by simp only [List.mem_append] at hc ⊢; tauto)
      (fun off h1 h2 _ => hsk off (by omega) (by omega) (by omega)) h24 h25,
    (hsk _ (by decide) (by decide) (by decide)).trans s238, (hsk _ (by decide) (by decide) (by decide)).trans s128⟩

/-- **`kappa`'s low limb** as the code's xor tree of the slots and registers holding the weights. -/
theorem kappa_lo {V : Ent} {s : E} {M : MachineState} {r : Reg → Word} (hKS : KSl V s kappaSlots M)
    (hKR : KRg s kappaRegs r) :
    M.getMem (V.sp + 520#64) ^^^ M.getMem (V.sp + 576#64) ^^^
      (M.getMem (V.sp + 600#64) ^^^ M.getMem (V.sp + 512#64)) ^^^
      (M.getMem (V.sp + 544#64) ^^^ M.getMem (V.sp + 488#64) ^^^ M.getMem (V.sp + 560#64)) ^^^
      (M.getMem (V.sp + 440#64) ^^^ M.getMem (V.sp + 456#64) ^^^
        M.getMem (V.sp + 448#64) ^^^ M.getMem (V.sp + 504#64)) ^^^
      (r .x19 ^^^ r .x9 ^^^ r .x18 ^^^ M.getMem (V.sp + 424#64) ^^^ r .x21) =
      (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).1 := by
  rw [show M.getMem (V.sp + 520#64) = wLimb s (14, false) from hKS (0x208, 14, false) (by decide),
    show M.getMem (V.sp + 576#64) = wLimb s (13, false) from hKS (0x240, 13, false) (by decide),
    show M.getMem (V.sp + 600#64) = wLimb s (12, false) from hKS (0x258, 12, false) (by decide),
    show M.getMem (V.sp + 512#64) = wLimb s (11, false) from hKS (0x200, 11, false) (by decide),
    show M.getMem (V.sp + 544#64) = wLimb s (10, false) from hKS (0x220, 10, false) (by decide),
    show M.getMem (V.sp + 488#64) = wLimb s (9, false) from hKS (0x1e8, 9, false) (by decide),
    show M.getMem (V.sp + 560#64) = wLimb s (8, false) from hKS (0x230, 8, false) (by decide),
    show M.getMem (V.sp + 440#64) = wLimb s (7, false) from hKS (0x1b8, 7, false) (by decide),
    show M.getMem (V.sp + 456#64) = wLimb s (6, false) from hKS (0x1c8, 6, false) (by decide),
    show M.getMem (V.sp + 448#64) = wLimb s (5, false) from hKS (0x1c0, 5, false) (by decide),
    show M.getMem (V.sp + 504#64) = wLimb s (4, false) from hKS (0x1f8, 4, false) (by decide),
    show M.getMem (V.sp + 424#64) = wLimb s (0, false) from hKS (0x1a8, 0, false) (by decide),
    show r .x19 = wLimb s (3, false) from hKR (.x19, 3, false) (by decide),
    show r .x9 = wLimb s (2, false) from hKR (.x9, 2, false) (by decide),
    show r .x18 = wLimb s (1, false) from hKR (.x18, 1, false) (by decide),
    show r .x21 = wLimb s (15, false) from hKR (.x21, 15, false) (by decide), kappa_limbs]
  ac_rfl

/-- **`kappa`'s high limb** as the code's xor tree of the slots and registers holding the weights. -/
theorem kappa_hi {V : Ent} {s : E} {M : MachineState} {r : Reg → Word} (hKS : KSl V s kappaSlots M)
    (hKR : KRg s kappaRegs r) :
    M.getMem (V.sp + 392#64) ^^^ M.getMem (V.sp + 608#64) ^^^
      (M.getMem (V.sp + 400#64) ^^^ M.getMem (V.sp + 552#64)) ^^^
      (M.getMem (V.sp + 584#64) ^^^ M.getMem (V.sp + 496#64) ^^^ M.getMem (V.sp + 592#64)) ^^^
      (M.getMem (V.sp + 464#64) ^^^ M.getMem (V.sp + 480#64) ^^^
        M.getMem (V.sp + 472#64) ^^^ M.getMem (V.sp + 536#64)) ^^^
      (r .x26 ^^^ M.getMem (V.sp + 416#64) ^^^ M.getMem (V.sp + 408#64) ^^^ M.getMem (V.sp + 432#64) ^^^ r .x27) =
      (Model.limbs (Model.sumRust (Model.instanceWeightsRust s))).2 := by
  rw [show M.getMem (V.sp + 392#64) = wLimb s (14, true) from hKS (0x188, 14, true) (by decide),
    show M.getMem (V.sp + 608#64) = wLimb s (13, true) from hKS (0x260, 13, true) (by decide),
    show M.getMem (V.sp + 400#64) = wLimb s (12, true) from hKS (0x190, 12, true) (by decide),
    show M.getMem (V.sp + 552#64) = wLimb s (11, true) from hKS (0x228, 11, true) (by decide),
    show M.getMem (V.sp + 584#64) = wLimb s (10, true) from hKS (0x248, 10, true) (by decide),
    show M.getMem (V.sp + 496#64) = wLimb s (9, true) from hKS (0x1f0, 9, true) (by decide),
    show M.getMem (V.sp + 592#64) = wLimb s (8, true) from hKS (0x250, 8, true) (by decide),
    show M.getMem (V.sp + 464#64) = wLimb s (7, true) from hKS (0x1d0, 7, true) (by decide),
    show M.getMem (V.sp + 480#64) = wLimb s (6, true) from hKS (0x1e0, 6, true) (by decide),
    show M.getMem (V.sp + 472#64) = wLimb s (5, true) from hKS (0x1d8, 5, true) (by decide),
    show M.getMem (V.sp + 536#64) = wLimb s (4, true) from hKS (0x218, 4, true) (by decide),
    show M.getMem (V.sp + 416#64) = wLimb s (2, true) from hKS (0x1a0, 2, true) (by decide),
    show M.getMem (V.sp + 408#64) = wLimb s (1, true) from hKS (0x198, 1, true) (by decide),
    show M.getMem (V.sp + 432#64) = wLimb s (0, true) from hKS (0x1b0, 0, true) (by decide),
    show r .x26 = wLimb s (3, true) from hKR (.x26, 3, true) (by decide),
    show r .x27 = wLimb s (15, true) from hKR (.x27, 15, true) (by decide), kappa_limbs]
  ac_rfl

/-- **Label 1589 from V-AB**: the check passed. -/
theorem ab_ok (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} {al : E} {r r' : Reg → Word} {M M' : MachineState}
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) (hbE : BufH eptr (24 * V.c.point.length) bE)
    (s210 : M.getMem (V.sl 0x210) = eptr) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hSc2 : Sc2 v1 t3 lp v2 t4 tt t5) (hck : t5.checked = true)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M)
    (s238 : M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length)
    (hLal : Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)) = some al)
    (s128 : M.getMem (V.sl 0x128) = (Model.limbs v2).2) (hK : KeepHi V M M')
    (hsk : ∀ off, off < 0x4e0 → off ≠ 0x130 → off ≠ 0x138 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hS : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) (h21 : r' .x21 = V.tr) (h22 : r' .x22 = pptr) (h23 : r' .x23 = BitVec.ofNat 64 cpt)
    (heq : al * (Model.sumRust (Model.instanceWeightsRust s) * tt.getD 0 0 +
      (Model.sumRust (Model.instanceWeightsRust s) + tt.getD 1 0) * tt.getD 2 0) = v2) : C1589 V r' M' := by
  obtain ⟨hMid', s210', hB', hTr', hBf', s238', -⟩ :=
    ab_keep hTK hO hMid s210 hB hTr hBf s238 s128 hK hsk hS hc h2 h24 h25
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hMid', hbE, s210', hSc1, hSc2, check2_ok hck hLal heq, hB', hTr', hBf', s238', h21, h22, h23⟩

/-- **Label 1444 from V-AB**: the check failed. -/
theorem ab_bad (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {point : List E} {v1 : E}
    {t3 : Model.TState} {lp : List E} {v2 : E} {t4 : Model.TState} {tt : List E} {t5 : Model.TState} {cpt : Nat}
    {bPt bL bT bZ bN : List Hole} {al : E} {r r' : Reg → Word} {M M' : MachineState}
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) (hbE : BufH eptr (24 * V.c.point.length) bE)
    (s210 : M.getMem (V.sl 0x210) = eptr) (hSc1 : Sc1 product s t2 point v1 t3 V.c)
    (hSc2 : Sc2 v1 t3 lp v2 t4 tt t5) (hck : t5.checked = true)
    (hB : Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M)
    (hTr : Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M)
    (hBf : Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M)
    (s238 : M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length)
    (hLal : Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)) = some al)
    (s128 : M.getMem (V.sl 0x128) = (Model.limbs v2).2) (hK : KeepHi V M M')
    (hsk : ∀ off, off < 0x4e0 → off ≠ 0x130 → off ≠ 0x138 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hS : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (h24 : r' .x24 = r .x24)
    (h25 : r' .x25 = r .x25) (h20 : r' .x20 = V.res) (h18 : r' .x18 = BitVec.ofNat 64 pcap) (h22 : r' .x22 = pptr)
    (h23 : r' .x23 = BitVec.ofNat 64 cpt)
    (hne : al * (Model.sumRust (Model.instanceWeightsRust s) * tt.getD 0 0 +
      (Model.sumRust (Model.instanceWeightsRust s) + tt.getD 1 0) * tt.getD 2 0) ≠ v2) : C1444 V r' M' := by
  obtain ⟨hMid', s210', hB', -, hBf', s238', s128'⟩ :=
    ab_keep hTK hO hMid s210 hB hTr hBf s238 s128 hK hsk hS hc h2 h24 h25
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hMid', hbE, s210', hSc1, hSc2, hck, check2_bad hck hLal hne, hB', hBf', h20, h18, s238', h22, h23,
    s128'⟩

set_option maxHeartbeats 640000 in
-- one executor run: 93 instructions and three `E::mul` calls, each of its three paths' cuts rebuilt
set_option rv_sym.heap true in
/-- **V-AB** (`GAB`, labels 1351 to 1443), from T's announced `TranscriptAtH.keep`. -/
theorem gAB_of (hTK : TrKeepT) : GAB := by
  intro V L need r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, al, hMid, hbE, s210, hSc1, hSc2, hck, hB, hTr, hBf, s238, hLal, hal, h23, hKS, hKR, s128⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nC, hCl, hnC⟩ := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC' := keepAbove hCl
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkC : V.env.stackLimit.toNat + nC ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  -- `t`'s three scalars
  have htl : tt.length = 3 := Model.Returns.nextScalars 3 _ _ _ hSc2.2
  obtain ⟨ct, s158, hET⟩ := hBf.2.2.2.1
  have h24 : r .x24 = 3#64 := hBf.2.2.2.2.1
  have s160 : M.getMem (V.sp + 352#64) = (Model.limbs v2).1 := hBf.2.2.1
  have hbT : ∀ c ∈ bT, c ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN := fun c hc => by simp [hc]
  obtain ⟨a0, a1, w0, w1, l0, l1, q0, q1, hlo, hhi⟩ := ebuf_rd hO hB.2.2.2.2.2 hET hbT (k := 0) (by omega)
  obtain ⟨b0, b1, x0, x1, n0, n1, p0, p1, -, -⟩ := ebuf_rd hO hB.2.2.2.2.2 hET hbT (k := 1) (by omega)
  obtain ⟨c0, c1, y0, y1, o0, o1, u0, u1, -, -⟩ := ebuf_rd hO hB.2.2.2.2.2 hET hbT (k := 2) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at a0 a1 w0 w1 l0 l1 q0 q1
  simp only [Nat.reduceMul, Nat.reduceAdd] at b0 b1 x0 x1 n0 n1 p0 p1 c0 c1 y0 y1 o0 o1 u0 u1
  have t304 : (V.sp + 304#64).toNat = V.top.toNat - 0x4e0 + 304 := sl_toNat hO (off := 304) (by decide)
  have t312 : (V.sp + 312#64).toNat = V.top.toNat - 0x4e0 + 312 := sl_toNat hO (off := 312) (by decide)
  have hR := And.intro hB.1 h24
  unfold At
  rv_introT hR
  rv_symTH hp stop [3178, 2888] with [hL, hnC] using [hC']
  · exact w0
  · exact w1
  · exact static_keep (static_keep hB.2.2.2.1 (KeepHi.store (by omega) (by omega))) (KeepHi.store (by omega)
      (by omega))
  · exact x0
  · exact x1
  · exact y0
  · exact y1
  all_goals
    have hK : KeepHi V M m3 := ((KeepHi.store (by omega) (by omega)).trans (KeepHi.store (by omega)
      (by omega))).trans ((KeepHi.call hO hret1_14).trans ((KeepHi.call hO hret2_14).trans (KeepHi.call hO hret3_14)))
    have hsk : ∀ off, off < 0x4e0 → off ≠ 0x130 → off ≠ 0x138 →
        m3.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho h1 h2 => by
        rw [slot3 hO hret1_18 hret2_18 hret3_18 ho]
        exact (MachineState.getMem_setMem_ne (a := V.sp + 312#64) (sl_ne hO ho (by decide) h2)).trans
          (MachineState.getMem_setMem_ne (a := V.sp + 304#64) (sl_ne hO ho (by decide) h1))
    have hcode : m3.code = M.code := by
      rw [hret3_19, hret2_19, hret1_19]; simp only [MachineState.code_setMem]
    have nst : ∀ a : Word, (r .x25).toNat ≤ a.toNat → a.toNat < (r .x25).toNat + 48 →
        m1.getMem a = M.getMem a := fun a h1 h2 => by
      rw [hret1_14 a fun h => by
        rcases h with ⟨h, -⟩ | h
        · omega
        · exact h]
      exact (MachineState.getMem_setMem_ne fun e => by subst e; omega).trans
        (MachineState.getMem_setMem_ne fun e => by subst e; omega)
    have e16 : m1.getMem (r .x25 + 16#64) = (Model.limbs (tt.getD 1 0)).1 := (nst _ (by omega) (by omega)).trans b0
    have e24 : m1.getMem (r .x25 + 24#64) = (Model.limbs (tt.getD 1 0)).2 := (nst _ (by omega) (by omega)).trans b1
    have e32 : m1.getMem (r .x25 + 32#64) = (Model.limbs (tt.getD 2 0)).1 := (nst _ (by omega) (by omega)).trans c0
    have e40 : m1.getMem (r .x25 + 40#64) = (Model.limbs (tt.getD 2 0)).2 := (nst _ (by omega) (by omega)).trans c1
    have hK9 := hret1_3.trans (kappa_lo hKS hKR)
    have hK26 := hret1_12.trans (kappa_hi hKS hKR)
    have hab := fun (r' : Reg → Word) (h2 : r' .x2 = V.sp) (h24' : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) =>
      And.intro (ab_ok hTK hO hMid hbE s210 hSc1 hSc2 hck hB hTr hBf s238 hLal s128 hK hsk hret3_15 hcode h2 h24' h25)
        (ab_bad hTK hO hMid hbE s210 hSc1 hSc2 hck hB hTr hBf s238 hLal s128 hK hsk hret3_15 hcode h2 h24' h25)
  -- the low word differs
  · rw [← hret1_3, ← hret1_12, hK9, hK26, e16, e24, e32, e40, a0, a1, hal.1, hal.2, ← chk_limbs, s160] at hc
    exact hk2 _ _ ((hab _ (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..)).2
      ((Tactic.rf_get_x20 ..).trans hMid.2.2.2.2.2.2.1) ((Tactic.rf_get_x18 ..).trans hMid.2.2.2.2.2.2.2.2.1)
      ((Tactic.rf_get_x22 ..).trans hMid.2.2.2.2.2.2.2.2.2) ((Tactic.rf_get_x23 ..).trans h23)
      fun e => hc (by rw [e]))
  -- equal: to `sample`
  · rw [← hret1_3, ← hret1_12, hK9, hK26, e16, e24, e32, e40, a0, a1, hal.1, hal.2, ← chk_limbs, s160] at hc_4
    rw [← hret1_3, ← hret1_12, hK9, hK26, e16, e24, e32, e40, a0, a1, hal.1, hal.2, ← chk_limbs] at hc
    exact hk1 _ _ ((hab _ (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..)).1
      ((Tactic.rf_get_x21 ..).trans hMid.2.2.2.2.2.1) ((Tactic.rf_get_x22 ..).trans hMid.2.2.2.2.2.2.2.2.2)
      ((Tactic.rf_get_x23 ..).trans h23) (limbs_inj (Prod.ext hc_4 (hc.trans s128))))
  -- the high word differs
  · rw [← hret1_3, ← hret1_12, hK9, hK26, e16, e24, e32, e40, a0, a1, hal.1, hal.2, ← chk_limbs] at hc
    exact hk2 _ _ ((hab _ (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x24 ..).trans h24.symm) (Tactic.rf_get_x25 ..)).2
      ((Tactic.rf_get_x20 ..).trans hMid.2.2.2.2.2.2.1) ((Tactic.rf_get_x18 ..).trans hMid.2.2.2.2.2.2.2.2.1)
      ((Tactic.rf_get_x22 ..).trans hMid.2.2.2.2.2.2.2.2.2) ((Tactic.rf_get_x23 ..).trans h23)
      fun e => hc (by rw [e]; exact s128.symm))

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gAB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gAB_of
