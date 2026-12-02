/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PY

  **V-Y of `verify_layer`** (`GY`, labels 1093 to 1184): the last instance weight (the powers at `RMFE_EMBED[15]`'s
  bits) from the copies, the fifteen weights read back from `mu`'s buffer into the kappa slots and callee-saved
  registers, the last weight stored, then `poly_eval(&product, s)`. Cut at label 1147 (`Y2295`, the executor's
  cost grows with the stores it reads through) and before the call (`Y2367`); the call's slice from `EBuf` by
  `ebuf_eslice`. The transcript is kept by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main definitions

  * `kappaFirst`, `WY`, `Y2295`, `Y2367`

  ## Main results

  * `own_keep`, `ebuf_eslice`, `mu_rd`, `embed15_bits`, `w15_eq`, `y_mk`
  * `y1a` (labels 1093 to 1146), `y1b` (1147 to 1183), `y2` (the call), `gY_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PW

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto

set_option linter.unusedSimpArgs false in
-- one `simp` for both words of an element, or for every case of a table
/-- **Stores into the stack below `top` and into a block `b` the call owns keep `Base`** (with the new memory's
static data, code and saved registers) **and a buffer of `E`s in another owned block.** -/
theorem own_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M M' : MachineState} {b : Hole}
    (hB : Base V bs spent r M) (hb : b ∈ bs) (hF : FrameW (W2W V b) M M') (hS : V.env.Static M')
    (hc : M'.code = M.code) (hsv : Saved V M') (h2 : r' .x2 = V.sp) :
    Base V bs spent r' M' ∧ ∀ {ptr : Word} {cap : Nat} {xs : List E} {c : List Hole}, EBuf M ptr cap xs c →
      (∀ d ∈ c, d ∈ bs ∧ d ≠ b) → EBuf M' ptr cap xs c := by
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hH := hB.2.2.2.2.2
  have hob := own_block hO hH hb
  have hbl := (hH.2.2.1 b hb).1
  have hss := V.env.stat_le_stack
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs', hlv⟩ := id hH
  have hnot : ∀ c ∈ bs ++ V.live, c ≠ b → ∀ x : Nat, b.Mem x → ¬ c.Mem x :=
    fun c hc hne x ha hca => hne (heap_eq_of_mem hH hc (List.mem_append_left _ hb) hca ha)
  have hH' : Heap V bs spent M' := by
    refine ⟨⟨g, allocAt_frame hat hF fun a ha => ?_, hhi⟩, hnd, hbs', fun c hc a ha => ?_⟩
    · rcases ha with ⟨h1, h2⟩ | ha
      · exact keepA_out hat.1 ⟨by omega, by omega⟩
      · exact keepA_live hat.1 (by simp only [Hole.Mem, Hole.stop] at ha; omega)
          (List.mem_append_left _ hb) ha
    · refine (hF a fun hw => ?_).trans (hlv c hc a ha)
      have hcb := hO.blk hc
      rcases hw with ⟨h1, h2⟩ | hw
      · simp only [Hole.Mem, Hole.stop] at ha hcb; omega
      · exact hnot c (List.mem_append_right _ hc) (fun e => hbl (e ▸ hc)) _ hw ha
  have hWr : ∀ a, W2W V b a → Wr V a := fun a hw => by
    rcases hw with ⟨h1, h2⟩ | hw
    · exact Or.inl ⟨h1, by rw [hO.sp0]; exact h2⟩
    · refine Or.inr (Or.inr (Or.inr ⟨by simp only [Hole.Mem, Hole.stop] at hw; omega,
        by simp only [Hole.Mem, Hole.stop] at hw; omega, ?_⟩))
      rintro ⟨c, hc, -, hca⟩
      exact hnot c (List.mem_append_right _ hc) (fun e => hbl (e ▸ hc)) _ hw hca
  refine ⟨⟨h2, hsv, fun a ha => (hF a fun hw => ha (hWr a hw)).trans (hB.2.2.1 a ha), hS, hc.trans hB.2.2.2.2.1,
    hH'⟩, fun {ptr cap xs c} hE hcb => ?_⟩
  obtain ⟨hbuf, hle, hlt, hl', he⟩ := hE
  refine ⟨hbuf, hle, hlt, hl', fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := he k hk
  rcases hbuf with ⟨h0c, -⟩ | ⟨-, d, hcq, hca, hcs⟩
  · simp only [List.length_map] at hk; simp only [GenF.Layouts.E.byteSize] at h0c; omega
  have hdm := hcb d (by rw [hcq]; simp)
  have hdb := own_block hO hH hdm.1
  have hal := Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [List.length_map] at hk
  simp only [GenF.Layouts.E.byteSize] at hal hcs hlt
  have hpl := ptr.isLt
  refine ⟨(hF _ fun hw => ?_).trans e0, (hF _ fun hw => ?_).trans e1⟩ <;>
  · simp only [W2W, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero, BitVec.toNat_add,
      BitVec.toNat_ofNat] at hw
    rcases hw with ⟨h1, -⟩ | hw
    · omega
    · refine hnot d (List.mem_append_left _ hdm.1) hdm.2 _ hw ?_
      simp only [Hole.Mem, Hole.stop, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero,
        BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- **A buffer of `E`s in a heap block is a slice** of its elements, for any callee's stack pointer. -/
theorem ebuf_eslice {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {ptr : Word} {cap : Nat}
    {xs : List E} {c : List Hole} (hE : EBuf M ptr cap xs c) (hc : ∀ d ∈ c, d ∈ bs) (sp : Word) :
    ESliceH V.env sp ptr (BitVec.ofNat 64 xs.length) xs M := by
  obtain ⟨hbuf, hle, hlt, hEL⟩ := hE
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  refine ⟨rfl, ⟨hEL.1, fun k hk => hEL.2 k hk⟩, ?_⟩
  by_cases hx : xs = []
  · exact .inl hx
  · right
    have hx0 : 0 < xs.length := List.length_pos_iff.2 hx
    rcases hbuf with ⟨h0, -⟩ | ⟨-, d, rfl, hda, hds⟩
    · simp only [GenF.Layouts.E.byteSize] at h0; omega
    · obtain ⟨hb1, hb2, hb3⟩ := own_block hO hH (hc d (List.mem_singleton_self d))
      have hal := Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * cap)
      simp only [GenF.Layouts.E.byteSize] at hda hds hal hlt ⊢
      refine ⟨by omega, ?_, .inl (by omega)⟩
      rw [inWindow_iff]; left; omega

/-- **Label 1183, before `poly_eval`**: the sixteen weights in `mu`'s buffer, `kappa`'s inputs in the frame and the
callee-saved registers, `poly_eval`'s arguments (the product's slice, `s`) in `a0` to `a3`. -/
def Y2367 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM,
    Base V (bP ++ bM) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M ∧ Tr V (bP ++ bM) t2 M ∧
    Prod V product t1 pcap pptr bP M ∧ PC V product t1 ∧ Samp t1 s t2 ∧ Mu0 V s mptr bM M ∧
    EListAt M mptr ((Model.instanceWeightsRust s).map Model.limbs) ∧
    KSl V s kappaSlots1185 M ∧ KRg s kappaRegs1185 r ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧
    r .x10 = pptr ∧ r .x11 = 47#64 ∧ LimbsIn (r .x12) (r .x13) s

set_option rv_sym.heap true in
/-- **Label 1184**: `poly_eval`. -/
theorem y2 (hTK : TrKeepT) (V : Ent) (L : GenF.Verifier.Keccak.VerifyLayer.Link) (need : Nat) (r : Reg → Word)
    (M : MachineState) (hO : Ok V L need) (hC : Y2367 V r M)
    (hk : ∀ r' M', C1185 V r' M' → At V 2370 r' M') : At V 2367 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, hB, hTr, hPr, hPC, hSm, hMu, hEL, hKS, hKR, s40, s48, s60,
    s50, s58, h10, h11, hs⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nE, hPE, hnE⟩ := hO.callees.2.2.2.2.2.2.2.1
  have hC' := keepAbove (hPE product s)
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstk : V.env.stackLimit.toNat + nE ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hES : ESliceH V.env V.sp pptr 47#64 product M := by
    have := ebuf_eslice hO hB.2.2.2.2.2 hPr.2.2 (fun c hc => List.mem_append_left _ hc) V.sp
    rwa [hPr.2.1] at this
  have hR := And.intro hB.1 (And.intro h10 (And.intro h11 (And.intro hs.1 hs.2)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2370] with [hL, hnE] using [hC']
  · exact hB.2.2.2.1
  · exact hES.2.1.2
  · exact hES.2.2
  have hK := KeepHi.call hO hret1_14
  have hsl : ∀ off, off < 0x4e0 → m1.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    exact hret1_18 _ (by rw [BitVec.le_def, t, hspn]; omega)
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsl _ (by omega)]; exact hB.2.1 k hk
  obtain ⟨⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩, s38⟩ := hMu
  have hmb : ∀ c ∈ bM, c ∈ bP ++ bM := fun c hc => List.mem_append_right _ hc
  have hlow : ∀ k, k < 2 * ((Model.instanceWeightsRust s).map Model.limbs).length →
      m1.getMem (mptr + BitVec.ofNat 64 (8 * k)) = M.getMem (mptr + BitVec.ofNat 64 (8 * k)) := fun k hk => by
    simp only [List.length_map, weights_length] at hk
    obtain ⟨-, b, rfl, hba, hbs⟩ :
        0 < 256 ∧ ∃ b : Hole, bM = [b] ∧ b.addr = mptr.toNat ∧ b.size = alignSize 256 :=
      hbuf.resolve_left fun h => by simp at h
    have hob := own_block hO hB.2.2.2.2.2 (b := b) (by simp)
    have hsl' := hO.pre.2.stackLimit_ge
    refine hK.low _ ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hks : ∀ q ∈ kappaSlots1185, q.1 < 0x4e0 := by decide
  refine hk _ _ ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM,
    base_keep hO hB hK hret1_15 hret1_19 hsv rfl, tr_keep hTK hO hTr hK,
    ⟨hPr.1, hPr.2.1, ebuf_keep hO hB.2.2.2.2.2 hK hPr.2.2 fun c hc => List.mem_append_left _ hc⟩, hPC, hSm,
    ⟨⟨(hsl _ (by decide)).trans s30, (hsl _ (by decide)).trans s28, hbuf, hm8, hmlt, (hsl _ (by decide)).trans s8,
      (hsl _ (by decide)).trans s10⟩, (hsl _ (by decide)).trans s38⟩, elist_keep hEL hlow,
    ⟨rfl, rfl⟩, fun q hq => (hsl _ (hks q hq)).trans (hKS q hq), ?_, (hsl _ (by decide)).trans s40,
    (hsl _ (by decide)).trans s48, (hsl _ (by decide)).trans s60, (hsl _ (by decide)).trans s50,
    (hsl _ (by decide)).trans s58⟩
  intro q hq
  have h := hKR q hq
  simp only [kappaRegs1185, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h

/-- **A weight read from `mu`'s buffer**, among the first `n` written. -/
theorem mu_rd {X : MachineState} {mptr : Word} {ws : List E} {n : Nat}
    (hEL : EListAt X mptr ((ws.take n).map Model.limbs)) {k : Nat} (hk : k < n) (hkl : k < ws.length) :
    X.getMem (mptr + BitVec.ofNat 64 (16 * k)) = (Model.limbs (ws.getD k 0)).1 ∧
      X.getMem (mptr + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (ws.getD k 0)).2 := by
  obtain ⟨h0, h1⟩ := hEL.2 k (by simp; omega)
  simp only [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, List.getElem_take,
    BitVec.add_zero] at h0 h1
  rw [List.getD_eq_getElem _ _ hkl]
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at h1
  exact ⟨h0, h1⟩

/-- `RMFE_EMBED[15]`'s bits below 24. -/
theorem embed15_bits : (List.range 24).filter (fun b => Model.bit32 (Model.rmfeEmbedRust.getD 15 0) b) =
    [1, 2, 4, 9, 11, 15, 16, 23] := by decide

/-- **The last instance weight's limbs**: the powers at `RMFE_EMBED[15]`'s bits `1, 2, 4, 9, 11, 15, 16, 23`. -/
theorem w15_eq (s : E) : Model.limbs ((Model.instanceWeightsRust s).getD 15 0) =
    ((Model.limbs ((Model.instancePowersRust s).getD 1 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 2 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 4 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 9 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 11 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 15 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 16 0)).1 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 23 0)).1,
    (Model.limbs ((Model.instancePowersRust s).getD 1 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 2 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 4 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 9 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 11 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 15 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 16 0)).2 ^^^
      (Model.limbs ((Model.instancePowersRust s).getD 23 0)).2)
    := by
  rewrite [weight_limbs s (by decide), embed15_bits]
  simp only [List.map_cons, List.map_nil, Model.eSum, List.foldl_cons, List.foldl_nil]
  simp only [Model.eAdd, Model.eZero]
  simp only [BitVec.zero_xor]


/-- The stores of labels 1093 to 1183: the kappa slots (frame words from `sp + 0x198` below `sp + 0x268`) and the
last weight's two words in `mu`'s buffer. -/
def WY (V : Ent) (mptr : Word) (a : Word) : Prop :=
  (V.sp.toNat + 0x198 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x268) ∨
    (mptr.toNat + 0xf0 ≤ a.toNat ∧ a.toNat < mptr.toNat + 0x100)

set_option linter.unusedSimpArgs false in
-- one `simp` for both words of an element, or for every case of a table
/-- **Label 1183 from label 1093's facts** and the stores of labels 1093 to 1183 (`WY`), with the last weight's
words, the kappa slots and registers, and `poly_eval`'s arguments. -/
theorem y_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 t2 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {s : E} {mptr : Word} {b : Hole} {r r' : Reg → Word} {M M' : MachineState}
    (hB : Base V (bP ++ [b]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M)
    (hTr : Tr V (bP ++ [b]) t2 M) (hPr : Prod V product t1 pcap pptr bP M) (hPC : PC V product t1)
    (hSm : Samp t1 s t2) (hMu : Mu0 V s mptr [b] M) (hba : b.addr = mptr.toNat) (hbs : b.size = alignSize 256)
    (hEL : EListAt M mptr (((Model.instanceWeightsRust s).take 15).map Model.limbs))
    (hF : FrameW (WY V mptr) M M') (hc : M'.code = M.code)
    (w0 : M'.getMem (mptr + 240#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 15 0)).1)
    (w1 : M'.getMem (mptr + 248#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 15 0)).2)
    (hKS : KSl V s kappaSlots1185 M') (hKR : KRg s kappaRegs1185 r')
    (s40 : M.getMem (V.sl 0x40) = V.tr) (s48 : M.getMem (V.sl 0x48) = V.res)
    (s60 : M.getMem (V.sl 0x60) = V.ca) (s50 : M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap)
    (s58 : M.getMem (V.sl 0x58) = pptr) (h2 : r' .x2 = V.sp) (h10 : r' .x10 = pptr) (h11 : r' .x11 = 47#64)
    (hs : LimbsIn (r' .x12) (r' .x13) s) : Y2367 V r' M' := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have hbm : b ∈ bP ++ [b] := by simp
  have hob := own_block hO hB.2.2.2.2.2 hbm
  have hal := Drop.VecVecForm.le_alignSize 256
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hW2 : FrameW (W2W V b) M M' := hF.mono fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (by simp only [Hole.Mem, Hole.stop]; omega)
  have hsk : ∀ off, off < 0x4e0 → (off + 8 ≤ 0x198 ∨ 0x268 ≤ off) →
      M'.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho h => by
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    exact hF _ fun hw => by rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]; exact hB.2.1 k hk
  have hwf := hO.pre.2.winFacts
  unfold WinFacts at hwf
  have hS : V.env.Static M' := EnvH.static_frameW hB.2.2.2.1 hF fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨hB', hEB⟩ := own_keep hO hB hbm hW2 hS hc hsv h2
  have hnd := hB.2.2.2.2.2.2.1
  obtain ⟨⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩, s38⟩ := hMu
  have hl16 := weights_length s
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, [b], hB', tr_own hTK hO hTr hB.2.2.2.2.2 hbm hW2,
    ⟨hPr.1, hPr.2.1, hEB hPr.2.2 fun d hd => ⟨List.mem_append_left _ hd, fun e => by
      subst e; simp [List.nodup_append] at hnd; exact hnd.2 _ hd rfl⟩⟩, hPC, hSm,
    ⟨⟨(hsk _ (by decide) (by decide)).trans s30, (hsk _ (by decide) (by decide)).trans s28, hbuf, hm8, hmlt,
      (hsk _ (by decide) (by decide)).trans s8, (hsk _ (by decide) (by decide)).trans s10⟩,
      (hsk _ (by decide) (by decide)).trans s38⟩, ⟨?_, fun k hk => ?_⟩, hKS, hKR,
    (hsk _ (by decide) (by decide)).trans s40, (hsk _ (by decide) (by decide)).trans s48,
    (hsk _ (by decide) (by decide)).trans s60, (hsk _ (by decide) (by decide)).trans s50,
    (hsk _ (by decide) (by decide)).trans s58, h10, h11, hs⟩
  · simp only [List.length_map, hl16, Layouts.E.byteSize]; omega
  · simp only [List.length_map, hl16] at hk
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, BitVec.add_zero]
    have hmn := mptr.isLt
    by_cases hk15 : k < 15
    · obtain ⟨h0, h1⟩ := hEL.2 k (by simp [hl16]; omega)
      simp only [Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, List.getElem_take,
        BitVec.add_zero] at h0 h1
      refine ⟨(hF _ fun hw => ?_).trans h0, (hF _ fun hw => ?_).trans h1⟩ <;>
      · simp only [WY, BitVec.toNat_add, BitVec.toNat_ofNat] at hw
        rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · obtain rfl : k = 15 := by omega
      rw [← List.getD_eq_getElem _ 0 (by omega)]
      exact ⟨w0, by rw [BitVec.add_assoc]; exact w1⟩

set_option hygiene false in
/-- The last weight's limb: the copies' words as the powers' limbs, then the exclusive or reordered. -/
macro "w15_tac" : tactic => `(tactic| (
  rw [w15_eq]
  simp only [c544, c560, c536, c552, c456, c464, c496, c512, c480, c504, c472, c488, c520, c528, c24, c32]
  generalize (Model.limbs ((Model.instancePowersRust s).getD 1 0)).1 = p1_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 1 0)).2 = p1_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 2 0)).1 = p2_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 2 0)).2 = p2_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 4 0)).1 = p4_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 4 0)).2 = p4_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 9 0)).1 = p9_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 9 0)).2 = p9_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 11 0)).1 = p11_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 11 0)).2 = p11_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 15 0)).1 = p15_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 15 0)).2 = p15_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 16 0)).1 = p16_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 16 0)).2 = p16_2 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 23 0)).1 = p23_1 at *
  generalize (Model.limbs ((Model.instancePowersRust s).getD 23 0)).2 = p23_2 at *
  ac_rfl))

/-- The kappa slots labels 1117 to 1146 store, `(offset, weight, high limb)`. -/
def kappaFirst : List (Nat × Nat × Bool) :=
  [(0x258, 12, false), (0x240, 13, false), (0x260, 13, true), (0x220, 10, false), (0x248, 10, true),
    (0x200, 11, false), (0x228, 11, true), (0x230, 8, false), (0x250, 8, true), (0x1e8, 9, false), (0x1f0, 9, true),
    (0x1c8, 6, false), (0x1e0, 6, true)]

/-- **Label 1147, halfway through the kappa slots' stores**: label 1093's facts at the memory `M0` of label 1093,
the stores since within `WY`, the first thirteen kappa slots stored, the copies' slots `0x208`, `0x210` kept, and the
registers: `mu`'s pointer, weights 14 and 12's limbs, and the last weight's four partial sums over the copies. -/
def Y2295 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr b M0,
    Base V (bP ++ [b]) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) (fun _ => V.sp) M0 ∧
    Tr V (bP ++ [b]) t2 M0 ∧ Prod V product t1 pcap pptr bP M0 ∧ PC V product t1 ∧ Samp t1 s t2 ∧
    Mu0 V s mptr [b] M0 ∧ b.addr = mptr.toNat ∧ b.size = alignSize 256 ∧
    EListAt M0 mptr (((Model.instanceWeightsRust s).take 15).map Model.limbs) ∧ Copies V s copies857 M0 ∧
    M0.getMem (V.sl 0x40) = V.tr ∧ M0.getMem (V.sl 0x48) = V.res ∧ M0.getMem (V.sl 0x60) = V.ca ∧
    M0.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M0.getMem (V.sl 0x58) = pptr ∧
    M0.getMem (V.sl 0x238) = 47#64 ∧ FrameW (WY V mptr) M0 M ∧ M.code = M0.code ∧ KSl V s kappaFirst M ∧
    M.getMem (V.sl 0x208) = M0.getMem (V.sl 0x208) ∧ M.getMem (V.sl 0x210) = M0.getMem (V.sl 0x210) ∧
    M.getMem (V.sl 0x238) = 47#64 ∧
    r .x2 = V.sp ∧ r .x14 = mptr ∧ LimbsIn (r .x8) (r .x20) ((Model.instanceWeightsRust s).getD 14 0) ∧
    r .x22 = wLimb s (12, true) ∧
    r .x10 = (M0.getMem (V.sp + 544#64) ^^^ M0.getMem (V.sp + 24#64) ^^^
      (M0.getMem (V.sp + 536#64) ^^^ M0.getMem (V.sp + 456#64))) ∧
    r .x11 = (M0.getMem (V.sp + 496#64) ^^^ M0.getMem (V.sp + 480#64) ^^^ M0.getMem (V.sp + 472#64)) ∧
    r .x12 = (M0.getMem (V.sp + 560#64) ^^^ M0.getMem (V.sp + 32#64) ^^^
      (M0.getMem (V.sp + 552#64) ^^^ M0.getMem (V.sp + 464#64))) ∧
    r .x13 = (M0.getMem (V.sp + 512#64) ^^^ M0.getMem (V.sp + 504#64) ^^^ M0.getMem (V.sp + 488#64))

set_option linter.unusedSimpArgs false in
-- one `simp` of the weights' and copies' words for every case of a table
set_option maxHeartbeats 700000 in
-- one executor run: 55 instructions, 13 stores read back through
set_option rv_sym.heap true in
/-- **Labels 1093 to 1146**: the last weight's partial sums, the first thirteen kappa slots. -/
theorem y1a (V : Ent) (L : GenF.Verifier.Keccak.VerifyLayer.Link) (need : Nat) (r : Reg → Word)
    (M : MachineState) (hO : Ok V L need) (hC : C1093 V r M)
    (hk : ∀ r' M', Y2295 V r' M' → At V 2295 r' M') : At V 2186 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, hB, hTr, hPr, hPC, hSm, hMu, h20, hEL, hcp, s40, s48, s60,
    s50, s58, s238⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hMu' := hMu
  obtain ⟨⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩, s38⟩ := hMu'
  obtain ⟨-, b, rfl, hba, hbs⟩ :
      0 < 256 ∧ ∃ b : Hole, bM = [b] ∧ b.addr = mptr.toNat ∧ b.size = alignSize 256 :=
    hbuf.resolve_left fun h => by simp at h
  have hob := own_block hO hB.2.2.2.2.2 (b := b) (by simp)
  have hal2 := Drop.VecVecForm.le_alignSize 256
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have h38 : M.getMem (V.sp + 56#64) = mptr := s38
  have hmb : 0x20000000 ≤ mptr.toNat ∧ mptr.toNat + 256 ≤ 0x78000000 := by omega
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [2295] with [hL, h38]
  simp only [h38]
  have m0 : M.getMem (mptr + 0#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 0 0)).1 :=
    (mu_rd hEL (k := 0) (by decide) (by rw [weights_length]; decide)).1
  have m8 : M.getMem (mptr + 8#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 0 0)).2 :=
    (mu_rd hEL (k := 0) (by decide) (by rw [weights_length]; decide)).2
  have m16 : M.getMem (mptr + 16#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 1 0)).1 :=
    (mu_rd hEL (k := 1) (by decide) (by rw [weights_length]; decide)).1
  have m24 : M.getMem (mptr + 24#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 1 0)).2 :=
    (mu_rd hEL (k := 1) (by decide) (by rw [weights_length]; decide)).2
  have m32 : M.getMem (mptr + 32#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 2 0)).1 :=
    (mu_rd hEL (k := 2) (by decide) (by rw [weights_length]; decide)).1
  have m40 : M.getMem (mptr + 40#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 2 0)).2 :=
    (mu_rd hEL (k := 2) (by decide) (by rw [weights_length]; decide)).2
  have m48 : M.getMem (mptr + 48#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 3 0)).1 :=
    (mu_rd hEL (k := 3) (by decide) (by rw [weights_length]; decide)).1
  have m56 : M.getMem (mptr + 56#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 3 0)).2 :=
    (mu_rd hEL (k := 3) (by decide) (by rw [weights_length]; decide)).2
  have m64 : M.getMem (mptr + 64#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 4 0)).1 :=
    (mu_rd hEL (k := 4) (by decide) (by rw [weights_length]; decide)).1
  have m72 : M.getMem (mptr + 72#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 4 0)).2 :=
    (mu_rd hEL (k := 4) (by decide) (by rw [weights_length]; decide)).2
  have m80 : M.getMem (mptr + 80#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 5 0)).1 :=
    (mu_rd hEL (k := 5) (by decide) (by rw [weights_length]; decide)).1
  have m88 : M.getMem (mptr + 88#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 5 0)).2 :=
    (mu_rd hEL (k := 5) (by decide) (by rw [weights_length]; decide)).2
  have m96 : M.getMem (mptr + 96#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 6 0)).1 :=
    (mu_rd hEL (k := 6) (by decide) (by rw [weights_length]; decide)).1
  have m104 : M.getMem (mptr + 104#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 6 0)).2 :=
    (mu_rd hEL (k := 6) (by decide) (by rw [weights_length]; decide)).2
  have m112 : M.getMem (mptr + 112#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 7 0)).1 :=
    (mu_rd hEL (k := 7) (by decide) (by rw [weights_length]; decide)).1
  have m120 : M.getMem (mptr + 120#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 7 0)).2 :=
    (mu_rd hEL (k := 7) (by decide) (by rw [weights_length]; decide)).2
  have m128 : M.getMem (mptr + 128#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 8 0)).1 :=
    (mu_rd hEL (k := 8) (by decide) (by rw [weights_length]; decide)).1
  have m136 : M.getMem (mptr + 136#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 8 0)).2 :=
    (mu_rd hEL (k := 8) (by decide) (by rw [weights_length]; decide)).2
  have m144 : M.getMem (mptr + 144#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 9 0)).1 :=
    (mu_rd hEL (k := 9) (by decide) (by rw [weights_length]; decide)).1
  have m152 : M.getMem (mptr + 152#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 9 0)).2 :=
    (mu_rd hEL (k := 9) (by decide) (by rw [weights_length]; decide)).2
  have m160 : M.getMem (mptr + 160#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 10 0)).1 :=
    (mu_rd hEL (k := 10) (by decide) (by rw [weights_length]; decide)).1
  have m168 : M.getMem (mptr + 168#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 10 0)).2 :=
    (mu_rd hEL (k := 10) (by decide) (by rw [weights_length]; decide)).2
  have m176 : M.getMem (mptr + 176#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 11 0)).1 :=
    (mu_rd hEL (k := 11) (by decide) (by rw [weights_length]; decide)).1
  have m184 : M.getMem (mptr + 184#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 11 0)).2 :=
    (mu_rd hEL (k := 11) (by decide) (by rw [weights_length]; decide)).2
  have m192 : M.getMem (mptr + 192#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 12 0)).1 :=
    (mu_rd hEL (k := 12) (by decide) (by rw [weights_length]; decide)).1
  have m200 : M.getMem (mptr + 200#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 12 0)).2 :=
    (mu_rd hEL (k := 12) (by decide) (by rw [weights_length]; decide)).2
  have m208 : M.getMem (mptr + 208#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 13 0)).1 :=
    (mu_rd hEL (k := 13) (by decide) (by rw [weights_length]; decide)).1
  have m216 : M.getMem (mptr + 216#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 13 0)).2 :=
    (mu_rd hEL (k := 13) (by decide) (by rw [weights_length]; decide)).2
  have m224 : M.getMem (mptr + 224#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 14 0)).1 :=
    (mu_rd hEL (k := 14) (by decide) (by rw [weights_length]; decide)).1
  have m232 : M.getMem (mptr + 232#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 14 0)).2 :=
    (mu_rd hEL (k := 14) (by decide) (by rw [weights_length]; decide)).2
  refine hk _ _ ⟨product, t1, pcap, pptr, bP, s, t2, mptr, b, M, ⟨rfl, hB.2⟩, hTr, hPr, hPC, hSm, hMu, hba, hbs,
    hEL, hcp, s40, s48, s60, s50, s58, s238, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ⟨m224, m232⟩, m200, rfl, rfl, rfl,
    rfl⟩
  · rv_frameTH
  · simp only [MachineState.code_setMem]
  · intro x hx
    simp only [kappaFirst, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Ent.sl, wLimb, ite_true, Bool.false_eq_true, ite_false]
      simp (disch := (refine add_ne_add ?_; decide)) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
      simp only [m0, m8, m16, m24, m32, m40, m48, m56, m64, m72, m80, m88, m96, m104, m112, m120, m128, m136, m144,
          m152, m160, m168, m176, m184, m192, m200, m208, m216, m224, m232]
  · simp only [Ent.sl]
    simp (disch := (refine add_ne_add ?_; decide)) only [MachineState.getMem_setMem_ne]
  · simp only [Ent.sl]
    simp (disch := (refine add_ne_add ?_; decide)) only [MachineState.getMem_setMem_ne]
  · simp only [Ent.sl]
    simp (disch := (refine add_ne_add ?_; decide)) only [MachineState.getMem_setMem_ne]
    exact s238


set_option linter.unusedSimpArgs false in
-- one `simp` of the weights' and copies' words for every case of a table
set_option maxHeartbeats 750000 in
-- one executor run: 37 instructions, 12 stores, then 25 words read through them
set_option rv_sym.heap true in
/-- **Labels 1147 to 1183**: the other kappa slots, the last weight stored, `poly_eval`'s arguments. -/
theorem y1b (hTK : TrKeepT) (V : Ent) (L : GenF.Verifier.Keccak.VerifyLayer.Link) (need : Nat) (r : Reg → Word)
    (M : MachineState) (hO : Ok V L need) (hC : Y2295 V r M)
    (hk : ∀ r' M', Y2367 V r' M' → At V 2367 r' M') : At V 2295 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, b, M0, hB, hTr, hPr, hPC, hSm, hMu, hba, hbs, hEL, hcp, s40,
    s48, s60, s50, s58, s238, hF, hc, hKS, h208, h210, h238, h2, h14, h820, h22, h10, h11, h12, h13⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after (hc.trans hB.2.2.2.2.1)
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hob := own_block hO hB.2.2.2.2.2 (b := b) (by simp)
  have hal2 := Drop.VecVecForm.le_alignSize 256
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hmb : 0x20000000 ≤ mptr.toNat ∧ mptr.toNat + 256 ≤ 0x78000000 := by omega
  obtain ⟨⟨s30, s28, -, -, -, -, -⟩, -⟩ := id hMu
  have hR := And.intro h2 h14
  unfold At
  rv_introT hR
  rv_symTH hp stop [2367] with [hL]
  have hmuF : ∀ c, c < 240 → M.getMem (mptr + BitVec.ofNat 64 c) = M0.getMem (mptr + BitVec.ofNat 64 c) :=
    fun c hc => hF _ fun hw => by
      have hmn := mptr.isLt
      simp only [WY, BitVec.toNat_add, BitVec.toNat_ofNat] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hslF : ∀ off, off + 8 ≤ 0x198 →
      M.getMem (V.sp + BitVec.ofNat 64 off) = M0.getMem (V.sp + BitVec.ofNat 64 off) :=
    fun off ho => hF _ fun hw => by
      have t : (V.sp + BitVec.ofNat 64 off).toNat = _ := sl_toNat hO (off := off) (by omega)
      simp only [WY] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have c544 : M0.getMem (V.sp + 544#64) = (Model.limbs ((Model.instancePowersRust s).getD 1 0)).2 :=
    hcp (544, 1, true) (by decide)
  have c560 : M0.getMem (V.sp + 560#64) = (Model.limbs ((Model.instancePowersRust s).getD 1 0)).1 :=
    hcp (560, 1, false) (by decide)
  have c536 : M0.getMem (V.sp + 536#64) = (Model.limbs ((Model.instancePowersRust s).getD 2 0)).2 :=
    hcp (536, 2, true) (by decide)
  have c552 : M0.getMem (V.sp + 552#64) = (Model.limbs ((Model.instancePowersRust s).getD 2 0)).1 :=
    hcp (552, 2, false) (by decide)
  have c456 : M0.getMem (V.sp + 456#64) = (Model.limbs ((Model.instancePowersRust s).getD 4 0)).2 :=
    hcp (456, 4, true) (by decide)
  have c464 : M0.getMem (V.sp + 464#64) = (Model.limbs ((Model.instancePowersRust s).getD 4 0)).1 :=
    hcp (464, 4, false) (by decide)
  have c496 : M0.getMem (V.sp + 496#64) = (Model.limbs ((Model.instancePowersRust s).getD 9 0)).2 :=
    hcp (496, 9, true) (by decide)
  have c512 : M0.getMem (V.sp + 512#64) = (Model.limbs ((Model.instancePowersRust s).getD 9 0)).1 :=
    hcp (512, 9, false) (by decide)
  have c480 : M0.getMem (V.sp + 480#64) = (Model.limbs ((Model.instancePowersRust s).getD 11 0)).2 :=
    hcp (480, 11, true) (by decide)
  have c504 : M0.getMem (V.sp + 504#64) = (Model.limbs ((Model.instancePowersRust s).getD 11 0)).1 :=
    hcp (504, 11, false) (by decide)
  have c472 : M0.getMem (V.sp + 472#64) = (Model.limbs ((Model.instancePowersRust s).getD 15 0)).2 :=
    hcp (472, 15, true) (by decide)
  have c488 : M0.getMem (V.sp + 488#64) = (Model.limbs ((Model.instancePowersRust s).getD 15 0)).1 :=
    hcp (488, 15, false) (by decide)
  have c520 : M0.getMem (V.sp + 520#64) = (Model.limbs ((Model.instancePowersRust s).getD 16 0)).2 :=
    hcp (520, 16, true) (by decide)
  have c528 : M0.getMem (V.sp + 528#64) = (Model.limbs ((Model.instancePowersRust s).getD 16 0)).1 :=
    hcp (528, 16, false) (by decide)
  have c24 : M0.getMem (V.sp + 24#64) = (Model.limbs ((Model.instancePowersRust s).getD 23 0)).2 :=
    hcp (24, 23, true) (by decide)
  have c32 : M0.getMem (V.sp + 32#64) = (Model.limbs ((Model.instancePowersRust s).getD 23 0)).1 :=
    hcp (32, 23, false) (by decide)
  have hm00 : M.getMem mptr = (Model.limbs ((Model.instanceWeightsRust s).getD 0 0)).1 := by
    have := (hmuF 0 (by decide)).trans (mu_rd hEL (k := 0) (by decide) (by rw [weights_length]; decide)).1
    simpa using this
  have m0 : M.getMem (mptr + 0#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 0 0)).1 :=
    (hmuF 0 (by decide)).trans (mu_rd hEL (k := 0) (by decide) (by rw [weights_length]; decide)).1
  have m8 : M.getMem (mptr + 8#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 0 0)).2 :=
    (hmuF 8 (by decide)).trans (mu_rd hEL (k := 0) (by decide) (by rw [weights_length]; decide)).2
  have m16 : M.getMem (mptr + 16#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 1 0)).1 :=
    (hmuF 16 (by decide)).trans (mu_rd hEL (k := 1) (by decide) (by rw [weights_length]; decide)).1
  have m24 : M.getMem (mptr + 24#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 1 0)).2 :=
    (hmuF 24 (by decide)).trans (mu_rd hEL (k := 1) (by decide) (by rw [weights_length]; decide)).2
  have m32 : M.getMem (mptr + 32#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 2 0)).1 :=
    (hmuF 32 (by decide)).trans (mu_rd hEL (k := 2) (by decide) (by rw [weights_length]; decide)).1
  have m40 : M.getMem (mptr + 40#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 2 0)).2 :=
    (hmuF 40 (by decide)).trans (mu_rd hEL (k := 2) (by decide) (by rw [weights_length]; decide)).2
  have m48 : M.getMem (mptr + 48#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 3 0)).1 :=
    (hmuF 48 (by decide)).trans (mu_rd hEL (k := 3) (by decide) (by rw [weights_length]; decide)).1
  have m56 : M.getMem (mptr + 56#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 3 0)).2 :=
    (hmuF 56 (by decide)).trans (mu_rd hEL (k := 3) (by decide) (by rw [weights_length]; decide)).2
  have m64 : M.getMem (mptr + 64#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 4 0)).1 :=
    (hmuF 64 (by decide)).trans (mu_rd hEL (k := 4) (by decide) (by rw [weights_length]; decide)).1
  have m72 : M.getMem (mptr + 72#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 4 0)).2 :=
    (hmuF 72 (by decide)).trans (mu_rd hEL (k := 4) (by decide) (by rw [weights_length]; decide)).2
  have m80 : M.getMem (mptr + 80#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 5 0)).1 :=
    (hmuF 80 (by decide)).trans (mu_rd hEL (k := 5) (by decide) (by rw [weights_length]; decide)).1
  have m88 : M.getMem (mptr + 88#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 5 0)).2 :=
    (hmuF 88 (by decide)).trans (mu_rd hEL (k := 5) (by decide) (by rw [weights_length]; decide)).2
  have m96 : M.getMem (mptr + 96#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 6 0)).1 :=
    (hmuF 96 (by decide)).trans (mu_rd hEL (k := 6) (by decide) (by rw [weights_length]; decide)).1
  have m104 : M.getMem (mptr + 104#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 6 0)).2 :=
    (hmuF 104 (by decide)).trans (mu_rd hEL (k := 6) (by decide) (by rw [weights_length]; decide)).2
  have m112 : M.getMem (mptr + 112#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 7 0)).1 :=
    (hmuF 112 (by decide)).trans (mu_rd hEL (k := 7) (by decide) (by rw [weights_length]; decide)).1
  have m120 : M.getMem (mptr + 120#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 7 0)).2 :=
    (hmuF 120 (by decide)).trans (mu_rd hEL (k := 7) (by decide) (by rw [weights_length]; decide)).2
  have m128 : M.getMem (mptr + 128#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 8 0)).1 :=
    (hmuF 128 (by decide)).trans (mu_rd hEL (k := 8) (by decide) (by rw [weights_length]; decide)).1
  have m136 : M.getMem (mptr + 136#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 8 0)).2 :=
    (hmuF 136 (by decide)).trans (mu_rd hEL (k := 8) (by decide) (by rw [weights_length]; decide)).2
  have m144 : M.getMem (mptr + 144#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 9 0)).1 :=
    (hmuF 144 (by decide)).trans (mu_rd hEL (k := 9) (by decide) (by rw [weights_length]; decide)).1
  have m152 : M.getMem (mptr + 152#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 9 0)).2 :=
    (hmuF 152 (by decide)).trans (mu_rd hEL (k := 9) (by decide) (by rw [weights_length]; decide)).2
  have m160 : M.getMem (mptr + 160#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 10 0)).1 :=
    (hmuF 160 (by decide)).trans (mu_rd hEL (k := 10) (by decide) (by rw [weights_length]; decide)).1
  have m168 : M.getMem (mptr + 168#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 10 0)).2 :=
    (hmuF 168 (by decide)).trans (mu_rd hEL (k := 10) (by decide) (by rw [weights_length]; decide)).2
  have m176 : M.getMem (mptr + 176#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 11 0)).1 :=
    (hmuF 176 (by decide)).trans (mu_rd hEL (k := 11) (by decide) (by rw [weights_length]; decide)).1
  have m184 : M.getMem (mptr + 184#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 11 0)).2 :=
    (hmuF 184 (by decide)).trans (mu_rd hEL (k := 11) (by decide) (by rw [weights_length]; decide)).2
  have m192 : M.getMem (mptr + 192#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 12 0)).1 :=
    (hmuF 192 (by decide)).trans (mu_rd hEL (k := 12) (by decide) (by rw [weights_length]; decide)).1
  have m200 : M.getMem (mptr + 200#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 12 0)).2 :=
    (hmuF 200 (by decide)).trans (mu_rd hEL (k := 12) (by decide) (by rw [weights_length]; decide)).2
  have m208 : M.getMem (mptr + 208#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 13 0)).1 :=
    (hmuF 208 (by decide)).trans (mu_rd hEL (k := 13) (by decide) (by rw [weights_length]; decide)).1
  have m216 : M.getMem (mptr + 216#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 13 0)).2 :=
    (hmuF 216 (by decide)).trans (mu_rd hEL (k := 13) (by decide) (by rw [weights_length]; decide)).2
  have m224 : M.getMem (mptr + 224#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 14 0)).1 :=
    (hmuF 224 (by decide)).trans (mu_rd hEL (k := 14) (by decide) (by rw [weights_length]; decide)).1
  have m232 : M.getMem (mptr + 232#64) = (Model.limbs ((Model.instanceWeightsRust s).getD 14 0)).2 :=
    (hmuF 232 (by decide)).trans (mu_rd hEL (k := 14) (by decide) (by rw [weights_length]; decide)).2
  have tq : ∀ c, c < 0x4e0 → (V.sp + BitVec.ofNat 64 c).toNat = _ := fun c hc => sl_toNat hO hc
  have e240 : (mptr + 240#64).toNat = mptr.toNat + 240 := by rw [BitVec.toNat_add]; simp; omega
  have e248 : (mptr + 248#64).toNat = mptr.toNat + 248 := by rw [BitVec.toNat_add]; simp; omega
  have hMa : ∀ c, c < 0x4e0 → V.sp + BitVec.ofNat 64 c ≠ mptr + 240#64 := fun c hc e => by
    have t := tq c hc; rw [e, e240] at t; omega
  have hMb : ∀ c, c < 0x4e0 → V.sp + BitVec.ofNat 64 c ≠ mptr + 248#64 := fun c hc e => by
    have t := tq c hc; rw [e, e248] at t; omega
  have hMc : mptr + 240#64 ≠ mptr + 248#64 := add_ne_add (by decide)
  have h528 : M.getMem (V.sp + 528#64) = M0.getMem (V.sp + 528#64) := h210
  have h520 : M.getMem (V.sp + 520#64) = M0.getMem (V.sp + 520#64) := h208
  refine hk _ _ (y_mk hTK hO hB hTr hPr hPC hSm hMu hba hbs hEL ?_ ?_ ?_ ?_ ?_ ?_ s40 s48 s60 s50 s58 rfl ?_ ?_ ?_)
  · exact fun a ha => ((show FrameW (WY V mptr) M _ by rv_frameTH) a ha).trans (hF a ha)
  · simp only [MachineState.code_setMem]; exact hc
  · simp (disch := w2_disch) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
    rw [h528, h12, h13]
    w15_tac
  · simp (disch := w2_disch) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
    rw [h520, h10, h11]
    w15_tac
  · intro x hx
    by_cases hf : x ∈ kappaFirst
    · rw [← hKS x hf]
      simp only [kappaSlots1185, kappaFirst, List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [Ent.sl]
        simp (disch := w2_disch) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
    · simp only [kappaSlots1185, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd (by decide) hf
        | (simp only [Ent.sl, wLimb, ite_true, Bool.false_eq_true, ite_false]
           simp (disch := w2_disch) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
           simp only [m0, m8, m16, m24, m32, m40, m48, m56, m64, m72, m80, m88, m96, m104, m112, m120, m128, m136,
               m144, m152, m160, m168, m176, m184, m192, m200, m208, m216, m224, m232, hm00])
  · intro x hx
    simp only [kappaRegs1185, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h820.1
    · simp only [Tactic.rf, wLimb, ite_true, Bool.false_eq_true, ite_false]; exact m32
    · simp only [Tactic.rf, wLimb, ite_true, Bool.false_eq_true, ite_false]; exact m16
    · simp only [Tactic.rf, wLimb, ite_true, Bool.false_eq_true, ite_false]; exact m48
    · exact h820.2
    · simp only [Tactic.rf, wLimb, ite_true, Bool.false_eq_true, ite_false]
      rw [h528, h12, h13]
      w15_tac
    · exact h22
    · simp only [Tactic.rf, wLimb, ite_true, Bool.false_eq_true, ite_false]; exact m56
    · simp only [Tactic.rf, wLimb, ite_true, Bool.false_eq_true, ite_false]
      rw [h520, h10, h11]
      w15_tac
  · show M.getMem (V.sp + 88#64) = pptr
    rw [hslF 88 (by decide)]; exact s58
  · exact h238
  · exact ⟨(hslF 48 (by decide)).trans s30, (hslF 40 (by decide)).trans s28⟩

/-- **V-Y** (`GY`, labels 1093 to 1184), from T's announced `TranscriptAtH.keep`. -/
theorem gY_of (hTK : TrKeepT) : GY := fun V L need r M hO hC hk =>
  y1a V L need r M hO hC fun r' M' h => y1b hTK V L need r' M' hO h fun r'' M'' h' =>
    y2 hTK V L need r'' M'' hO h' hk

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gY_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gY_of

