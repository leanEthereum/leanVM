/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PA

  **V-A of `verify_layer`** (`GA`, labels 0 to 73 and 333 to 336): the prologue (the thirteen callee-saved registers,
  `depth` and `log_steps` spilled), `product = next_scalars(47)?`, the `checked` byte, `mu.len ≥ 2`, the masks
  copied from the static data; to the projected loop at `c = 0` (74), to `grind_check(3)` unchecked (549), or
  `next_scalars`' `Err` forwarded into the result's slot and the epilogue (1572). Cut in three: the prologue (labels
  0 to 19, to `P20`), the call (20 to 23, to `A24ok` or `A24err`), and the two continuations. The transcript is kept
  by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main definitions

  * `P20`, `A24ok`, `A24err`

  ## Main results

  * `a0`, `a1`, `a2err`, `a2ok`, `gA_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PR
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PEpi
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PE1
import Rv64mcFaithful.ProofF.BytecodeNew.Front.Pro

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- **The prologue's registers and slots**: the claim in `x19`, `step` in `x21`, the transcript in `x9`, the result
in `x8`, `depth` at `0x208`, `log_steps` at `0x200`. -/
def PRegs (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x19 = V.ca ∧ r .x21 = BitVec.ofNat 64 V.step ∧ r .x9 = V.tr ∧ r .x8 = V.res ∧
    M.getMem (V.sl 0x208) = BitVec.ofNat 64 V.shape.depth ∧ M.getMem (V.sl 0x200) = BitVec.ofNat 64 V.shape.logSteps

/-- **Label 20, the prologue done**: nothing allocated, the transcript at the entry's state, the transcript in
`x11`. -/
def P20 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  Base V [] 0 r M ∧ Tr V [] V.t M ∧ PRegs V r M ∧ r .x11 = V.tr

/-- **Label 24, `next_scalars(47)`'s `Ok`**: its vector at the scratch slot `0x2b0` (block `bP`), the transcript at
`t1`. -/
def A24ok (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 bP, (Model.TM.nextScalars 47).run V.t = some (product, t1) ∧ Base V bP (nsD 47) r M ∧
    Tr V bP t1 M ∧ EVecAtH M (V.sl 0x2b0) (product.map Model.limbs) bP ∧ PRegs V r M

/-- **Label 24, `next_scalars(47)`'s `Err`**: the niche in the scratch slot, nothing allocated, no panic. -/
def A24err (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  (Model.TM.nextScalars 47).run V.t = none ∧ ¬ nextScalarsFail 47 V.t ∧ Base V [] 0 r M ∧
    M.getMem (V.sl 0x2b0) = 0xffffffffffffffff#64 ∧ PRegs V r M

set_option rv_sym.heap true in
/-- **The prologue** (labels 0 to 19). -/
theorem a0 (hTK : TrKeepT) : ∀ V L need, Ok V L need → (∀ r M, P20 V r M → At V 40 r M) →
    At V 0 V.regs V.m := by
  intro V L need hO hk
  have hp := hO.hp
  have hW : WindowsH V.env V.top V.m := hO.pre.2
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have h2 : V.regs .x2 = V.top := hO.sp0
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [40]
  obtain ⟨h12, h13, h14, -⟩ := hO.vl.2.2.2.2.2
  have hT0 : TranscriptAtH V.env V.m V.tr V.t V.bs := hO.vl.2.2.1.2.1.1
  obtain ⟨g, hat, -, hhi⟩ := hO.pre.1.2.2.2.1.2
  have hsl := hO.pre.2.stackLimit_ge
  have eS : ∀ off, V.sl off = V.top + BitVec.ofNat 64 (18446744073709550368 + off) := fun off => by
    simp only [Ent.sl, Ent.sp, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have tW : ∀ c : Nat, 18446744073709550368 ≤ c → c < 2 ^ 64 →
      V.env.stackLimit.toNat ≤ (V.top + BitVec.ofNat 64 c).toNat ∧ (V.top + BitVec.ofNat 64 c).toNat < V.top.toNat :=
    fun c h1 h2 => by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]; omega
  generalize hM0 : ((((((((((((((V.m.setMem (V.top + 18446744073709551608#64) (V.regs .x1)).setMem
      (V.top + 18446744073709551600#64) (V.regs .x8)).setMem (V.top + 18446744073709551592#64) (V.regs .x9)).setMem
      (V.top + 18446744073709551584#64) (V.regs .x18)).setMem (V.top + 18446744073709551576#64) (V.regs .x19)).setMem
      (V.top + 18446744073709551568#64) (V.regs .x20)).setMem (V.top + 18446744073709551560#64) (V.regs .x21)).setMem
      (V.top + 18446744073709551552#64) (V.regs .x22)).setMem (V.top + 18446744073709551544#64) (V.regs .x23)).setMem
      (V.top + 18446744073709551536#64) (V.regs .x24)).setMem (V.top + 18446744073709551528#64) (V.regs .x25)).setMem
      (V.top + 18446744073709551520#64) (V.regs .x26)).setMem (V.top + 18446744073709551512#64) (V.regs .x27)).setMem
      (V.top + 18446744073709550888#64) (V.regs .x13)).setMem (V.top + 18446744073709550880#64) (V.regs .x12) = M0
    at *
  have hF : FrameW (fun a : Word => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) V.m M0 := by
    rw [← hM0]
    repeat' refine FrameW.setMem ?_ (tW _ (by norm_num) (by norm_num))
    exact FrameW.refl _ _
  have hK : KeepHi V V.m M0 := hF
  have hS0 : V.env.Static M0 := static_keep hO.pre.1.2.2.1 hK
  have hsv : Saved V M0 := fun k hk => by
    simp only [savedRegs, List.length_cons, List.length_nil] at hk
    rw [← hM0, eS]
    interval_cases k <;>
      simp (disch := decide) only [savedRegs, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceMul,
        Nat.reduceSub, Nat.reduceAdd, BytecodeNew.Front.getMem_setMem_off, MachineState.getMem_setMem_eq]
  have hH : Heap V [] 0 M0 := ⟨⟨g, Drop.VecVecForm.allocAt_above hat hK.low, by simpa using hhi⟩, List.nodup_nil,
    by simp, fun b hb a ha => hK a fun h => by have := hO.blk hb; simp only [Hole.Mem, Hole.stop] at ha this; omega⟩
  refine hk _ _ ⟨⟨Tactic.rf_get_x2 .., hsv, hF.mono fun a h => Or.inl ⟨h.1, by rw [hO.sp0]; exact h.2⟩, hS0,
    by rw [← hM0]; simp only [MachineState.code_setMem], hH⟩, tr_keep hTK hO ⟨hT0, rfl⟩ hK,
    ⟨Tactic.rf_get_x19 .., (Tactic.rf_get_x21 ..).trans h14, Tactic.rf_get_x9 .., Tactic.rf_get_x8 .., ?_, ?_⟩,
    Tactic.rf_get_x11 ..⟩
  · rw [← hM0, eS]
    simp (disch := decide) only [Nat.reduceAdd, BytecodeNew.Front.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact h13
  · rw [← hM0, eS]
    simp (disch := decide) only [Nat.reduceAdd, MachineState.getMem_setMem_eq]
    exact h12


/-- **Label 24 from `next_scalars(47)`'s return**: `P20`'s facts at `M`, the callee's frame, heap post and Model
post. -/
theorem a1_post {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {r r' : Reg → Word} {M m1 : MachineState} (hB : Base V [] 0 r M) (hTr : Tr V [] V.t M) (hP : PRegs V r M)
    (hF : FrameW (CallW V V.live 24 M) M m1) (hS : V.env.Static m1) (hc : m1.code = M.code)
    {h' : LHeap} {live' : List Hole} (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel V.live [] (V.τ + 0) (collectP 47) live')
    (hm : match (Model.TM.nextScalars 47).run V.t with
      | some (vs, t') => ∃ bufs, live'.Perm (bufs ++ V.live) ∧ (∀ b ∈ bufs, b ∉ V.live) ∧
          ResultVecEAt m1 (V.sl 0x2b0) (some (vs.map Model.limbs)) bufs ∧
          m1.getMem (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap 47) ∧
          TranscriptAtH V.env m1 V.tr t' V.bs ∧
          proofAddr m1 V.tr = proofAddr M V.tr
      | none => live'.Perm V.live ∧ ResultVecEAt m1 (V.sl 0x2b0) none [] ∧
          m1.getMem (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧ ¬ nextScalarsFail 47 V.t)
    (h2 : r' .x2 = V.sp) (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21) (h9 : r' .x9 = r .x9)
    (h8 : r' .x8 = r .x8) : (A24ok V r' m1 ∨ A24err V r' m1) := by
  have hH := hB.2.2.2.2.2
  have hlvb : ∀ d ∈ V.live, d.addr + d.size ≤ 0x78000000 := fun d hd => (live_block hO hH hd).2.1
  obtain ⟨hsk1, hbk1, hOW, hOL⟩ := callW_facts hO hlvb (by decide) hF
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk1 _ (by omega) (by omega)]; exact hB.2.1 k hk
  obtain ⟨p19, p21, p9, p8, p208, p200⟩ := hP
  have hP' : PRegs V r' m1 := ⟨h19.trans p19, h21.trans p21, h9.trans p9, h8.trans p8,
    (hsk1 _ (by decide) (.inl (by decide))).trans p208, (hsk1 _ (by decide) (.inl (by decide))).trans p200⟩
  split at hm
  · rename_i vs t' hrun
    obtain ⟨bufs, hp, hfrs, hev, -, hT, hq⟩ := hm
    left
    exact ⟨vs, t', bufs, hrun, base_call hO hB (regs := fun _ => V.sp) rfl hA' hr hp hfrs hF hOW hOL hsv hS hc h2,
      ⟨hT, hq.trans hTr.2⟩, hev, hP'⟩
  · rename_i hrun
    obtain ⟨hp, ⟨-, htag⟩, -, hnf⟩ := hm
    right
    have hr0 : PostRel ([] ++ V.live) [] (V.τ + 0) 0 live' :=
      ⟨fun b hb _ => hp.mem_iff.2 hb, fun b hb hbl => absurd (hp.mem_iff.1 hb) hbl⟩
    have hB' := base_call (bufs := []) (D := 0) hO hB (regs := fun _ => V.sp) rfl hA' hr0 (by simpa using hp)
      (by simp) hF hOW hOL hsv hS hc h2
    simp only [List.append_nil, Nat.add_zero] at hB'
    exact ⟨hrun, hnf, hB', by simpa [GenF.Layouts.ResultVecE.tagOffset] using htag, hP'⟩

set_option rv_sym.heap true in
/-- **The call** (labels 20 to 23): `next_scalars(47)`; to its return, `Ok` or `Err`. -/
theorem a1 : ∀ V L need r M, Ok V L need → P20 V r M →
    (∀ r' M', A24ok V r' M' ∨ A24err V r' M' → At V 48 r' M') → At V 40 r M := by
  intro V L need r M hO ⟨hB, hTr, hP, h11⟩ hk
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nN, hNS, hnN⟩ := hO.callees.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkN : V.env.stackLimit.toNat + nN ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := id hB.2.2.2.2.2
  have hts : True → TranscSlotPre V.env V.live V.bs V.sp V.tr (V.sl 0x2b0) 24 V.t M := fun _ =>
    tslot_pre hO hTr (fun b hb => hb) (by decide) (by decide) (by decide)
  have hR := And.intro hB.1 h11
  unfold At
  rv_introT hR
  rv_symTH hp stop [48] with [hL, hnN] using [hNS V.t V.bs V.live [] (V.τ + 0)]
  · exact hB.2.2.2.1
  · exact (hts trivial).1
  · exact (hts trivial).2.1.1
  · exact (hts trivial).2.1.2.1
  · exact (hts trivial).2.1.2.2.1
  · exact (hts trivial).2.1.2.2.2
  · exact (hts trivial).2.2.1
  · exact (hts trivial).2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.2
  · exact ⟨g, hat, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    refine hO.hstop fr st r' m' ⟨h10, ?_⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (47#64 : Word).toNat = 47 from rfl] at hs
    rcases hs with hr | hf
    · left; intro hroom; apply hr
      unfold Room at hroom ⊢
      have : nsP 47 ≤ vlPR V.regs V.m := by unfold vlPR vlP; omega
      simp only [nsP] at this; omega
    · exact .inr (.inl hf)
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [show (47#64 : Word).toNat = 47 from rfl] at hm
    have hF : FrameW (CallW V V.live 24 M) M m1 := fun a ha => hret1_14 a fun hw => ha (by
      simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
      exact hw)
    exact hk _ _ (a1_post hO hB hTr hP hF hret1_15 hret1_17 hA' hr hm (Tactic.rf_get_x2 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x8 ..))


set_option rv_sym.heap true in
/-- **`next_scalars(47)`'s `Err` forwarded** (labels 24 to 28, 333 to 336): the error into the result's slot; to the
epilogue. -/
theorem a2err : ∀ V L need r M, Ok V L need → A24err V r M →
    (∀ r' M', C1572 V r' M' → At V 3144 r' M') → At V 48 r M := by
  intro V L need r M hO ⟨hrun, hnf, hB, s2b0, ⟨_, _, _, h8, _, _⟩⟩ hk
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  obtain ⟨w0, w8, w16, a0, a8, a16⟩ := res3_win hO
  have s2b0' : M.getMem (V.sp + 688#64) = 0xffffffffffffffff#64 := s2b0
  have hR := And.intro hB.1 h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [3144, 58]
  · exact w0
  · exact hW.noCodeAt_of_code rfl w0 (by decide)
  · exact w8
  · exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) w8 (by decide)
  · exact w16
  · exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) w16 (by decide)
  · obtain ⟨hB3, hres3, -⟩ := errSlot3_facts hO hB (a := 18446744073709551615#64) (b := M.getMem (V.sp + 696#64))
      (c := M.getMem (V.sp + 704#64)) (r' := fun _ => V.sp) rfl
    exact hk _ _ (c1572_of_err ⟨vl_none_ns hrun, not_vlFail_ns hrun hnf, ⟨Tactic.rf_get_x2 .., hB3.2⟩, hres3⟩)
  · exact absurd s2b0' hc


/-- A store into the frame, after others. -/
theorem KeepHi.setm {V : Ent} {M X : MachineState} {a v : Word} (h : KeepHi V M X)
    (h1 : V.env.stackLimit.toNat ≤ a.toNat) (h2 : a.toNat < V.top.toNat) : KeepHi V M (X.setMem a v) :=
  h.trans (KeepHi.store h1 h2)

/-- `Base` for a larger charge. -/
theorem base_mono {V : Ent} {bs : List Hole} {s s' : Nat} {r : Reg → Word} {M : MachineState}
    (h : Base V bs s r M) (hs : s ≤ s') : Base V bs s' r M := by
  obtain ⟨h2, hsv, hfr, hst, hc, ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩⟩ := h
  exact ⟨h2, hsv, hfr, hst, hc, ⟨⟨g, hat, by omega⟩, hnd, fun b hb => ⟨(hbs b hb).1, by have := (hbs b hb).2; omega⟩,
    hlv⟩⟩

/-- **`whenChecked` skips** on an unchecked transcript. -/
theorem whenChecked_skip {t : Model.TState} (h : t.checked = false) (x : Model.TM Unit) :
    (Model.TM.whenChecked x).run t = some ((), t) := by
  change (if t.checked = true then x else pure ()) t = _
  simp [h]; rfl

/-- `mu`'s length word, read through the claim's header. -/
theorem mu_len {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState} (hB : Base V bs spent r M) :
    M.getMem (V.ca + 16#64) = 16#64 := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -, -⟩, hva⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, hmv, -, -, -⟩ := hkc
  obtain ⟨-, -, -, -, -, hml, -⟩ := evec_elems hmv
  simp only [List.length_map, GenF.Layouts.KeccakClaim.mu, GenF.Layouts.Vec.len, BitVec.add_assoc,
    BitVec.ofNat_add_ofNat, Nat.zero_add] at hml
  rw [(hdr_kept hO hB (k := 16) (by decide)).2.2.1, show V.ca = V.regs .x15 from rfl]
  rw [hml, hva.2.2.2.2.2.2.2.2.2.1]

/-- **Label 549 from V-A, unchecked**: the product's check skipped. -/
theorem a_unchecked {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {bP : List Hole} {pcap : Nat} {pptr : Word} {r r' : Reg → Word}
    {M : MachineState} (hrun : (Model.TM.nextScalars 47).run V.t = some (product, t1)) (hlen : product.length = 47)
    (hB : Base V bP (nsD 47) r M) (hTr : Tr V bP t1 M) (hE : EBuf M pptr pcap product bP)
    (hck : t1.checked = false) (s208 : M.getMem (V.sl 0x208) = BitVec.ofNat 64 V.shape.depth)
    (hTK : TrKeepT) (h2 : r' .x2 = V.sp) (h9 : r' .x9 = V.tr) (h8 : r' .x8 = V.res)
    (h18 : r' .x18 = BitVec.ofNat 64 pcap) (h22 : r' .x22 = pptr) (h20 : r' .x20 = 47#64) :
    C549 V r' (M.setMem (V.sp + 96#64) V.ca) := by
  have hfr := hO.frame
  have t96 : (V.sp + 96#64).toNat = V.top.toNat - 0x4e0 + 96 := sl_toNat hO (off := 96) (by decide)
  have hsl := hO.pre.2.stackLimit_ge
  have hK : KeepHi V M (M.setMem (V.sp + 96#64) V.ca) := KeepHi.store (by omega) (by omega)
  have hsk : ∀ off, off < 0x4e0 → off ≠ 0x60 → (M.setMem (V.sp + 96#64) V.ca).getMem (V.sl off) =
      M.getMem (V.sl off) := fun off ho hne =>
    MachineState.getMem_setMem_ne (a := V.sp + 96#64) (sl_ne hO ho (by decide) hne)
  have hsv : Saved V (M.setMem (V.sp + 96#64) V.ca) := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega)]; exact hB.2.1 k hk
  have hB' := base_keep hO hB hK (static_keep hB.2.2.2.1 hK) (by simp only [MachineState.code_setMem]) hsv h2
  refine ⟨product, t1, pcap, pptr, bP, base_mono hB' (by omega), tr_keep hTK hO hTr hK,
    ⟨hrun, hlen, ebuf_keep hO hB.2.2.2.2.2 hK hE fun c hc => hc⟩, whenChecked_skip hck _, h9, h8, h18, h22, h20,
    (hsk _ (by decide) (by decide)).trans s208, MachineState.getMem_setMem_eq⟩

/-- **Label 47, checked, `mu.len ≥ 2`**: the product's header and the other slots of `Sl1` stored, `mu`'s pointer in
`x21`, the product's cursor in `x17`, `mu.len` in `x16`, the accumulators and `c` zero. -/
def A47 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 bP pcap pptr, (Model.TM.nextScalars 47).run V.t = some (product, t1) ∧ product.length = 47 ∧
    Base V bP (nsD 47) r M ∧ Tr V bP t1 M ∧ EBuf M pptr pcap product bP ∧ V.t.checked ∧ Sl1 V M pcap pptr ∧
    M.getMem (V.sl 0x200) = BitVec.ofNat 64 V.shape.logSteps ∧ r .x8 = 0#64 ∧ r .x24 = 0#64 ∧ r .x20 = 0#64 ∧
    r .x21 = muPtr V M ∧ r .x17 = pptr + 8#64 ∧ r .x16 = 16#64

/-- **Label 74 from V-A, checked**: `A47`'s facts, the masks and `mu.len` stored. -/
theorem a_checked (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {bP : List Hole} {pcap : Nat} {pptr : Word}
    {r r' : Reg → Word} {M M' : MachineState} (hrun : (Model.TM.nextScalars 47).run V.t = some (product, t1))
    (hlen : product.length = 47) (hB : Base V bP (nsD 47) r M) (hTr : Tr V bP t1 M)
    (hE : EBuf M pptr pcap product bP) (hck : V.t.checked = true) (hK : KeepHi V M M') (hsv : Saved V M')
    (hc : M'.code = M.code) (hSl : Sl1 V M' pcap pptr)
    (s200 : M'.getMem (V.sl 0x200) = BitVec.ofNat 64 V.shape.logSteps)
    (hM : Masks V M') (s258 : M'.getMem (V.sl 0x258) = 16#64)
    (h2 : r' .x2 = V.sp) (h20 : r' .x20 = 0#64) (h16 : r' .x16 = 16#64) (h21 : r' .x21 = muPtr V M)
    (h17 : r' .x17 = pptr + 8#64) (h8 : r' .x8 = 0#64) (h24 : r' .x24 = 0#64) : C74 V 0 r' M' := by
  have hS := static_keep hB.2.2.2.1 hK
  have hB' := base_keep hO hB hK hS hc hsv h2
  have hmu : muPtr V M' = muPtr V M := by
    have hw8 := hdr_kept hO hB (k := 8) (by decide)
    have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 8 := hw8.1
    exact (hdr_kept_w hO hB' ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
  refine ⟨product, t1, pcap, pptr, bP, by decide, hB', tr_keep hTK hO hTr hK,
    ⟨hrun, hlen, ebuf_keep hO hB.2.2.2.2.2 hK hE fun c hc => hc⟩, hSl, s200,
    hM, s258, hck, h20, h16, by rw [h21, hmu], by rw [h17], ?_⟩
  rw [h8, h24]
  simp [projAcc, LimbsIn, sumRust_nil, Model.limbs_zero, Model.eZero]

set_option maxHeartbeats 460000 in
-- one executor run over four paths, the checked one's seven stores rebuilt into `A47`
set_option rv_sym.heap true in
/-- **`next_scalars(47)`'s `Ok`** (labels 24 to 46): the `checked` byte; unchecked to `grind_check(3)` (549), checked
`mu.len ≥ 2` and the product's header stored; to `A47`. -/
theorem a2ok1 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A24ok V r M →
    (∀ r' M', A47 V r' M' → At V 94 r' M') → (∀ r' M', C549 V r' M' → At V 1098 r' M') → At V 48 r M := by
  intro V L need r M hO ⟨product, t1, bP, hrun, hB, hTr, hev, ⟨h19, h21, h9, h8, s208, s200⟩⟩ hk1 hk2
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  have hlen : product.length = 47 := Model.Returns.nextScalars 47 _ _ _ hrun
  obtain ⟨pcap, pptr, hcap, hptr, hplen, hclt, hE⟩ := evec_ebuf hev
  simp only [Ent.sl, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd, hlen] at hcap hptr hplen
  have hck : t1.checked = V.t.checked := nextScalars_checked 47 hrun
  have hbyte : M.getByte (V.tr + 352#64) = Spec.Transcript.boolByte V.t.checked := by
    rw [← hck]; exact hTr.1.checked
  have htt := tr_top hO
  have wck : inWindow (V.tr + 352#64) 1 = true := by
    rw [inWindow_iff, BitVec.toNat_add, show (352#64 : Word).toNat = 352 from rfl,
      Nat.mod_eq_of_lt (by simp only [Ent.tr] at htt ⊢; omega)]
    simp only [Ent.tr] at htt ⊢; omega
  obtain ⟨t16, a16, k16, w16⟩ := hdr_kept hO hB (k := 16) (by decide)
  obtain ⟨t8, a8, k8, w8⟩ := hdr_kept hO hB (k := 8) (by decide)
  have hcoff := ca_off hO
  have hR := And.intro hB.1 (And.intro h19 (And.intro h21 (And.intro h9 h8)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [94, 1098, 666, 3620]
  · exfalso
    have := hE.2.2.1
    rw [hcap] at hc
    have e := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt, show (18446744073709551615#64 : Word).toNat = 18446744073709551615
      from rfl] at e
    simp only [GenF.Layouts.E.byteSize] at this; omega
  · have hf : V.t.checked = false := by
      rw [hbyte] at hc
      cases hv : V.t.checked
      · rfl
      · rw [hv] at hc; exact absurd hc (by decide)
    exact hk2 _ _ (a_unchecked hO hrun hlen hB hTr hE (hck.trans hf) s208 hTK (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x18 ..).trans hcap)
      ((Tactic.rf_get_x22 ..).trans hptr) ((Tactic.rf_get_x20 ..).trans hplen))
  · exact w16
  · exact w8
  · have hT : V.t.checked = true := by
      rw [hbyte] at hc_2
      cases hv : V.t.checked
      · rw [hv] at hc_2; exact absurd hc_2 (by decide)
      · rfl
    have tsl : ∀ off, off < 0x4e0 → (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off :=
      fun off ho => sl_toNat hO ho
    have m16 := mu_len hO hB
    generalize hM' : ((((((M.setMem (V.sp + 96#64) V.ca).setMem (V.sp + 504#64) (BitVec.ofNat 64 V.step)).setMem
        (V.sp + 568#64) (M.getMem (V.sp + 704#64))).setMem (V.sp + 64#64) V.tr).setMem (V.sp + 72#64) V.res).setMem
        (V.sp + 80#64) (M.getMem (V.sp + 688#64))).setMem (V.sp + 88#64) (M.getMem (V.sp + 696#64)) = M'
    have hFr : FrameW (fun a : Word => V.sp.toNat + 64 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x260) M M' := by
      rw [← hM']
      repeat' refine FrameW.setMem ?_ ⟨by rw [tsl _ (by decide)]; omega, by rw [tsl _ (by decide)]; omega⟩
      exact FrameW.refl _ _
    have hK : KeepHi V M M' := hFr.mono fun a h => ⟨by omega, by omega⟩
    have hsv : Saved V M' := fun k hk => by
      have hk' : k < 13 := by simpa [savedRegs] using hk
      have t : (V.sl (0x4d8 - 8 * k)).toNat = V.top.toNat - 0x4e0 + (0x4d8 - 8 * k) := sl_toNat hO (by omega)
      exact (hFr _ fun h => by omega).trans (hB.2.1 k hk)
    have hB' := base_keep hO hB hK (static_keep hB.2.2.2.1 hK) (by rw [← hM']; simp only [MachineState.code_setMem])
      hsv (r' := fun _ => V.sp) rfl
    have hmu : muPtr V M' = M.getMem (V.ca + 8#64) := by
      have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
        V.ca.toNat + 8 := t8
      exact (hdr_kept_w hO hB' ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
        (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
    refine hk1 _ _ ⟨product, t1, bP, pcap, pptr, hrun, hlen, ⟨Tactic.rf_get_x2 .., hB'.2⟩, tr_keep hTK hO hTr hK,
      ebuf_keep hO hB.2.2.2.2.2 hK hE fun c hc => hc, hT, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      Tactic.rf_get_x8 .., Tactic.rf_get_x24 .., Tactic.rf_get_x20 .., by rw [Tactic.rf_get_x21, hmu],
      by rw [Tactic.rf_get_x17, hptr], (Tactic.rf_get_x16 ..).trans m16⟩
    all_goals rw [← hM']; simp only [Ent.sl]
    all_goals simp (disch := decide) only [BytecodeNew.Front.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · exact s208
    · exact hcap
    · exact hptr
    · exact hplen
    · exact s200
  · rw [mu_len hO hB] at hc; exact absurd hc (by decide)

set_option maxHeartbeats 500000 in
-- one executor run: 27 instructions, seven data loads, the cut's slots and masks read through nine stores
set_option rv_sym.heap true in
/-- **The masks** (labels 47 to 73): the eight `RMFE_PROJECT` masks to the frame, `mu.len` to `0x258`; to the
projected loop at `c = 0` (74). -/
theorem a2ok2 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → A47 V r M →
    (∀ r' M', C74 V 0 r' M' → At V 148 r' M') → At V 94 r M := by
  intro V L need r M hO ⟨product, t1, bP, pcap, pptr, hrun, hlen, hB, hTr, hE, hT, hSl, s200, h8, h24, h20, h21, h17,
    h16⟩ hk1
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨d3, dw3, da3⟩ := data_word hO hO.data.1 rfl hB.2.2.2.1
  obtain ⟨d4, dw4, da4⟩ := data_word hO hO.data.2.1 rfl hB.2.2.2.1
  obtain ⟨d5, dw5, da5⟩ := data_word hO hO.data.2.2.1 rfl hB.2.2.2.1
  obtain ⟨d6, dw6, da6⟩ := data_word hO hO.data.2.2.2.1 rfl hB.2.2.2.1
  obtain ⟨d7, dw7, da7⟩ := data_word hO hO.data.2.2.2.2.1 rfl hB.2.2.2.1
  obtain ⟨d8, dw8, da8⟩ := data_word hO hO.data.2.2.2.2.2.1 rfl hB.2.2.2.1
  obtain ⟨d9, dw9, da9⟩ := data_word hO hO.data.2.2.2.2.2.2.1 rfl hB.2.2.2.1
  rw [← hL.d_c8_d403398f] at d3 dw3 da3
  rw [← hL.d_c8_c68c9e46] at d4 dw4 da4
  rw [← hL.d_c8_643ade9a] at d5 dw5 da5
  rw [← hL.d_c8_5a825392] at d6 dw6 da6
  rw [← hL.d_c8_f070df58] at d7 dw7 da7
  rw [← hL.d_c8_b6ddaff9] at d8 dw8 da8
  rw [← hL.d_c8_9f8f4f66] at d9 dw9 da9
  have dlt : ∀ {a : Word} {ws : List Word}, DataWords V.env a ws → 0 < ws.length →
      a.toNat < V.env.stackLimit.toNat := fun hd h0 => by
    have := data_in_static hB.2.2.2.1 (hd 0 h0)
    simp only [Nat.mul_zero, BitVec.add_zero] at this
    have := V.env.layout; omega
  have l3 := dlt hO.data.1 (by decide)
  have l4 := dlt hO.data.2.1 (by decide)
  have l5 := dlt hO.data.2.2.1 (by decide)
  have l6 := dlt hO.data.2.2.2.1 (by decide)
  have l7 := dlt hO.data.2.2.2.2.1 (by decide)
  have l8 := dlt hO.data.2.2.2.2.2.1 (by decide)
  have l9 := dlt hO.data.2.2.2.2.2.2.1 (by decide)
  rw [← hL.d_c8_d403398f] at l3
  rw [← hL.d_c8_c68c9e46] at l4
  rw [← hL.d_c8_643ade9a] at l5
  rw [← hL.d_c8_5a825392] at l6
  rw [← hL.d_c8_f070df58] at l7
  rw [← hL.d_c8_b6ddaff9] at l8
  rw [← hL.d_c8_9f8f4f66] at l9
  have hR := And.intro hB.1 (And.intro h8 (And.intro h24 (And.intro h20 (And.intro h21 (And.intro h17 h16)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [148]
  · exact dw3
  · exact dw4
  · exact dw5
  · exact dw6
  · exact dw7
  · exact dw8
  · exact dw9
  have tsl : ∀ off, off < 0x4e0 → (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off :=
    fun off ho => sl_toNat hO ho
  generalize hM' : ((((((((M.setMem (V.sp + 592#64) (M.getMem (L.d_c8_d403398f.hi + L.d_c8_d403398f.lo))).setMem
      (V.sp + 584#64) (M.getMem (L.d_c8_c68c9e46.hi + L.d_c8_c68c9e46.lo))).setMem
      (V.sp + 576#64) (M.getMem (L.d_c8_643ade9a.hi + L.d_c8_643ade9a.lo))).setMem
      (V.sp + 560#64) (M.getMem (L.d_c8_5a825392.hi + L.d_c8_5a825392.lo))).setMem
      (V.sp + 552#64) (M.getMem (L.d_c8_f070df58.hi + L.d_c8_f070df58.lo))).setMem
      (V.sp + 544#64) (M.getMem (L.d_c8_b6ddaff9.hi + L.d_c8_b6ddaff9.lo))).setMem
      (V.sp + 536#64) (M.getMem (L.d_c8_9f8f4f66.hi + L.d_c8_9f8f4f66.lo))).setMem
      (V.sp + 528#64) 6939470531743#64).setMem (V.sp + 600#64) 16#64 = M'
  have hFr : FrameW (fun a : Word => V.sp.toNat + 0x210 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x260) M M' := by
    rw [← hM']
    repeat' refine FrameW.setMem ?_ ⟨by rw [tsl _ (by decide)]; omega, by rw [tsl _ (by decide)]; omega⟩
    exact FrameW.refl _ _
  have hk : ∀ off, off < 0x4e0 → (off + 8 ≤ 0x210 ∨ 0x260 ≤ off) → M'.getMem (V.sl off) = M.getMem (V.sl off) :=
    fun off ho h => hFr _ fun h' => by have := sl_toNat hO ho; simp only [Ent.sl] at this h'; omega
  have hK : KeepHi V M M' := hFr.mono fun a h => ⟨by omega, by omega⟩
  have hsv : Saved V M' := fun k hk' => by
    have hk'' : k < 13 := by simpa [savedRegs] using hk'
    rw [hk _ (by omega) (.inr (by omega))]; exact hB.2.1 k hk'
  obtain ⟨a40, a48, a60, a1f8, a208, a50, a58, a238⟩ := hSl
  refine hk1 _ _ (a_checked hTK hO hrun hlen hB hTr hE hT hK hsv (by rw [← hM']; simp only [MachineState.code_setMem])
    ⟨(hk _ (by decide) (.inl (by decide))).trans a40, (hk _ (by decide) (.inl (by decide))).trans a48,
      (hk _ (by decide) (.inl (by decide))).trans a60, (hk _ (by decide) (.inl (by decide))).trans a1f8,
      (hk _ (by decide) (.inl (by decide))).trans a208, (hk _ (by decide) (.inl (by decide))).trans a50,
      (hk _ (by decide) (.inl (by decide))).trans a58, ?_⟩ ((hk _ (by decide) (.inl (by decide))).trans s200) ?_ ?_
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x16 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x17 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x24 ..))
  · rw [← hM']; simp only [Ent.sl]
    simp (disch := decide) only [BytecodeNew.Front.getMem_setMem_off]; exact a238
  · intro q hq
    simp only [maskSlots, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rw [← hM']
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [Ent.sl, BytecodeNew.Front.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · rfl
    · rw [d9]; rfl
    · rw [d8]; rfl
    · rw [d7]; rfl
    · rw [d6]; rfl
    · rw [d5]; rfl
    · rw [d4]; rfl
    · rw [d3]; rfl
  · rw [← hM']; simp only [Ent.sl]
    simp (disch := decide) only [MachineState.getMem_setMem_eq]

/-- **V-A** (`GA`, labels 0 to 73, 333 to 336), from T's announced `TranscriptAtH.keep`. -/
theorem gA_of (hTK : TrKeepT) : GA := fun V L need hO k74 k549 k1572 =>
  a0 hTK V L need hO fun r M h => a1 V L need r M hO h fun r' M' h' =>
    h'.elim (fun ho => a2ok1 hTK V L need r' M' hO ho (fun r2 M2 h2 => a2ok2 hTK V L need r2 M2 hO h2 k74) k549)
      (fun he => a2err V L need r' M' hO he k1572)

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gA_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gA_of
