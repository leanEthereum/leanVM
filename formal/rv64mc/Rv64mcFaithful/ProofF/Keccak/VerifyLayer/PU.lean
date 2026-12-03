/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PU

  **V-U of `verify_layer`** (`GU`, labels 549 to 626): `grind_check(3)`, its `Err` written to the result's slot and
  sent to the product's free or the epilogue (labels 555 to 558); on `Ok` the inlined `Transcript::sample`: the
  three slots stored, the ground challenge's tag read and cleared, then either the ground challenge taken (its two
  words) or `Sponge::duplex` called and the state's first two lanes taken (`Rv64mc.Proof.Transcript.Sample`'s
  `ground_tag`, `sample_some`, `sample_none`, `with_none`, `challenge_at`, as T's `Sample.total` uses them); then
  `powers = [ONE; 24]` in the frame (labels 573 to 626), to the powers' head at `b = 1`.

  The transcript is kept by T's announced `TranscriptAtH.keep` (`TrKeepT`) and carried to the sample's state by its
  announced `TranscriptAtH.of_sponge` (`TrSpongeT`, stated here in `TrKeepT`'s form), both hypotheses until they
  land.

  ## Main definitions

  * `TrSpongeT`, `KeepT`, `U573` (the state at label 573), `chain3`, `ones`

  ## Main results

  * `KeepT.call`, `KeepT.store`, `KeepT.low`, `heap_low`, `base_keepT`, `ebuf_low`, `tpre_of`, `tr_sponge`
  * `u1` (labels 549 to 572), `u2` (573 to 626), `gU_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PE0
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PUV
import Rv64mc.Proof.Transcript.Sample

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript.Sample (ground_tag sample_none sample_some with_none challenge_at)

/-- **T's announced `TranscriptAtH.of_sponge`** (`Shared/Lemmas/Transcript.lean`, not landed yet), as a hypothesis
(WFcommon 7: no private copy), in the form `TrKeepT` has: the transcript with its sponge `s` and stream offset `o`
read from `M'`, where `M'` keeps the transcript's words from its proof reference on (the proof reference, the two
offsets, `checked`), the `Proof`'s 48 bytes and the proof's blocks. -/
def TrSpongeT : Prop :=
  ∀ (env : EnvH) (M M' : MachineState) (a : Word) (t : Model.TState) (bs : List Hole) (s : Model.SpongeRust)
    (o : Nat) (W : Word → Prop),
    TranscriptAtH env M a t bs → SpongeAt M' (a + BitVec.ofNat 64 GenF.Layouts.Transcript.sponge) s →
    M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Transcript.stream_offset) = BitVec.ofNat 64 o → FrameW W M M' →
    (∀ x : Word, a.toNat + GenF.Layouts.Transcript.proof ≤ x.toNat →
      x.toNat < a.toNat + GenF.Layouts.Transcript.byteSize → ¬ W x) →
    (∀ x : Word, (proofAddr M a).toNat / 8 * 8 ≤ x.toNat →
      x.toNat < (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize → ¬ W x) →
    (∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) →
    o ≤ t.proof.stream.length → TranscriptAtH env M' a { t with sponge := s, streamOffset := o } bs

/-! ## The stack below `top` and the transcript -/

/-- **Only the stack below `top` and the transcript changed** between `M` and `M'`. -/
def KeepT (V : Ent) (M M' : MachineState) : Prop :=
  ∀ a : Word, ¬ (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) →
    ¬ (V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + 360) → M'.getMem a = M.getMem a

/-- `KeepT` composes. -/
theorem KeepT.trans {V : Ent} {M M1 M2 : MachineState} (h1 : KeepT V M M1) (h2 : KeepT V M1 M2) : KeepT V M M2 :=
  fun a ha hb => (h2 a ha hb).trans (h1 a ha hb)

/-- A change below `top` only. -/
theorem KeepT.of_hi {V : Ent} {M M' : MachineState} (h : KeepHi V M M') : KeepT V M M' := fun a ha _ => h a ha

/-- A callee entered at `sp` writing its stack and the transcript's first `n` bytes. -/
theorem KeepT.call {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M M' : MachineState} {n : Nat} (hn : n ≤ 360)
    (hk : ∀ a, ¬ StackW V.env V.sp (fun a => V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + n) a →
      M'.getMem a = M.getMem a) : KeepT V M M' := fun a ha hb => hk a fun hw => by
  have := hO.frame
  rcases hw with ⟨h1, h2⟩ | h
  · exact ha ⟨h1, by rw [sp_toNat hO] at h2; omega⟩
  · exact hb ⟨h.1, by omega⟩

/-- A store into the transcript. -/
theorem KeepT.store {V : Ent} {M : MachineState} {a v : Word} (h1 : V.tr.toNat ≤ a.toNat)
    (h2 : a.toNat < V.tr.toNat + 360) : KeepT V M (M.setMem a v) := fun _b _ hb =>
  MachineState.getMem_setMem_ne fun e => hb (e ▸ ⟨h1, h2⟩)

/-- The transcript lies at or above `top`. -/
theorem tr_top {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    V.top.toNat ≤ V.tr.toNat ∧ V.tr.toNat + 360 ≤ 0xc0000000 := by
  obtain ⟨-, -, -, ⟨htr1, htr2⟩, -, -⟩ := hO.vl
  rw [hO.sp0] at htr1
  exact ⟨htr1, htr2⟩

/-- Nothing below the stack limit changed. -/
theorem KeepT.low {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M M' : MachineState} (h : KeepT V M M') :
    ∀ a : Word, a.toNat < V.env.stackLimit.toNat → M'.getMem a = M.getMem a := fun a ha => by
  have := tr_top hO
  have := hO.frame
  exact h a (fun h' => by omega) (fun h' => by omega)

/-- **The heap at a cut is kept** where nothing below the stack limit changed. -/
theorem heap_low {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M M' : MachineState} (hH : Heap V bs spent M)
    (hl : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → M'.getMem a = M.getMem a) : Heap V bs spent M' := by
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨⟨hh, hat, hhi⟩, hnd, hfr, hlv⟩ := id hH
  refine ⟨⟨hh, Drop.VecVecForm.allocAt_above hat hl, hhi⟩, hnd, hfr, fun b hb a ha => ?_⟩
  have hb' := live_block hO hH hb
  rw [hl a (by simp only [Hole.Mem, Hole.stop] at ha; omega)]
  exact hlv b hb a ha

/-- **Every cut's common part is kept** where only the stack below `top` and the transcript changed. -/
theorem base_keepT {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M M' : MachineState} (hB : Base V bs spent r M)
    (h : KeepT V M M') (hs : V.env.Static M') (hc : M'.code = M.code) (hsv : Saved V M') (h2 : r' .x2 = V.sp) :
    Base V bs spent r' M' :=
  ⟨h2, hsv, fun a ha => (h a (fun hst => ha (Or.inl ⟨hst.1, by rw [hO.sp0]; exact hst.2⟩))
    (fun htr => ha (HeapW.out (Or.inr htr)))).trans (hB.2.2.1 a ha), hs, hc.trans hB.2.2.2.2.1,
    heap_low hO hB.2.2.2.2.2 (h.low hO)⟩

/-- **A buffer of `E`s in a block the call owns is kept** where nothing below the stack limit changed. -/
theorem ebuf_low {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M M' : MachineState} (hH : Heap V bs spent M)
    (hl : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → M'.getMem a = M.getMem a)
    {ptr : Word} {cap : Nat} {xs : List E} {b : List Hole} (hE : EBuf M ptr cap xs b) (hb : ∀ c ∈ b, c ∈ bs) :
    EBuf M' ptr cap xs b := by
  obtain ⟨hbuf, hle, hlt, hl', he⟩ := hE
  refine ⟨hbuf, hle, hlt, hl', fun k hk => ?_⟩
  have hsl := hO.pre.2.stackLimit_ge
  simp only [List.length_map] at hk
  obtain ⟨h0, h1⟩ := he k (by simpa using hk)
  rcases hbuf with ⟨h0c, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0c; omega
  have hcb := own_block hO hH (hb c (by simp))
  have hal := Shared.le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hal hcs hlt
  refine ⟨(hl _ ?_).trans h0, (hl _ ?_).trans h1⟩
  · simp only [Layouts.E.c0, Layouts.E.byteSize, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [Layouts.E.c1, Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **The transcript at a call's entry**, for a callee entered at `sp`: T's `TranscPre` from the entry's. -/
theorem tpre_of {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {tk : Model.TState} {M : MachineState} (hT : Tr V bs tk M) :
    TranscPre V.env V.sp V.tr tk V.bs M := by
  obtain ⟨-, -, ⟨-, ⟨-, hd, hrq, hap⟩, -⟩, -⟩ := hO.vl
  rw [hO.sp0, show V.regs .x11 = V.tr from rfl] at hd hrq
  have hspn := sp_toNat hO
  have hfr := hO.frame
  refine ⟨hT.1, ?_, ?_, hap⟩
  · unfold DstOk at hd ⊢
    simp only [Ent.tr] at hd ⊢
    omega
  · rw [hT.2]
    unfold ReadOk at hrq ⊢
    simp only [GenF.Layouts.Proof.byteSize] at hrq ⊢
    rcases hrq with h | ⟨hw, h⟩
    · exact .inl h
    · exact .inr ⟨hw, by omega⟩

/-- **The transcript with its sponge replaced** (`TrSpongeT`) where only the stack below `top` and the sponge
changed. -/
theorem tr_sponge (hTS : TrSpongeT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {bs : List Hole} {tk : Model.TState} {M1 M' : MachineState}
    (hT : TranscriptAtH V.env M1 V.tr tk V.bs) (hq : proofAddr M1 V.tr = proofAddr V.m V.tr)
    (hF : FrameW (fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) ∨
      (V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + 328)) M1 M') {s : Model.SpongeRust}
    (hs : SpongeAt M' V.tr s) : Tr V bs { tk with sponge := s } M' := by
  obtain ⟨-, -, ⟨-, ⟨-, -, hrq, -⟩, -⟩, -, -, -⟩ := hO.vl
  rw [hO.sp0, show V.regs .x11 = V.tr from rfl] at hrq
  have hfr := hO.frame
  have htt := tr_top hO
  have hwf := hO.pre.2.winFacts
  unfold WinFacts at hwf
  unfold ReadOk at hrq
  simp only [GenF.Layouts.Proof.byteSize] at hrq
  have hpa := hT.proof_apart
  have hal := hT.proof.aligned
  rw [hq] at hpa hal
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hpa
  have hn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have e : ∀ k, k < 360 → (V.tr + BitVec.ofNat 64 k).toNat = V.tr.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hq' : proofAddr M' V.tr = proofAddr M1 V.tr := by
    unfold proofAddr
    refine hF _ fun hx => ?_
    simp only [GenF.Layouts.Transcript.proof, e 328 (by omega)] at hx
    omega
  refine ⟨hTS _ _ _ _ _ _ _ tk.streamOffset _ hT (by simpa using hs) ?_ hF (fun x h1 h2 hx => ?_)
    (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_) hT.stream_le, hq'.trans hq⟩
  · rw [hF _ fun hx => by simp only [GenF.Layouts.Transcript.stream_offset, e 336 (by omega)] at hx; omega]
    exact hT.streamOffset
  · simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] at h1 h2
    omega
  · rw [hq] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h1 h2
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · omega
    · omega
  · have hb' := hT.proof.heap b hb
    unfold InHeapB at hb'
    omega

/-! ## V-U's first half (labels 549 to 572): `grind_check(3)` and the inlined `sample` -/

/-- **Label 573, the sample taken**: `C549`'s state with the transcript at `t2` (`Samp`), `s` in `(x25, x26)`, the
transcript in `x9`, the product's pointer in `x22`, and the slots `0x48`, `0x50`, `0x238` stored. -/
def U573 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2, Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V bP t2 M ∧
    Prod V product t1 pcap pptr bP M ∧ PC V product t1 ∧ Samp t1 s t2 ∧ LimbsIn (r .x25) (r .x26) s ∧
    r .x9 = V.tr ∧ r .x22 = pptr ∧ M.getMem (V.sl 0x48) = V.res ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x238) = 47#64 ∧ M.getMem (V.sl 0x60) = V.ca

/-- **Label 573 from the facts the two `sample` paths share**: the memory changed only below `top` and in the
transcript (`KeepT`), the frame's other slots kept, the three slots stored, the transcript at the sample's state. -/
theorem u573_mk {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 tg : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (hB : Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M)
    (hPr : Prod V product t1 pcap pptr bP M) (hPC : PC V product t1)
    (hgc : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (s60 : M.getMem (V.sl 0x60) = V.ca) (hK : KeepT V M M') (hc : M'.code = M.code)
    (hsl : ∀ off, off < 0x4e0 → off ≠ 0x238 → off ≠ 0x48 → off ≠ 0x50 →
      M'.getMem (V.sl off) = M.getMem (V.sl off))
    (s48 : M'.getMem (V.sl 0x48) = V.res) (s50 : M'.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap)
    (s238 : M'.getMem (V.sl 0x238) = 47#64) (hTr : Tr V bP { tg with sponge := tg.sponge.sample.2 } M')
    (h2 : r' .x2 = V.sp) (hs : LimbsIn (r' .x25) (r' .x26) tg.sponge.sample.1) (h9 : r' .x9 = V.tr)
    (h22 : r' .x22 = pptr) : U573 V r' M' := by
  have hS : V.env.Static M' :=
    V.env.static_frame M M' (fun a _ ha => hK.low hO a (by have := V.env.layout; omega)) hB.2.2.2.1
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsl _ (by omega) (by omega) (by omega) (by omega)]
    exact hB.2.1 k hk
  exact ⟨product, t1, pcap, pptr, bP, tg.sponge.sample.1, { tg with sponge := tg.sponge.sample.2 },
    base_keepT hO hB hK hS hc hsv h2, hTr,
    ⟨hPr.1, hPr.2.1, ebuf_low hO hB.2.2.2.2.2 (hK.low hO) hPr.2.2 fun c hc => hc⟩, hPC, ⟨tg, hgc, rfl⟩, hs, h9,
    h22, s48, s50, s238, (hsl 0x60 (by decide) (by decide) (by decide) (by decide)).trans s60⟩

/-- A frame slot is not an address at or above `top`. -/
theorem sl_ne_hi {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {off : Nat} (ho : off < 0x4e0) {b : Word} (hb : V.top.toNat ≤ b.toNat) : b ≠ V.sl off := fun e => by
  have t : (V.sl off).toNat = _ := sl_toNat hO ho
  have := hO.frame
  rw [← e] at t
  omega

/-- The three slots `sample`'s paths store before the tag's clearing, then the tag cleared. -/
def chain3 (V : Ent) (pcap : Nat) (m1 : MachineState) : MachineState :=
  ((m1.setMem (V.sl 0x238) 47#64).setMem (V.sl 0x48) V.res).setMem (V.sl 0x50) (BitVec.ofNat 64 pcap)

/-- **What the three stores and the tag's clearing keep**, after `grind_check`'s frame. -/
theorem chain3_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {pcap : Nat} {M m1 : MachineState}
    (hk1 : ∀ a, ¬ StackW V.env V.sp (fun a => V.tr.toNat ≤ a.toNat ∧
      a.toNat < V.tr.toNat + GenF.Layouts.Transcript.byteSize) a → m1.getMem a = M.getMem a) :
    KeepT V M ((chain3 V pcap m1).setMem V.tr 0#64) ∧
      (∀ off, off < 0x4e0 → off ≠ 0x238 → off ≠ 0x48 → off ≠ 0x50 →
        ((chain3 V pcap m1).setMem V.tr 0#64).getMem (V.sl off) = M.getMem (V.sl off)) ∧
      ((chain3 V pcap m1).setMem V.tr 0#64).getMem (V.sl 0x48) = V.res ∧
      ((chain3 V pcap m1).setMem V.tr 0#64).getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧
      ((chain3 V pcap m1).setMem V.tr 0#64).getMem (V.sl 0x238) = 47#64 ∧
      FrameW (fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) ∨
        (V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + 328)) m1 ((chain3 V pcap m1).setMem V.tr 0#64) ∧
      ∀ b : Word, V.top.toNat ≤ b.toNat → (chain3 V pcap m1).getMem b = m1.getMem b := by
  have hfr := hO.frame
  have htt := tr_top hO
  have hspn := sp_toNat hO
  have hn : V.tr ≠ V.sl 0x238 ∧ V.tr ≠ V.sl 0x48 ∧ V.tr ≠ V.sl 0x50 :=
    ⟨sl_ne_hi hO (by decide) htt.1, sl_ne_hi hO (by decide) htt.1, sl_ne_hi hO (by decide) htt.1⟩
  have hhi : ∀ b : Word, V.top.toNat ≤ b.toNat → (chain3 V pcap m1).getMem b = m1.getMem b := fun b hb => by
    unfold chain3
    rw [MachineState.getMem_setMem_ne (sl_ne_hi hO (off := 0x50) (by decide) hb),
      MachineState.getMem_setMem_ne (sl_ne_hi hO (off := 0x48) (by decide) hb),
      MachineState.getMem_setMem_ne (sl_ne_hi hO (off := 0x238) (by decide) hb)]
  have st : ∀ off, off < 0x4e0 → V.env.stackLimit.toNat ≤ (V.sl off).toNat ∧ (V.sl off).toNat < V.top.toNat :=
    fun off ho => by rw [show (V.sl off).toNat = _ from sl_toNat hO ho]; omega
  refine ⟨((KeepT.call hO (le_refl _) hk1).trans (KeepT.of_hi (((KeepHi.store (st 0x238 (by decide)).1
    (st 0x238 (by decide)).2).trans (KeepHi.store (st 0x48 (by decide)).1 (st 0x48 (by decide)).2)).trans
    (KeepHi.store (st 0x50 (by decide)).1 (st 0x50 (by decide)).2)))).trans (KeepT.store le_rfl (by omega)),
    fun off ho h1 h2 h3 => ?_, ?_, ?_, ?_, fun a ha => ?_, hhi⟩ <;> unfold chain3
  · rw [MachineState.getMem_setMem_ne (sl_ne_hi hO ho htt.1).symm,
      MachineState.getMem_setMem_ne (sl_ne hO ho (by decide) h3),
      MachineState.getMem_setMem_ne (sl_ne hO ho (by decide) h2),
      MachineState.getMem_setMem_ne (sl_ne hO ho (by decide) h1)]
    refine hk1 _ fun hw => ?_
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    rcases hw with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
  · rw [MachineState.getMem_setMem_ne hn.2.1.symm, MachineState.getMem_setMem_ne (sl_ne hO (by decide) (by decide)
      (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hn.2.2.symm, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hn.1.symm, MachineState.getMem_setMem_ne (sl_ne hO (by decide) (by decide)
      (by decide)), MachineState.getMem_setMem_ne (sl_ne hO (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · have ha' : ¬ (V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + 328) := fun h => ha (.inr h)
    have hs' : ∀ off, off < 0x4e0 → a ≠ V.sl off := fun off ho e => ha (.inl (e ▸ st off ho))
    rw [MachineState.getMem_setMem_ne fun e => ha' (by rw [e]; omega),
      MachineState.getMem_setMem_ne (hs' 0x50 (by decide)), MachineState.getMem_setMem_ne (hs' 0x48 (by decide)),
      MachineState.getMem_setMem_ne (hs' 0x238 (by decide))]

set_option maxHeartbeats 550000 in
-- two executor runs: 24 instructions and `grind_check` on four paths, then 4 instructions and `duplex`
set_option rv_sym.heap true in
/-- **Labels 549 to 572**: `grind_check(3)` and the inlined `sample`, or its `Err`. -/
theorem u1 (hTS : TrSpongeT) (V : Ent) (L : GenF.Verifier.Keccak.VerifyLayer.Link) (need : Nat) (r : Reg → Word)
    (M : MachineState) (hO : Ok V L need) (hC : C549 V r M)
    (k573 : ∀ r' M', U573 V r' M' → At V 1146 r' M') (hk1 : ∀ r' M', C1561 V r' M' → At V 3122 r' M')
    (hk2 : ∀ r' M', C1572 V r' M' → At V 3144 r' M') : At V 1098 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, hB, hTr, hPr, hPC, h9, h8, h18, h22, h20, s208, s60⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nG, hG, hnG⟩ := hO.callees.2.2.2.2.1
  obtain ⟨nX, hX, hnX⟩ := hO.callees.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkG : V.env.stackLimit.toNat + nG ≤ V.sp.toNat := by omega
  have hstkX : V.env.stackLimit.toNat + nX ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hstop := hO.hstop
  have htt := tr_top hO
  have hpre := tpre_of hO hTr
  have hta : V.tr.toNat % 8 = 0 := hTr.1.aligned
  have hwt : ∀ k, k + 8 ≤ 360 → inWindow (V.tr + BitVec.ofNat 64 k) 8 = true := fun k hk => by
    rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw0 : inWindow V.tr 8 = true := by simpa using hwt 0 (by decide)
  have hw8 := hwt 8 (by decide)
  have hw16 := hwt 16 (by decide)
  obtain ⟨-, ⟨hra, hrle, hrhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hrle
  simp only [GenF.Layouts.ResultKeccakClaim.byteSize] at hrhi
  have hra' : V.res.toNat % 8 = 0 := hra
  have hle' : V.top.toNat ≤ V.res.toNat := hrle
  have hhi' : V.res.toNat + 88 ≤ 0xc0000000 := hrhi
  have e8 : (V.res + 8#64).toNat = V.res.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwin0 : inWindow V.res 8 = true := by rw [inWindow_iff]; omega
  have hwin8 : inWindow (V.res + 8#64) 8 = true := by rw [inWindow_iff, e8]; omega
  have hR := And.intro hB.1 (And.intro h9 (And.intro h8 (And.intro h18 (And.intro h22 h20))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1146, 1140, 3122, 3144] with [hL, hnG, hnX] using [hG t1 V.bs]
  · exact hB.2.2.2.1
  · exact hTr.1
  · exact hpre.2.2.1
  · exact hpre.2.2.2
  · exact .inr (vlFail_grind hPr.1 hPC (by rw [grindBits46]; exact ⟨by decide, hs_3, hs_4⟩))
  all_goals
    have hsv1 : Saved V m1 := fun k hk => by
      have hk' : k < 13 := by simpa [savedRegs] using hk
      have t : (V.sl (0x4d8 - 8 * k)).toNat = _ := sl_toNat hO (off := 0x4d8 - 8 * k) (by omega)
      rw [hret1_14 _ fun hw => by rcases hw with ⟨-, h⟩ | ⟨h, -⟩ <;> omega]
      exact hB.2.1 k hk
    have hK1 : KeepT V M m1 := KeepT.call hO le_rfl hret1_14
    have hB1 : Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) (fun _ => V.sp) m1 :=
      base_keepT hO hB hK1 hret1_15 hret1_17 hsv1 rfl
    rcases hgg : StateT.run (Model.TM.grindCheck (3#64).toNat) t1 with _ | ⟨⟨⟩, tg⟩ <;> rw [hgg] at hret1_16
  -- a ground challenge: taken
  · exact absurd hc_1 (GrindCheckC.err_ne_ok hret1_16.1)
  · obtain ⟨-, hT1, hq1⟩ := hret1_16
    have hgc : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg) := by
      rw [grindBits46]; exact hgg
    have hs1 : SpongeAt m1 V.tr tg.sponge := by simpa using hT1.sponge
    obtain ⟨hK, hsl, s48, s50, s238, hF, hhi⟩ := chain3_facts (pcap := pcap) hO hret1_14
    rcases ground_tag hs1 with ⟨h0, -⟩ | ⟨e, -, hg, he0, he1⟩
    · exact absurd h0 hc
    have hs2 : SpongeAt (chain3 V pcap m1) V.tr tg.sponge :=
      hs1.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => hhi b (le_trans htt.1 hb.1)
    have hTr' := tr_sponge hTS hO (bs := bP) hT1 (hq1.trans hTr.2) hF (hs2.clearGround (by omega))
    rw [← (sample_some hg ▸ rfl : tg.sponge.sample.2 = { tg.sponge with ground := none })] at hTr'
    refine k573 _ _ (u573_mk hO hB hPr hPC hgc s60 hK ?_ hsl s48 s50 s238 hTr' rfl ?_ rfl rfl)
    · simp only [MachineState.code_setMem]; exact hret1_17
    · show _ = _ ∧ _ = _
      rw [sample_some hg]; exact ⟨he0, he1⟩
  -- no ground challenge: the sponge permuted
  · exact absurd hc_1 (GrindCheckC.err_ne_ok hret1_16.1)
  · obtain ⟨-, hT1, hq1⟩ := hret1_16
    have hgc : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg) := by
      rw [grindBits46]; exact hgg
    have hs1 : SpongeAt m1 V.tr tg.sponge := by simpa using hT1.sponge
    obtain ⟨hK, hsl, s48, s50, s238, hF, hhi⟩ := chain3_facts (pcap := pcap) hO hret1_14
    rcases ground_tag hs1 with ⟨-, hg⟩ | ⟨e, h1, -⟩
    rotate_left
    · exact absurd hc h1
    have hs2 : SpongeAt (chain3 V pcap m1) V.tr tg.sponge :=
      hs1.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => hhi b (le_trans htt.1 hb.1)
    have hs3 : SpongeAt ((((m1.setMem (V.sp + 568#64) 47#64).setMem (V.sp + 72#64) V.res).setMem (V.sp + 80#64)
        (BitVec.ofNat 64 pcap)).setMem V.tr 0#64) V.tr tg.sponge := by
      have := hs2.clearGround (by omega); rwa [with_none hg] at this
    have hdst : DstOk V.env V.sp V.tr GenF.Layouts.Sponge.byteSize := by
      have := hpre.2.1
      unfold DstOk at this ⊢
      simp only [GenF.Layouts.Sponge.byteSize, GenF.Layouts.Transcript.byteSize] at this ⊢
      omega
    have hw24 := hwt 24 (by decide)
    have hw32 := hwt 32 (by decide)
    have hcode1 := hret1_17
    clear hc hc_1 hgg
    generalize m1 = M0 at *
    rv_symTH hp stop [1146] with [hL, hnX] using [hX tg.sponge]
    have hfs : ∀ a : Word, V.sp.toNat ≤ a.toNat → ¬ (V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + 328) →
        m1.getMem a = ((chain3 V pcap M0).setMem V.tr 0#64).getMem a := fun a h1 h2 =>
      hret1_14 a fun hw => by
        simp only [GenF.Layouts.Sponge.byteSize] at hw
        rcases hw with ⟨-, h⟩ | h <;> omega
    have hsl2 : ∀ off, off < 0x4e0 → ((chain3 V pcap M0).setMem V.tr 0#64).getMem (V.sl off) =
        ((chain3 V pcap M0).setMem V.tr 0#64).getMem (V.sl off) → m1.getMem (V.sl off) =
        ((chain3 V pcap M0).setMem V.tr 0#64).getMem (V.sl off) := fun off ho _ => by
      have t : (V.sl off).toNat = _ := sl_toNat hO ho
      exact hfs _ (by omega) (by omega)
    have hF' : FrameW (fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) ∨
        (V.tr.toNat ≤ a.toNat ∧ a.toNat < V.tr.toNat + 328)) M0 m1 := fun a ha =>
      (hret1_14 a fun hw => by
        simp only [GenF.Layouts.Sponge.byteSize] at hw
        rcases hw with ⟨h1, h2⟩ | h
        · exact ha (.inl ⟨h1, by omega⟩)
        · exact ha (.inr h)).trans (hF a ha)
    have hTr' := tr_sponge hTS hO (bs := bP) hT1 (hq1.trans hTr.2) hF' hret1_16
    rw [← (sample_none hg ▸ rfl : tg.sponge.sample.2 = tg.sponge.duplex)] at hTr'
    refine k573 _ _ (u573_mk hO hB hPr hPC hgc s60 (hK.trans (KeepT.call hO (by decide) hret1_14)) ?_
      (fun off ho h1 h2 h3 => (hsl2 off ho rfl).trans (hsl off ho h1 h2 h3)) ((hsl2 _ (by decide) rfl).trans s48)
      ((hsl2 _ (by decide) rfl).trans s50) ((hsl2 _ (by decide) rfl).trans s238) hTr' rfl ?_ rfl rfl)
    · rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcode1
    · show _ = _ ∧ _ = _
      rw [sample_none hg]; exact challenge_at hret1_16
  -- `grind_check`'s `Err`: written, then the product's free or the epilogue
  all_goals
    have hres : ((m1.setMem V.res 18446744073709551615#64).setMem (V.res + 8#64) (r1 .x10)).getMem V.res =
        18446744073709551615#64 := by
      rw [MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; rw [e8] at this; omega,
        MachineState.getMem_setMem_eq]
    have hBe := base_slot hO (base_slot hO hB1 le_rfl (by omega) (r' := fun _ => V.sp) (a := V.res)
      (v := 18446744073709551615#64) rfl) (by omega)
      (by omega) (r' := fun _ => V.sp) (a := V.res + 8#64) (v := r1 .x10) rfl
  · obtain ⟨-, hnf⟩ := hret1_16
    have hg' : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = none := by
      rw [grindBits46]; exact hgg
    exact hk1 _ _ ⟨bP, _, ⟨vl_none_grind hPr.1 hPC hg', not_vlFail_grind hPr.1 hPC hg'
      (by rw [grindBits46]; exact hnf), ⟨rfl, hBe.2⟩, hres⟩, fun h => absurd rfl h, pcap, bP, rfl, hPr.2.2.1, rfl,
      fun e => hc (by rw [e])⟩
  · exact absurd hret1_16.1 hc_1
  · obtain ⟨-, hnf⟩ := hret1_16
    have hg' : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = none := by
      rw [grindBits46]; exact hgg
    have hlt := hPr.2.2.2.2.1
    simp only [GenF.Layouts.E.byteSize] at hlt
    have hp0 : pcap = 0 := by
      have e := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      simpa using e
    have hb0 : bP = [] := by
      rcases hPr.2.2.1 with ⟨-, h⟩ | ⟨hpos, -⟩
      · exact h
      · simp only [GenF.Layouts.E.byteSize, hp0] at hpos; omega
    subst hb0
    exact hk2 _ _ (c1572_of_err ⟨vl_none_grind hPr.1 hPC hg', not_vlFail_grind hPr.1 hPC hg'
      (by rw [grindBits46]; exact hnf), ⟨rfl, hBe.2⟩, hres⟩)
  · exact absurd hret1_16.1 hc_1

/-! ## V-U's second half (labels 573 to 626): `powers = [ONE; 24]` -/

/-- The first `n` of the 24 powers set to `ONE` (limbs `1`, `0`) in the frame from `0x2b0`. -/
def ones (V : Ent) (M : MachineState) : Nat → MachineState
  | 0 => M
  | n + 1 => ((ones V M n).setMem (V.sl (0x2b0 + 16 * n)) 1#64).setMem (V.sl (0x2b0 + 16 * n + 8)) 0#64

/-- **What `ones` writes and keeps.** -/
theorem ones_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (M : MachineState) : ∀ n, n ≤ 24 →
      KeepHi V M (ones V M n) ∧
      (∀ off, off < 0x4e0 → (off + 8 ≤ 0x2b0 ∨ 0x2b0 + 16 * n ≤ off) →
        (ones V M n).getMem (V.sl off) = M.getMem (V.sl off)) ∧
      ∀ k, k < n → (ones V M n).getMem (V.sl (0x2b0 + 16 * k)) = 1#64 ∧
        (ones V M n).getMem (V.sl (0x2b0 + 16 * k + 8)) = 0#64
  | 0, _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    obtain ⟨hK, hsl, hv⟩ := ones_facts hO M n (by omega)
    have hfr := hO.frame
    have t0 : (V.sl (0x2b0 + 16 * n)).toNat = _ := sl_toNat hO (off := 0x2b0 + 16 * n) (by omega)
    have t8 : (V.sl (0x2b0 + 16 * n + 8)).toNat = _ := sl_toNat hO (off := 0x2b0 + 16 * n + 8) (by omega)
    refine ⟨(hK.trans (KeepHi.store (by omega) (by omega))).trans (KeepHi.store (by omega) (by omega)),
      fun off ho h => ?_, fun k hk => ?_⟩
    · show (((ones V M n).setMem _ _).setMem _ _).getMem _ = _
      rw [MachineState.getMem_setMem_ne (sl_ne hO ho (by omega) (by omega)),
        MachineState.getMem_setMem_ne (sl_ne hO ho (by omega) (by omega))]
      exact hsl off ho (by omega)
    · show (((ones V M n).setMem _ _).setMem _ _).getMem _ = _ ∧ (((ones V M n).setMem _ _).setMem _ _).getMem _ = _
      by_cases e : k = n
      · subst e
        rw [MachineState.getMem_setMem_ne (sl_ne hO (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
        exact ⟨rfl, rfl⟩
      · rw [MachineState.getMem_setMem_ne (sl_ne hO (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (sl_ne hO (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (sl_ne hO (by omega) (by omega) (by omega)),
          MachineState.getMem_setMem_ne (sl_ne hO (by omega) (by omega) (by omega))]
        exact hv k (by omega)

/-- `ONE`'s limbs. -/
theorem limbs_one : Model.limbs (1 : E) = (1#64, 0#64) := by decide

/-- No power computed yet. -/
theorem powersAcc_one (s : E) : powersAcc s 1 = List.replicate 24 1 := rfl

/-- **The 24 powers at `ONE`** in the frame. -/
theorem ones_elist {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    (M : MachineState) (s : E) : EListAt (ones V M 24) (V.sl 0x2b0) ((powersAcc s 1).map Model.limbs) := by
  have hfr := hO.frame
  have t : (V.sl 0x2b0).toNat = _ := sl_toNat hO (off := 0x2b0) (by omega)
  refine ⟨by simp only [powersAcc_one, List.length_map, List.length_replicate, Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩
  simp only [powersAcc_one, List.length_map, List.length_replicate] at hk
  have hv := (ones_facts hO M 24 le_rfl).2.2 k hk
  simp only [powersAcc_one, List.getElem_map, List.getElem_replicate, limbs_one, EAt, Layouts.E.c0, Layouts.E.c1,
    Layouts.E.byteSize, BitVec.add_zero]
  have e0 : V.sl 0x2b0 + BitVec.ofNat 64 (16 * k) = V.sl (0x2b0 + 16 * k) := by
    simp only [Ent.sl]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have e8 : V.sl (0x2b0 + 16 * k) + 8#64 = V.sl (0x2b0 + 16 * k + 8) := by
    simp only [Ent.sl]; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e0, e8]
  exact hv

/-- `ones` keeps the code. -/
theorem ones_code (V : Ent) (M : MachineState) : ∀ n, (ones V M n).code = M.code
  | 0 => rfl
  | n + 1 => by simp only [ones, MachineState.code_setMem]; exact ones_code V M n

/-- **Label 627 at `b = 1`** from label 573's facts, after the two slots' stores and the 24 powers at `ONE`. -/
theorem c627_one (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 t2 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {s : E} {r r' : Reg → Word} {M : MachineState} (hB : Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M)
    (hTr : Tr V bP t2 M) (hPr : Prod V product t1 pcap pptr bP M) (hPC : PC V product t1) (hSm : Samp t1 s t2)
    (s48 : M.getMem (V.sl 0x48) = V.res) (s50 : M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap)
    (s238 : M.getMem (V.sl 0x238) = 47#64) (s60 : M.getMem (V.sl 0x60) = V.ca) (h2 : r' .x2 = V.sp)
    (hs : LimbsIn (r' .x25) (r' .x26) s) (h21 : r' .x21 = r' .x25 ^^^ r' .x26) (h23 : r' .x23 = V.sl 0x2c0)
    (h24 : r' .x24 = V.sl 0x430) :
    C627 V 1 r' (ones V ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr) 24) := by
  have hfr := hO.frame
  have st : ∀ off, off < 0x4e0 → V.env.stackLimit.toNat ≤ (V.sl off).toNat ∧ (V.sl off).toNat < V.top.toNat :=
    fun off ho => by rw [show (V.sl off).toNat = _ from sl_toNat hO ho]; omega
  have hK1 : KeepHi V M ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr) :=
    (KeepHi.store (st 0x40 (by decide)).1 (st 0x40 (by decide)).2).trans
      (KeepHi.store (st 0x58 (by decide)).1 (st 0x58 (by decide)).2)
  obtain ⟨hK2, hsl, -⟩ := ones_facts hO ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr) 24 le_rfl
  have hK := hK1.trans hK2
  have hm : ∀ off, off < 0x4e0 → (off + 8 ≤ 0x2b0 ∨ 0x430 ≤ off) →
      (ones V ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr) 24).getMem (V.sl off) =
        ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr).getMem (V.sl off) := fun off ho h =>
    hsl off ho (by omega)
  have hrd : ∀ off, off < 0x4e0 → (off + 8 ≤ 0x2b0 ∨ 0x430 ≤ off) → off ≠ 0x40 → off ≠ 0x58 →
      (ones V ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr) 24).getMem (V.sl off) = M.getMem (V.sl off) :=
    fun off ho h h1 h2 => by
      rw [hm off ho h, MachineState.getMem_setMem_ne (sl_ne hO ho (by decide) h2),
        MachineState.getMem_setMem_ne (sl_ne hO ho (by decide) h1)]
  have hsv : Saved V (ones V ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr) 24) := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hrd _ (by omega) (by omega) (by omega) (by omega)]
    exact hB.2.1 k hk
  have hc : (ones V ((M.setMem (V.sl 0x40) V.tr).setMem (V.sl 0x58) pptr) 24).code = M.code := by
    rw [ones_code]; simp only [MachineState.code_setMem]
  refine ⟨product, t1, pcap, pptr, bP, s, t2, le_rfl, by decide,
    base_keep hO hB hK (static_keep hB.2.2.2.1 hK) hc hsv h2, tr_keep hTK hO hTr hK,
    ⟨hPr.1, hPr.2.1, ebuf_keep hO hB.2.2.2.2.2 hK hPr.2.2 fun c hc => hc⟩, hPC, hSm, hs, h21, h23, h24,
    ones_elist hO _ s, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm _ (by decide) (by decide), MachineState.getMem_setMem_ne (sl_ne hO (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  · rw [hrd _ (by decide) (by decide) (by decide) (by decide)]; exact s48
  · rw [hrd _ (by decide) (by decide) (by decide) (by decide)]; exact s60
  · rw [hrd _ (by decide) (by decide) (by decide) (by decide)]; exact s50
  · rw [hm _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  · rw [hrd _ (by decide) (by decide) (by decide) (by decide)]; exact s238

set_option maxHeartbeats 650000 in
-- one executor run: 54 instructions, 50 of them stores into the frame
set_option rv_sym.heap true in
/-- **Labels 573 to 626**: the two slots and `powers = [ONE; 24]`. -/
theorem u2 (hTK : TrKeepT) (V : Ent) (L : GenF.Verifier.Keccak.VerifyLayer.Link) (need : Nat) (r : Reg → Word)
    (M : MachineState) (hO : Ok V L need) (hC : U573 V r M) (hk : ∀ r' M', C627 V 1 r' M' → At V 1254 r' M') :
    At V 1146 r M := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, hB, hTr, hPr, hPC, hSm, hs, h9, h22, s48, s50, s238, s60⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hR := And.intro hB.1 (And.intro h9 h22)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1254] with [hL]
  exact hk _ _ (c627_one hTK hO hB hTr hPr hPC hSm s48 s50 s238 s60 rfl hs rfl rfl rfl)

/-- **V-U** (`GU`, labels 549 to 626), from T's announced `TranscriptAtH.keep` and `TranscriptAtH.of_sponge`. -/
theorem gU_of (hTK : TrKeepT) (hTS : TrSpongeT) : GU := by
  intro V L need r M hO hC hk1 hk2 hk3
  exact u1 hTS V L need r M hO hC (fun r' M' h => u2 hTK V L need r' M' hO h hk1) hk2 hk3

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gU_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gU_of
