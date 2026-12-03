/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PZ

  **V-Z of `verify_layer`**: `equalities = point.map(Some).collect()`, its allocation (`GZ`, labels 1185 to 1248) and
  fill loop (`GZ0`, labels 1249 to 1256), and the first `sumcheck` (`GZ1`, labels 1257 to 1266). The transcript is
  kept by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  The second half gives the pieces every heap callee of a cut needs (the first ones in `verify_layer` called
  through a `ContractXTH`, by `rv_symTH`'s `using`): T's `TranscSlotPre` for a slot in the frame (`tslot_pre`), the
  callee's write set as a frame (`CallW`, `callW_facts`), and the cut's `Base` after its return with the callee's new
  blocks and drift (`heap_call`, `base_call`).

  ## Main definitions

  * `spentZ`, `spentW`, `CallW`

  ## Main results

  * `blk_keep`, `mid_own`, `opts_snoc`, `z0_mk`, `gZ0_of`
  * `hi_ge_bottom`, `heap_call`, `base_call`, `offFree_mono`, `tslot_pre`, `ebuf_blk`, `mid_keep`, `callW_facts`
  * `vlFail_sc1`, `vlPR_ge_sc1`, `eqs_facts`, `z1_post`, `gZ1_of`
  * `z_mk`, `z_empty`, `point_len_lt`, `gZ_of` (`GZ`, labels 1185 to 1248: `equalities`' allocation)
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PY
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAD
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PDiamond

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto


/-- **Stores into one owned block** keep the frame's slots, the static data and the saved registers, and are
within `W2W`. -/
theorem blk_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M M' : MachineState} {b : Hole}
    (hB : Base V bs spent r M) (hb : b ∈ bs) (hF : FrameW (fun a : Word => b.Mem a.toNat) M M') :
    (∀ off, off < 0x4e0 → M'.getMem (V.sl off) = M.getMem (V.sl off)) ∧ V.env.Static M' ∧ Saved V M' ∧
      FrameW (W2W V b) M M' := by
  have hfr := hO.frame
  have hob := own_block hO hB.2.2.2.2.2 hb
  have hwf := hO.pre.2.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hsk : ∀ off, off < 0x4e0 → M'.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    exact hF _ fun hw => by simp only [Hole.Mem, Hole.stop] at hw; omega
  refine ⟨hsk, EnvH.static_frameW hB.2.2.2.1 hF fun a ha => by simp only [Hole.Mem, Hole.stop] at ha; omega,
    fun k hk => ?_, hF.mono fun a ha => Or.inr ha⟩
  have hk' : k < 13 := by simpa [savedRegs] using hk
  rw [hsk _ (by omega)]; exact hB.2.1 k hk

/-- **`Mid` is kept by stores into an owned block `b`** other than the product's and `mu`'s. -/
theorem mid_own {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M M' : MachineState} {b : Hole}
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole}
    (hB : Base V bs spent r M) (hb : b ∈ bs) (hsub : ∀ d ∈ bP ++ bM, d ∈ bs ∧ d ≠ b)
    (hF : FrameW (fun a : Word => b.Mem a.toNat) M M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp)
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) :
    Base V bs spent r' M' ∧ Mid V product t1 pcap pptr bP s t2 mptr bM M' ∧
      ∀ off, off < 0x4e0 → M'.getMem (V.sl off) = M.getMem (V.sl off) := by
  obtain ⟨hsk, hS, hsv, hW2⟩ := blk_keep hO hB hb hF
  obtain ⟨hB', hEB⟩ := own_keep hO hB hb hW2 hS hc hsv h2
  obtain ⟨hPr, hPC, hSm, ⟨⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩, s38⟩, hEL, s40, s48, s60, s50, s58⟩ := hMid
  have hE : EBuf M mptr 16 (Model.instanceWeightsRust s) bM :=
    ⟨hbuf, by rw [weights_length], hmlt, hEL⟩
  have hE' := hEB hE fun d hd => hsub d (List.mem_append_right _ hd)
  refine ⟨hB', ⟨⟨hPr.1, hPr.2.1, hEB hPr.2.2 fun d hd => hsub d (List.mem_append_left _ hd)⟩, hPC, hSm,
    ⟨⟨(hsk _ (by decide)).trans s30, (hsk _ (by decide)).trans s28, hbuf, hm8, hmlt,
      (hsk _ (by decide)).trans s8, (hsk _ (by decide)).trans s10⟩, (hsk _ (by decide)).trans s38⟩, hE'.2.2.2,
    (hsk _ (by decide)).trans s40, (hsk _ (by decide)).trans s48, (hsk _ (by decide)).trans s60,
    (hsk _ (by decide)).trans s50, (hsk _ (by decide)).trans s58⟩, hsk⟩

/-- **`Option<E>`s, one more `Some`**: the entries before `k` kept, entry `k` written. -/
theorem opts_snoc {M M' : MachineState} {eptr : Word} {pt : List E} {k : Nat} (hk : k < pt.length)
    (hlt : eptr.toNat + 24 * pt.length < 2 ^ 64) (hOp : OptionsAtH M eptr ((pt.map some).take k))
    (hF : FrameW (fun a : Word => eptr.toNat + 24 * k ≤ a.toNat ∧ a.toNat < eptr.toNat + 24 * k + 24) M M')
    (w0 : M'.getMem (eptr + BitVec.ofNat 64 (24 * k)) = 1#64)
    (w8 : M'.getMem (eptr + BitVec.ofNat 64 (24 * k + 8)) = (Model.limbs (pt[k]'hk)).1)
    (w16 : M'.getMem (eptr + BitVec.ofNat 64 (24 * k + 16)) = (Model.limbs (pt[k]'hk)).2) :
    OptionsAtH M' eptr ((pt.map some).take (k + 1)) := by
  refine ⟨by simp only [List.length_take, List.length_map, GenF.Layouts.OptionE.byteSize]; omega, fun j hj => ?_⟩
  simp only [List.length_take, List.length_map] at hj
  simp only [List.getElem_take, List.getElem_map, Spec.Transcript.OptionEAt, EAt, GenF.Layouts.OptionE.byteSize,
    BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Rv64mc.Layouts.OptionE.Some.tag,
    Rv64mc.Layouts.OptionE.Some.f0, Rv64mc.Layouts.E.c1]
  by_cases hjk : j < k
  · have hj' := hOp.2 j (by simp only [List.length_take, List.length_map]; omega)
    simp only [List.getElem_take, List.getElem_map, GenF.Layouts.OptionE.byteSize, BitVec.add_zero, BitVec.add_assoc,
      BitVec.ofNat_add_ofNat, Spec.Transcript.OptionEAt, EAt] at hj'
    obtain ⟨e0, e1, e2⟩ := hj'
    refine ⟨(hF _ fun hw => ?_).trans e0, (hF _ fun hw => ?_).trans e1, (hF _ fun hw => ?_).trans e2⟩ <;>
    · simp only at hw; rw [toNat_add_ofNat (by omega)] at hw; omega
  · obtain rfl : j = k := by omega
    exact ⟨w0, w8, w16⟩

/-- The fill's charges: `product`, `segments`, `mu`, `equalities`. -/
abbrev spentZ (V : Ent) : Nat :=
  nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 + alignSize (24 * V.c.point.length)

/-- **The next fill state, or label 1257's**, from label 1249's facts at `k`, the iteration's three stores (into
entry `k` of `equalities`) and the new registers. -/
theorem z0_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {k : Nat}
    {r r' : Reg → Word} {M M' : MachineState} (hk : k < V.c.point.length)
    (hB : Base V (bP ++ bM ++ bE) (spentZ V) r M) (hTr : Tr V (bP ++ bM ++ bE) t2 M)
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) (hbE : BufH eptr (24 * V.c.point.length) bE)
    (hOpt : OptionsAtH M eptr ((V.c.point.map some).take k))
    (s238 : M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length) (hKS : KSl V s kappaSlots M)
    (hF : FrameW (fun a : Word => eptr.toNat + 24 * k ≤ a.toNat ∧ a.toNat < eptr.toNat + 24 * k + 24) M M')
    (hc : M'.code = M.code)
    (w0 : M'.getMem (eptr + BitVec.ofNat 64 (24 * k)) = 1#64)
    (w8 : M'.getMem (eptr + BitVec.ofNat 64 (24 * k + 8)) = (Model.limbs (V.c.point[k]'hk)).1)
    (w16 : M'.getMem (eptr + BitVec.ofNat 64 (24 * k + 16)) = (Model.limbs (V.c.point[k]'hk)).2)
    (h2 : r' .x2 = V.sp) (h15 : r' .x15 = eptr)
    (h22 : r' .x22 = M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 (16 * (k + 1) + 8))
    (h10 : r' .x10 = eptr + BitVec.ofNat 64 (24 * (k + 1) + 16))
    (h8 : r' .x8 = eptr + BitVec.ofNat 64 (24 * V.c.point.length + 16))
    (hv : LimbsIn (r' .x23) (r' .x25) (Model.polyEvalRust product s)) (h11 : r' .x11 = 1#64)
    (h24 : r' .x24 = BitVec.ofNat 64 V.c.point.length) (hKR : KRg s kappaRegs1249 r') :
    (k + 1 < V.c.point.length → C1249 V (k + 1) r' M') ∧ (k + 1 = V.c.point.length → C1257 V r' M') := by
  have hH := hB.2.2.2.2.2
  obtain ⟨-, b, rfl, hba, hbs⟩ : 0 < 24 * V.c.point.length ∧ ∃ b : Hole, bE = [b] ∧ b.addr = eptr.toNat ∧
      b.size = alignSize (24 * V.c.point.length) := hbE.resolve_left fun h => by omega
  have hbm : b ∈ bP ++ bM ++ [b] := by simp
  have hob := own_block hO hH hbm
  have hal := Shared.le_alignSize (24 * V.c.point.length)
  have hnd := hH.2.1
  have hsub : ∀ d ∈ bP ++ bM, d ∈ bP ++ bM ++ [b] ∧ d ≠ b := fun d hd =>
    ⟨List.mem_append_left _ hd, fun e => by
      subst e; rw [List.nodup_append] at hnd; exact hnd.2.2 d hd d (List.mem_singleton_self d) rfl⟩
  have hFb : FrameW (fun a : Word => b.Mem a.toNat) M M' := hF.mono fun a ha => by
    simp only [Hole.Mem, Hole.stop]; omega
  obtain ⟨hB', hMid', hsk⟩ := mid_own hO hB hbm hsub hFb hc h2 hMid
  have hTr' := tr_own hTK hO hTr hH hbm (blk_keep hO hB hbm hFb).2.2.2
  have hOpt' := opts_snoc hk (by omega) hOpt hF w0 w8 w16
  have hKS' : KSl V s kappaSlots M' := fun q hq => by
    have hq1 : q.1 < 0x4e0 := by revert hq; generalize q = q'; revert q'; decide
    rw [hsk _ hq1]; exact hKS q hq
  have s238' := (hsk _ (by decide)).trans s238
  have hP : M'.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) =
      M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) := by
    have hca := hO.ca_lt
    have e : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)).toNat =
        V.ca.toNat + 32 := by
      rw [toNat_add_ofNat (by simp only [GenF.Layouts.KeccakClaim.point, GenF.Layouts.Vec.ptr]; omega)]; rfl
    rw [hdr_kept_w hO hB' ⟨by omega, by omega⟩, hdr_kept_w hO hB ⟨by omega, by omega⟩]
  refine ⟨fun hlt => ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, [b], hlt, hB', hTr', hMid', hbE, h15,
    hOpt', by rw [hP]; exact h22, h10, h8, hv, h11, h24, s238', hKS', hKR⟩, fun he => ⟨product, t1, pcap, pptr, bP,
    s, t2, mptr, bM, eptr, [b], hB', hTr', hMid', hbE, h15, ?_, hv, h24, s238', hKS', hKR⟩⟩
  rw [he, ← List.length_map (f := some), List.take_length] at hOpt'
  exact hOpt'

set_option rv_sym.heap true in
/-- **V-Z0** (`GZ0`, labels 1249 to 1256), from T's announced `TranscriptAtH.keep`. -/
theorem gZ0_of (hTK : TrKeepT) : GZ0 := by
  intro V L need k r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, hk, hB, hTr, hMid, hbE, h15, hOpt, h22, h10, h8,
    hv, h11, h24, s238, hKS, hKR⟩ := hC
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  -- the point's element `k`
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hcl, hcb, -⟩, -⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, -, hpv, -, hbs⟩ := hcl
  have hbv : ∀ b ∈ bp, b ∈ V.live := fun b hb => hcb b (by rw [hbs]; simp [hb])
  have rd := claim_vec_rd hO hB (off := 24) (by decide) (show EVecAtH V.m (V.ca + BitVec.ofNat 64 24) _ bp from hpv)
    hbv (z := k) hk
  dsimp only at rd
  obtain ⟨e0, e8, hal, hlo, hhi, v0, v1⟩ := rd
  generalize hPd : M.getMem (V.ca + BitVec.ofNat 64 (24 + 8)) = P at e0 e8 hal hlo hhi v0 v1
  have hx22 : r .x22 = P + BitVec.ofNat 64 (16 * k + 8) := by rw [h22, ← hPd]
  have hP8 : P + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64 = P + BitVec.ofNat 64 (16 * k) := by
    rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 8 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  -- `equalities`' block
  have hH := hB.2.2.2.2.2
  obtain ⟨-, b, rfl, hba, hbs⟩ : 0 < 24 * V.c.point.length ∧ ∃ b : Hole, bE = [b] ∧ b.addr = eptr.toNat ∧
      b.size = alignSize (24 * V.c.point.length) := hbE.resolve_left fun h => by omega
  have hob := own_block hO hH (b := b) (by simp)
  have hal2 := Shared.le_alignSize (24 * V.c.point.length)
  have hen := eptr.isLt
  have hA0 : eptr + BitVec.ofNat 64 (24 * k + 16) + 18446744073709551600#64 = eptr + BitVec.ofNat 64 (24 * k) := by
    rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 16 + 18446744073709551600#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  have hA8 : eptr + BitVec.ofNat 64 (24 * k + 16) + 18446744073709551608#64 =
      eptr + BitVec.ofNat 64 (24 * k + 8) := by
    rw [show 24 * k + 16 = (24 * k + 8) + 8 by omega, ← BitVec.ofNat_add_ofNat (24 * k + 8), BitVec.add_assoc,
      BitVec.add_assoc, show (BitVec.ofNat 64 8 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  have t0 : (eptr + BitVec.ofNat 64 (24 * k)).toNat = eptr.toNat + 24 * k := toNat_add_ofNat (by omega)
  have t8 : (eptr + BitVec.ofNat 64 (24 * k + 8)).toNat = eptr.toNat + 24 * k + 8 := toNat_add_ofNat (by omega)
  have t16 : (eptr + BitVec.ofNat 64 (24 * k + 16)).toNat = eptr.toNat + 24 * k + 16 :=
    toNat_add_ofNat (by omega)
  have hR := And.intro hB.1 (And.intro h10 hx22)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2498, 2514]
  · rw [hA0]; exact hW.heap (by omega) (by omega)
  · rw [hA0]; omega
  · rw [hA0]; exact hW.noCodeAt_of_code rfl (hW.heap (by omega) (by omega)) (by decide)
  · rw [hA8]; exact hW.heap (by omega) (by omega)
  · rw [hA8]; omega
  · rw [hA8]; exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (hW.heap (by omega) (by omega))
      (by decide)
  · exact hW.heap (by omega) (by omega)
  · omega
  · exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (hW.heap (by omega) (by omega)) (by decide)
  all_goals
    rw [hA0, hA8] at *
    have hX1 : eptr + BitVec.ofNat 64 (24 * k) ≠ eptr + BitVec.ofNat 64 (24 * k + 8) := fun e => by
      have := congrArg BitVec.toNat e; omega
    have hX2 : eptr + BitVec.ofNat 64 (24 * k) ≠ eptr + BitVec.ofNat 64 (24 * k + 16) := fun e => by
      have := congrArg BitVec.toNat e; omega
    have hX3 : eptr + BitVec.ofNat 64 (24 * k + 8) ≠ eptr + BitVec.ofNat 64 (24 * k + 16) := fun e => by
      have := congrArg BitVec.toNat e; omega
    have h10' : eptr + BitVec.ofNat 64 (24 * k + 16) + 24#64 = eptr + BitVec.ofNat 64 (24 * (k + 1) + 16) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 24 * k + 16 + 24 = 24 * (k + 1) + 16 by omega]
    have h22' : P + BitVec.ofNat 64 (16 * k + 8) + 16#64 =
        M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * (k + 1) + 8) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 * k + 8 + 16 = 16 * (k + 1) + 8 by omega, ← hPd]
    have hiff : eptr + BitVec.ofNat 64 (24 * k + 16) + 24#64 = r .x8 ↔ k + 1 = V.c.point.length := by
      rw [h10', h8]; constructor
      · intro e; have := congrArg BitVec.toNat e
        rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this; omega
      · intro e; rw [← e]
    have hKR' : ∀ r' : Reg → Word, r' .x9 = r .x9 → r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 →
        r' .x21 = r .x21 → r' .x26 = r .x26 → r' .x27 = r .x27 → KRg s kappaRegs1249 r' :=
      fun r' a9 a18 a19 a20 a21 a26 a27 q hq => by
        have := hKR q hq
        simp only [kappaRegs1249, List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [a9]; exact this
        · rw [a18]; exact this
        · rw [a19]; exact this
        · rw [a20]; exact this
        · rw [a21]; exact this
        · rw [a26]; exact this
        · rw [a27]; exact this
    have hxm := fun M' hF hc w0 w8 w16 r' h2 h15 h22 h10 h8 hv h11 h24 hKR =>
      z0_mk (r := r) (r' := r') (M' := M') hTK hO hk hB hTr hMid hbE hOpt s238 hKS hF hc w0 w8 w16 h2 h15 h22 h10
        h8 hv h11 h24 hKR
    first
      | (have hlt : k + 1 < V.c.point.length := by
           have := mt hiff.2 hc; have := hk; omega
         refine hk1 _ _ hlt ?_
         refine (hxm _ ?_ ?_ ?_ ?_ ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 hlt)
      | (refine hk2 _ _ ?_
         refine (hxm _ ?_ ?_ ?_ ?_ ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 (hiff.1 hc))
    · rv_frameTH
    · simp only [MachineState.code_setMem]
    · simp (disch := first | exact hX1 | exact hX2 | exact hX3) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
      exact h11
    · simp (disch := first | exact hX1 | exact hX2 | exact hX3 | exact hX3.symm) only [MachineState.getMem_setMem_ne,
        MachineState.getMem_setMem_eq]
      rw [hP8, v0]
    · simp only [MachineState.getMem_setMem_eq]
      rw [v1]
    · exact Tactic.rf_get_x2 ..
    · exact (Tactic.rf_get_x15 ..).trans h15
    · exact (Tactic.rf_get_x22 ..).trans h22'
    · exact (Tactic.rf_get_x10 ..).trans h10'
    · exact (Tactic.rf_get_x8 ..).trans h8
    · unfold LimbsIn at hv ⊢; rw [Tactic.rf_get_x23, Tactic.rf_get_x25]; exact hv
    · exact (Tactic.rf_get_x11 ..).trans h11
    · exact (Tactic.rf_get_x24 ..).trans h24
    · exact hKR' _ (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x21 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)


/-! ## A heap callee at a cut -/

/-- The allocator's high mark is at least the heap's bottom. -/
theorem hi_ge_bottom {ae : AllocEnv} {h : LHeap} {live : List Hole} (hg : GhostOk ae h live)
    (hbt : ae.bottom ≤ ae.top) : ae.bottom ≤ h.list.hi := by
  obtain ⟨hb, ht, hc, -⟩ := hg
  unfold HoleList.hi topOf
  split
  · rename_i x hx
    have := hc.hole x (List.mem_of_getLast? hx)
    split <;> omega
  · omega

/-- **The heap after a heap callee** entered at a cut whose own blocks are `bs`: the callee's new blocks `bufs`
appended, its drift `D` charged; the entry's blocks' words kept where its `Out` misses them. -/
theorem heap_call {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs bufs : List Hole} {spent D : Nat} {M M' : MachineState} (hH : Heap V bs spent M)
    {g' : LHeap} {live' : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    (hA' : AllocAt V.env.alloc M' g' live') (hr : PostRel (bs ++ V.live) [] (V.τ + spent) D live')
    (hp : live'.Perm (bufs ++ (bs ++ V.live))) (hfr : ∀ b ∈ bufs, b ∉ bs ++ V.live)
    (hF : FrameW (HeapW V.env (bs ++ V.live) [] Out regs M) M M')
    (hOL : ∀ b ∈ V.live, ∀ a : Word, b.Mem a.toNat → ¬ Out regs M a) :
    Heap V (bs ++ bufs) (spent + D) M' := by
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := hH
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hsl := hO.pre.2.stackLimit_ge
  have hss := V.env.stat_le_stack
  have hp' : live'.Perm ((bs ++ bufs) ++ V.live) := hp.trans (by
    rw [← List.append_assoc, List.append_assoc bs]
    exact (List.perm_append_comm.append_right _).trans (by rw [List.append_assoc]))
  have hnd' := hp'.nodup_iff.1 (canon_nodup hA'.1.2.2.1)
  have hbt : V.env.alloc.bottom ≤ V.env.alloc.top := by rw [i11, i12]; omega
  refine ⟨⟨g', BytecodeNew.AllocAt.perm hA' hp', ?_⟩, (List.nodup_append.1 hnd').1, fun b hb => ?_,
    fun b hb a ha => ?_⟩
  · by_cases hroom : V.τ + spent + D ≤ V.env.alloc.top
    · have := PostRel.hi_le hat.1 hhi hA'.1 hr hroom (le_trans (hi_ge_bottom hat.1 hbt) hhi)
      omega
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  · rcases List.mem_append.1 hb with hb | hb
    · exact ⟨(hbs b hb).1, by have := (hbs b hb).2; omega⟩
    · have hn := hfr b hb
      refine ⟨fun h => hn (List.mem_append_right _ h), ?_⟩
      have := hr.2 b (hp.mem_iff.2 (List.mem_append_left _ hb)) hn
      omega
  · refine (hF a fun hw => ?_).trans (hlv b hb a ha)
    have hcb := hO.blk hb
    simp only [Hole.Mem, Hole.stop] at ha hcb
    rcases hw with ⟨h1, -⟩ | h | ⟨h1, -⟩ | ⟨-, -, hp⟩
    · omega
    · exact hOL b hb a ⟨ha.1, by simp only [Hole.stop]; omega⟩ h
    · rw [i1] at h1; omega
    · exact hp ⟨b, List.mem_append_right _ hb, by simp, ⟨ha.1, by simp only [Hole.stop]; omega⟩⟩

/-- **Every cut's common part after a heap callee** entered at `sp`, whose `Out` is in the contract's write set
and misses the entry's blocks; the saved registers' slots, the static data and the code given. -/
theorem base_call {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs bufs : List Hole} {spent D : Nat} {r r' : Reg → Word} {M M' : MachineState} (hB : Base V bs spent r M)
    {g' : LHeap} {live' : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    (h2r : regs .x2 = V.sp)
    (hA' : AllocAt V.env.alloc M' g' live') (hr : PostRel (bs ++ V.live) [] (V.τ + spent) D live')
    (hp : live'.Perm (bufs ++ (bs ++ V.live))) (hfr : ∀ b ∈ bufs, b ∉ bs ++ V.live)
    (hF : FrameW (HeapW V.env (bs ++ V.live) [] Out regs M) M M')
    (hOW : ∀ a, Out regs M a → Wr V a) (hOL : ∀ b ∈ V.live, ∀ a : Word, b.Mem a.toNat → ¬ Out regs M a)
    (hsv : Saved V M') (hS : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V (bs ++ bufs) (spent + D) r' M' := by
  have hfrm := hO.frame
  have hspn := sp_toNat hO
  refine ⟨h2, hsv, fun a ha => (hF a fun hw => ha ?_).trans (hB.2.2.1 a ha), hS, hc.trans hB.2.2.2.2.1,
    heap_call hO hB.2.2.2.2.2 hA' hr hp hfr hF hOL⟩
  rcases hw with ⟨h1, h2'⟩ | h | h | ⟨h1, h2', hp'⟩
  · rw [h2r] at h2'; exact Or.inl ⟨h1, by rw [hO.sp0]; omega⟩
  · exact hOW a h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2', fun ⟨b, hb, _, hm⟩ =>
      hp' ⟨b, List.mem_append_right _ hb, by simp, hm⟩⟩))

/-! ## V-Z, the call (labels 1257 to 1266): the first `sumcheck` -/

/-- **The first `sumcheck`'s panic is the layer's**, every step before it succeeding. -/
theorem vlFail_sc1 {shape : Model.KeccakShape} {step : Nat} {c : KeccakClaim} {t t1 tg t2 : Model.TState}
    {product : List E} {s : E} (hns : (Model.TM.nextScalars 47).run t = some (product, t1))
    (hpc : (vlCheck1 shape step c product).run t1 = some ((), t1))
    (hg : (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg))
    (hs : Model.TM.sample.run tg = some (s, t2))
    (hf : sumcheckFail 3 (c.point.map some) ([], Model.polyEvalRust product s) t2) : vlFail shape step c t :=
  Or.inr ⟨product, t1, hns, t1, hpc, Or.inr ⟨tg, hg, s, t2, hs, Or.inl hf⟩⟩

/-- `OffFree` for a larger live set. -/
theorem offFree_mono {env : EnvH} {live live' : List Hole} {a : Word} {n : Nat} (h : OffFree env live a n)
    (hl : ∀ b ∈ live, b ∈ live') : OffFree env live' a n := by
  rcases h with h | h | ⟨b, hb, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, hl b hb, h1, h2⟩)

/-- **A transcript callee's slot in the frame**: T's `TranscSlotPre` for the transcript at a cut, its slot at
`sp + off`, for any live set holding the entry's. -/
theorem tslot_pre {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {tk : Model.TState} {M : MachineState} (hT : Tr V bs tk M) {live : List Hole}
    (hlv : ∀ b ∈ V.live, b ∈ live) {off n : Nat} (ho : off + n ≤ 0x4e0) (h8 : off % 8 = 0) (hn : 0 < n) :
    TranscSlotPre V.env live V.bs V.sp V.tr (V.sl off) n tk M := by
  obtain ⟨-, -, ⟨hbl, ⟨-, -, hrq, -⟩, hoffT, hoffP, -⟩, -, -, -⟩ := hO.vl
  have hpre := tpre_of hO hT
  have hq : proofAddr M V.tr = proofAddr V.m V.tr := hT.2
  have htt := tr_top hO
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hwf := hO.pre.2.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO (by omega)
  rw [hO.sp0, show V.regs .x11 = V.tr from rfl] at hrq
  unfold ReadOk at hrq
  simp only [GenF.Layouts.Proof.byteSize] at hrq
  refine ⟨fun b hb => hlv b (hbl b hb), hpre, offFree_mono hoffT hlv, by rw [hq]; exact offFree_mono hoffP hlv,
    .inr (.inl ⟨by omega, by omega⟩), by omega, .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩),
    .inl (by simp only [Ent.tr] at htt ⊢; omega), ?_, fun b hb => ?_⟩
  · rw [hq]
    unfold Apart
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · right; simp only [GenF.Layouts.Proof.byteSize]; omega
    · left; omega
  · have := hT.1.proof.heap b hb
    unfold InHeapB at this
    unfold Apart
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    left; omega

/-- **The peak covers the first `sumcheck`**: the charges up to `equalities` and its peak. -/
theorem vlPR_ge_sc1 {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    spentZ V + scP 3 V.c.point.length ≤ vlPR V.regs V.m := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -⟩, hva⟩ := hO.vl
  obtain ⟨h12, -, -, -, -, h4, hle, h59, -⟩ := hva
  obtain ⟨bm, bp, bw, -, -, hpv, -, -⟩ := hkc
  obtain ⟨cp, pp, -, -, hlen, -, -⟩ := evec_ebuf hpv
  have e : V.regs .x15 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) =
      V.regs .x15 + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.point + BitVec.ofNat 64 GenF.Layouts.Vec.len := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  unfold vlPR vlP spentZ
  rw [e, hlen, h12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show V.shape.logSteps < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show V.c.point.length < 2 ^ 64 by omega)]
  simp only [Ent.pb]
  have := ekD_le_ekP (V.c.point.length - (V.shape.logSteps - 4))
  have e47 : nsD 47 = nsP 47 := rfl
  omega


/-- **`equalities` as `sumcheck`'s input**: readable, in a block in use, apart from the transcript, aligned, and its
`Option<E>`s, in any memory keeping its bytes. -/
theorem eqs_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M M1 : MachineState} (hB : Base V bs spent r M) {eptr : Word}
    {bE : List Hole} (hbE : BufH eptr (24 * V.c.point.length) bE) (hbs : ∀ b ∈ bE, b ∈ bs)
    (hOp : OptionsAtH M eptr (V.c.point.map some))
    (hk' : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → M1.getMem a = M.getMem a) :
    ReadOk V.env V.sp eptr (GenF.Layouts.OptionE.byteSize * (V.c.point.map some).length) ∧
      OffFree V.env (bs ++ V.live) eptr (GenF.Layouts.OptionE.byteSize * (V.c.point.map some).length) ∧
      (GenF.Layouts.OptionE.byteSize * (V.c.point.map some).length = 0 ∨
        Apart eptr (GenF.Layouts.OptionE.byteSize * (V.c.point.map some).length) V.tr
          GenF.Layouts.Transcript.byteSize) ∧
      (V.c.point.map some = [] ∨ eptr.toNat % 8 = 0) ∧
      ∀ k (h : k < (V.c.point.map some).length),
        OptEAtH M1 (eptr + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
          ((V.c.point.map some)[k].map Model.limbs) := by
  simp only [List.length_map, GenF.Layouts.OptionE.byteSize, GenF.Layouts.Transcript.byteSize]
  rcases hbE with ⟨h0, rfl⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · have hl : V.c.point = [] := List.length_eq_zero_iff.1 (by omega)
    simp [hl, ReadOk, OffFree]
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hbm := hbs b (List.mem_singleton_self b)
  have hob := own_block hO hB.2.2.2.2.2 hbm
  have hal := Shared.le_alignSize (24 * V.c.point.length)
  have htt := tr_top hO
  have hfr := hO.frame
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  refine ⟨.inr ⟨?_, .inl (by omega)⟩, .inr (.inr ⟨b, List.mem_append_left _ hbm, by omega, by omega⟩),
    .inr (.inl (by simp only [Ent.tr] at htt ⊢; omega)), .inr (by omega), fun k hk => ?_⟩
  · rw [show eptr.toNat / 8 * 8 = eptr.toNat by omega]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hW.heap (by omega) (by omega)
  · have e := hOp.2 k (by simpa using hk)
    simp only [List.getElem_map, Option.map_some, OptEAtH, EAtH, Spec.Transcript.OptionEAt, EAt,
      GenF.Layouts.OptionE.tagOffset, GenF.Layouts.OptionE.Some.tag, GenF.Layouts.OptionE.Some.f0,
      GenF.Layouts.E.c0, GenF.Layouts.E.c1, Rv64mc.Layouts.OptionE.tagOffset, Rv64mc.Layouts.OptionE.Some.tag,
      Rv64mc.Layouts.OptionE.Some.f0, Rv64mc.Layouts.E.c0, Rv64mc.Layouts.E.c1, GenF.Layouts.OptionE.byteSize,
      BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at e ⊢
    obtain ⟨e0, e1, e2⟩ := e
    refine ⟨(hk' _ ?_).trans e0, (hk' _ ?_).trans e1, (hk' _ ?_).trans e2⟩ <;>
      rw [toNat_add_ofNat (by omega)] <;> omega


/-- **A buffer of `E`s is kept** where its block's words are. -/
theorem ebuf_blk {M M' : MachineState} {ptr : Word} {cap : Nat} {xs : List E} {c : List Hole}
    (hE : EBuf M ptr cap xs c) (hk : ∀ d ∈ c, ∀ a : Word, d.Mem a.toNat → M'.getMem a = M.getMem a) :
    EBuf M' ptr cap xs c := by
  obtain ⟨hbuf, hle, hlt, hl, he⟩ := hE
  refine ⟨hbuf, hle, hlt, hl, fun k hk' => ?_⟩
  simp only [List.length_map] at hk'
  obtain ⟨h0, h1⟩ := he k (by simpa using hk')
  rcases hbuf with ⟨h0c, -⟩ | ⟨-, d, rfl, hda, hds⟩
  · simp only [GenF.Layouts.E.byteSize] at h0c; omega
  have hal := Shared.le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hal hds hlt
  refine ⟨(hk d (by simp) _ ?_).trans h0, (hk d (by simp) _ ?_).trans h1⟩
  · simp only [Hole.Mem, Hole.stop, Layouts.E.c0, Layouts.E.byteSize, BitVec.add_zero, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  · simp only [Hole.Mem, Hole.stop, Layouts.E.c1, Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- **`Mid` is kept** where the frame's words below `0x68` and the product's and `mu`'s blocks
are. -/
theorem mid_keep {V : Ent} {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {s : E} {t2 : Model.TState} {mptr : Word} {bM : List Hole} {M M' : MachineState}
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M)
    (hsk : ∀ off, off + 8 ≤ 0x68 → M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hbk : ∀ d ∈ bP ++ bM, ∀ a : Word, d.Mem a.toNat → M'.getMem a = M.getMem a) :
    Mid V product t1 pcap pptr bP s t2 mptr bM M' := by
  obtain ⟨hPr, hPC, hSm, ⟨⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩, s38⟩, hEL, s40, s48, s60, s50, s58⟩ := hMid
  have hE : EBuf M mptr 16 (Model.instanceWeightsRust s) bM := ⟨hbuf, by rw [weights_length], hmlt, hEL⟩
  have hE' := ebuf_blk hE fun d hd => hbk d (List.mem_append_right _ hd)
  exact ⟨⟨hPr.1, hPr.2.1, ebuf_blk hPr.2.2 fun d hd => hbk d (List.mem_append_left _ hd)⟩, hPC, hSm,
    ⟨⟨(hsk _ (by decide)).trans s30, (hsk _ (by decide)).trans s28, hbuf, hm8, hmlt,
      (hsk _ (by decide)).trans s8, (hsk _ (by decide)).trans s10⟩, (hsk _ (by decide)).trans s38⟩, hE'.2.2.2,
    (hsk _ (by decide)).trans s40, (hsk _ (by decide)).trans s48, (hsk _ (by decide)).trans s60,
    (hsk _ (by decide)).trans s50, (hsk _ (by decide)).trans s58⟩

/-- The write set of a transcript callee entered at `sp` with its slot at `sp + 0x2b0` (`n` bytes). -/
abbrev CallW (V : Ent) (live : List Hole) (n : Nat) (M : MachineState) : Word → Prop :=
  HeapW V.env live [] (fun _ _ a => ((V.sl 0x2b0).toNat ≤ a.toNat ∧ a.toNat < (V.sl 0x2b0).toNat + n) ∨
    TrOut V.tr a) (fun _ => V.sp) M

/-- **What a transcript callee keeps**: the frame outside its slot, the blocks in use, the transcript's proof
reference; its `Out` is in the contract's write set and misses the entry's blocks. -/
theorem callW_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {live : List Hole} (hlv : ∀ d ∈ live, d.addr + d.size ≤ 0x78000000) {n : Nat} (hn : n ≤ 0x30)
    {M M' : MachineState} (hF : FrameW (CallW V live n M) M M') :
    (∀ off, off < 0x4e0 → (off + 8 ≤ 0x2b0 ∨ 0x2b0 + n ≤ off) →
        M'.getMem (V.sl off) = M.getMem (V.sl off)) ∧
      (∀ d ∈ live, ∀ a : Word, d.Mem a.toNat → M'.getMem a = M.getMem a) ∧
      (∀ a, ((V.sl 0x2b0).toNat ≤ a.toNat ∧ a.toNat < (V.sl 0x2b0).toNat + n) ∨ TrOut V.tr a → Wr V a) ∧
      (∀ b ∈ V.live, ∀ a : Word, b.Mem a.toNat →
        ¬ (((V.sl 0x2b0).toNat ≤ a.toNat ∧ a.toNat < (V.sl 0x2b0).toNat + n) ∨ TrOut V.tr a)) := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have htt := tr_top hO
  have hsl := hO.pre.2.stackLimit_ge
  have hss := V.env.stat_le_stack
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have t2b : (V.sl 0x2b0).toNat = V.top.toNat - 0x4e0 + 0x2b0 := sl_toNat hO (by decide)
  refine ⟨fun off ho h => ?_, fun d hd a ha => ?_, fun a ha => ?_, fun b hb a ha hw => ?_⟩
  · have t : (V.sl off).toNat = _ := sl_toNat hO ho
    refine hF _ fun hw => ?_
    rcases hw with ⟨-, h1⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    all_goals simp only [Ent.tr] at h1 htt; omega
  · refine hF _ fun hw => ?_
    rcases hw with ⟨h1, -⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ | ⟨-, -, hp⟩
    rotate_left 4
    · exact hp ⟨d, hd, by simp, ha⟩
    all_goals
      have := hlv d hd
      simp only [Hole.Mem, Hole.stop] at ha
      simp only [Ent.tr] at h1 htt
      omega
  · rcases ha with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨by omega, by rw [hO.sp0]; omega⟩
    · exact Or.inr (Or.inl (Or.inr h))
  · have hcb := hO.blk hb
    simp only [Hole.Mem, Hole.stop] at ha hcb
    simp only [TrOut, Ent.tr] at hw htt
    omega


/-- `(x, x + n)` and `(y, y + k)` apart, as numbers. -/
theorem slot_ne {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {a b : Nat} (ha : a < 0x4e0) (hb : b < 0x4e0) (h : a ≠ b) : V.sl a ≠ V.sl b := fun e => by
  have t1 : (V.sl a).toNat = _ := sl_toNat hO ha
  have t2 : (V.sl b).toNat = _ := sl_toNat hO hb
  rw [e] at t1; omega

/-- **Label 1267 from the first `sumcheck`'s return**: `C1257`'s facts at `M`, the slot store at label 1263, and the
callee's frame, heap post and Model post. -/
theorem z1_post {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {eptr : Word} {bE : List Hole} {r r' : Reg → Word}
    {M m1 : MachineState} (hB : Base V (bP ++ bM ++ bE) (spentZ V) r M) (hTr : Tr V (bP ++ bM ++ bE) t2 M)
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) (hbE : BufH eptr (24 * V.c.point.length) bE)
    (s238 : M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length) (hKS : KSl V s kappaSlots M)
    (hF : FrameW (CallW V (bP ++ bM ++ bE ++ V.live) 40 (M.setMem (V.sl 0x210) eptr)) (M.setMem (V.sl 0x210) eptr)
      m1) (hS : V.env.Static m1) (hc : m1.code = M.code)
    {h' : LHeap} {live' : List Hole} (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ bM ++ bE ++ V.live) [] (V.τ + spentZ V) (scD V.c.point.length) live')
    (hm : match (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (V.c.point.map some)).run t2 with
      | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ (bP ++ bM ++ bE ++ V.live)) ∧
          (∀ b ∈ bufs, b ∉ bP ++ bM ++ bE ++ V.live) ∧
          EVecAtH m1 (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
          EAtH m1 (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH V.env m1 V.tr t' V.bs ∧ proofAddr m1 V.tr = proofAddr (M.setMem (V.sl 0x210) eptr) V.tr
      | none => live'.Perm (bP ++ bM ++ bE ++ V.live) ∧
          m1.getMem (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
            BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
          ErrWordOk m1 (V.sl 0x2b0 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0) ∧
          ¬ sumcheckFail 3 (V.c.point.map some) ([], Model.polyEvalRust product s) t2)
    (h2 : r' .x2 = V.sp) (h20 : r' .x20 = V.tr) (hKR : KRg s kappaRegs r') : C1267 V r' m1 := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have htt := tr_top hO
  have hH := hB.2.2.2.2.2
  have e : bP ++ bM ++ bE ++ V.live = (bP ++ bM ++ bE) ++ V.live := by simp only [List.append_assoc]
  have hlvb : ∀ d ∈ bP ++ bM ++ bE ++ V.live, d.addr + d.size ≤ 0x78000000 := fun d hd => by
    rw [e] at hd
    rcases List.mem_append.1 hd with hd | hd
    · exact (own_block hO hH hd).2.1
    · exact (live_block hO hH hd).2.1
  obtain ⟨hsk1, hbk1, hOW, hOL⟩ := callW_facts hO hlvb (by decide) hF
  -- the slot store of label 1263
  have t210 : (V.sl 0x210).toNat = V.top.toNat - 0x4e0 + 0x210 := sl_toNat hO (by decide)
  have hK0 : KeepHi V M (M.setMem (V.sl 0x210) eptr) := KeepHi.store (by omega) (by omega)
  have hsk : ∀ off, off < 0x4e0 → off ≠ 0x210 → (off + 8 ≤ 0x2b0 ∨ 0x2d8 ≤ off) →
      m1.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho hne h => by
    rw [hsk1 off ho h, MachineState.getMem_setMem_ne (slot_ne hO ho (by decide) hne)]
  have hbk : ∀ d ∈ (bP ++ bM ++ bE) ++ V.live, ∀ a : Word, d.Mem a.toNat → m1.getMem a = M.getMem a :=
    fun d hd a ha => by
      rw [hbk1 d (by rw [e]; exact hd) a ha]
      refine hK0 a fun h => ?_
      have := hlvb d (by rw [e]; exact hd)
      simp only [Hole.Mem, Hole.stop] at ha; omega
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hMid' : Mid V product t1 pcap pptr bP s t2 mptr bM m1 :=
    mid_keep hMid (fun off ho => hsk off (by omega) (by omega) (.inl (by omega)))
      fun d hd => hbk d (List.mem_append_left _ (List.mem_append_left _ (by simpa using hd)))
  have hKS' : KSl V s kappaSlots m1 := fun q hq => by
    have hq1 : q.1 < 0x4e0 ∧ q.1 ≠ 0x210 ∧ q.1 + 8 ≤ 0x2b0 := by
      revert hq; generalize q = q'; revert q'; decide
    rw [hsk _ hq1.1 hq1.2.1 (.inl hq1.2.2)]; exact hKS q hq
  have s210 : m1.getMem (V.sl 0x210) = eptr := by
    rw [hsk1 _ (by decide) (.inl (by decide)), MachineState.getMem_setMem_eq]
  have s238' : m1.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length :=
    (hsk _ (by decide) (by decide) (.inl (by decide))).trans s238
  have hsk0 : ∀ off, off < 0x4e0 → off ≠ 0x210 →
      (M.setMem (V.sl 0x210) eptr).getMem (V.sl off) = M.getMem (V.sl off) := fun off ho hne =>
    MachineState.getMem_setMem_ne (slot_ne hO ho (by decide) hne)
  have hB1 : Base V (bP ++ bM ++ bE) (spentZ V) r (M.setMem (V.sl 0x210) eptr) :=
    base_keep hO hB hK0 (static_keep hB.2.2.2.1 hK0) (by simp only [MachineState.code_setMem])
      (fun k hk => by
        have hk' : k < 13 := by simpa [savedRegs] using hk
        rw [hsk0 _ (by omega) (by omega)]; exact hB.2.1 k hk) hB.1
  rw [e] at hF hr
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, hMid', hbE, s210, s238', h20, hKS', hKR, ?_⟩
  split at hm
  · rename_i point c t' hrun
    rw [hrun]
    obtain ⟨bufs, hp, hfrs, hev, hea, hT, hq⟩ := hm
    rw [e] at hp hfrs
    refine ⟨bufs, base_call hO hB1 rfl hA' hr hp hfrs hF hOW hOL hsv hS
      (by rw [hc]; simp only [MachineState.code_setMem]) h2, ⟨hT, ?_⟩, ?_⟩
    · rw [hq]
      exact (show proofAddr (M.setMem (V.sl 0x210) eptr) V.tr = proofAddr M V.tr from
        hK0 _ fun h => by
          simp only [Ent.tr, GenF.Layouts.Transcript.proof] at h htt
          rw [toNat_add_ofNat (by omega)] at h; omega).trans hTr.2
    · obtain ⟨cap, ptr, hcap, hptr, hlen, hclt, hE⟩ := evec_ebuf hev
      simp only [Ent.sl, BitVec.add_assoc, BitVec.ofNat_add_ofNat, GenF.Layouts.VecEE.f0, GenF.Layouts.VecEE.f1,
        GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Nat.add_zero] at hcap hptr hlen hea ⊢
      simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
        Nat.reduceAdd] at hptr hlen hea
      have hcl : cap < 2 ^ 60 := by have := hE.2.2.1; simp only [GenF.Layouts.E.byteSize] at this; omega
      refine ⟨?_, ?_, hlen, hea.1, hea.2⟩
      · rw [hcap]; intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt] at this
        simp at this; omega
      · rw [hptr, hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt]; exact hE
  · rename_i hrun
    rw [hrun]
    obtain ⟨hp, htag, -, hnf⟩ := hm
    rw [e] at hp
    have hr0 : PostRel ((bP ++ bM ++ bE) ++ V.live) [] (V.τ + spentZ V) 0 live' :=
      ⟨fun b hb _ => hp.mem_iff.2 hb, fun b hb hbl => absurd (hp.mem_iff.1 hb) hbl⟩
    have hB' := base_call (bufs := []) (D := 0) hO hB1 rfl hA' hr0 (by simpa using hp) (by simp) hF hOW hOL hsv hS
      (by rw [hc]; simp only [MachineState.code_setMem]) h2
    simp only [List.append_nil, Nat.add_zero] at hB'
    refine ⟨hB', ?_, hnf⟩
    simpa [GenF.Layouts.ResultVecEE.tagOffset] using htag

set_option maxHeartbeats 400000 in
-- one executor run: 10 instructions and `sumcheck`, its pre's 19 side goals closed from the frame's facts
set_option rv_sym.heap true in
/-- **V-Z, the call** (`GZ1`, labels 1257 to 1266), from T's announced `TranscriptAtH.keep`. -/
theorem gZ1_of (hTK : TrKeepT) : GZ1 := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, hB, hTr, hMid, hbE, h15, hOpt, hv, h24, s238,
    hKS, hKR⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nS, hS, hnS⟩ := hO.callees.2.2.2.2.2.2.2.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkS : V.env.stackLimit.toNat + nS ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hstop := hO.hstop
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  have hS0 := hB.2.2.2.1
  have s40 : M.getMem (V.sp + 64#64) = V.tr := hMid.2.2.2.2.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have t528 : (V.sp + 528#64).toNat = V.top.toNat - 0x4e0 + 528 := sl_toNat hO (by decide)
  have hk1 : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → (M.setMem (V.sp + 528#64) eptr).getMem a = M.getMem a :=
    fun a ha => MachineState.getMem_setMem_ne fun e => by subst e; omega
  have hts : True → TranscSlotPre V.env (bP ++ bM ++ bE ++ V.live) V.bs V.sp V.tr (V.sl 0x2b0) 40 t2
      (M.setMem (V.sp + 528#64) eptr) := fun _ =>
    tslot_pre hO (tr_keep hTK hO hTr (KeepHi.store (by omega) (by omega)) : Tr V (bP ++ bM ++ bE) t2 _)
      (fun b hb => List.mem_append_right _ hb) (by decide) (by decide) (by decide)
  have heq := fun (_ : True) => eqs_facts hO hB hbE (fun b hb => List.mem_append_right _ hb) hOpt hk1
  clear hk1
  have hR := And.intro hB.1 (And.intro h15 (And.intro hv h24))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2534] with [hL, hnS] using [hS t2 V.bs (Model.polyEvalRust product s) (V.c.point.map some)
    (bP ++ bM ++ bE ++ V.live) [] (V.τ + spentZ V)]
  · exact (hts trivial).1
  · rw [s40]; exact (hts trivial).2.1.1
  · rw [s40]; exact (hts trivial).2.1.2.1
  · rw [s40]; exact (hts trivial).2.1.2.2.1
  · rw [s40]; exact (hts trivial).2.1.2.2.2
  · rw [s40]; exact (hts trivial).2.2.1
  · rw [s40]; exact (hts trivial).2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.1
  · rw [s40]; exact (hts trivial).2.2.2.2.2.2.2.1
  · rw [s40]; exact (hts trivial).2.2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.2
  · rw [List.length_map]; rfl
  · exact (heq trivial).1
  · exact (heq trivial).2.1
  · rw [s40]; exact (heq trivial).2.2.1
  · exact (heq trivial).2.2.2.1
  · exact (heq trivial).2.2.2.2
  · exact ⟨g, Drop.VecVecForm.allocAt_above hat fun a ha => MachineState.getMem_setMem_ne fun e => by subst e; omega,
      by simp, hhi⟩
  · obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
    have hl59 : V.c.point.length < 2 ^ 59 := hva.2.2.2.2.2.2.2.1
    rcases hs_2 with hr | hf
    · left; intro hroom; apply hr
      have := vlPR_ge_sc1 hO
      have el : (BitVec.ofNat 64 V.c.point.length).toNat = V.c.point.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold Room at hroom ⊢
      rw [el, show (3#64).toNat = 3 from rfl]
      simp only [scP, spentZ] at this hroom ⊢
      omega
    · right
      obtain ⟨tg, hg, hsm⟩ := hMid.2.2.1
      exact vlFail_sc1 hMid.1.1 hMid.2.1 hg hsm hf
  · obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
    have hl59 : V.c.point.length < 2 ^ 59 := hva.2.2.2.2.2.2.2.1
    obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    have el : (BitVec.ofNat 64 V.c.point.length).toNat = V.c.point.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [el] at hr
    rw [show (3#64).toNat = 3 from rfl, s40] at hm
    refine hk _ _ (z1_post hO hB hTr hMid hbE s238 hKS ?_ hret1_15
      (hret1_17.trans (by simp only [MachineState.code_setMem])) hA' hr hm (Tactic.rf_get_x2 ..) ?_ ?_)
    · intro a ha
      refine hret1_14 a fun hw => ha ?_
      rcases hw with h | (h | h) | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · have h' : (M.getMem (V.sp + 64#64)).toNat ≤ a.toNat ∧
            a.toNat < (M.getMem (V.sp + 64#64)).toNat + GenF.Layouts.Transcript.byteSize := h
        rw [s40] at h'
        exact Or.inr (Or.inl (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact (Tactic.rf_get_x20 ..).trans s40
    · intro q hq
      simp only [kappaRegs, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Tactic.rf_get_x9]; exact hKR (.x9, 2, false) (by simp [kappaRegs1249])
      · rw [Tactic.rf_get_x18]; exact hKR (.x18, 1, false) (by simp [kappaRegs1249])
      · rw [Tactic.rf_get_x19]; exact hKR (.x19, 3, false) (by simp [kappaRegs1249])
      · rw [Tactic.rf_get_x21]; exact hKR (.x21, 15, false) (by simp [kappaRegs1249])
      · rw [Tactic.rf_get_x26]; exact hKR (.x26, 3, true) (by simp [kappaRegs1249])
      · rw [Tactic.rf_get_x27]; exact hKR (.x27, 15, true) (by simp [kappaRegs1249])


/-- The charges up to `mu`'s buffer. -/
abbrev spentW (V : Ent) : Nat := nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256

set_option maxHeartbeats 570000 in
-- the cut's 22 conjuncts rebuilt through four stores, a call and the allocation's heap
/-- **Label 1249 at `k = 0`** from label 1185's facts, the two spills of labels 1216 and 1217, `equalities`' block
`q` allocated (`AllocNew` after the `used` store at `M2`), and the stores of labels 1237 and 1238. -/
theorem z_mk (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {r r' : Reg → Word} {M m1 M2 : MachineState}
    {g g' : LHeap} {q : Nat} {eptr : Word} (hlen0 : 0 < V.c.point.length)
    (hB : Base V (bP ++ bM) (spentW V) r M) (hTr : Tr V (bP ++ bM) t2 M)
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) (hKS : KSl V s kappaSlots1185 M)
    (hKR : KRg s kappaRegs1185 r)
    (hf1 : ∀ a, ¬ (StepW V.env (bP ++ bM ++ V.live) V.sp a ∨ a = V.sp + 688#64 ∨ a = V.sp + 688#64 + 8 ∨
      a = V.sp + 688#64 + 16) → m1.getMem a = ((M.setMem (V.sp + 400#64) (r .x22)).setMem (V.sp + 520#64)
        (r .x8)).getMem a)
    (hM2 : ∀ a, a.toNat < 0xa0002008 ∨ 0xa0002010 ≤ a.toNat → M2.getMem a = m1.getMem a)
    (hN : AllocNew V.env g (bP ++ bM ++ V.live) (V.τ + spentW V) (24 * V.c.point.length) 8 q g' M2)
    (hS : V.env.Static m1) (hc : m1.code = M.code) (hc2 : M2.code = m1.code) (hq : eptr.toNat = q)
    (h2 : r' .x2 = V.sp) (h15 : r' .x15 = eptr)
    (h22 : r' .x22 = M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) +
      8#64)
    (h10 : r' .x10 = eptr + 16#64) (h8 : r' .x8 = eptr + BitVec.ofNat 64 (24 * V.c.point.length + 16))
    (hv : LimbsIn (r' .x23) (r' .x25) (Model.polyEvalRust product s)) (h11 : r' .x11 = 1#64)
    (h24 : r' .x24 = BitVec.ofNat 64 V.c.point.length)
    (hKR' : ∀ q ∈ kappaRegs1249, r' q.1 = r q.1) :
    C1249 V 0 r' ((M2.setMem (V.sp + 568#64) (BitVec.ofNat 64 V.c.point.length)).setMem (V.sp + 392#64) (r .x20))
    := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  obtain ⟨⟨g0, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have tq : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (by decide)
  have t8 : (V.sp + 688#64 + 8).toNat = V.top.toNat - 0x4e0 + 696 := by rw [BitVec.toNat_add, tq]; simp; omega
  have t16 : (V.sp + 688#64 + 16).toNat = V.top.toNat - 0x4e0 + 704 := by rw [BitVec.toNat_add, tq]; simp; omega
  have t400 : (V.sp + 400#64).toNat = V.top.toNat - 0x4e0 + 400 := sl_toNat hO (by decide)
  have t520 : (V.sp + 520#64).toNat = V.top.toNat - 0x4e0 + 520 := sl_toNat hO (by decide)
  have t568 : (V.sp + 568#64).toNat = V.top.toNat - 0x4e0 + 568 := sl_toNat hO (by decide)
  have t392 : (V.sp + 392#64).toNat = V.top.toNat - 0x4e0 + 392 := sl_toNat hO (by decide)
  set M' := (M2.setMem (V.sp + 568#64) (BitVec.ofNat 64 V.c.point.length)).setMem (V.sp + 392#64) (r .x20) with hM'
  -- what the four stores and the call change: the stack below `top`, the allocator's static, the free heap
  have hFW : FrameW (StepW V.env (bP ++ bM ++ V.live) V.top) M M' := by
    intro a ha
    have n0 : a ≠ V.sp + 392#64 := by rintro rfl; exact ha (StepW.stack (by omega) (by omega))
    have n1 : a ≠ V.sp + 568#64 := by rintro rfl; exact ha (StepW.stack (by omega) (by omega))
    have n2 : a.toNat < 0xa0002008 ∨ 0xa0002010 ≤ a.toNat := by
      by_contra h; exact ha (StepW.static (by rw [i1]; omega) (by rw [i1, i2]; omega))
    have n3 : ¬ (StepW V.env (bP ++ bM ++ V.live) V.sp a ∨ a = V.sp + 688#64 ∨ a = V.sp + 688#64 + 8 ∨
        a = V.sp + 688#64 + 16) := by
      rintro (h | h | h | h)
      · rcases h with h | h | h | ⟨h1, h2, hp⟩
        · exact ha (StepW.stack h.1 (by omega))
        · exact h.elim
        · exact ha (StepW.static h.1 h.2)
        · exact ha (Or.inr (Or.inr (Or.inr ⟨h1, h2, hp⟩)))
      all_goals subst h; exact ha (StepW.stack (by omega) (by omega))
    have n4 : a ≠ V.sp + 520#64 := by rintro rfl; exact ha (StepW.stack (by omega) (by omega))
    have n5 : a ≠ V.sp + 400#64 := by rintro rfl; exact ha (StepW.stack (by omega) (by omega))
    rw [hM', MachineState.getMem_setMem_ne n0, MachineState.getMem_setMem_ne n1, hM2 a n2, hf1 a n3,
      MachineState.getMem_setMem_ne n4, MachineState.getMem_setMem_ne n5]
  have hsk : ∀ off, off < 0x4e0 → off ≠ 400 → off ≠ 520 → off ≠ 568 → off ≠ 392 →
      (off + 8 ≤ 688 ∨ 712 ≤ off) → M'.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho a1 a2 a3 a4 h => by
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    have n3 : ¬ (StepW V.env (bP ++ bM ++ V.live) V.sp (V.sl off) ∨ V.sl off = V.sp + 688#64 ∨
        V.sl off = V.sp + 688#64 + 8 ∨ V.sl off = V.sp + 688#64 + 16) := by
      rintro (h | h | h | h)
      · rcases stepW_img hO h with h | h | h <;> omega
      all_goals have := congrArg BitVec.toNat h; omega
    rw [hM', MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 392#64 from slot_ne hO ho (by decide) a4),
      MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 568#64 from slot_ne hO ho (by decide) a3),
      hM2 _ (by omega), hf1 _ n3,
      MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 520#64 from slot_ne hO ho (by decide) a2),
      MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 400#64 from slot_ne hO ho (by decide) a1)]
  have hlvE : ∀ c ∈ V.live, c ∈ bP ++ bM ++ V.live := fun c hc => List.mem_append_right _ hc
  have hmb : (⟨q, alignSize (24 * V.c.point.length)⟩ : Hole).stop ≤
      V.τ + (spentW V + alignSize (24 * V.c.point.length)) := by
    have := hN.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
    have := hN.top
    omega
  have hA' : AllocAt V.env.alloc M' g' (⟨q, alignSize (24 * V.c.point.length)⟩ :: (bP ++ bM ++ V.live)) :=
    Drop.VecVecForm.allocAt_above hN.mem fun a ha => by
      rw [hM', MachineState.getMem_setMem_ne (fun e => by subst e; omega),
        MachineState.getMem_setMem_ne (fun e => by subst e; omega)]
  have hH : Heap V (bP ++ bM ++ [⟨q, alignSize (24 * V.c.point.length)⟩])
      (spentW V + alignSize (24 * V.c.point.length)) M' := by
    refine ⟨⟨g', BytecodeNew.AllocAt.perm hA' (by
        have := (List.perm_middle (a := (⟨q, alignSize (24 * V.c.point.length)⟩ : Hole)) (l₁ := bP ++ bM)
          (l₂ := V.live)).symm
        simpa [List.append_assoc] using this),
      by have := hN.top; omega⟩,
      List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb e => ?_⟩, fun b hb => ?_,
      fun b hb a ha => ?_⟩
    · simp only [List.mem_singleton] at hb
      subst hb e
      exact hN.fresh (List.mem_append_left _ ha)
    · rcases List.mem_append.1 hb with hb | hb
      · exact ⟨(hbs b hb).1, by have := (hbs b hb).2; omega⟩
      · simp only [List.mem_singleton] at hb
        subst hb
        exact ⟨fun h => hN.fresh (List.mem_append_right _ h), hmb⟩
    · refine (hFW a fun hw => ?_).trans (hlv b hb a ha)
      have hcb := hO.blk hb
      have ha' := ha
      simp only [Hole.Mem, Hole.stop] at ha' hcb
      rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
      · omega
      · omega
      · exact h b (hlvE b hb) ha
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hB.2.1 k hk
  have hwf := hO.pre.2.winFacts
  unfold WinFacts at hwf
  have hS' : V.env.Static M' := by
    refine EnvH.static_frameW hS (W := fun a => (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002010) ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat)) (fun a ha => ?_) fun a ha => ?_
    · have n0 : a ≠ V.sp + 392#64 := by rintro rfl; exact ha (.inr ⟨by omega, by omega⟩)
      have n1 : a ≠ V.sp + 568#64 := by rintro rfl; exact ha (.inr ⟨by omega, by omega⟩)
      rw [hM', MachineState.getMem_setMem_ne n0, MachineState.getMem_setMem_ne n1]
      exact hM2 a (by by_contra h; exact ha (.inl ⟨by omega, by omega⟩))
    · rw [i1] at hwf
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hcM : M'.code = M.code := by
    rw [hM']; simp only [MachineState.code_setMem]; rw [hc2, hc]
  have hB' : Base V (bP ++ bM ++ [⟨q, alignSize (24 * V.c.point.length)⟩])
      (spentW V + alignSize (24 * V.c.point.length)) r' M' :=
    ⟨h2, hsv, fun a ha => (hFW a fun h => ha (StepW.heapW h (fun c hc _ => hlvE c hc) (by rw [hO.sp0]))).trans
      (hB.2.2.1 a ha), hS', hcM.trans hB.2.2.2.2.1, hH⟩
  obtain ⟨hPr, hPC, hSm, ⟨⟨s30, s28, hbuf, hm8, hmlt, s8, s10⟩, s38⟩, hEL, s40, s48, s60, s50, s58⟩ := hMid
  have hE : EBuf M mptr 16 (Model.instanceWeightsRust s) bM := ⟨hbuf, by rw [weights_length], hmlt, hEL⟩
  have hE' := ebuf_step hO hB.2.2.2.2.2 hFW hE fun c hc => ⟨by simp [hc], by simp [hc]⟩
  have hMid' : Mid V product t1 pcap pptr bP s t2 mptr bM M' :=
    ⟨⟨hPr.1, hPr.2.1, ebuf_step hO hB.2.2.2.2.2 hFW hPr.2.2 fun c hc => ⟨by simp [hc], by simp [hc]⟩⟩, hPC,
      hSm,
      ⟨⟨(hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s30,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s28, hbuf, hm8, hmlt,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s8,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s10⟩,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s38⟩, hE'.2.2.2,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s40,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s48,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s60,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s50,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans s58⟩
  have hqe : eptr.toNat + 24 * V.c.point.length < 2 ^ 64 := by
    have h1 := hN.hi; have := Shared.le_alignSize (24 * V.c.point.length)
    rw [i12] at h1; omega
  have hn3 : ∀ off, off < 0x4e0 → (off + 8 ≤ 688 ∨ 712 ≤ off) →
      ¬ (StepW V.env (bP ++ bM ++ V.live) V.sp (V.sp + BitVec.ofNat 64 off) ∨
        V.sp + BitVec.ofNat 64 off = V.sp + 688#64 ∨
        V.sp + BitVec.ofNat 64 off = V.sp + 688#64 + 8 ∨ V.sp + BitVec.ofNat 64 off = V.sp + 688#64 + 16) :=
    fun off ho h => by
      have t : (V.sp + BitVec.ofNat 64 off).toNat = _ := sl_toNat hO ho
      rintro (h | h | h | h)
      · rcases stepW_img hO h with h | h | h <;> omega
      all_goals have := congrArg BitVec.toNat h; omega
  have e400 : M'.getMem (V.sp + 400#64) = r .x22 := by
    rw [hM', MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega), hM2 _ (by omega),
      hf1 _ (hn3 400 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_eq]
  have e520 : M'.getMem (V.sp + 520#64) = r .x8 := by
    rw [hM', MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega), hM2 _ (by omega),
      hf1 _ (hn3 520 (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have e392 : M'.getMem (V.sp + 392#64) = r .x20 := by rw [hM', MachineState.getMem_setMem_eq]
  have e568 : M'.getMem (V.sp + 568#64) = BitVec.ofNat 64 V.c.point.length := by
    rw [hM', MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_eq]
  have hP' : M'.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) =
      M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) := by
    have hca := hO.ca_lt
    have e : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)).toNat =
        V.ca.toNat + 32 := by
      rw [toNat_add_ofNat (by simp only [GenF.Layouts.KeccakClaim.point, GenF.Layouts.Vec.ptr]; omega)]; rfl
    rw [hdr_kept_w hO hB' ⟨by omega, by omega⟩, hdr_kept_w hO hB ⟨by omega, by omega⟩]
  have hKS' : KSl V s kappaSlots M' := by
    intro x hx
    simp only [kappaSlots, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · have h1 : x.1 < 0x4e0 ∧ x.1 ≠ 400 ∧ x.1 ≠ 520 ∧ x.1 ≠ 568 ∧ x.1 ≠ 392 ∧ x.1 + 8 ≤ 688 := by
        revert hx; generalize x = x'; revert x'; decide
      rw [hsk _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 (.inl h1.2.2.2.2.2)]; exact hKS x hx
    · exact e392.trans (hKR (.x20, 14, true) (by simp [kappaRegs1185]))
    · exact e400.trans (hKR (.x22, 12, true) (by simp [kappaRegs1185]))
    · exact e520.trans (hKR (.x8, 14, false) (by simp [kappaRegs1185]))
  exact ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, [⟨q, alignSize (24 * V.c.point.length)⟩], hlen0, hB',
    tr_stepT hTK hO hTr hFW hlvE, hMid', .inr ⟨by omega, _, rfl, hq.symm, rfl⟩, h15,
    ⟨by simp only [List.take_zero, List.length_nil]; omega, fun k hk => absurd hk (by simp)⟩,
    by rw [h22, hP'], h10, h8, hv, h11, h24, e568, hKS',
    fun x hx => (hKR' x hx).trans (hKR x (by
      simp only [kappaRegs1249, kappaRegs1185, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h | h | h | h | h | h <;> simp [h]))⟩


/-- **Label 1257 for an empty point**: no allocation (`eptr = 8`), the four spills of labels 1216, 1217, 1241 and
1243. -/
theorem z_empty (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole} {s : E}
    {t2 : Model.TState} {mptr : Word} {bM : List Hole} {r r' : Reg → Word} {M : MachineState}
    (hlen0 : V.c.point.length = 0)
    (hB : Base V (bP ++ bM) (spentW V) r M) (hTr : Tr V (bP ++ bM) t2 M)
    (hMid : Mid V product t1 pcap pptr bP s t2 mptr bM M) (hKS : KSl V s kappaSlots1185 M)
    (hKR : KRg s kappaRegs1185 r) (h2 : r' .x2 = V.sp) (h15 : r' .x15 = 8#64)
    (hv : LimbsIn (r' .x23) (r' .x25) (Model.polyEvalRust product s))
    (h24 : r' .x24 = BitVec.ofNat 64 V.c.point.length) (hKR' : ∀ q ∈ kappaRegs1249, r' q.1 = r q.1) :
    C1257 V r' ((((M.setMem (V.sp + 400#64) (r .x22)).setMem (V.sp + 520#64) (r .x8)).setMem (V.sp + 568#64)
      0#64).setMem (V.sp + 392#64) (r .x20)) := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  set M' := (((M.setMem (V.sp + 400#64) (r .x22)).setMem (V.sp + 520#64) (r .x8)).setMem (V.sp + 568#64)
      0#64).setMem (V.sp + 392#64) (r .x20) with hM'
  have tt : ∀ off, off < 0x4e0 → (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off :=
    fun off ho => sl_toNat hO ho
  have hK : KeepHi V M M' := by
    rw [hM']
    refine ((((KeepHi.store ?_ ?_).trans (KeepHi.store ?_ ?_)).trans (KeepHi.store ?_ ?_)).trans
      (KeepHi.store ?_ ?_)) <;> (rw [tt _ (by decide)]; omega)
  have hsk : ∀ off, off < 0x4e0 → off ≠ 400 → off ≠ 520 → off ≠ 568 → off ≠ 392 →
      M'.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho a1 a2 a3 a4 => by
    rw [hM', MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 392#64 from slot_ne hO ho (by decide) a4),
      MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 568#64 from slot_ne hO ho (by decide) a3),
      MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 520#64 from slot_ne hO ho (by decide) a2),
      MachineState.getMem_setMem_ne (show V.sl off ≠ V.sp + 400#64 from slot_ne hO ho (by decide) a1)]
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hB.2.1 k hk
  have hB' := base_keep hO hB hK (static_keep hB.2.2.2.1 hK) (by rw [hM']; simp only [MachineState.code_setMem])
    hsv h2
  have hsl := hO.pre.2.stackLimit_ge
  have hMid' : Mid V product t1 pcap pptr bP s t2 mptr bM M' :=
    mid_keep hMid (fun off ho => hsk off (by omega) (by omega) (by omega) (by omega) (by omega))
      fun d hd a ha => hK a fun h => by
        have := own_block hO hB.2.2.2.2.2 hd |>.2.1
        simp only [Hole.Mem, Hole.stop] at ha; omega
  have hpt : V.c.point = [] := List.length_eq_zero_iff.1 hlen0
  have e392 : M'.getMem (V.sp + 392#64) = r .x20 := by rw [hM', MachineState.getMem_setMem_eq]
  have ne : ∀ a b, a < 0x4e0 → b < 0x4e0 → a ≠ b → V.sp + BitVec.ofNat 64 a ≠ V.sp + BitVec.ofNat 64 b :=
    fun a b ha hb h => slot_ne hO ha hb h
  have e568 : M'.getMem (V.sp + 568#64) = 0#64 := by
    rw [hM', MachineState.getMem_setMem_ne (ne 568 392 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_eq]
  have e520 : M'.getMem (V.sp + 520#64) = r .x8 := by
    rw [hM', MachineState.getMem_setMem_ne (ne 520 392 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 520 568 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have e400 : M'.getMem (V.sp + 400#64) = r .x22 := by
    rw [hM', MachineState.getMem_setMem_ne (ne 400 392 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 400 568 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 400 520 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  have hKS' : KSl V s kappaSlots M' := by
    intro x hx
    simp only [kappaSlots, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl
    · have h1 : x.1 < 0x4e0 ∧ x.1 ≠ 400 ∧ x.1 ≠ 520 ∧ x.1 ≠ 568 ∧ x.1 ≠ 392 := by
        revert hx; generalize x = x'; revert x'; decide
      rw [hsk _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2]; exact hKS x hx
    · exact e392.trans (hKR (.x20, 14, true) (by simp [kappaRegs1185]))
    · exact e400.trans (hKR (.x22, 12, true) (by simp [kappaRegs1185]))
    · exact e520.trans (hKR (.x8, 14, false) (by simp [kappaRegs1185]))
  obtain ⟨b1, b2, b3, b4, b5, ⟨⟨hh, hat, hhi⟩, hnd, hbs, hlv⟩⟩ := hB'
  have es : spentW V = nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 := rfl
  rw [es] at hhi hbs
  refine ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, 8#64, [], ⟨b1, b2, b3, b4, b5,
    ⟨⟨hh, by rw [List.append_nil]; exact hat, by omega⟩, by rw [List.append_nil]; exact hnd,
      fun b hb => by rw [List.append_nil] at hb; exact ⟨(hbs b hb).1, by have := (hbs b hb).2; omega⟩, hlv⟩⟩,
    tr_keep hTK hO hTr hK, hMid', by rw [hlen0]; exact BufH.nil _, h15,
    ⟨by rw [hpt]; decide, fun k hk => absurd hk (by simp [hpt])⟩, hv, h24, by rw [hlen0]; exact e568, hKS',
    fun x hx => (hKR' x hx).trans (hKR x (by
      simp only [kappaRegs1249, kappaRegs1185, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with h | h | h | h | h | h | h <;> simp [h]))⟩


/-- **The claim's point fits its block in the heap**: fewer than `2^27` coordinates (the contract's `2^59` does not
keep `24 · len` below `isize::MAX`; the heap does). -/
theorem point_len_lt {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) : V.c.point.length < 2 ^ 27 := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hcl, hcb, -⟩, -⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, -, hpv, -, hbsc⟩ := hcl
  obtain ⟨cp, pp, -, -, -, -, hbuf, hle, -⟩ := evec_ebuf hpv
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, -, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  · have := live_block hO hH (hcb b (by rw [hbsc]; simp))
    have hal := Shared.le_alignSize (GenF.Layouts.E.byteSize * cp)
    simp only [GenF.Layouts.E.byteSize] at hal hbs
    omega

/-! ## V-Z (labels 1185 to 1248): `equalities`' allocation -/

set_option maxHeartbeats 290000 in
-- one executor run: 64 instructions, `allocate_first_fit`, `capacity_overflow` and `halt` on six paths
set_option rv_sym.heap true in
/-- **V-Z** (`GZ`, labels 1185 to 1248), from T's announced `TranscriptAtH.keep`. -/
theorem gZ_of (hTK : TrKeepT) : GZ := by
  intro V L need r M hO hC hk1 hk2
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, hB, hTr, hPr, hPC, hSm, hMu, hEL, hv, hKS, hKR, s40, s48,
    s60, s50, s58⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hAff := hO.callees.2.2.2.2.2.2.1
  have hCO := hO.callees.2.2.2.2.2.2.2.2.1
  have hH := hO.callees.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hstop := hO.hstop
  have hS0 := hB.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hAS : AllocAtS V.env M g ((bP ++ bM) ++ V.live) := ⟨hat⟩
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts V.env hW
  have ha := hAff.site hO.hae (lv := (bP ++ bM) ++ V.live) hhi (A := 0xa0002008#64) (by rw [i1]; rfl)
  obtain ⟨hdw, hdwin, hda⟩ := data_word hO hO.data.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl hS0
  have hdw' : M.getMem (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo) = 0x0555555555555555#64 := by
    rw [hL.d_c8_d6dfd6bc]; exact hdw
  -- the claim's point: its length and pointer
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hcl, hcb, -⟩, hva⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, -, hpv, -, hbsc⟩ := hcl
  obtain ⟨cp, pp, -, hpp, hplen, -, -⟩ := evec_ebuf hpv
  have hl59 : V.c.point.length < 2 ^ 59 := hva.2.2.2.2.2.2.2.1
  obtain ⟨t40, a40, hk40, w40⟩ := hdr_kept hO hB (k := 40) (by decide)
  obtain ⟨t32, a32, hk32, w32⟩ := hdr_kept hO hB (k := 32) (by decide)
  have hlen : M.getMem (V.ca + 40#64) = BitVec.ofNat 64 V.c.point.length := by
    rw [hk40, ← hplen]; simp only [Ent.ca, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rfl
  have s60' : M.getMem (V.sp + 96#64) = V.ca := s60
  have hm8 : True → ∀ m1 : MachineState,
      (∀ a, ¬ (StepW V.env (bP ++ bM ++ V.live) V.sp a ∨ a = V.sp + 688#64 ∨
      a = V.sp + 688#64 + 8 ∨ a = V.sp + 688#64 + 16) → m1.getMem a =
        ((M.setMem (V.sp + 400#64) (r .x22)).setMem (V.sp + 520#64) (r .x8)).getMem a) →
      m1.getMem (V.sp + 8#64) = 0xa0002008#64 := fun _ m1 hf => by
    have t8 : (V.sp + 8#64).toNat = V.top.toNat - 0x4e0 + 8 := sl_toNat hO (by decide)
    have tq : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (by decide)
    rw [hf _ fun h => by
      rcases h with h | h | h | h
      · rcases stepW_img hO h with h | h | h <;> omega
      all_goals
        have := congrArg BitVec.toNat h
        rw [t8] at this
        first | (rw [tq] at this; omega) | (rw [BitVec.toNat_add, tq] at this; simp at this; omega),
      MachineState.getMem_setMem_ne (show V.sp + 8#64 ≠ V.sp + 520#64 from
        slot_ne hO (a := 8) (b := 520) (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (show V.sp + 8#64 ≠ V.sp + 400#64 from
        slot_ne hO (a := 8) (b := 400) (by decide) (by decide) (by decide))]
    exact hMu.1.2.2.2.2.2.1
  have w40' : inWindow (M.getMem (V.sp + 96#64) + 40#64) 8 = true := by rw [s60']; exact w40
  have a40' : (M.getMem (V.sp + 96#64) + 40#64).toNat % 8 = 0 := by
    rw [s60']; simp only [Nat.reduceMod] at a40; omega
  have w32' : inWindow (M.getMem (V.sp + 96#64) + 32#64) 8 = true := by rw [s60']; exact w32
  have a32' : (M.getMem (V.sp + 96#64) + 32#64).toNat % 8 = 0 := by
    rw [s60']; simp only [Nat.reduceMod] at a32; omega
  have hdwin' : inWindow (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo) 8 = true := by
    rw [hL.d_c8_d6dfd6bc]; exact hdwin
  have hda' : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo).toNat % 8 = 0 := by rw [hL.d_c8_d6dfd6bc]; exact hda
  have hR := And.intro hB.1 (And.intro s60 (And.intro hlen hdw'))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2498, 2514] with [hL] using [ha, hH, hCO]
  · exact w40'
  · exact hdwin'
  · exact w32'
  -- an empty point: nothing allocated
  · rw [s60', hlen] at hc
    have hl0 : V.c.point.length = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simpa using this
    refine hk2 _ _ (z_empty hTK hO hl0 hB hTr ⟨hPr, hPC, hSm, hMu, hEL, s40, s48, s60, s50, s58⟩ hKS hKR
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x15 ..) ?_ ?_ ?_)
    · unfold LimbsIn at hv ⊢; rw [Tactic.rf_get_x23, Tactic.rf_get_x25]; exact hv
    · rw [Tactic.rf_get_x24, s60', hlen]
    · intro q hq
      simp only [kappaRegs1249, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- an empty allocation of a nonempty point: impossible
  · exfalso
    rw [s60', hlen] at hc hc_2
    have h0 : 24 * V.c.point.length = 0 := by rw [← shl43 hl59, hc_2]; rfl
    exact hc (by rw [show V.c.point.length = 0 by omega])
  · have h16 : M.getMem (V.sp + 16#64) = 0xa0002010#64 := hMu.1.2.2.2.2.2.2
    rw [h16, i1]; rfl
  · have hl : (BitVec.ofNat 64 V.c.point.length).toNat = V.c.point.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [s60', hlen, hdw', BitVec.le_def, hl, show (0x0555555555555555#64).toNat = 0x0555555555555555 from rfl]
      at hc_1
    rw [s60', hlen, shl43 hl59, show (8#64).toNat = 8 from rfl]; omega
  · left
    have tq : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (by decide)
    have t696 : (V.sp + 696#64).toNat = V.top.toNat - 0x4e0 + 696 := sl_toNat hO (by decide)
    have hn := AffErr.of_eq hret1_16 (w := V.sp + 696#64) (by rw [t696, tq]) hc
    have := galloc_none_not_room hat.1 hhi ⟨1, rfl⟩ hn
    rw [s60', hlen, shl43 hl59] at this
    have hge := vlPR_ge_sc1 hO
    unfold Room at this ⊢
    simp only [spentZ, scP] at hge
    omega
  · rw [hm8 trivial m1 hret1_14]; exact hW.alloc (by omega) (by rw [i1]; decide) (by rw [i1, i2]; decide)
  · rw [hm8 trivial m1 hret1_14]; decide
  · rw [hm8 trivial m1 hret1_14]; exact hW.alloc (by omega) (by rw [i1]; decide) (by rw [i1, i2]; decide)
  · rw [hm8 trivial m1 hret1_14]; decide
  · rw [hm8 trivial m1 hret1_14]
    exact hW.noCodeAt_of_code (by rw [hret1_17]; simp only [MachineState.code_setMem])
      (hW.alloc (by omega) (by rw [i1]; decide) (by rw [i1, i2]; decide)) (by decide)
  · have tq : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (by decide)
    have t696 : (V.sp + 696#64).toNat = V.top.toNat - 0x4e0 + 696 := sl_toNat hO (by decide)
    have t704 : (V.sp + 704#64).toNat = V.top.toNat - 0x4e0 + 704 := sl_toNat hO (by decide)
    obtain ⟨q, g', hN0⟩ := AffNew.of_ne hret1_16 (w := V.sp + 696#64) (by rw [t696, tq]) hc_3
    have hD := hN0.done (V.sp + 704#64) (by rw [t704, tq])
    have hq := hN0.ptr (V.sp + 688#64) rfl
    rw [s60', hlen, shl43 hl59] at hD
    rw [s60', hlen] at hc
    have hl0 : 0 < V.c.point.length := by
      rcases Nat.eq_zero_or_pos V.c.point.length with h | h
      · exact absurd (by rw [h]) hc
      · exact h
    have hshl : BitVec.ofNat 64 V.c.point.length <<< 4 + BitVec.ofNat 64 V.c.point.length <<< 3 =
        BitVec.ofNat 64 (24 * V.c.point.length) := by
      apply BitVec.eq_of_toNat_eq; rw [shl43 hl59, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcap : V.top.toNat ≤ V.ca.toNat ∨ V.ca.toNat + 88 ≤ 0x78000000 := by
      obtain ⟨-, -, -, -, ⟨-, hstb, -⟩, -⟩ := hO.vl
      simp only [NextWeights.StableAt, Drop.Claim.HdrAtN, GenF.Layouts.KeccakClaim.byteSize] at hstb
      rcases hstb.2 with ⟨h1, -⟩ | ⟨b, hb, -, -, h2⟩
      · rw [hO.sp0] at h1; exact .inl h1
      · have := hO.blk hb; simp only [Hole.stop] at h2 this; exact .inr (by simp only [Ent.ca]; omega)
    have hne : ∀ off, off < 0x4e0 → V.ca + 32#64 ≠ V.sp + BitVec.ofNat 64 off := fun off ho e => by
      have t := sl_toNat hO ho
      rw [← e, t32] at t
      have := hO.pre.2.stackLimit_ge
      rcases hcap with h | h <;> omega
    rw [hm8 trivial m1 hret1_14, s60', hlen]
    refine hk1 _ _ hl0 (z_mk hTK hO hl0 hB hTr ⟨hPr, hPC, hSm, hMu, hEL, s40, s48, s60, s50, s58⟩ hKS hKR hret1_14
      (fun a ha => MachineState.getMem_setMem_ne fun e => by subst e; simp at ha) hD hret1_15
      (by rw [hret1_17]; simp only [MachineState.code_setMem]) (by simp only [MachineState.code_setMem]) hq
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x15 ..) ?_ ?_ ?_ ?_ (Tactic.rf_get_x11 ..) (Tactic.rf_get_x24 ..) ?_)
    · rw [Tactic.rf_get_x22, MachineState.getMem_setMem_ne (hne 520 (by decide)),
        MachineState.getMem_setMem_ne (hne 400 (by decide))]; rfl
    · exact Tactic.rf_get_x10 ..
    · rw [Tactic.rf_get_x8, hshl, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_comm]
    · unfold LimbsIn at hv ⊢; rw [Tactic.rf_get_x23, Tactic.rf_get_x25]; exact hv
    · intro q hq
      simp only [kappaRegs1249, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exfalso; rw [hc] at hc_2; exact hc_2 rfl
  · exfalso
    have hl : (BitVec.ofNat 64 V.c.point.length).toNat = V.c.point.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hdw', s60', hlen, BitVec.lt_def, hl, show (0x0555555555555555#64).toNat = 0x0555555555555555 from rfl] at hc
    have := point_len_lt hO hB.2.2.2.2.2
    omega

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gZ0_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gZ0_of

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gZ1_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gZ1_of

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gZ_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gZ_of
