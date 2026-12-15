module

public import NativeRustcArm.XmssVerify.Parse.Loop

/-!
# The parse: from the entry to `b4` (`parse_spec : ParseSpec`)

After the chain values' copy (`head_spec`, `copy_loop`): `b2` copies the path's raw bytes to
`1968`, the leaf index to `1944` and the randomizer to `1948`, stores the chain values' address
`base + 648` at `16`, and `memcpy`s the chain values from `3336` to `648`; `b3` `memcpy`s the path
from `1968` to `72` (`tail_spec`). The frame's bytes `72` to `1966` are then the parsed signature
in rustc's layout (`sigMem_eq`).
-/

namespace NativeRustcArm.XmssVerifyProof.Parse

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

public section

variable (r : Run) [NativeRustcArm.Host]

/-- **`b2`, `b3` and their `memcpy`s**: from `CopyDone`, `AtDigest` at `b4`. -/
theorem tail_spec (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {st : MachineState}
    (h : CopyDone r st) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc b4Offset ∧ r.AtDigest st.data) st := by
  obtain ⟨hpc, ⟨hF, hpk, hch, -, -, h11, h21, h19, h20, h24, h25, h22, h23, h28⟩, h8⟩ := h
  have hch : BytesAt st.data.dmem (r.off 3336) (slice r.sigB 22 1296) := hch
  have hlC := Run.length_sl r (a := 22) (n := 1296) (by decide)
  have hlP := Run.length_sl r (a := 1318) (n := 576) (by decide)
  have hlR := Run.length_sl r (a := 4) (n := 18) (by decide)
  have hlL := length_u32Bytes r.e
  have hlL' := length_u32Bytes (u32Of (r.sigB.take 4))
  have hlK := r.hpk
  have hlW := length_wordBytes (r.addr 648)
  -- `b2`: the path, the leaf index, the randomizer, the chain values' address at `16`
  obtain ⟨hsm, hsw⟩ := r.sig_mapped hpre hF
  have hsig := r.sig_bytesAt hpre hF
  have hwf := wf_frame_ext r hpre hF.2.2.2.2 hsm hsw (r.pre_sig hpre).2.2 (fun _ ↦ 0)
  have hd0 : [(r.base, 5184), (r.sigPtr, 1894)][0]? = some (r.base, 5184) := rfl
  have hd1 : [(r.base, 5184), (r.sigPtr, 1894)][1]? = some (r.sigPtr, 1894) := rfl
  have hl : (Sym.load 1 0 4).eval (Env.ofMachine st.data [(r.base, 5184), (r.sigPtr, 1894)]) =
      r.e.toUInt64.toBitVec := Run.load_e r hsig
  have hm : Match (Env.ofMachine st.data [(r.base, 5184), (r.sigPtr, 1894)]) b2S st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by decide), trivial⟩
      (hF.1.trans ((eval_ptrN hd0 0).trans (add_ofNat_zero _)).symm)
      ⟨h11.trans (eval_ptrN hd1 1318).symm, h8.trans (eval_ptrN hd1 1300).symm,
        h21.trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _)).symm, h25.trans hl.symm,
        h22.trans (eval_ptrN hd0 1968).symm, hF.2.1.trans (eval_ptrN hd0 5088).symm, trivial⟩
      trivial trivial trivial
  refine pc_at hpc (blk r hp b2_in_code (List.cons_ne_nil _ _) run_b2 hwf hm fun st1 hm1 hpc1 ↦ ?_)
  have hout1 := sameOutside_hull hm1 hwf hd0 (lo := 16) (hi := 2544) (by decide) (by decide)
  have hF1 : r.Frame st1.data :=
    hF.of_block ((hm1.sp.trans (eval_ptrN hd0 0)).trans (add_ofNat_zero _))
      ((hm1.regs .X29 _ rfl).trans (eval_ptrN hd0 5088)) hout1
      (fun _ hp ↦ r.inRange_off hpre (a := 16) (n := 2528) (by decide) hp) (hm1.kept hwf)
  have hpath1 : BytesAt st1.data.dmem (r.off 1968) (slice r.sigB 1318 576) :=
    copy hm1 hd0 (o := 1968) (r' := 1) (o' := 1318) (n := 576) (by decide) (by decide +kernel) hlP
      (bytesAt_slice hsig 1318 576 (by rw [r.hsig]))
  have hrand1 : BytesAt st1.data.dmem (r.off 1948) (slice r.sigB 4 18) :=
    copy hm1 hd0 (o := 1948) (r' := 1) (o' := 4) (n := 18) (by decide) (by decide) hlR
      (bytesAt_slice hsig 4 18 (by rw [r.hsig]; decide))
  have hleaf1 : BytesAt st1.data.dmem (r.off 1944) (u32Bytes r.e) := by
    have := bytesAt_write_val hm1 hd0 (o := 1944) (n := 4) (by decide) (v := .load 1 0 4)
      (by decide)
    rwa [hl, toBitVec_toUInt64, bytes_u32] at this
  have hword1 : r.WordAt st1.data 16 (r.addr 648) := by
    have := bytesAt_write_val hm1 hd0 (o := 16) (n := 8) (by decide) (v := .ptr 0 (648 : Nat)) (by decide)
    rwa [eval_ptrN hd0 648, ← Hasher.wordBytes_ofBitVec] at this
  have hpk1 : BytesAt st1.data.dmem (r.off 32) r.pkB :=
    kept_unwritten hm1 hd0 (by rw [r.hpk]; decide) (by rw [r.hpk]; decide) hpk
  have hch1 := keep r hpre hch hout1 (by omega) (by omega) (by decide)
  have h0 : Run.RegIs st1.data .X0 (r.off 648) := (hm1.regs .X0 _ rfl).trans (eval_ptrN hd0 648)
  have h1 : Run.RegIs st1.data .X1 (r.off 3336) := (hm1.regs .X1 _ rfl).trans (eval_ptrN hd0 3336)
  have h2' : st1.data.regs.X2.toNat = 1296 := x2_eq hm1 rfl (by decide)
  have h21 : Run.RegIs st1.data .X21 r.sigPtr :=
    (hm1.regs .X21 _ rfl).trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _))
  have h22 : Run.RegIs st1.data .X22 (r.off 1968) := (hm1.regs .X22 _ rfl).trans (eval_ptrN hd0 1968)
  have h25 : Run.RegIs st1.data .X25 r.e.toUInt64.toBitVec := (hm1.regs .X25 _ rfl).trans hl
  -- the chain values' `memcpy` to `648`
  refine call_then hpc1 hc.1 (r.memcpy_pre hpre hF1 h0 h1 h2' (by decide) (by decide) (by decide))
    fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hcp, hout2, hS2⟩ := r.memcpy_out h0 h1 h2' hpost
  have hb := bytesOf_of_bytesAt hch1
  rw [hlC] at hb
  rw [hb] at hcp
  have hF2 := r.frame_of_call hpre hF1 hS2 (a := 648) (n := 1296) (N := 0) (by decide)
    (Nat.zero_le _) hout2
  have k2 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 5184 → (o + bs.length ≤ 648 ∨ 1944 ≤ o) →
      BytesAt st1.data.dmem (r.off o) bs → BytesAt st2.data.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hF1 (a := 648) (n := 1296) (N := 0) (by decide)
      (Nat.zero_le _) hout2 ho hd h
  -- `b3` and the path's `memcpy` to `72`
  have hwf3 := r.frame_wf hpre hF2 (fun _ ↦ 0)
  have hm3 := r.match_frame hpre hF2 (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 5088)])
    (labels := []) (bounds := []) (aliases := []) ⟨known_ptr hF2.2.1, trivial⟩ trivial trivial
    trivial
  have hpc2 : st2.pc = r.pc b3Offset :=
    hpc2.trans (congrArg r.pc (by decide +kernel : b2Offset + b2.length = b3Offset))
  refine pc_at hpc2 (blk r hp b3_in_code (List.cons_ne_nil _ _) run_b3 hwf3 hm3 fun st3 hm3' hpc3 ↦ ?_)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3'.dmem_eq hwf3 rfl
  have hF3 := Run.Frame.of_match r hpre hF2 hm3' hwf3 rfl rfl rfl
  have k3 : ∀ {o : Nat} {bs : List UInt8}, BytesAt st2.data.dmem (r.off o) bs →
      BytesAt st3.data.dmem (r.off o) bs := fun h ↦ by rw [hd3]; exact h
  have h0' : Run.RegIs st3.data .X0 (r.off 72) := regIs_ptr hm3' (o := 72) rfl
  have h1' : Run.RegIs st3.data .X1 (r.off 1968) := regIs_ptr hm3' (o := 1968) rfl
  have h2'' : st3.data.regs.X2.toNat = 576 := x2_eq hm3' rfl (by decide)
  have hpath3 := k3 (k2 (by omega) (by omega) hpath1)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hF3 h0' h1' h2'' (by decide) (by decide) (by decide))
    fun st4 hpc4 hpost' ↦ ?_
  obtain ⟨hcp', hout4, hS4⟩ := r.memcpy_out h0' h1' h2'' hpost'
  have hb' := bytesOf_of_bytesAt hpath3
  rw [hlP] at hb'
  rw [hb'] at hcp'
  have hF4 := r.frame_of_call hpre hF3 hS4 (a := 72) (n := 576) (N := 0) (by decide)
    (Nat.zero_le _) hout4
  have k4 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 5184 →
      (o + bs.length ≤ 72 ∨ 648 ≤ o) → BytesAt st3.data.dmem (r.off o) bs →
      BytesAt st4.data.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hF3 (a := 72) (n := 576) (N := 0) (by decide)
      (Nat.zero_le _) hout4 ho hd h
  have k : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 5184 → (o + bs.length ≤ 72 ∨ 1944 ≤ o) →
      BytesAt st1.data.dmem (r.off o) bs → BytesAt st4.data.dmem (r.off o) bs :=
    fun ho hd h ↦ k4 ho (by omega) (k3 (k2 ho (by omega) h))
  have hsigMem : BytesAt st4.data.dmem (r.off 72) (sigMem r.sig) := by
    show BytesAt _ _ (sigMem (Signature.fromBytes r.sigB))
    rw [sigMem_eq]
    refine BytesAt.cat hcp' (BytesAt.cat (k4 (by omega) (by omega) (k3 hcp))
      (BytesAt.cat (k (by omega) (by omega) hleaf1) (k (by omega) (by omega) hrand1) (by omega))
      (by omega)) (by omega)
  exact .done _ ⟨hpc4, hF4, ⟨k (by omega) (by omega) hpk1, hsigMem⟩,
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h19))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h20))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h21)),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h24))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h25)),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h22)),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h23))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h28))),
    k (by omega) (by omega) hword1⟩

end

end NativeRustcArm.XmssVerifyProof.Parse

namespace NativeRustcArm.XmssVerifyProof

/-- **The parse**: from the entry, the machine inevitably reaches `b4` with the key and the parsed
signature in the frame and the registers the digest reads. -/
public theorem parse_spec [NativeRustcArm.Host] : ParseSpec := by
  intro r hp hc hpre m hm
  subst hm
  exact Eventually.bind (Parse.head_spec r hp hpre) fun _ h ↦
    Eventually.bind (Parse.copy_loop r hp hpre h) fun _ h ↦ Parse.tail_spec r hp hc hpre h

end NativeRustcArm.XmssVerifyProof
