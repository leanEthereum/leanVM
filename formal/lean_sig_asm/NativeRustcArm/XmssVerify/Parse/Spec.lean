module

public import NativeRustcArm.XmssVerify.Parse.Loop

/-!
# The parse: from the entry to `b4` (`parse_spec : ParseSpec`)

After the chain values' copy (`head_spec`, `copy_loop`): `b2` copies the path's raw bytes to
`1616`, the randomizer to `1596` and the leaf index to `1612`, and `memcpy`s the chain values from
`2704` to `60`; `b3` `memcpy`s the path from `1616` to `1084` (`tail_spec`). The frame's bytes `60`
to `1616` are then the parsed signature in rustc's layout (`sigMem_eq`).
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
  obtain ⟨hpc, ⟨hF, hpk, hch, -, -, h12, h2, h8, h19, h21, h25, h26⟩, h9⟩ := h
  have hch : BytesAt st.data.dmem (r.off 2704) (slice r.sigB 20 1024) := hch
  have hlC := Run.length_sl r (a := 20) (n := 1024) (by decide)
  have hlP := Run.length_sl r (a := 1044) (n := 512) (by decide)
  have hlR := Run.length_sl r (a := 4) (n := 16) (by decide)
  have hlL := length_u32Bytes r.e
  have hlL' := length_u32Bytes (u32Of (r.sigB.take 4))
  have hlK := r.hpk
  -- `b2`: the path, the randomizer, the leaf index
  obtain ⟨hsm, hsw⟩ := r.sig_mapped hpre hF
  have hsig := r.sig_bytesAt hpre hF
  have hwf := wf_frame_ext r hpre hF.2.2.2.2 hsm hsw (r.pre_sig hpre).2.2 (fun _ ↦ 0)
  have hd0 : [(r.base, 4784), (r.sigPtr, 1556)][0]? = some (r.base, 4784) := rfl
  have hd1 : [(r.base, 4784), (r.sigPtr, 1556)][1]? = some (r.sigPtr, 1556) := rfl
  have hl : (Sym.load 1 0 4).eval (Env.ofMachine st.data [(r.base, 4784), (r.sigPtr, 1556)]) =
      r.e.toUInt64.toBitVec := Run.load_e r hsig
  have hm : Match (Env.ofMachine st.data [(r.base, 4784), (r.sigPtr, 1556)]) b2S st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by decide), trivial⟩
      (hF.1.trans ((eval_ptrN hd0 0).trans (add_ofNat_zero _)).symm)
      ⟨h12.trans (eval_ptrN hd1 1044).symm, h9.trans (eval_ptrN hd1 1028).symm,
        h2.trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _)).symm, h21.trans hl.symm,
        h8.trans (eval_ptrN hd0 60).symm, hF.2.1.trans (eval_ptrN hd0 4688).symm, trivial⟩
      trivial trivial trivial
  refine pc_at hpc (blk r hp b2_in_code (List.cons_ne_nil _ _) run_b2 hwf hm fun st1 hm1 hpc1 ↦ ?_)
  have hout1 := sameOutside_hull hm1 hwf hd0 (lo := 1596) (hi := 2128) (by decide) (by decide)
  have hF1 : r.Frame st1.data :=
    hF.of_block ((hm1.sp.trans (eval_ptrN hd0 0)).trans (add_ofNat_zero _))
      ((hm1.regs .X29 _ rfl).trans (eval_ptrN hd0 4688)) hout1
      (fun _ hp ↦ r.inRange_off hpre (a := 1596) (n := 532) (by decide) hp) (hm1.kept hwf)
  have hpath1 : BytesAt st1.data.dmem (r.off 1616) (slice r.sigB 1044 512) :=
    copy hm1 hd0 (o := 1616) (r' := 1) (o' := 1044) (n := 512) (by decide) (by decide +kernel) hlP
      (bytesAt_slice hsig 1044 512 (by rw [r.hsig]))
  have hrand1 : BytesAt st1.data.dmem (r.off 1596) (slice r.sigB 4 16) :=
    copy hm1 hd0 (o := 1596) (r' := 1) (o' := 4) (n := 16) (by decide) (by decide) hlR
      (bytesAt_slice hsig 4 16 (by rw [r.hsig]; decide))
  have hleaf1 : BytesAt st1.data.dmem (r.off 1612) (u32Bytes r.e) := by
    have := bytesAt_write_val hm1 hd0 (o := 1612) (n := 4) (by decide) (v := .load 1 0 4)
      (by decide)
    rwa [hl, toBitVec_toUInt64, bytes_u32] at this
  have hpk1 := keep r hpre hpk hout1 (by omega) (by omega) (by decide)
  have hch1 := keep r hpre hch hout1 (by omega) (by omega) (by decide)
  have h0 : Run.RegIs st1.data .X0 (r.off 60) := (hm1.regs .X0 _ rfl).trans (eval_ptrN hd0 60)
  have h1 : Run.RegIs st1.data .X1 (r.off 2704) := (hm1.regs .X1 _ rfl).trans (eval_ptrN hd0 2704)
  have h2' : st1.data.regs.X2.toNat = 1024 := x2_eq hm1 rfl (by decide)
  have h20 : Run.RegIs st1.data .X20 (r.off 60) := (hm1.regs .X20 _ rfl).trans (eval_ptrN hd0 60)
  have h21 : Run.RegIs st1.data .X21 r.e.toUInt64.toBitVec := (hm1.regs .X21 _ rfl).trans hl
  -- the chain values' `memcpy`
  refine call_then hpc1 hc.1 (r.memcpy_pre hpre hF1 h0 h1 h2' (by decide) (by decide) (by decide))
    fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hcp, hout2, hS2⟩ := r.memcpy_out h0 h1 h2' hpost
  have hb := bytesOf_of_bytesAt hch1
  rw [hlC] at hb
  rw [hb] at hcp
  have hF2 := r.frame_of_call hpre hF1 hS2 (a := 60) (n := 1024) (N := 0) (by decide)
    (Nat.zero_le _) hout2
  have k2 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4784 → (o + bs.length ≤ 60 ∨ 1084 ≤ o) →
      BytesAt st1.data.dmem (r.off o) bs → BytesAt st2.data.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hF1 (a := 60) (n := 1024) (N := 0) (by decide)
      (Nat.zero_le _) hout2 ho hd h
  -- `b3` and the path's `memcpy`
  have hwf3 := r.frame_wf hpre hF2 (fun _ ↦ 0)
  have hm3 := r.match_frame hpre hF2 (vars := fun _ ↦ 0)
    (known := [(.X20, .ptr 0 60), (.X29, .ptr 0 4688)]) (labels := []) (bounds := [])
    (aliases := []) ⟨known_ptr (RegIs.of_saved hS2 rfl h20), known_ptr hF2.2.1, trivial⟩
    trivial trivial trivial
  refine pc_at hpc2 (blk r hp b3_in_code (List.cons_ne_nil _ _) run_b3 hwf3 hm3 fun st3 hm3' hpc3 ↦ ?_)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3'.dmem_eq hwf3 rfl
  have hF3 := Run.Frame.of_match r hpre hF2 hm3' hwf3 rfl rfl rfl
  have k3 : ∀ {o : Nat} {bs : List UInt8}, BytesAt st2.data.dmem (r.off o) bs →
      BytesAt st3.data.dmem (r.off o) bs := fun h ↦ by rw [hd3]; exact h
  have h0' : Run.RegIs st3.data .X0 (r.off 1084) := regIs_ptr hm3' (o := 1084) rfl
  have h1' : Run.RegIs st3.data .X1 (r.off 1616) := regIs_ptr hm3' (o := 1616) rfl
  have h2'' : st3.data.regs.X2.toNat = 512 := x2_eq hm3' rfl (by decide)
  have hpath3 := k3 (k2 (by omega) (by omega) hpath1)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hF3 h0' h1' h2'' (by decide) (by decide) (by decide))
    fun st4 hpc4 hpost' ↦ ?_
  obtain ⟨hcp', hout4, hS4⟩ := r.memcpy_out h0' h1' h2'' hpost'
  have hb' := bytesOf_of_bytesAt hpath3
  rw [hlP] at hb'
  rw [hb'] at hcp'
  have hF4 := r.frame_of_call hpre hF3 hS4 (a := 1084) (n := 512) (N := 0) (by decide)
    (Nat.zero_le _) hout4
  have k4 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4784 →
      (o + bs.length ≤ 1084 ∨ 1596 ≤ o) → BytesAt st3.data.dmem (r.off o) bs →
      BytesAt st4.data.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hF3 (a := 1084) (n := 512) (N := 0) (by decide)
      (Nat.zero_le _) hout4 ho hd h
  have hsigMem : BytesAt st4.data.dmem (r.off 60) (sigMem r.sig) := by
    show BytesAt _ _ (sigMem (Signature.fromBytes r.sigB))
    rw [sigMem_eq]
    refine BytesAt.cat (k4 (by omega) (by omega) (k3 hcp)) (BytesAt.cat hcp'
      (BytesAt.cat (k4 (by omega) (by omega) (k3 (k2 (by omega) (by omega) hrand1)))
        (k4 (by omega) (by omega) (k3 (k2 (by omega) (by omega) hleaf1))) (by omega))
      (by omega)) (by omega)
  exact .done _ ⟨hpc4, hF4, ⟨k4 (by omega) (by omega) (k3 (k2 (by omega) (by omega) hpk1)),
    hsigMem⟩,
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h19))),
    RegIs.of_saved hS4 rfl (regIs_ptr hm3' (o := 60) rfl),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h21)),
    RegIs.of_saved hS4 rfl (regIs_ptr hm3' (o := 1084) rfl),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h25))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h26)))⟩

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
