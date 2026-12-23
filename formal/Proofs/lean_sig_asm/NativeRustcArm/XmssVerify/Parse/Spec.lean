module

public import NativeRustcArm.XmssVerify.Parse.Loop

/-!
# The parse: from the entry to `b4` (`parse_spec : ParseSpec`)

After the chain values' copy (`head_spec`, `copy_loop`): `b2` copies the path's raw bytes (from `1624`)
to `2856`, loads `BE32(e)` from `468` into X25, stores its `REV`, the leaf index, at `8` (zero-extended)
and `2752`, the randomizer (bytes `4` to `24`) at `2756` and the chain values' address
`base + 1152` at `448`, and `memcpy`s the chain values from `4456` to `1152`; `b3` `memcpy`s the path
from `2856` to `512` (`tail_spec`). The frame's bytes `512` to `2776` are then the parsed signature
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
  obtain ⟨hpc, ⟨hF, hpk, hbe, hch, h9, -, -, h19, h20, h21, h22, h23, h26, h15⟩, h8⟩ := h
  have hch : BytesAt st.data.dmem (r.off 4456) (slice r.sigB 24 1600) := hch
  have hlC := Run.length_sl r (a := 24) (n := 1600) (by native_decide)
  have hlP := Run.length_sl r (a := 1624) (n := 640) (by native_decide)
  have hlR := Run.length_sl r (a := 4) (n := 20) (by native_decide)
  have hlL := length_u32Bytes r.e
  have hlL' := length_u32Bytes (u32Of (r.sigB.take 4).reverse)
  have hlK := length_keyMem r
  have hlW := length_wordBytes (r.addr 1152)
  -- `b2`: the path, the leaf index, the randomizer, the chain values' address at `448`
  obtain ⟨hsm, hsw⟩ := r.sig_mapped hpre hF
  have hsig := r.sig_bytesAt hpre hF
  have hwf := wf_frame_ext r hpre hF.2.2.2.2 hsm hsw (r.pre_sig hpre).2.2 (fun _ ↦ 0)
  have hd0 : [(r.base, 6608), (r.sigPtr, 2264)][0]? = some (r.base, 6608) := rfl
  have hd1 : [(r.base, 6608), (r.sigPtr, 2264)][1]? = some (r.sigPtr, 2264) := rfl
  have hm : Match (Env.ofMachine st.data [(r.base, 6608), (r.sigPtr, 2264)]) b2S st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
      (hF.1.trans ((eval_ptrN hd0 0).trans (add_ofNat_zero _)).symm)
      ⟨h8.trans (eval_ptrN hd1 1604).symm, h9.trans (eval_ptrN hd1 1624).symm,
        h21.trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _)).symm,
        h15.trans (eval_ptrN hd0 2776).symm, h26.trans (eval_ptrN hd0 2856).symm,
        hF.2.1.trans (eval_ptrN hd0 6512).symm, trivial⟩
      trivial trivial trivial
  refine pc_at hpc (blk r hp b2_in_code (List.cons_ne_nil _ _) run_b2 hwf hm fun st1 hm1 hpc1 ↦ ?_)
  have hout1 := sameOutside_hull hm1 hwf hd0 (lo := 8) (hi := 3496) (by native_decide) (by native_decide)
  have hF1 : r.Frame st1.data :=
    hF.of_block ((hm1.sp.trans (eval_ptrN hd0 0)).trans (add_ofNat_zero _))
      ((hm1.regs .X29 _ rfl).trans (eval_ptrN hd0 6512)) hout1
      (fun _ hp ↦ r.inRange_off hpre (a := 8) (n := 3488) (by native_decide) hp) (hm1.kept hwf)
  have hpath1 : BytesAt st1.data.dmem (r.off 2856) (slice r.sigB 1624 640) :=
    copy hm1 hd0 (o := 2856) (r' := 1) (o' := 1624) (n := 640) (by native_decide) (by native_decide) hlP
      (bytesAt_slice hsig 1624 640 (by rw [r.hsig]))
  have hrand1 : BytesAt st1.data.dmem (r.off 2756) (slice r.sigB 4 20) :=
    copy hm1 hd0 (o := 2756) (r' := 1) (o' := 4) (n := 20) (by native_decide) (by native_decide) hlR
      (bytesAt_slice hsig 4 20 (by rw [r.hsig]; native_decide))
  have hX25 : (Env.ofMachine st.data [(r.base, 6608), (r.sigPtr, 2264)]).load 0 468 4 =
      BitVec.ofNat 64 (u32Of (be32 r.e)).toNat := by
    rw [Env.load_of_bytesAt (length_be32 _) hbe, ofBytes_take4 (length_be32 _)]
  have hrev : (Sym.un .rev .W32 (.load 0 468 4)).eval
      (Env.ofMachine st.data [(r.base, 6608), (r.sigPtr, 2264)]) =
        UnOp.apply .rev .W32 (BitVec.ofNat 64 (u32Of (be32 r.e)).toNat) := by
    rw [← hX25]
    rfl
  have hleaf1 : BytesAt st1.data.dmem (r.off 2752) (u32Bytes r.e) := by
    have := bytesAt_write_val hm1 hd0 (o := 2752) (n := 4) (by native_decide)
      (v := .un .rev .W32 (.load 0 468 4)) (by native_decide)
    rwa [hrev, rev_bytes, be32_rev_load] at this
  have hW1 : r.Word32At st1.data 8 r.e := by
    have := bytesAt_write_val hm1 hd0 (o := 8) (n := 8) (by native_decide)
      (v := .un .rev .W32 (.load 0 468 4)) (by native_decide)
    rwa [hrev, rev_word_bytes, be32_rev_load, ← wordBytes_u32] at this
  have h25 : Run.RegIs st1.data .X25 (BitVec.ofNat 64 (u32Of (be32 r.e)).toNat) :=
    (hm1.regs .X25 _ rfl).trans hX25
  have hbe1 : BytesAt st1.data.dmem (r.off 468) (be32 r.e) :=
    kept_unwritten hm1 hd0 (by rw [length_be32]; native_decide) (by rw [length_be32]; native_decide) hbe
  have hword1 : r.WordAt st1.data 448 (r.addr 1152) := by
    have := bytesAt_write_val hm1 hd0 (o := 448) (n := 8) (by native_decide) (v := .ptr 0 (1152 : Nat))
      (by native_decide)
    rwa [eval_ptrN hd0 1152, ← Hasher.wordBytes_ofBitVec] at this
  have hpk1 : BytesAt st1.data.dmem (r.off 472) r.keyMem :=
    kept_unwritten hm1 hd0 (by rw [length_keyMem]; native_decide) (by rw [length_keyMem]; native_decide) hpk
  have hch1 := keep r hpre hch hout1 (by omega) (by omega) (by native_decide)
  have h0 : Run.RegIs st1.data .X0 (r.off 1152) := (hm1.regs .X0 _ rfl).trans (eval_ptrN hd0 1152)
  have h1 : Run.RegIs st1.data .X1 (r.off 4456) := (hm1.regs .X1 _ rfl).trans (eval_ptrN hd0 4456)
  have h2' : st1.data.regs.X2.toNat = 1600 := x2_eq hm1 rfl (by native_decide)
  have h21' : Run.RegIs st1.data .X21 r.sigPtr :=
    (hm1.regs .X21 _ rfl).trans ((eval_ptrN hd1 0).trans (add_ofNat_zero _))
  have h24 : Run.RegIs st1.data .X24 (r.off 4456) := (hm1.regs .X24 _ rfl).trans (eval_ptrN hd0 4456)
  have h26' : Run.RegIs st1.data .X26 (r.off 2856) := (hm1.regs .X26 _ rfl).trans (eval_ptrN hd0 2856)
  -- the chain values' `memcpy` to `1152`
  refine call_then hpc1 hc.1 (r.memcpy_pre hpre hF1 h0 h1 h2' (by native_decide) (by native_decide) (by native_decide))
    fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hcp, hout2, hS2⟩ := r.memcpy_out h0 h1 h2' hpost
  have hb := bytesOf_of_bytesAt hch1
  rw [hlC] at hb
  rw [hb] at hcp
  have hF2 := r.frame_of_call hpre hF1 hS2 (a := 1152) (n := 1600) (N := 0) (by native_decide)
    (Nat.zero_le _) hout2
  have k2 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6608 → (o + bs.length ≤ 1152 ∨ 2752 ≤ o) →
      BytesAt st1.data.dmem (r.off o) bs → BytesAt st2.data.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hF1 (a := 1152) (n := 1600) (N := 0) (by native_decide)
      (Nat.zero_le _) hout2 ho hd h
  -- `b3` and the path's `memcpy` to `512`
  have hwf3 := r.frame_wf hpre hF2 (fun _ ↦ 0)
  have hm3 := r.match_frame hpre hF2 (vars := fun _ ↦ 0) (known := [(.X29, .ptr 0 6512)])
    (labels := []) (bounds := []) (aliases := []) ⟨known_ptr hF2.2.1, trivial⟩ trivial trivial
    trivial
  have hpc2 : st2.pc = r.pc b3Offset :=
    hpc2.trans (congrArg r.pc (by native_decide : b2Offset + b2.length = b3Offset))
  refine pc_at hpc2 (blk r hp b3_in_code (List.cons_ne_nil _ _) run_b3 hwf3 hm3 fun st3 hm3' hpc3 ↦ ?_)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3'.dmem_eq hwf3 rfl
  have hF3 := Run.Frame.of_match r hpre hF2 hm3' hwf3 rfl rfl rfl
  have k3 : ∀ {o : Nat} {bs : List UInt8}, BytesAt st2.data.dmem (r.off o) bs →
      BytesAt st3.data.dmem (r.off o) bs := fun h ↦ by rw [hd3]; exact h
  have h0' : Run.RegIs st3.data .X0 (r.off 512) := regIs_ptr hm3' (o := 512) rfl
  have h1' : Run.RegIs st3.data .X1 (r.off 2856) := regIs_ptr hm3' (o := 2856) rfl
  have h2'' : st3.data.regs.X2.toNat = 640 := x2_eq hm3' rfl (by native_decide)
  have hpath3 := k3 (k2 (by omega) (by omega) hpath1)
  refine call_then hpc3 hc.1 (r.memcpy_pre hpre hF3 h0' h1' h2'' (by native_decide) (by native_decide) (by native_decide))
    fun st4 hpc4 hpost' ↦ ?_
  obtain ⟨hcp', hout4, hS4⟩ := r.memcpy_out h0' h1' h2'' hpost'
  have hb' := bytesOf_of_bytesAt hpath3
  rw [hlP] at hb'
  rw [hb'] at hcp'
  have hF4 := r.frame_of_call hpre hF3 hS4 (a := 512) (n := 640) (N := 0) (by native_decide)
    (Nat.zero_le _) hout4
  have k4 : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6608 →
      (o + bs.length ≤ 512 ∨ 1152 ≤ o) → BytesAt st3.data.dmem (r.off o) bs →
      BytesAt st4.data.dmem (r.off o) bs :=
    fun ho hd h ↦ r.bytesAt_of_call hpre hF3 (a := 512) (n := 640) (N := 0) (by native_decide)
      (Nat.zero_le _) hout4 ho hd h
  have k : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6608 → (o + bs.length ≤ 512 ∨ 2752 ≤ o) →
      BytesAt st1.data.dmem (r.off o) bs → BytesAt st4.data.dmem (r.off o) bs :=
    fun ho hd h ↦ k4 ho (by omega) (k3 (k2 ho (by omega) h))
  have hsigMem : BytesAt st4.data.dmem (r.off 512) (sigMem r.sig) := by
    show BytesAt _ _ (sigMem (Signature.fromBytes r.sigB))
    rw [sigMem_eq]
    refine BytesAt.cat hcp' (BytesAt.cat (k4 (by omega) (by omega) (k3 hcp))
      (BytesAt.cat (k (by omega) (by omega) hleaf1) (k (by omega) (by omega) hrand1) (by omega))
      (by omega)) (by omega)
  exact .done _ ⟨hpc4, hF4, ⟨k (by omega) (by omega) hpk1, hsigMem⟩,
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h19))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h20))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h21')),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h22))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl (regIs_keep hm1 rfl h23))),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h24)),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h25)),
    RegIs.of_saved hS4 rfl (regIs_reg hm3' rfl (RegIs.of_saved hS2 rfl h26')),
    k (by simp [length_wordBytes]) (by simp [length_wordBytes]) hW1, k (by omega) (by omega) hword1,
    k (by simp [length_be32]) (by simp [length_be32]) hbe1⟩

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
