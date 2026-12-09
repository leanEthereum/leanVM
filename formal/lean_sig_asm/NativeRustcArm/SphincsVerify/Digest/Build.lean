module

public import NativeRustcArm.SphincsVerify.Digest.Copy
public import NativeRustcArm.SphincsVerify.Digest.Exec
public import NativeRustcArm.Rodata.Names
public import NativeRustcArm.Hasher.Bytes

/-!
# The digest's input: `b36`

`b36` builds `R | PK.seed | PK.root | FRAME | M` (132 bytes, `digestInput`) at `10520` and copies it
to `23840` (`memcpy`). `b36A` reads `FRAME` (rodata), `b36B` the message (at `X27`, loaded from
`[sp + 48]`): the two read regions are never in one environment.
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **At `b36`, with the digest's register**: `AtDigest` and X20 the digest's place. -/
def _root_.NativeRustcArm.SphincsVerifyProof.Run.AtDigestX (r : Run) (m : MachineData) : Prop :=
  r.AtDigest m ∧ Run.RegIs m .X20 (r.off 22544)

/-- The digest input. -/
def _root_.NativeRustcArm.SphincsVerifyProof.Run.dInput (r : Run) : List UInt8 := digestInput r.sig.randomizer r.seed r.pk.root r.msg

end

public section

section
variable {r : Run} [Labels]

omit [Labels] in
theorem bytesAt_cat {d : DataMem} {a b : Nat} {xs ys : List UInt8} (h1 : BytesAt d (r.off a) xs)
    (h2 : BytesAt d (r.off b) ys) (hb : a + xs.length = b) : BytesAt d (r.off a) (xs ++ ys) :=
  bytesAt_append h1 (by rw [Run.off_add, hb]; exact h2)

omit [Labels] in
theorem Run.seed_at {m : MachineData} (hI : r.Inputs m) : BytesAt m.dmem (r.off 56) r.seed := by
  have h := hI.1
  rw [← List.take_append_drop 18 r.pkBytes] at h
  exact bytesAt_append_left h

omit [Labels] in
theorem Run.root_at {m : MachineData} (hI : r.Inputs m) : BytesAt m.dmem (r.off 74) r.pk.root := by
  have h := hI.1
  rw [← List.take_append_drop 18 r.pkBytes] at h
  have := bytesAt_append_right h
  rw [List.length_take, r.hpk, Run.off_add] at this
  exact this

omit [Labels] in
theorem Run.length_seed : r.seed.length = 18 := by
  simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]

omit [Labels] in
theorem Run.length_root : r.pk.root.length = 18 := by
  simp [Run.pk, PublicKey.fromBytes, r.hpk]

omit [Labels] in
theorem length_frame : frame.length = 42 := by decide

end

variable [NativeRustcArm.Host]

/-- **After `b36A`**: the input's first 78 bytes and its last 10 at `10606`, X9 `FRAME`'s bytes
`24 .. 32`, the registers `b36B` reads. -/
@[expose] def BuiltA (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X20 (r.off 22544) ∧ Run.RegIs m .X27 r.msgPtr ∧
    Run.RegIs m .X11 (r.off 10520) ∧ Run.RegIs m .X0 (r.off 23840) ∧
    Run.RegIs m .X1 (r.off 10520) ∧ Run.RegIs m .X2 (BitVec.ofNat 64 132) ∧
    m.regs.X9.toBitVec = BitVec.ofInt 64 (Int.ofBytes ((frame.drop 24).take 8)) ∧
    BytesAt m.dmem (r.off 10520) (r.sig.randomizer ++ r.seed ++ r.pk.root ++ frame.take 24) ∧
    BytesAt m.dmem (r.off 10606) (frame.drop 32)

/-- **`b36A`**: `R`, `PK.seed`, `PK.root` and `FRAME` into the input. -/
theorem build_a (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hA : Run.AtDigestX r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc (Sphincs.SphincsVerify.b36Offset + 37) ∧ BuiltA r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b36Offset⟩ := by
  obtain ⟨⟨hF, hI, h48, h23, h21, h27, -⟩, h20⟩ := hA
  have hK : KeepD r m := ⟨hF, hI⟩
  have hfd := r.frameData hpre hF
  have hmap : Mapped m.dmem (Labels.label frameLabel).toBitVec 42 := by
    have := mapped_of_bytesAt hfd
    rwa [length_frame] at this
  have hnw : NoWrap (Labels.label frameLabel).toBitVec 42 := hpre.2.2.2.1
  have hap : Apart (Labels.label frameLabel).toBitVec 42 (stackBelow r.m0 sphincsStack) sphincsStack :=
    hpre.2.2.2.2.1
  have hwf := Run.wf_frame_ext r hpre hF hmap hnw hap (fun _ ↦ 0)
  have hE := envF_ofMachine r m [((Labels.label frameLabel).toBitVec, 42)] (fun _ ↦ 0)
  have hm : Match (Env.ofMachine m [(r.base, 25776), ((Labels.label frameLabel).toBitVec, 42)] (fun _ ↦ 0))
      sA m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, (fun h ↦ by cases h), trivial⟩ ?_
      ?_ ⟨rfl, trivial⟩ trivial trivial
    · show _ = r.base + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hF.1
    · exact ⟨known_ptrX hE hF.2.1, known_ptrX hE h23, known_ptrX hE h21, known_ptrX hE h27, trivial⟩
  refine Run.frameFallX r hp hpre b36A_in_code (j' := Sphincs.SphincsVerify.b36Offset + 37) (by decide)
    (by decide) run_b36A (by decide) hK hm hwf hE fun m₁ hm₁ hK₁ hkb ↦ ?_
  have e20 : Run.RegIs m₁ .X20 (r.off 22544) := regIs_keep hm₁ rfl h20
  have e27 : Run.RegIs m₁ .X27 r.msgPtr := by
    have h := hm₁.regs .X27 _ rfl
    unfold Run.RegIs
    rw [h]
    show Env.load _ 0 48 8 = _
    rw [load_wordX hE h48]
  have e11 := regIs_ptrX hE hm₁ (y := .X11) (o := 10520) rfl
  have e0 := regIs_ptrX hE hm₁ (y := .X0) (o := 23840) rfl
  have e1 := regIs_ptrX hE hm₁ (y := .X1) (o := 10520) rfl
  have e2 := regIs_lit hm₁ (y := .X2) (c := 132) rfl
  have e9 : m₁.regs.X9.toBitVec = BitVec.ofInt 64 (Int.ofBytes ((frame.drop 24).take 8)) := by
    have h := hm₁.regs .X9 _ rfl
    rw [← getXReg_X9', h]
    show Env.load _ 1 24 8 = _
    exact Env.load_of_bytesAt (by simp [length_frame]) (bytesAt_slice hfd 24 8 (by rw [length_frame]; omega))
  have hseed := Run.seed_at hI
  have hroot := Run.root_at hI
  have hR : BytesAt m.dmem (r.off 10004) r.sig.randomizer := hI.2.2.2.2.2.2
  have c1 : BytesAt m₁.dmem (r.off 10520) r.sig.randomizer :=
    copy hm₁ (r := 0) (r' := 0) (o' := 10004) (n := 18) rfl (by omega) (by decide)
      (Run.length_randomizer r) hR
  have c2 : BytesAt m₁.dmem (r.off 10538) r.seed :=
    copy hm₁ (r := 0) (r' := 0) (o' := 56) (n := 18) rfl (by omega) (by decide)
      (Run.length_seed (r := r)) hseed
  have c3 : BytesAt m₁.dmem (r.off 10556) r.pk.root :=
    copy hm₁ (r := 0) (r' := 0) (o' := 74) (n := 18) rfl (by omega) (by decide)
      (Run.length_root (r := r)) hroot
  have f24 : BytesAt m.dmem ((Labels.label frameLabel).toBitVec + BitVec.ofNat 64 0)
      (frame.take 24) := by
    have := bytesAt_slice hfd 0 24 (by rw [length_frame]; omega)
    rwa [List.drop_zero] at this
  have c4 : BytesAt m₁.dmem (r.off 10574) (frame.take 24) :=
    copy hm₁ (r := 0) (r' := 1) (o' := 0) (n := 24) rfl (by omega) (by decide)
      (by simp [length_frame]) f24
  have c5 : BytesAt m₁.dmem (r.off 10606) ((frame.drop 32).take 8) :=
    copy hm₁ (r := 0) (r' := 1) (o' := 32) (n := 8) rfl (by omega) (by decide)
      (by simp [length_frame]) (bytesAt_slice hfd 32 8 (by rw [length_frame]; omega))
  have c6 : BytesAt m₁.dmem (r.off 10614) (frame.drop 40) :=
    bytesAt_lit hm₁ (r := 0) (o := 10614) (n := 2) (v := 12852) rfl (by omega) (by decide) (by decide)
  refine .done _ ⟨rfl, hK₁, e20, e27, e11, e0, e1, e2, e9, ?_, ?_⟩
  · refine bytesAt_cat (bytesAt_cat (bytesAt_cat c1 c2 (by simp [Run.length_randomizer])) c3
      (by simp [Run.length_randomizer, Run.length_seed])) c4 (by simp [Run.length_randomizer,
        Run.length_seed, Run.length_root])
  · have := bytesAt_cat c5 c6 (by simp [length_frame])
    rwa [show (frame.drop 32).take 8 ++ frame.drop 40 = frame.drop 32 by decide] at this

omit [NativeRustcArm.Host] in
/-- A word's bytes read back. -/
theorem map_byteOf_ofBytes (bs : List UInt8) (hn : bs.length = 8) :
    (List.range 8).map (byteOf (BitVec.ofInt 64 (Int.ofBytes bs))) = bs := by
  apply List.ext_getElem (by simp [hn])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [Hasher.byteOf_ofBytes_of_le bs (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

omit [NativeRustcArm.Host] in
theorem frame_split : frame.take 24 ++ ((frame.drop 24).take 8 ++ frame.drop 32) = frame := by
  decide

omit [NativeRustcArm.Host] in
theorem Run.dInput_eq (r : Run) : r.dInput =
    (r.sig.randomizer ++ r.seed ++ r.pk.root ++ frame.take 24 ++ (frame.drop 24).take 8 ++
      frame.drop 32) ++ r.msg := by
  unfold _root_.NativeRustcArm.SphincsVerifyProof.Run.dInput digestInput
  conv_lhs => rw [← frame_split]
  simp only [List.append_assoc]

omit [NativeRustcArm.Host] in
theorem Run.length_dInput (r : Run) : r.dInput.length = 132 := by
  rw [Run.dInput_eq]
  simp [Run.length_randomizer, Run.length_seed (r := r), Run.length_root (r := r), length_frame,
    Run.msg, r.hmsg]

/-- **After `b36`**: what the digest keeps, X20, the digest input copied to `23840`. -/
@[expose] def Built (r : Run) (m : MachineData) : Prop :=
  KeepD r m ∧ Run.RegIs m .X20 (r.off 22544) ∧ BytesAt m.dmem (r.off 23840) r.dInput

/-- **`b36B`**: the message into the input, then the copy. -/
theorem build_b (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : BuiltA r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b37Offset ∧ Built r st.data)
      ⟨m, r.pc (Sphincs.SphincsVerify.b36Offset + 37)⟩ := by
  obtain ⟨hK, h20, h27, h11, h0, h1, h2, h9, hP1, hP3⟩ := hA
  have hF := hK.1
  have hmsg := r.msg_bytesAt hpre hF
  have hwf := Run.wf_frame_ext r hpre hF (r.msg_mapped hpre hF).1 (r.pre_msg hpre).2.1
    (r.pre_msg hpre).2.2 (fun _ ↦ m.regs.X9.toBitVec)
  have hE := envF_ofMachine r m [(r.msgPtr, 36)] (fun _ ↦ m.regs.X9.toBitVec)
  have hm : Match (Env.ofMachine m [(r.base, 25776), (r.msgPtr, 36)] (fun _ ↦ m.regs.X9.toBitVec))
      sB m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ r.base_aligned hpre, rfl, (fun h ↦ by cases h), trivial⟩ ?_
      ?_ trivial trivial trivial
    · show _ = r.base + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact hF.1
    · refine ⟨known_ptrX hE hF.2.1, known_ptrX hE h0, known_ptrX hE h1, h2, rfl, known_ptrX hE h11,
        ?_, trivial⟩
      show _ = r.msgPtr + BitVec.ofInt 64 0
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact h27
  have l1 : (r.sig.randomizer ++ r.seed ++ r.pk.root ++ frame.take 24).length = 78 := by
    simp [Run.length_randomizer, Run.length_seed (r := r), Run.length_root (r := r), length_frame]
  have l3 : (frame.drop 32).length = 10 := by decide
  have lm : r.msg.length = 36 := r.hmsg
  refine Run.memcpyCallX r hp hpre hc (j' := Sphincs.SphincsVerify.b37Offset) b36B_in_code
    (by decide) run_b36B (by decide) hK hm hwf hE (a := 23840) (b := 10520) (n := 132) rfl rfl
    rfl ⟨by decide, by decide⟩ (by decide) (by decide) (bs := r.dInput) (Run.length_dInput r)
    fun m₁ hm₁ hK₁ hkb ↦ ⟨?_, fun m₂ hK₂ hS₂ hkc₂ hB₂ ↦ .done _ ⟨rfl, hK₂, ?_, hB₂⟩⟩
  · have p1 := hkb 10520 _ (by omega) (by rw [l1]; decide) hP1
    have p3 := hkb 10606 _ (by omega) (by rw [l3]; decide) hP3
    have p2 : BytesAt m₁.dmem (r.off 10598) ((frame.drop 24).take 8) := by
      have := hm₁.bytesAt_write (r := 0) (o := 10598) (n := 8) (b := r.base) (sz := 25776) rfl
        (by omega) (v := .var 0) (by decide)
      have hv : Sym.eval (Env.ofMachine m [(r.base, 25776), (r.msgPtr, 36)]
          (fun _ ↦ m.regs.X9.toBitVec)) (.var 0) =
          BitVec.ofInt 64 (Int.ofBytes ((frame.drop 24).take 8)) := h9
      rw [hv, map_byteOf_ofBytes _ (by simp [length_frame])] at this
      exact this
    have p4 : BytesAt m₁.dmem (r.off 10616) r.msg := by
      have h0' : BytesAt m.dmem (r.msgPtr + BitVec.ofNat 64 0) r.msg := by simpa [Run.msg] using hmsg
      exact copy hm₁ (r := 0) (o := 10616) (r' := 1) (o' := 0) (n := 36) rfl (by omega)
        (by decide) lm h0'
    rw [Run.dInput_eq]
    have l2 : ((frame.drop 24).take 8).length = 8 := by decide
    exact bytesAt_cat (bytesAt_cat (bytesAt_cat p1 p2 (by rw [l1])) p3
      (by rw [List.length_append, l1, l2])) p4 (by rw [List.length_append, List.length_append, l1, l2, l3])
  · exact regIs_of_saved hS₂ rfl (regIs_keep hm₁ rfl h20)

/-- **`b36`**: the digest input at `23840`. -/
theorem build_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    (hc : Callees) {m : MachineData} (hA : Run.AtDigestX r m) :
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun st ↦ st.pc = r.pc Sphincs.SphincsVerify.b37Offset ∧ Built r st.data)
      ⟨m, r.pc Sphincs.SphincsVerify.b36Offset⟩ :=
  Run.stage r (build_a r hp hpre hA) fun _ h ↦ build_b r hp hpre hc h

end

end NativeRustcArm.SphincsVerifyProof.Digest
