module

public import NativeRustcX64.WotsLeaf.EncEnv
public import NativeRustcX64.WotsLeaf.Load
public import NativeRustcX64.WotsLeaf.Regs
public meta import NativeRustcX64.WotsLeaf.Bytes

/-!
# The entry block of `wots_leaf` and the encoder's hash (x86-64)

From the entry, `b0` saves the registers, spills the arguments to the frame, builds the 66 bytes
of `encodeInput` at `1560` and calls `keccak256::hash(528, 1560, 66)`. `entry_spec`: the machine
reaches `b1` with the frame's invariant, the 32 bytes of `encoding` at `528` and the spills
(`Spills`) in place.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

public section

/-- The writes of a symbolic state are in region 0 below the return address, or in region 1. -/
@[expose] def wrBound (S : SState) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ 2408)) || (w.r == 1 && decide (w.off + w.n ≤ 16))

theorem mapped_slice {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) (k m : Nat)
    (hk : k + m ≤ n) : Mapped d (a + BitVec.ofNat 64 k) m := fun i hi ↦ by
  rw [Hasher.add_ofNat_add]
  exact h (k + i) (by omega)

theorem length_be32 (v : UInt32) : (be32 v).length = 4 := rfl
theorem length_be64 (v : UInt64) : (be64 v).length = 8 := rfl

theorem bytes_lit7 : (List.range 1).map (byteOf (BitVec.ofNat 64 7)) = [7] := by native_decide

theorem bytes_lit0 :
    (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = be32 0 ++ be32 0 := by native_decide

/-- The layer byte's list. -/
theorem layer_byte {l : List UInt8} (h : l.length = 1) : [(leNat l).toUInt8] = l := by
  match l, h with
  | [b], _ => simp [leNat]

/-- **20 bytes copied** by two 8-byte loads and a 4-byte one. -/
theorem copy20 [Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {b : BitVec 64} {sz : Nat} (hb : env.regions[0]? = some (b, sz)) {o o' k : Nat}
    (ho : o + 20 ≤ sz) (w1 : covers S.mem 0 o 8 (.load k o' 8) = true)
    (w2 : covers S.mem 0 (o + 8) 8 (.load k (o' + 8) 8) = true)
    (w3 : covers S.mem 0 (o + 16) 4 (.load k (o' + 16) 4) = true)
    {bs : List UInt8} (hlen : bs.length = 20)
    (h : BytesAt env.mem0 (env.base k + BitVec.ofNat 64 o') bs) :
    BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  have h16 := copy16 hm hb (by omega) w1 w2 (bs := bs.take 16) (by simp [hlen])
    (by simpa using BytesAt.slice h 0 16)
  have h4 := bytesAt_write_load hm hb (o := o + 16) (n := 4) (by omega) w3 (bs := bs.drop 16)
    (by simp [hlen]) (by native_decide) (by
      have := BytesAt.slice h 16 4
      rwa [addr_add_add, List.take_of_length_le (by simp [hlen])] at this)
  rw [← List.take_append_drop 16 bs]
  refine BytesAt.append h16 ?_
  rw [List.length_take, Nat.min_eq_left (by omega), addr_add_add]
  exact h4

namespace Run

variable (r : Run) [Labels]

/-- The spills of the entry block. -/
@[expose] def Spills (m : MachineData) : Prop :=
  r.WordAt m 80 (UInt64.ofBitVec r.keyPtr) ∧ r.WordAt m 184 (UInt64.ofBitVec r.outPtr) ∧
    r.WordAt m 192 (UInt64.ofBitVec r.seedPtr) ∧ r.WordAt m 352 (UInt64.ofBitVec r.sigPtr) ∧
    BytesAt m.dmem (r.off 7) [r.key.layer.toUInt8] ∧ BytesAt m.dmem (r.off 224) (be64 r.key.tree) ∧
    BytesAt m.dmem (r.off 180) (be32 r.key.leaf)

/-- **After the entry block**, at the `hash` call. -/
@[expose] def AtHash (m : MachineData) : Prop :=
  r.AtCall m ∧ RegIs m .rdi (r.off 528) ∧ RegIs m .rsi (r.off 1560) ∧ (reg m .rdx).toNat = 66 ∧
    BytesAt m.dmem (r.off 1560) (encodeInput r.seed r.key r.msg r.counter) ∧ r.Spills m

/-- **The entry block's state describes the entry machine.** -/
theorem match_entry (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Sym.Match (r.encEnv r.m0 vars ret) entryS r.m0 := by
  apply Sym.match_ofMachine
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · show r.m0.regs.get64 .rsp = r.base + BitVec.ofInt 64 2408
      show rspOf r.m0 = _
      rw [show BitVec.ofInt 64 2408 = BitVec.ofNat 64 frameSize from rfl]
      unfold base
      bv_omega
    · show r.m0.regs.get64 .rsi = r.seedPtr + BitVec.ofInt 64 0
      simp [seedPtr, reg]
    · show r.m0.regs.get64 .rdx = r.keyPtr + BitVec.ofInt 64 0
      simp [keyPtr, reg]
    · show r.m0.regs.get64 .rcx = r.msgPtr + BitVec.ofInt 64 0
      simp [msgPtr, reg]
  · trivial
  · trivial
  · refine ⟨alias8 r, ?_, trivial⟩
    change r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 (-16) = -16#64 by native_decide, show BitVec.ofInt 64 0 = 0#64 by native_decide]
    bv_omega

/-- The writes of a state bounded by `wrBound` are in the stack area. -/
theorem written_stack (hpre : r.Pre) {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hw : wrBound S = true) {p : BitVec 64}
    (hp : Sym.Written (r.encEnv m vars ret) S p) : r.StackArea p := by
  have hb := r.base_toNat hpre
  obtain ⟨w, hwm, b, sz, hr, h1, h2⟩ := hp
  simp only [wrBound, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  rw [r.stackArea_iff hpre]
  rcases hw w hwm with ⟨hw0, hwn⟩ | ⟨hw1, hwn⟩
  · rw [hw0] at hr
    cases hr
    omega
  · rw [hw1] at hr
    cases hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    rw [hlo] at h1 h2
    omega

/-- **The state after a block from the entry** that pushed the registers and made a call: the
call's frame. -/
theorem atCall_entry (hpre : r.Pre) {m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Sym.Match (r.encEnv r.m0 vars ret) S m')
    (hwf : (r.encEnv r.m0 vars ret).WF) (hsp : S.reg .rsp = some (.ptr 0 (-8)))
    (hw : wrBound S = true)
    (hsv : BytesAt m'.dmem (r.off 2360) (savedBytes r.m0)) : r.AtCall m' := by
  refine ⟨?_, hsv, ?_, hm.kept hwf⟩
  · rw [rspOf, hm.regs .rsp _ hsp]
    show r.base + BitVec.ofInt 64 (-8) + 8#64 = r.base
    rw [show BitVec.ofInt 64 (-8) = -8#64 by native_decide]
    bv_omega
  · exact SameOutside.mono (hm.sameOutside hwf) fun p hp ↦ r.written_stack hpre hw hp

/-- **After the encoder's hash**: the frame's invariant, `encoding` at `528`, the spills, R15 the
encoding's address. -/
@[expose] def AfterHash (m : MachineData) : Prop :=
  r.Frame m ∧ BytesAt m.dmem (r.off 528) (encoding r.seed r.key r.msg r.counter) ∧ r.Spills m ∧
    RegIs m .r15 (r.off 528)

omit [Labels] in
theorem length_encodeInput : (encodeInput r.seed r.key r.msg r.counter).length = 66 := by
  simp [encodeInput, OtsKey.adrs, adrs, be32, be64, Run.seed, Run.msg, Hasher.length_bytesOf]

end Run


section
variable [Host]

/-- **The entry block and the encoder's hash**: from the entry the machine reaches `b1` after
`keccak256::hash`, the frame's invariant holding, `encoding` at `528`, the spills in place and R15 its address. -/
theorem entry_spec (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees)
    (hpre : r.Pre) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b1Offset ∧ r.AfterHash st.data)
      ⟨r.m0, r.pc b0Offset⟩ := by
  have hk0 : Kept r.m0.dmem r.m0.dmem := fun _ h ↦ h
  have hwf := r.enc_wf hpre hk0 (fun _ ↦ 0) (r.pc (b0Offset + b0.length)).toBitVec
  have hpre' := hpre
  unfold Run.Pre WotsLeafPre at hpre'
  obtain ⟨-, -, -, -, ms, -, mk, -, mg, -, -⟩ := hpre'
  change Mapped r.m0.dmem r.seedPtr 20 at ms
  change Mapped r.m0.dmem r.keyPtr 24 at mk
  change Mapped r.m0.dmem r.msgPtr 20 at mg
  refine blk r hp b0_in_code (List.cons_ne_nil _ _) run_b0 hwf (fun _ _ ↦ rfl) (r.match_entry _ _)
    fun st hm1 hpc ↦ ?_
  have h0 : (r.encEnv r.m0 (fun _ ↦ 0) (r.pc (b0Offset + b0.length)).toBitVec).regions[0]? =
      some (r.base, frameRegion) := rfl
  have hfr : ∀ n, n ≤ 2416 → n ≤ frameRegion := fun n h ↦ by simpa [frameRegion, frameSize] using h
  have wl : (2416 : Nat) = frameRegion := rfl
  have s0 := frame_write_word hm1 h0 (o := 2360) (hfr _ (by native_decide)) (v := .reg .rbx)
    (by native_decide) (w := UInt64.ofBitVec (reg r.m0 .rbx)) rfl
  have s1 := frame_write_word hm1 h0 (o := 2368) (hfr _ (by native_decide)) (v := .reg .r12)
    (by native_decide) (w := UInt64.ofBitVec (reg r.m0 .r12)) rfl
  have s2 := frame_write_word hm1 h0 (o := 2376) (hfr _ (by native_decide)) (v := .reg .r13)
    (by native_decide) (w := UInt64.ofBitVec (reg r.m0 .r13)) rfl
  have s3 := frame_write_word hm1 h0 (o := 2384) (hfr _ (by native_decide)) (v := .reg .r14)
    (by native_decide) (w := UInt64.ofBitVec (reg r.m0 .r14)) rfl
  have s4 := frame_write_word hm1 h0 (o := 2392) (hfr _ (by native_decide)) (v := .reg .r15)
    (by native_decide) (w := UInt64.ofBitVec (reg r.m0 .r15)) rfl
  have s5 := frame_write_word hm1 h0 (o := 2400) (hfr _ (by native_decide)) (v := .reg .rbp)
    (by native_decide) (w := UInt64.ofBitVec (reg r.m0 .rbp)) rfl
  have hsv : BytesAt st.data.dmem (r.off 2360) (savedBytes r.m0) := by
    unfold savedBytes Native.Keccak.wordsBytes
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact BytesAt.cat s0 (BytesAt.cat s1 (BytesAt.cat s2 (BytesAt.cat s3 (BytesAt.cat s4 s5
      (by simp [NativeRustc.length_wordBytes])) (by simp [NativeRustc.length_wordBytes]))
      (by simp [NativeRustc.length_wordBytes])) (by simp [NativeRustc.length_wordBytes]))
      (by simp [NativeRustc.length_wordBytes])
  have hcall := r.atCall_entry hpre hm1 hwf rfl (by native_decide) hsv
  have hrdi := regIs_ptr hm1 (r := r) (y := .rdi) (o := 528) rfl
  have hrsi := regIs_ptr hm1 (r := r) (y := .rsi) (o := 1560) rfl
  have hr15 := regIs_ptr hm1 (r := r) (y := .r15) (o := 528) rfl
  have hrdx : (reg st.data .rdx).toNat = 66 := by
    have := regIs_lit hm1 (y := .rdx) (c := 66) rfl
    unfold Run.RegIs at this
    rw [this]
    rfl
  refine call_then hpc hc.2.2.2.2.2 (r.hash_pre hpre hcall hrdi hrsi hrdx (by native_decide) (by native_decide)
    (by native_decide)) fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hbytes, hout, hsaved⟩ := r.hash_out hrdi hrsi hrdx hpost
  have hF : r.Frame st'.data := Run.Frame.of_post hcall hsp' hsaved hout fun _ hp ↦
    hp.elim (r.inRange_off hpre (by native_decide)) (r.inRange_below hpre hcall (by native_decide))
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 528 →
      BytesAt st.data.dmem (r.off o) bs → BytesAt st'.data.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hcall (by native_decide) (by native_decide) hout (by omega) (Or.inl ho) h
  have hsrc : ∀ {p : BitVec 64} {n : Nat}, Mapped r.m0.dmem p n →
      BytesAt r.m0.dmem (p + BitVec.ofNat 64 0) (bytesOf r.m0.dmem p n) := fun h ↦
    bytesAt_add_zero (Hasher.bytesAt_bytesOf h)
  have hkb1 : Mapped r.m0.dmem r.keyPtr 1 := fun i hi ↦ mk i (by omega)
  have hlay : [r.key.layer.toUInt8] = bytesOf r.m0.dmem r.keyPtr 1 :=
    layer_byte (by simp [Hasher.length_bytesOf])
  have hsrc8 : BytesAt r.m0.dmem (r.keyPtr + BitVec.ofNat 64 8)
      (bytesOf r.m0.dmem (r.keyPtr + 8) 8) := Hasher.bytesAt_bytesOf (mapped_slice mk 8 8 (by omega))
  have hsrc16 : BytesAt r.m0.dmem (r.keyPtr + BitVec.ofNat 64 16)
      (bytesOf r.m0.dmem (r.keyPtr + 16) 4) := Hasher.bytesAt_bytesOf (mapped_slice mk 16 4 (by omega))
  have L7 := bytesAt_write_tz hm1 h0 (o := 7) (n := 1) (hfr _ (by native_decide)) (w := .W8) rfl
    (by native_decide) (r' := 5) (o' := 0) (by native_decide) (bs := bytesOf r.m0.dmem r.keyPtr 1)
    (by simp [Hasher.length_bytesOf]) (by native_decide) (hsrc hkb1)
  have L1580 := bytesAt_write_tz hm1 h0 (o := 1580) (n := 1) (hfr _ (by native_decide)) (w := .W8) rfl
    (by native_decide) (r' := 5) (o' := 0) (by native_decide) (bs := bytesOf r.m0.dmem r.keyPtr 1)
    (by simp [Hasher.length_bytesOf]) (by native_decide) (hsrc hkb1)
  have T224 := frame_write_val hm1 h0 (o := 224) (n := 8) (hfr _ (by native_decide))
    (v := .un .bswap .W64 (.load 5 8 8)) (by native_decide)
  have T1581 := frame_write_val hm1 h0 (o := 1581) (n := 8) (hfr _ (by native_decide))
    (v := .un .bswap .W64 (.load 5 8 8)) (by native_decide)
  have eT : (List.range 8).map (byteOf ((Sym.un .bswap .W64 (.load 5 8 8)).eval
      (r.encEnv r.m0 (fun _ ↦ 0) (r.pc (b0Offset + b0.length)).toBitVec))) = be64 r.key.tree :=
    bytes_bswap_load64 (bs := bytesOf r.m0.dmem (r.keyPtr + 8) 8) (by simp [Hasher.length_bytesOf])
      hsrc8
  rw [eT] at T224 T1581
  have F180 := frame_write_val hm1 h0 (o := 180) (n := 4) (hfr _ (by native_decide))
    (v := .un .trunc .W32 (.un .bswap .W32 (.load 5 16 4))) (by native_decide)
  have F1590 := frame_write_val hm1 h0 (o := 1590) (n := 4) (hfr _ (by native_decide))
    (v := .un .trunc .W32 (.un .bswap .W32 (.load 5 16 4))) (by native_decide)
  have eF : (List.range 4).map (byteOf ((Sym.un .trunc .W32 (.un .bswap .W32 (.load 5 16 4))).eval
      (r.encEnv r.m0 (fun _ ↦ 0) (r.pc (b0Offset + b0.length)).toBitVec))) = be32 r.key.leaf :=
    bytes_bswap_load32 (bs := bytesOf r.m0.dmem (r.keyPtr + 16) 4) (by simp [Hasher.length_bytesOf])
      hsrc16
  rw [eF] at F180 F1590
  have W80 := frame_write_word hm1 h0 (o := 80) (hfr _ (by native_decide)) (v := .ptr 5 0)
    (by native_decide) (w := UInt64.ofBitVec r.keyPtr)
    (by show r.keyPtr + BitVec.ofInt 64 0 = r.keyPtr; simp)
  have W184 := frame_write_word hm1 h0 (o := 184) (hfr _ (by native_decide)) (v := .reg .rdi)
    (by native_decide) (w := UInt64.ofBitVec r.outPtr) rfl
  have W192 := frame_write_word hm1 h0 (o := 192) (hfr _ (by native_decide)) (v := .ptr 4 0)
    (by native_decide) (w := UInt64.ofBitVec r.seedPtr)
    (by show r.seedPtr + BitVec.ofInt 64 0 = r.seedPtr; simp)
  have W352 := frame_write_word hm1 h0 (o := 352) (hfr _ (by native_decide)) (v := .reg .r9)
    (by native_decide) (w := UInt64.ofBitVec r.sigPtr) rfl
  have hSp : r.Spills st.data := by
    refine ⟨W80, W184, W192, W352, ?_, T224, F180⟩
    rw [hlay]
    exact L7
  have e1 := copy20 hm1 h0 (o := 1560) (o' := 0) (k := 4) (hfr _ (by native_decide)) (by native_decide)
    (by native_decide) (by native_decide) (bs := r.seed) (by simp [Run.seed, Hasher.length_bytesOf])
    (hsrc ms)
  have e7 := copy20 hm1 h0 (o := 1602) (o' := 0) (k := 6) (hfr _ (by native_decide)) (by native_decide)
    (by native_decide) (by native_decide) (bs := r.msg) (by simp [Run.msg, Hasher.length_bytesOf])
    (hsrc mg)
  have e4 := frame_write_val hm1 h0 (o := 1589) (n := 1) (hfr _ (by native_decide)) (v := .lit 7)
    (by native_decide)
  have e6 := frame_write_val hm1 h0 (o := 1594) (n := 8) (hfr _ (by native_decide)) (v := .lit 0)
    (by native_decide)
  have e8 := frame_write_val hm1 h0 (o := 1622) (n := 4) (hfr _ (by native_decide))
    (v := .un .trunc .W32 (.un .bswap .W32 (.reg .r8))) (by native_decide)
  rw [show (Sym.lit 7).eval (r.encEnv r.m0 (fun _ ↦ 0) (r.pc (b0Offset + b0.length)).toBitVec) =
    BitVec.ofNat 64 7 from rfl, bytes_lit7] at e4
  rw [show (Sym.lit 0).eval (r.encEnv r.m0 (fun _ ↦ 0) (r.pc (b0Offset + b0.length)).toBitVec) =
    BitVec.ofNat 64 0 from rfl, bytes_lit0] at e6
  rw [show (Sym.un .trunc .W32 (.un .bswap .W32 (.reg .r8))).eval
    (r.encEnv r.m0 (fun _ ↦ 0) (r.pc (b0Offset + b0.length)).toBitVec) =
      UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (reg r.m0 .r8)) from rfl,
    bytes_trunc_bswap32] at e8
  have hEnc : BytesAt st.data.dmem (r.off 1560) (encodeInput r.seed r.key r.msg r.counter) := by
    unfold encodeInput OtsKey.adrs adrs
    rw [← hlay] at L1580
    exact BytesAt.cat (BytesAt.cat (BytesAt.cat e1 (BytesAt.cat L1580 (BytesAt.cat T1581
      (BytesAt.cat e4 (BytesAt.cat F1590 e6 (by simp [length_be32])) (by simp))
      (by simp [length_be64])) (by simp)) (by simp [Run.seed, Hasher.length_bytesOf]))
      e7 (by simp [Run.seed, Hasher.length_bytesOf, length_be32, length_be64]))
      e8 (by simp [Run.seed, Run.msg, Hasher.length_bytesOf, length_be32, length_be64])
  have hb2 : bytesOf st.data.dmem (r.off 1560) 66 = encodeInput r.seed r.key r.msg r.counter := by
    have := bytesOf_of_bytesAt hEnc
    rwa [r.length_encodeInput] at this
  rw [hb2] at hbytes
  refine .done _ ⟨by rw [hpc', b0_next], hF, hbytes, ?_, RegIs.of_saved hsaved (by native_decide) hr15⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hSp
  refine ⟨keep (by simp [NativeRustc.length_wordBytes]) k1,
    keep (by simp [NativeRustc.length_wordBytes]) k2,
    keep (by simp [NativeRustc.length_wordBytes]) k3,
    keep (by simp [NativeRustc.length_wordBytes]) k4,
    keep (by simp) k5, keep (by rw [length_be64]; native_decide) k6,
    keep (by rw [length_be32]; native_decide) k7⟩

end

end

end NativeRustcX64.WotsLeafProof
