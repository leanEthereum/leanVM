module

public import NativeRustcArm.WotsLeaf.Enc0
public import NativeRustcArm.WotsLeaf.Inv

/-!
# The encoding's hash call

After the prologue the 62-byte encoding input is in the frame; `keccak256::hash` writes its digest
at `F + 184`. `H1`: what the machine holds after the call.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- After the hash call. -/
structure H1 (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 832
  x27 : (m.regs.getXReg .X27).toBitVec = frA m0 + BitVec.ofNat 64 184
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 1936
  c80 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 80) (wordB (outA m0))
  c88 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 88) (wordB (sigA m0))
  c128 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 128) (wordB (keyA m0))
  c136 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 136) (wordB (seedA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c20 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 20) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c8 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 8) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c16 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 16) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digest : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 184)
    (Sphincs.encoding (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0))
      (bytesOf m0.dmem (msgA m0) 18) (UInt32.ofNat m0.regs.X4.toNat))
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

end

public section

variable [Labels]

omit [Labels] in
theorem sb_eq {m0 m1 : MachineData} (h : m1.regs.SP.toBitVec = frA m0) :
    stackBelow m1 hashStack = stackBelow m0 wotsLeafStack := by
  rw [stackBelow, stackBelow, h, frA, sp0, BitVec.sub_sub]
  rfl

theorem hashPre_of {m0 m1 : MachineData} (hpre : WotsLeafPre m0) (hB : B0 m0 m1) : HashPre m1 := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hmap := mapped_frame0 hpre
  have hmst : Mapped m0.dmem (stackBelow m0 wotsLeafStack) 2624 := hpre.1.2.2
  have hs := g.s
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hl := m0.regs.SP.toBitVec.isLt
  have hsp : m1.regs.SP.toNat = m0.regs.SP.toNat - 2032 := by
    have := congrArg BitVec.toNat hB.sp
    rw [hf] at this
    exact this
  have hsb : (stackBelow m1 hashStack).toNat = m0.regs.SP.toNat - 2624 := by
    rw [sb_eq hB.sp]; exact stk_toNat g
  have hfr : ∀ j, j < 2032 → (frA m0 + BitVec.ofNat 64 j).toNat = (frA m0).toNat + j :=
    fun j hj => toNat_add_ofNat' (by omega)
  have hfm : ∀ j, j < 2032 → (m1.dmem.get? (frA m0 + BitVec.ofNat 64 j)).isSome := fun j hj =>
    hB.kept _ (hmap j hj)
  have hx0 : m1.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 184 := hB.x0
  have hx1 : m1.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 832 := hB.x1
  have hx2 : m1.regs.X2.toNat = 62 := by
    have := congrArg BitVec.toNat hB.x2
    rw [BitVec.toNat_ofNat] at this
    exact this
  have hu : hashStack = 592 := rfl
  have hrcl : rcBytes.length = 192 := by
    rw [rcBytes, List.length_flatMap]
    simp only [NativeRustc.length_wordBytes]
    rfl
  obtain ⟨-, ⟨hrcb, hrcn, hrca⟩, -⟩ := hpre
  unfold Apart at hrca
  rw [stk_toNat g] at hrca
  have hrc : rcAddr.toNat + 192 ≤ m0.regs.SP.toNat - 2624 ∨ m0.regs.SP.toNat ≤ rcAddr.toNat := by
    have : wotsLeafStack = 2624 := rfl
    rw [this] at hrca
    omega
  have hfn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hrcn' : rcAddr.toNat + 192 ≤ 2 ^ 64 := hrcn
  refine ⟨?_, ⟨?_, ?_, fun i hi => ?_⟩, ⟨fun i hi => ?_, hrcn, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show m1.regs.X2.toNat < 135
    omega
  · show m1.regs.SP.toNat % 16 = 0
    have := g.al
    omega
  · show 592 ≤ m1.regs.SP.toNat
    omega
  · show (m1.dmem.get? (stackBelow m1 hashStack + BitVec.ofNat 64 i)).isSome
    rw [sb_eq hB.sp]
    exact hB.kept _ (hmst i (by show i < 2624; rw [hu] at hi; omega))
  · rw [hrcl] at hi
    rw [hB.same _ (fun h ↦ by
      rw [inRange_iff hfn, toNat_add_ofNat' (a := rcAddr) (i := i) (by omega)] at h
      omega)]
    exact hrcb i (by rw [hrcl]; exact hi)
  · show rcAddr.toNat + 192 ≤ (stackBelow m1 hashStack).toNat ∨
      (stackBelow m1 hashStack).toNat + hashStack ≤ rcAddr.toNat
    rw [hsb, hu]
    omega
  · intro i hi
    show (m1.dmem.get? (m1.regs.X1.toBitVec + BitVec.ofNat 64 i)).isSome
    rw [hx1, addr_add_add]
    exact hfm _ (by omega)
  · show m1.regs.X1.toBitVec.toNat + m1.regs.X2.toNat ≤ 2 ^ 64
    rw [hx1, hx2, hfr 832 (by omega)]
    omega
  · intro i hi
    show (m1.dmem.get? (m1.regs.X0.toBitVec + BitVec.ofNat 64 i)).isSome
    rw [hx0, addr_add_add]
    exact hfm _ (by omega)
  · show m1.regs.X0.toBitVec.toNat + 32 ≤ 2 ^ 64
    rw [hx0, hfr 184 (by omega)]
    omega
  · show m1.regs.X1.toBitVec.toNat + m1.regs.X2.toNat ≤ (stackBelow m1 hashStack).toNat ∨
      (stackBelow m1 hashStack).toNat + hashStack ≤ m1.regs.X1.toBitVec.toNat
    rw [hx1, hsb, hu, hfr 832 (by omega)]
    omega
  · show m1.regs.X0.toBitVec.toNat + 32 ≤ (stackBelow m1 hashStack).toNat ∨
      (stackBelow m1 hashStack).toNat + hashStack ≤ m1.regs.X0.toBitVec.toNat
    rw [hx0, hsb, hu, hfr 184 (by omega)]
    omega

omit [Labels] in
theorem length_encodeInput {s m : List UInt8} {key : Sphincs.OtsKey} {c : UInt32} (hs : s.length = 18) (hm : m.length = 18) :
    (Sphincs.encodeInput s key m c).length = 62 := by
  simp [Sphincs.encodeInput, Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32, hs, hm]

end

public section

variable [Host] {k : Nat}

/-- **The prologue and the encoding's hash call.** -/
theorem enc_hash (hp : Placed code k)
    (hhash : Spec (Labels.label NativeRustcArm.Common.Hash.entryLabel) HashPre HashPost)
    {m0 : MachineData} (hpre : WotsLeafPre m0) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧ H1 m0 st.data) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  refine exec_then (hb0 hp) run_b0 (wf0 hpre) (match0 hpre) fun st1 hm1 hpc => ?_
  have hm1' : Match (Env.ofMachine m0 (regs0 m0)) (after b0 entryS) st1.data := by
    rw [after_eq run_b0]; exact hm1
  have hB := b0_post hpre hm1'
  have hK := b0_key hm1'
  refine call_then hpc hhash (hashPre_of hpre hB) fun st2 hpc2 hpost => ?_
  obtain ⟨hbytes, hsame, hsaved⟩ := hpost
  have hx0 : st1.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 184 := hB.x0
  have hx1 : st1.data.regs.X1.toBitVec = frA m0 + BitVec.ofNat 64 832 := hB.x1
  have hx2 : st1.data.regs.X2.toNat = 62 := by
    have := congrArg BitVec.toNat hB.x2
    rw [BitVec.toNat_ofNat] at this
    exact this
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hsb : stackBelow st1.data hashStack = frA m0 - BitVec.ofNat 64 592 := by
    rw [stackBelow, hB.sp]; rfl
  have hsame' : SameOutside st1.data.dmem st2.data.dmem (fun p ↦
      InRange (frA m0 + BitVec.ofNat 64 184) 32 p ∨ InRange (frA m0 - BitVec.ofNat 64 592) 592 p) := by
    have := hsame
    rw [hx0, hsb] at this
    exact this
  have hlen := length_encodeInput (key := keyOfMem m0.dmem (keyA m0)) (c := UInt32.ofNat m0.regs.X4.toNat)
    (length_bytesOf m0.dmem (seedA m0) 18) (length_bytesOf m0.dmem (msgA m0) 18)
  have hin : bytesOf st1.data.dmem (frA m0 + BitVec.ofNat 64 832) 62 =
      Sphincs.encodeInput (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0))
        (bytesOf m0.dmem (msgA m0) 18) (UInt32.ofNat m0.regs.X4.toNat) := by
    have := bytesOf_of_bytesAt hK.input
    rwa [hlen] at this
  have hkeep : ∀ c (bs : List UInt8), BytesAt st1.data.dmem (frA m0 + BitVec.ofNat 64 c) bs →
      c + bs.length ≤ 184 → BytesAt st2.data.dmem (frA m0 + BitVec.ofNat 64 c) bs :=
    fun c bs h hc ↦ keep_frame hFn (by omega) (by omega) (by omega) (.inl hc) hsame' h
  have hkeep' : ∀ c (bs : List UInt8), BytesAt st1.data.dmem (frA m0 + BitVec.ofNat 64 c) bs →
      216 ≤ c → c + bs.length ≤ 2032 → BytesAt st2.data.dmem (frA m0 + BitVec.ofNat 64 c) bs :=
    fun c bs h hc hc2 ↦ keep_frame hFn (by omega) (by omega) hc2 (.inr (by omega)) hsame' h
  refine .done _ ⟨?_, ?_⟩
  · rw [hpc2, Nat.add_assoc, b0_next]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hB.sp]; exact congrArg UInt64.toBitVec hsaved.2.1
    · rw [hsaved.1 .X26 rfl]; exact hB.x26
    · rw [hsaved.1 .X27 rfl]; exact hB.x27
    · rw [hsaved.1 .X29 rfl]; exact hB.x29
    · exact hkeep _ _ hB.c80 (by simp [wordB])
    · exact hkeep _ _ hB.c88 (by simp [wordB])
    · exact hkeep _ _ hB.c128 (by simp [wordB])
    · exact hkeep _ _ hB.c136 (by simp [wordB])
    · intro q hq
      have := hB.slots q hq
      exact hkeep' _ _ this (by simp only [slotList, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by simp only [slotList, List.mem_cons, List.not_mem_nil, or_false] at hq; simp [wordB]; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    · exact hkeep _ _ hK.c20 (by simp [layerW])
    · exact hkeep _ _ hK.c8 (by simp [Sphincs.be64])
    · exact hkeep _ _ hK.c16 (by simp [Sphincs.be32])
    · have := hbytes
      rw [hx0, hx1, hx2, hin] at this
      exact this
    · intro q hq
      rw [hsame q (fun hr ↦ hq (by
        rcases hr with hr | hr
        · exact chg_sub g (o := 184) (n := 32) (by omega) (by rw [← hx0]; exact hr)
        · rw [hsb] at hr
          exact chg_below g (k := 592) (by omega) hr)), hB.same q (fun hr ↦ hq (chg_frame g hr))]
    · exact fun q hq ↦ hsaved.2.2 q (hB.kept q hq)

end

end NativeRustcArm.WotsLeaf
