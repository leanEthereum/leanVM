module

public import NativeRustcArm.WotsLeaf.ChainStep4

/-!
# The hash step: the final absorb and `keccak_f` (AArch64)

`b29` absorbs the padded block into the zero state at `F + 1592` and calls `keccak_f` on it
(`seg6`): the state holds the permutation of the padded block.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf
  NativeRustc.Keccak LeanVM.Protocol.KeccakHash

public section

variable [Host] {k : Nat}

theorem seg6 (hp : Placed code k) (hc : Callees) {m0 mc m : MachineData} {j : Nat} {buf : List UInt8}
    (hpre : WotsLeafPre m0) (hs0 : SameOutside m0.dmem mc.dmem (ChgW m0)) (hH : HF m0 mc m j buf)
    (hbl : buf.length = 58) (hx24 : (m.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 58)
    {R : MachineState → Prop}
    (cont : ∀ m', SG m0 mc m' j →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 1592)
        (keccakF (xorBlock (List.replicate 200 0) (finalBlock buf))) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b30Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b29Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hG := hH.g
  have hwf := wfStep hpre hG.kept
  have hf' : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  have hb : (Env.ofMachine m (regsStep m0)).regions[0]? = some (frA m0, 2032) := rfl
  have hm : Match (Env.ofMachine m (regsStep m0)) s27 m :=
    matchS hpre hG (extra := [(.X24, .lit 58)]) ⟨hx24, trivial⟩
  refine exec_then (hb29 hp) run_b29 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hm1' : Match (Env.ofMachine m (regsStep m0)) s29 st1.data := by
    show Match _ (after b29 _) _
    rw [after_eq run_b29]; exact hm1
  have hxor : BytesAt st1.data.dmem (frA m0 + BitVec.ofNat 64 1592)
      (xorBlock (List.replicate 200 0) (finalBlock buf)) := by
    have := NativeRustcArm.InlineTh.xorFinal hm1' hwf hb (oA := 1592) (oK := 1792) (L := 58)
      (by decide) b29_final hbl (by decide) hH.kb
    have hz : bytesOf m.dmem (frA m0 + BitVec.ofNat 64 1592) 200 = List.replicate 200 0 := by
      have := bytesOf_of_bytesAt hH.st
      rwa [List.length_replicate] at this
    rw [show (Env.ofMachine m (regsStep m0)).mem0 = m.dmem from rfl, hz] at this
    exact this
  have hx0 : st1.data.regs.X0.toBitVec = frA m0 + BitVec.ofNat 64 1592 := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1'.regs .X0 _ b29_reg0]; exact hf' 1592
  have hsp : st1.data.regs.SP.toBitVec = frA m0 := by
    rw [hm1'.sp, (show s29.sp = .ptr 0 0 by decide +kernel)]
    show (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseStep0]; simp
  have hkst : Kept m0.dmem st1.data.dmem := fun p hp ↦ hm1.kept hwf p (hG.kept p hp)
  have hsm : SameOutside m.dmem st1.data.dmem (ChgS m0) := same_mono (hm1'.sameOutside hwf)
    (fun p hp hw ↦ hp (writtenS hpre (fun w hw ↦ by
      have := b29_mem w hw
      omega) hw))
  have hs1 : SameOutside m0.dmem st1.data.dmem (ChgW m0) :=
    same_trans hs0 (same_trans hG.same hsm fun _ h ↦ h) fun _ h ↦ chgS_sub g h
  have hc136 : BytesAt st1.data.dmem (frA m0 + BitVec.ofNat 64 136) (wordB (seedA m0)) :=
    keepS g (by simp [wordB]) (Or.inl (by simp [wordB])) (Or.inl (by simp [wordB])) hsm hG.c136
  have hSG : SG m0 mc st1.data j :=
    sg_of_match hm1' b29_keeps (by rw [hm1'.regs .X19 _ rfl]; exact hG.x19) hc136 (same_trans hG.same hsm fun _ h ↦ h) hkst
      (fun p hp ↦ hm1'.kept hwf p (hG.keptc p hp))
  have hsb : stackBelow st1.data keccakFStack = frA m0 - BitVec.ofNat 64 192 := by
    rw [stackBelow, hsp]; rfl
  have hrc := rc_keep_step hpre hs1
  have hu : wotsLeafStack = 2624 := rfl
  obtain ⟨-, hrcn, hrca⟩ := hpre.2.1
  unfold Apart at hrca
  rw [stk_toNat g, hu] at hrca
  have hrn : rcAddr.toNat + 192 ≤ 2 ^ 64 := hrcn
  have h192 : (frA m0 - BitVec.ofNat 64 192).toNat = m0.regs.SP.toNat - 2032 - 192 := by
    rw [toNat_sub_ofNat'' (by omega), hf]
  have hmapA : Mapped st1.data.dmem st1.data.regs.X0.toBitVec 200 := by
    intro i hi
    rw [hx0, addr_add_add]
    exact hkst _ (mapped_frame0 hpre (1592 + i) (by omega))
  have hpk : KeccakFPre st1.data := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨hrc, hrcn, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show st1.data.regs.SP.toNat % 16 = 0
      have : st1.data.regs.SP.toNat = (frA m0).toNat := by
        have := congrArg BitVec.toNat hsp
        exact this
      have := g.al
      omega
    · show keccakFStack ≤ st1.data.regs.SP.toNat
      have : st1.data.regs.SP.toNat = (frA m0).toNat := congrArg BitVec.toNat hsp
      show 192 ≤ _
      omega
    · show Mapped st1.data.dmem (st1.data.regs.SP.toBitVec - BitVec.ofNat 64 keccakFStack) keccakFStack
      rw [hsp]
      intro i hi
      exact hkst _ (mapped_below hpre i hi)
    · show Apart rcAddr 192 (stackBelow st1.data keccakFStack) keccakFStack
      rw [hsb]
      unfold Apart
      rw [h192]
      show _ ≤ _ ∨ _ + 192 ≤ _
      rcases hrca with h | h
      · exact Or.inl (Nat.le_trans h (by omega))
      · exact Or.inr (by omega)
    · exact hmapA
    · show st1.data.regs.X0.toBitVec.toNat + 200 ≤ 2 ^ 64
      rw [hx0, toNat_add_ofNat' (by omega)]; omega
    · show Apart st1.data.regs.X0.toBitVec 200 (stackBelow st1.data keccakFStack) keccakFStack
      rw [hsb, hx0]
      unfold Apart
      rw [h192, toNat_add_ofNat' (by omega)]
      show _ ∨ _ + 192 ≤ _
      omega
    · show Apart st1.data.regs.X0.toBitVec 200 rcAddr 192
      rw [hx0]
      unfold Apart
      rw [toNat_add_ofNat' (by omega)]
      omega
  refine call_then hpc1 hc.2.2.2.2.1 hpk fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hbytes, hsame2, hsaved⟩ := hpost
  obtain ⟨d2, pc2⟩ := st2
  have hpc2' : pc2 = Host.addrOf (k + b30Offset) := by
    have h : pc2 = Host.addrOf (k + b29Offset + b29.length) := hpc2
    rw [h, Nat.add_assoc, b29_next]
  subst hpc2'
  rw [hx0] at hbytes hsame2
  rw [hsb] at hsame2
  have hxl : (xorBlock (List.replicate 200 0) (finalBlock buf)).length = 200 := by
    rw [xorBlock, length_stateBytes]
  have hxb : bytesOf st1.data.dmem (frA m0 + BitVec.ofNat 64 1592) 200 =
      xorBlock (List.replicate 200 0) (finalBlock buf) := by
    have := bytesOf_of_bytesAt hxor
    rwa [hxl] at this
  rw [hxb] at hbytes
  exact cont d2 (hSG.call g hsame2 (fun p hr ↦ by
    rcases hr with hr | hr
    · exact Or.inr (Or.inl (inRange_sub hFn (o := 1512) (n := 416) (by omega) ⟨by omega, by omega⟩ hr))
    · exact Or.inr (Or.inr hr)) hsaved) hbytes

end

end NativeRustcArm.WotsLeaf
