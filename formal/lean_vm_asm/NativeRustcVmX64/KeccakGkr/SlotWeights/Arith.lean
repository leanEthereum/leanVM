module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Defs
public import NativeRustcVmX64.Arrays.Common

/-! Addresses of the sixteen-byte fields used by the hot loops. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Arrays NativeVm.Model
open NativeRustcVm (Region EWAt)
open NativeRustcVm.Transcript (off off_off toNat_off Mapped.keeps)

public section

variable {m0 d : MachineData} {segment weights slots : Array EW}

theorem off_apart {a b : BitVec 64} {N M o p n k : Nat}
    (ha : NativeRustcVm.NoWrap a N) (hb : NativeRustcVm.NoWrap b M)
    (h : NativeRustcVm.Apart a N b M) (ho : o + n ≤ N) (hp : p + k ≤ M)
    (hn : 0 < n) (hk : 0 < k) : NativeRustcVm.Apart (off a o) n (off b p) k := by
  unfold NativeRustcVm.NoWrap at ha hb
  unfold NativeRustcVm.Apart at h ⊢
  rw [toNat_off (by omega), toNat_off (by omega)]
  omega

theorem frame_apart_off {a : BitVec 64} {N o n : Nat} (h : PreOk m0 segment weights slots)
    (ha : NativeRustcVm.NoWrap a N)
    (hap : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8) a N)
    (ho : o + n ≤ N) (hn : 0 < n) : NativeRustcVm.Apart (fb m0) 200 (off a o) n := by
  have hfa := Apart.symm' (apart_frame (Apart.symm' hap) h.st.1 frame_le)
  simpa only [NativeRustcVm.Transcript.off_zero] using
    off_apart (frame_noWrap h.st frame_le) ha hfa (o := 0) (p := o) (n := 200) (k := n)
      (by decide) ho (by decide) hn

theorem ok_off {a : BitVec 64} {N o n : Nat} (h : Region.Ok m0.dmem ⟨a, N⟩)
    (hk : Kept m0.dmem d.dmem) (ho : o + n ≤ N) (hn : 0 < n) :
    NativeRustcVm.Mapped d.dmem (off a o) n ∧ NativeRustcVm.NoWrap (off a o) n := by
  refine ⟨Mapped.keeps (mapped_off h.1 ho) hk, ?_⟩
  have ha : a.toNat + N ≤ 2 ^ 64 := h.2
  unfold NativeRustcVm.NoWrap
  rw [toNat_off (by omega)]
  omega

theorem wf_elem {a : BitVec 64} {N o : Nat} {ret : BitVec 64} (h : PreOk m0 segment weights slots)
    (hk : Kept m0.dmem d.dmem) (ha : Region.Ok m0.dmem ⟨a, N⟩)
    (hap : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8) a N)
    (ho : o + 16 ≤ N) : (frameEnv m0 d frameBytes [(off a o, 16)] (fun _ ↦ 0) ret).WF :=
  wf h hk (fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst x
    exact ok_off ha hk ho (show 0 < 16 by decide))
    (List.pairwise_pair.mpr (frame_apart_off h ha.2 hap ho (show 0 < 16 by decide)))

theorem load_lo [Labels] {env : Env} {r : Nat} {a : BitVec 64} {x : EW}
    (hr : env.base r = a) (hx : EWAt env.mem0 a x) : env.load r 0 8 = x.c0.toBitVec := by
  rw [NativeRustcVm.ewAt_iff] at hx
  apply load_of_wordAt
  simpa only [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hx.1

theorem load_hi [Labels] {env : Env} {r : Nat} {a : BitVec 64} {x : EW}
    (hr : env.base r = a) (hx : EWAt env.mem0 a x) : env.load r 8 8 = x.c1.toBitVec := by
  rw [NativeRustcVm.ewAt_iff] at hx
  apply load_of_wordAt
  simpa only [hr, off] using hx.2

theorem shift_lane {lane : Nat} (h : lane < 25) :
    BitVec.ofNat 64 lane <<< (4 : Nat) = BitVec.ofNat 64 (16 * lane) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), Nat.shiftLeft_eq]
  rw [show (2 : Nat) ^ 4 = 16 by decide, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

theorem ewArg_limbs (x : EW) : ewArg x.c0.toBitVec x.c1.toBitVec = x := by cases x; simp [ewArg]

theorem mul_limbs {d' : MachineData} {a b : EW} (h : EWMulPost d d')
    (ha : ewArg (reg d .rdi) (reg d .rsi) = a) (hb : ewArg (reg d .rdx) (reg d .rcx) = b) :
    reg d' .rax = (a * b).c0.toBitVec ∧ reg d' .rdx = (a * b).c1.toBitVec := by
  have hp : EW.mul (ewArg (reg d .rdi) (reg d .rsi)) (ewArg (reg d .rdx) (reg d .rcx)) = a * b := by
    rw [ha, hb]
    rfl
  exact ⟨h.1.trans (congrArg (fun x : EW ↦ x.c0.toBitVec) hp),
    h.2.1.trans (congrArg (fun x : EW ↦ x.c1.toBitVec) hp)⟩

theorem add_lo (a b : EW) : a.c0.toBitVec ^^^ b.c0.toBitVec = (a + b).c0.toBitVec := by
  change _ = (a.c0 ^^^ b.c0).toBitVec
  rw [UInt64.toBitVec_xor]

theorem add_hi (a b : EW) : a.c1.toBitVec ^^^ b.c1.toBitVec = (a + b).c1.toBitVec := by
  change _ = (a.c1 ^^^ b.c1).toBitVec
  rw [UInt64.toBitVec_xor]

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
