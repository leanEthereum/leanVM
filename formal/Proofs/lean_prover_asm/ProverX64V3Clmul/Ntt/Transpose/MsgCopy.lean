module

public import ProverX64V3Clmul.Ntt.Transpose.PadLoop
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a message lane's word

`msg_bytes`, `copy_word`: the word a message lane's row copies is the message's at the entry.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

section
variable [Kraken.Labels] {x : Ctx}

theorem msg_mem : (x.c.msg, 8 * x.c.msgLen) ∈ roRegions x := by simp [roRegions, tlmRegions]

/-- **The message's word, copied**: the bytes of a word read from the message where it is as at the
entry. -/
theorem msg_bytes (hx : Ok x) {d d' : DataMem} (hmo : MemOk x d) {m : Nat} (hm : m < x.c.msgLen)
    {b : BitVec 64}
    (h : BytesAt d' b ((List.range 8).map (Sym.byteOf (BitVec.ofNat 64
      (wordOf d (x.c.msg + BitVec.ofNat 64 (8 * m)) 8))))) :
    BytesAt d' b (bytesOf x.m0.dmem (x.c.msg + BitVec.ofNat 64 (8 * m)) 8) := by
  have hnw := hx.noWrapR _ (show (x.c.msg, 8 * x.c.msgLen) ∈ tlmRegions x.c x.a by simp [tlmRegions])
  unfold NoWrap at hnw
  dsimp only at hnw
  have hmap : Mapped x.m0.dmem x.c.msg (8 * x.c.msgLen) := hx.2.2.2.2.2.2.2.2.2.1
  have hin : ∀ j < 8, InRange x.c.msg (8 * x.c.msgLen) (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 j) :=
    fun j hj ↦ by rw [ProverAsm.Runtime.add_ofNat_add]; exact inRange_self (by omega)
  have hm0 : ∀ j < 8, (x.m0.dmem.get? (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 j)).isSome :=
    fun j hj ↦ mapped_of_inRange hmap (hin j hj)
  have hd : ∀ j < 8, d.get? (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 j) =
      x.m0.dmem.get? (x.c.msg + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 j) :=
    fun j hj ↦ hmo _ msg_mem _ (hin j hj) (hm0 j hj)
  have hmapd : Mapped d (x.c.msg + BitVec.ofNat 64 (8 * m)) 8 := fun j hj ↦ by rw [hd j hj]; exact hm0 j hj
  intro i hi
  have hi' : i < 8 := by simpa [NativeRustcX64.bytesOf] using hi
  rw [h i (by simpa using hi')]
  simp only [List.getElem_map, List.getElem_range, NativeRustcX64.bytesOf]
  rw [byteOf_ofNat hi', ← hd i hi', (show WordAt d _ 8 _ from ⟨hmapd, rfl⟩).byte hi']
  rfl

end

variable [Host] {k : Nat} {x : Ctx}

/-- The word a message lane's row copies, from region `15` at a cut whose region `15` is it. -/
theorem copy_word (hx : Ok x) {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {S : SState}
    {d' : MachineData} (hm : Match (c.envAt k g d) S d') (hmo : MemOk x d.dmem)
    (hb14 : (c.envAt k g d).regions[14]? = some (g 56, 8)) (hb15 : (c.envAt k g d).regions[15]? = some (g 58, 8))
    (hw : (List.range 8).all (fun i ↦ findWrite 14 i S.mem == some (.load 15 0 8, i)) = true)
    {m : Nat} (hm' : m < x.c.msgLen) (e58 : g 58 = x.c.msg + BitVec.ofNat 64 (8 * m)) :
    BytesAt d'.dmem (g 56) (bytesOf x.m0.dmem (x.c.msg + BitVec.ofNat 64 (8 * m)) 8) := by
  have h := hm.bytesAt_write hb14 (o := 0) (n := 8) (v := .load 15 0 8) (by decide) fun i hi ↦ by
    rw [Nat.zero_add]
    exact beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  refine msg_bytes hx hmo hm' ?_
  have hl : (Sym.load 15 0 8).eval (c.envAt k g d) =
      BitVec.ofNat 64 (wordOf d.dmem (x.c.msg + BitVec.ofNat 64 (8 * m)) 8) := by
    show (c.envAt k g d).load 15 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb15, e58,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  rwa [hl] at h

end

end ProverX64V3Clmul.Ntt.Transpose
