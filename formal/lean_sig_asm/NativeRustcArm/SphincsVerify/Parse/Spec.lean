module

public import NativeRustcArm.SphincsVerify.Parse.Layers3
public import NativeRustc.Sphincs.ParseBytes
public meta import NativeRustcArm.SphincsVerify.Parse.Layers3
public import NativeRustcArm.SphincsVerify.Sig
public import NativeRustcArm.SphincsVerify.Compose

/-!
# `ParseSpec`

From the entry to `b27`: the prologue (`b0_spec`), the 16 openings (`open_loop`), the paths'
scratch (`l5`), the three layers (`l6` to `l22`), the signature's frame (`l23` to `l26`). The
facts the last block leaves, with the registers, are `AtDigest` (`parse_atDigest`): the parsed
signature in rustc's layout is what the facts say, the openings, the paths and the layers
concatenations of the facts (`forsMem_eq`, `pathsMem_eq`, `layerBytes_eq`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

namespace Parse

public section

variable (r : Run)

/-- The openings in rustc's layout are the loop's. -/
theorem forsMem_eq : r.forsMem = r.openPre 16 := by
  show ((sigOfBytes r.sigBytes).fors.map openingMem).flatten = _
  rw [SigMemBytes.sig_fors, List.map_map]
  refine congrArg List.flatten (List.map_congr_left fun c _ ↦ ?_)
  simp only [Function.comp, openingMem, ParseMem.obytesB]
  rw [flatten_slices]

/-- The path nodes in rustc's layout are the three slices. -/
theorem pathsMem_eq : r.pathsMem = ParseMem.pbytesB r.sigBytes := by
  show (sigOfBytes r.sigBytes).paths.flatten = _
  simp only [SigMemBytes.sig_paths, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatten_append, ParseMem.pbytesB]
  rw [flatten_slices, flatten_slices, flatten_slices]
  rfl

/-- A layer in rustc's layout is its chain values, then its counter little-endian. -/
theorem layerBytes_eq {l : Nat} (hl : l < 3) :
    r.layerBytes l = ParseMem.lbytesB r.sigBytes l := by
  have hle : sigLayerOff l + 4 ≤ r.sigBytes.length := by
    rw [r.hsig]; interval_cases l <;> decide
  unfold Run.layerBytes
  rw [r.layerSig_eq hl, layerMem, ParseMem.lbytesB, le32,
    be32_be32Of (slice r.sigBytes (sigLayerOff l) 4) (length_slice hle)]
  simp only
  rw [flatten_slices]

/-- **The last block's facts and registers are `AtDigest`.** -/
theorem parse_atDigest {m : MachineData}
    (h : PS r sdA (paF r :: cf r 5912 4670 (by decide) :: ch2 r 5264 ::
      (cf r 4608 3186 (by decide) :: cf r 5260 3928 (by decide) :: Lq25 r)) kn25 (cr25 r) m) :
    r.AtDigest m := by
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  have hpk : BytesAt m.dmem (r.off 248) r.pkBytes := hL (pk0 r) (by simp [Lq25, B0])
  have hmsg : BytesAt m.dmem (r.off 192) (wordBytes (UInt64.ofBitVec r.msgPtr)) :=
    hL (msg0 r) (by simp [Lq25, B0])
  have hrand : BytesAt m.dmem (r.off 5916) r.sig.randomizer := hL (rand2 r) (by simp [Lq25])
  have hfors : BytesAt m.dmem (r.off 288) (r.openPre 16) := hL (fors2 r) (by simp [Lq25])
  have hpaths : BytesAt m.dmem (r.off 3456) (ParseMem.pbytesB r.sigBytes) := hL (paF r) (by simp)
  have hch0 : BytesAt m.dmem (r.off 3960) (slice r.sigBytes 3190 648) :=
    hL (ch0 r 3960) (by simp [Lq25])
  have hch1 : BytesAt m.dmem (r.off 4612) (slice r.sigBytes 3932 648) :=
    hL (ch1 r 4612) (by simp [Lq25])
  have hch2 : BytesAt m.dmem (r.off 5264) (slice r.sigBytes 4674 648) := hL (ch2 r 5264) (by simp)
  have hc0 : BytesAt m.dmem (r.off 4608) (slice r.sigBytes 3186 4).reverse :=
    hL (cf r 4608 3186 (by decide)) (by simp)
  have hc1 : BytesAt m.dmem (r.off 5260) (slice r.sigBytes 3928 4).reverse :=
    hL (cf r 5260 3928 (by decide)) (by simp)
  have hc2 : BytesAt m.dmem (r.off 5912) (slice r.sigBytes 4670 4).reverse :=
    hL (cf r 5912 4670 (by decide)) (by simp)
  have l648 : ∀ s, s + 648 ≤ 5646 → (slice r.sigBytes s 648).length = 648 := fun s hs ↦ by
    simp [slice, r.hsig]; omega
  refine ⟨hF, ⟨hpk, ?_, ?_, ?_, ?_, ?_, hrand⟩, hmsg, hK (.X21, .f 12872) (by simp [kn25]),
    hK (.X22, .f 5916) (by simp [kn25]), hK (.X23, .f 13520) (by simp [kn25]),
    hK (.X25, .f 6464) (by simp [kn25])⟩
  · rw [forsMem_eq]; exact hfors
  · rw [pathsMem_eq]; exact hpaths
  · rw [layerBytes_eq r (by decide : 0 < 3)]
    exact bytesAt_cat (r := r) (o := 3960) (n := 648) (l648 3190 (by omega)) hch0 hc0
  · rw [layerBytes_eq r (by decide : 1 < 3)]
    exact bytesAt_cat (r := r) (o := 4612) (n := 648) (l648 3932 (by omega)) hch1 hc1
  · rw [layerBytes_eq r (by decide : 2 < 3)]
    exact bytesAt_cat (r := r) (o := 5264) (n := 648) (l648 4674 (by omega)) hch2 hc2

variable [NativeRustcArm.Host]

/-- **The parse's region**: from the entry to `AtDigest` at `b27`. -/
theorem parse_spec : ParseSpec := by
  intro r hp hc hpre m hm
  subst hm
  refine Eventually.bind (b0_spec r hp hpre) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (open_loop r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l5 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l6 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l7 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l8 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l9 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l10 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l11 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l12 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l13 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l14 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l15 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l16 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l17 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l18 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l19 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l20 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l21 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l22 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l23 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l24 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  refine Eventually.bind (l25 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  exact Eventually.mono (l26 r hp hpre hc.1 hm) fun st ⟨hpc, hP⟩ ↦ ⟨hpc, parse_atDigest r hP⟩

end

end Parse

end NativeRustcArm.SphincsVerifyProof
