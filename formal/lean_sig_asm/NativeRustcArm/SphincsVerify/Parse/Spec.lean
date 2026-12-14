module

public import NativeRustcArm.SphincsVerify.Parse.Layers3
public import NativeRustc.Sphincs.ParseBytes
public meta import NativeRustcArm.SphincsVerify.Parse.Layers3
public import NativeRustcArm.SphincsVerify.Sig
public import NativeRustcArm.SphincsVerify.Compose

/-!
# `ParseSpec`

From the entry to `b28`: the prologue (`b0_spec`), the 17 openings (`open_loop`), the paths'
scratch (`l5`), the three layers (`l6` to `l22`), the signature's frame (`l23` to `l27`). The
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
theorem forsMem_eq : r.forsMem = r.openPre 17 := by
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
theorem parse_atDigest {m : MachineData} (h : PS r sd18 (L27 r) kn25 (cr27 r) m) :
    r.AtDigest m := by
  obtain ⟨hF, hSp, hL, hK, hC⟩ := h
  have hpk : BytesAt m.dmem (r.off 80) r.pkBytes := hL (pk0 r) (by simp [L27, Lq26, B0])
  have hmsg : BytesAt m.dmem (r.off 72) (wordBytes (UInt64.ofBitVec r.msgPtr)) :=
    hL (msg0 r) (by simp [L27, Lq26, B0])
  have h48 : BytesAt m.dmem (r.off 48) (wordBytes (UInt64.ofBitVec (r.off 740))) :=
    hSp ⟨48, 8, wordBytes (UInt64.ofBitVec (r.off 740)), length_wordBytes _⟩ (by simp [spillFacts, sd18])
  have hrand : BytesAt m.dmem (r.off 720) r.sig.randomizer := hL (rand2 r) (by simp [L27, Lq26])
  have hfors : BytesAt m.dmem (r.off 740) (r.openPre 17) := hL (fors2 r) (by simp [L27, Lq26])
  have hpaths : BytesAt m.dmem (r.off 120) (ParseMem.pbytesB r.sigBytes) := hL (paF r) (by simp [L27])
  have hch0 : BytesAt m.dmem (r.off 4480) (slice r.sigBytes 3764 800) :=
    hL (ch0 r 4480) (by simp [L27, Lq26])
  have hch1 : BytesAt m.dmem (r.off 5284) (slice r.sigBytes 4668 800) :=
    hL (ch1 r 5284) (by simp [L27, Lq26])
  have hch2 : BytesAt m.dmem (r.off 6088) (slice r.sigBytes 5572 800) := hL (ch2 r 6088) (by simp [L27])
  have hc0 : BytesAt m.dmem (r.off 5280) (slice r.sigBytes 3760 4).reverse :=
    hL (cf r 5280 3760 (by decide)) (by simp [L27, Lq26])
  have hc1 : BytesAt m.dmem (r.off 6084) (slice r.sigBytes 4664 4).reverse :=
    hL (cf r 6084 4664 (by decide)) (by simp [L27])
  have hc2 : BytesAt m.dmem (r.off 6888) (slice r.sigBytes 5568 4).reverse :=
    hL (cf r 6888 5568 (by decide)) (by simp [L27])
  have l800 : ∀ s, s + 800 ≤ 6772 → (slice r.sigBytes s 800).length = 800 := fun s hs ↦ by
    simp [slice, r.hsig]; omega
  refine ⟨hF, ⟨hpk, ?_, ?_, ?_, ?_, ?_, hrand⟩, hmsg, h48, hK (.X22, .f 7520) (by simp [kn25]),
    hK (.X23, .f 14464) (by simp [kn25]), hK (.X24, .f 16064) (by simp [kn25])⟩
  · rw [forsMem_eq]; exact hfors
  · rw [pathsMem_eq]; exact hpaths
  · rw [layerBytes_eq r (by decide : 0 < 3)]
    exact bytesAt_cat (r := r) (o := 4480) (n := 800) (l800 3764 (by omega)) hch0 hc0
  · rw [layerBytes_eq r (by decide : 1 < 3)]
    exact bytesAt_cat (r := r) (o := 5284) (n := 800) (l800 4668 (by omega)) hch1 hc1
  · rw [layerBytes_eq r (by decide : 2 < 3)]
    exact bytesAt_cat (r := r) (o := 6088) (n := 800) (l800 5572 (by omega)) hch2 hc2

variable [NativeRustcArm.Host]

/-- **The parse's region**: from the entry to `AtDigest` at `b28`. -/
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
  refine Eventually.bind (l26 r hp hpre hc.1 hm) (at_pc fun m hm ↦ ?_)
  exact Eventually.mono (l27 r hp hpre hc.1 hm) fun st ⟨hpc, hP⟩ ↦ ⟨hpc, parse_atDigest r hP⟩

end

end Parse

end NativeRustcArm.SphincsVerifyProof
