module

public import NativeRustcX64.SphincsVerify.Parse.Assemble

/-!
# The parse (x86-64): `parse_spec : ParseSpec`

From the entry: the prologue (`prologue_spec`), the 28 FORS openings (`open_loop`), the three
layers (`layer0_spec`, `layer1_spec`, `layer2_spec`), and the assembly (`assemble_spec`); at `b34`
the facts give `AtHMsg`: the key at `16`, the parsed signature at `14508` (`sigImage_eq_bytes`),
R15 `sigPtr`, R14 `memcpy`, `msgPtr` at `8`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

public section

/-- **The parsed signature in memory**, from the raw signature bytes' slices. -/
theorem sigImage_eq_bytes {sb : List UInt8} (hsb : sb.length = 9930) :
    sigImage (sigOfBytes sb) = ((List.range 28).map (obytesB sb)).flatten ++
      ((lbytesB sb 0 ++ (lbytesB sb 1 ++ lbytesB sb 2)) ++ (pbytesB sb ++ slice sb 0 18)) := by
  have hf : ((sigOfBytes sb).fors.map openingImage).flatten =
      ((List.range 28).map (obytesB sb)).flatten := by
    rw [SigMemBytes.sig_fors, List.map_map]
    refine congrArg List.flatten (List.map_congr_left fun c _ ↦ ?_)
    simp only [Function.comp, openingImage, obytesB]
    rw [flatten_slices]
  have hp : (sigOfBytes sb).paths.flatten = pbytesB sb := by
    simp only [SigMemBytes.sig_paths, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.flatten_append, pbytesB]
    rw [flatten_slices, flatten_slices, flatten_slices]
    rfl
  have hl : ∀ l, l < 3 → layerImage ⟨be32Of (slice sb (sigLayerOff l) 4),
      (List.range 72).map fun i ↦ slice sb (sigLayerOff l + 4 + 18 * i) 18⟩ =
      lbytesB sb l := fun l hl ↦ by
    have hle : sigLayerOff l + 4 ≤ sb.length := by rw [hsb]; interval_cases l <;> decide
    rw [show layerImage _ = layerMem _ from rfl, layerMem, lbytesB, le32,
      le32_be32Of (slice sb (sigLayerOff l) 4) (length_slice hle)]
    simp only
    rw [flatten_slices]
  have hL : ((sigOfBytes sb).layers.map layerImage).flatten =
      lbytesB sb 0 ++ (lbytesB sb 1 ++ lbytesB sb 2) := by
    simp only [SigMemBytes.sig_layers, show List.range 3 = [0, 1, 2] from rfl, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide)]
  rw [sigImage, hf, hp, SigMemBytes.sig_randomizer, hL]

/-- **The facts at `b34`** are `AtHMsg`'s. -/
theorem atHMsg_of (r : Run) [Labels] {m : MachineData} (hF : r.Frame m) (hL : Facts r m.dmem (L4e r))
    (hq : QA r m) : r.AtHMsg m := by
  have g : ∀ {o n : Nat} {bs : List UInt8}, (o, n, bs) ∈ L4e r → BytesAt m.dmem (r.off o) bs :=
    fun h ↦ hL.get h
  have ls : ∀ a n, a + n ≤ 9930 → (slice r.sigB a n).length = n :=
    fun _ _ h ↦ length_slice (by rw [r.hsig]; exact h)
  have lr : ∀ a, a + 4 ≤ 9930 → (slice r.sigB a 4).reverse.length = 4 :=
    fun a h ↦ by rw [List.length_reverse, ls a 4 h]
  have hlo : (opens r).length = 5544 := by unfold opens; rw [length_openingsB r.hsig le_rfl]
  have hsig : BytesAt m.dmem (r.off 14508) (sigImage r.sig) := by
    show BytesAt m.dmem (r.off 14508) (sigImage (sigOfBytes r.sigB))
    rw [sigImage_eq_bytes r.hsig]
    have e0 := g (o := 14508) (n := 5544) (bs := opens r)
      (by simp [L4e, L4d, L4c, L4b, L4a])
    have e1 := g (o := 20052) (n := 1296) (bs := slice r.sigB 5566 1296)
      (by simp [L4e, L4d, L4c, L4b])
    have e2 := g (o := 21348) (n := 4) (bs := (slice r.sigB 5562 4).reverse)
      (by simp [L4e, L4d, L4c])
    have e3 := g (o := 21352) (n := 1296) (bs := slice r.sigB 7010 1296)
      (by simp [L4e, L4d, L4c])
    have e4 := g (o := 22648) (n := 4) (bs := (slice r.sigB 7006 4).reverse)
      (by simp [L4e, L4d])
    have e5 := g (o := 22652) (n := 1296) (bs := slice r.sigB 8454 1296)
      (by simp [L4e, L4d])
    have e6 := g (o := 23948) (n := 4) (bs := (slice r.sigB 8450 4).reverse)
      (by simp [L4e])
    have e7 := g (o := 23952) (n := 468) (bs := pbytesB r.sigB) (by simp [L4e])
    have e8 := g (o := 24420) (n := 18) (bs := slice r.sigB 0 18)
      (by simp [L4e, L4d, L4c, L4b, L4a])
    simp only [lbytesB, List.append_assoc, sigLayerOff]
    refine bytesAt_cat e0 hlo rfl (bytesAt_cat e1 (ls _ _ (by decide)) rfl
      (bytesAt_cat e2 (lr _ (by decide)) rfl (bytesAt_cat e3 (ls _ _ (by decide)) rfl
        (bytesAt_cat e4 (lr _ (by decide)) rfl (bytesAt_cat e5 (ls _ _ (by decide)) rfl
          (bytesAt_cat e6 (lr _ (by decide)) rfl (bytesAt_cat e7 (length_pbytesB r.hsig) rfl e8)))))))
  exact ⟨hF, ⟨g (o := 16) (n := 36) (bs := r.pkB) (by simp [L4e, L4d, L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0, base3]),
    hsig⟩, hq.1, hq.2.1,
    g (o := 8) (n := 8) (bs := wordBytes (UInt64.ofBitVec r.msgPtr))
      (by simp [L4e, L4d, L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0, base3])⟩

/-- **The parse** (`b0` to `b33`): from the entry, `AtHMsg` at `b34`. -/
theorem parse_spec [Host] : ParseSpec := by
  intro r hp hc hpre m hm
  subst hm
  refine Eventually.bind (prologue_spec r hp hpre) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (open_loop r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer0_spec r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer1_spec r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (layer2_spec r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact Eventually.mono (assemble_spec r hp hpre hc h) fun st ⟨hpc, hF, hL, hq⟩ ↦
    ⟨hpc, atHMsg_of r hF hL hq⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
