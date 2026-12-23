module

public import ProverX64V3Clmul.Ntt.Transform.ValHead
public import ProverX64V3Clmul.Ntt.Transform.ValTpSeg

/-!
# The transpose's closure at its dispatch's head

At `c291` the frame holds `transpose_lane_major`'s closure (`tlmWords`): `Call.tpCapR` is the capture there, its
addresses in the frame and its numbers `transform`'s (`Call.tpc`'s, whose claims it makes: `tlmEff` and the tiles
are `Call.tpc`'s). `Call.tpCapR_at`: the closure in memory (`TCaptureAt`) at the job's environment, region `0`'s
offset `176`; `Call.tlmInv_head`: the job's invariant (`TlmInv`) at the head.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose ProverAsm.Model.Ntt
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- **The transpose's capture at `c291`**, the frame's base at `b` (ghost `17`): `Call.tpc`'s numbers, the
addresses of the closure's words in the frame (`tlmWords`), the stream byte `s` (ghost `64`) set. -/
def tpCapR (b s : BitVec 64) : TCapture :=
  { c.tpc with
    cl := b + BitVec.ofNat 64 88, fp := b + BitVec.ofNat 64 296, cap := b + BitVec.ofNat 64 328,
    view := b + BitVec.ofNat 64 216, pTileRows := b + BitVec.ofNat 64 152, pRowWords := b + BitVec.ofNat 64 200,
    pPad := b + BitVec.ofNat 64 128, pRows := b + BitVec.ofNat 64 208, pStream := b + BitVec.ofNat 64 192,
    stream := decide (s = 1#64) }

end Call

section

theorem Call.tpCapR_eff (c : Call) (b s : BitVec 64) : tlmEff (c.tpCapR b s) = tlmEff c.tpc := rfl

theorem Call.tpCapR_tiles (c : Call) (b s : BitVec 64) : (c.tpCapR b s).tiles = c.tpc.tiles := rfl

theorem Call.tpCap_R (c : Call) (b s : BitVec 64) : c.TpCap (c.tpCapR b s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

theorem ofNat_eq_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : BitVec.ofNat 64 n = x := by
  rw [← h]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' x

section
variable [Host] {k : Nat} {c : Call} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A word of `c291` in the frame (region `0`'s offset `o`): its eight bytes. -/
theorem c291_word (hA : At2 k c.m0 fsz c.Out H c291 P g st) {o : Nat} {v : Sym}
    (hw : (⟨0, o, 8, v⟩ : Write) ∈ c291.words) :
    KeccakF.WordAt st.data.dmem (g 17 + BitVec.ofNat 64 o) (v.eval (c291.envAt k g st.data)) := by
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, add_add_ofNat]
  exact hA.m.known _ hw i hi

/-- A pointer word of `c291` in the frame: region `0`'s offset `o'`. -/
theorem c291_ptr (hA : At2 k c.m0 fsz c.Out H c291 P g st) {o o' : Nat}
    (hw : (⟨0, o, 8, .ptr 0 o'⟩ : Write) ∈ c291.words) :
    KeccakF.WordAt st.data.dmem (g 17 + BitVec.ofNat 64 o) (g 17 + BitVec.ofNat 64 o') := by
  have := c291_word hA hw
  rwa [show (Sym.ptr 0 (o' : Int)).eval (c291.envAt k g st.data) = g 17 + BitVec.ofNat 64 o' from by
    show g 17 + BitVec.ofInt 64 (o' : Int) = _
    rw [BitVec.ofInt_natCast]] at this

/-- A ghost word of `c291` in the frame. -/
theorem c291_var (hA : At2 k c.m0 fsz c.Out H c291 P g st) {o j : Nat}
    (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ c291.words) :
    KeccakF.WordAt st.data.dmem (g 17 + BitVec.ofNat 64 o) (g j) :=
  c291_word hA hw

/-- **The closure at the transpose's head**: at region `0`'s offset `176`, the job's environment, the capture
`Call.tpCapR` in memory, in any memory `d` that agrees with the head's on the closure's bytes (region `0`'s `88`
to `104` and `128` to `384`). -/
theorem Call.tpCapR_at (hA : At2 k c.m0 fsz c.Out H c291 P g st) (hb : BaseAt c 291 g st.data) {d : DataMem}
    (hag : ∀ o, 88 ≤ o → o < 384 → (o < 104 ∨ 128 ≤ o) →
      d.get? (g 17 + BitVec.ofNat 64 o) = st.data.dmem.get? (g 17 + BitVec.ofNat 64 o)) :
    TCaptureAt d (g 17 + BitVec.ofNat 64 176) (c.tpCapR (g 17) (g 64)) := by
  obtain ⟨h62, h63, h64, h65, h66, h67, h68, h69, h78, h79, -, -⟩ := hb.tp291 rfl
  have tr : ∀ {o : Nat} {w : BitVec 64}, 88 ≤ o → o + 8 ≤ 384 → (o + 8 ≤ 104 ∨ 128 ≤ o) →
      KeccakF.WordAt st.data.dmem (g 17 + BitVec.ofNat 64 o) w → KeccakF.WordAt d (g 17 + BitVec.ofNat 64 o) w :=
    fun h1 h2 h3 hw ↦ keccakWordAt_congr hw fun i hi ↦ by
      rw [add_add_ofNat]
      exact hag _ (by omega) (by omega) (by omega)
  have hnw : (g 17).toNat + 632 ≤ 2 ^ 64 := hA.wf.noWrap 0 _ _ rfl
  have nwo : ∀ o n, o + n ≤ 632 → 0 < n → NoWrap (g 17 + BitVec.ofNat 64 o) n := fun o n h hn ↦ by
    unfold NoWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (g 17).toNat + o < 2 ^ 64 by omega)]
    omega
  have v : ∀ {o j : Nat} {n : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c291.words → (g j).toNat = n →
      KeccakF.WordAt st.data.dmem (g 17 + BitVec.ofNat 64 o) (BitVec.ofNat 64 n) := fun hw hn ↦ by
    rw [ofNat_eq_of_toNat hn]
    exact c291_var hA hw
  unfold TCaptureAt
  dsimp only [Call.tpCapR, Call.tpc]
  simp only [add_add_ofNat]
  refine ⟨tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 176) (o' := 88) (by decide)),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 88) (o' := 296) (by decide)),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 96) (o' := 216) (by decide)),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 296) (o' := 328) (by decide)),
    tr (by decide) (by decide) (by decide) (h66 ▸ c291_var hA (o := 216) (j := 66) (by decide)),
    tr (by decide) (by decide) (by decide) (v (o := 224) (j := 67) (by decide) h67),
    tr (by decide) (by decide) (by decide) (v (o := 232) (j := 68) (by decide) h68),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 328) (o' := 152) (by decide)),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 336) (o' := 200) (by decide)),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 344) (o' := 128) (by decide)),
    tr (by decide) (by decide) (by decide) (h69 ▸ c291_var hA (o := 352) (j := 69) (by decide)),
    tr (by decide) (by decide) (by decide) (v (o := 360) (j := 78) (by decide) h78),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 368) (o' := 208) (by decide)),
    tr (by decide) (by decide) (by decide) (c291_ptr hA (o := 376) (o' := 192) (by decide)),
    tr (by decide) (by decide) (by decide) (v (o := 152) (j := 63) (by decide) h63),
    tr (by decide) (by decide) (by decide) (v (o := 200) (j := 79) (by decide) h79),
    tr (by decide) (by decide) (by decide) (v (o := 128) (j := 62) (by decide) h62),
    tr (by decide) (by decide) (by decide) (v (o := 208) (j := 65) (by decide) h65), ?_,
    (by have := (g 67).isLt; rw [h67] at this; exact this), (by have := (g 68).isLt; rw [h68] at this; exact this), (by have := (g 78).isLt; rw [h78] at this; exact this),
    (by have := (g 63).isLt; rw [h63] at this; exact this), (by have := (g 79).isLt; rw [h79] at this; exact this), (by have := (g 62).isLt; rw [h62] at this; exact this),
    (by have := (g 65).isLt; rw [h65] at this; exact this), ?_⟩
  · -- the stream byte
    have hs := hA.m.known (⟨0, 192, 1, .var 64⟩ : Write) (by decide) 0 (by decide)
    change st.data.dmem.get? (g 17 + BitVec.ofNat 64 (192 + 0)) = some (byteOf (g 64) 0) at hs
    rw [hag 192 (by decide) (by decide) (by decide), hs]
    rcases h64 with h | h <;> rw [h] <;> rfl
  · intro r hr
    simp only [TCapture.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact nwo 176 8 (by decide) (by decide)
    · exact nwo 88 16 (by decide) (by decide)
    · exact nwo 296 8 (by decide) (by decide)
    · exact nwo 216 24 (by decide) (by decide)
    · exact nwo 328 56 (by decide) (by decide)
    · exact nwo 152 8 (by decide) (by decide)
    · exact nwo 200 8 (by decide) (by decide)
    · exact nwo 128 8 (by decide) (by decide)
    · exact nwo 208 8 (by decide) (by decide)
    · exact nwo 192 1 (by decide) (by decide)

end

end

end ProverX64V3Clmul.Ntt.Transform
