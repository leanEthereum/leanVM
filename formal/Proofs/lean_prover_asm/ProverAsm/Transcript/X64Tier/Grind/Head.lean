module

public import ProverAsm.Transcript.X64Tier.Grind.Entry

/-!
# `grind`'s head: from the zero nonce's join to the first window

From `join0` the walk stores the zero nonce with `DS_POW_NONCE` at lane `4 p` of the copy (`p < 4`
scalars waiting), counts it, and copies the copy's lanes to the template at the frame's offset 424
(`tmpl_bytes`): the template is the lanes of the state with the zero nonce absorbed (`tmplOf`), and
the nonce's lane `4 p` (`posOf`). Then `__tls_get_addr` (`TlsGetAddrSpec`, through its PLT entry)
gives the thread's block, and the walk reaches the first window's head.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustc NativeRustcX64.Hasher NativeProver.Transcript NativeRustcProverX64.Transcript
open NativeRustcProverX64.Transcript.Observe LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The template -/

/-- The grind's template: the lanes of the state with the zero nonce absorbed. -/
def tmplOf (s : Sponge) : KeccakState := duplexInput (nonced s)

/-- The nonce's lane in the template: `4 p`, `p` the scalars waiting before it. -/
def posOf (s : Sponge) : Nat := 4 * ((nonced s).pending.length - 1)

/-- Byte `i` of `src` written at `off` into `h`. -/
theorem getD_writeAt (h src : List UInt8) (off i : Nat) (hl : off + src.length ≤ h.length) :
    (writeAt h off src).getD i 0 =
      if off ≤ i ∧ i < off + src.length then src.getD (i - off) 0 else h.getD i 0 := by
  unfold writeAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_take, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first
    | omega
    | rfl
    | (congr 2; omega)

theorem length_writeAt' (h src : List UInt8) (off : Nat) (hl : off + src.length ≤ h.length) :
    (writeAt h off src).length = h.length := by
  simp only [writeAt, List.length_append, List.length_take, List.length_drop]
  omega

theorem getD_append_mid (a b c : List UInt8) {j k : Nat} (hk : k = a.length + j) (hj : j < b.length) :
    (a ++ b ++ c).getD k 0 = b.getD j 0 := by
  subst hk
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-- **A byte of the template**: in the nonce's 32 bytes (lane `4 p` on), the zero scalar's and
the tag's; elsewhere the state's lanes' byte, `B` the state's bytes before the nonce. -/
theorem tmpl_byte {B : List UInt8} {s : Sponge} (hB : StateBytes B s) (hp : s.pending.length < 4)
    {j : Nat} (hj : j < 200) :
    (lanesBytes (tmplOf s)).getD j 0 =
      if 32 * s.pending.length ≤ j ∧ j < 32 * s.pending.length + 32 then
        ((0 : E).toBytes ++ wordBytes dsPowNonce.toUInt64).getD (j - 32 * s.pending.length) 0
      else B.getD (32 + j) 0 := by
  have hBl : B.length = 240 := length_stateBytes hB
  have hsrc : ((0 : E).toBytes ++ wordBytes dsPowNonce.toUInt64).length = 32 := by
    rw [List.length_append, length_toBytes, length_wordBytes]
  have h' := stateBytes_absorb hB (0 : E) dsPowNonce
  rw [absorbBytes_room _ _ (by omega)] at h'
  obtain ⟨-, spare, hsp, hEq⟩ := h'
  have hG := length_groundBytes (Id.run (absorb (m := Id) keccakF1600 s 0 dsPowNonce)).ground hsp
  have hL := length_lanesBytes (duplexInput (Id.run (absorb (m := Id) keccakF1600 s 0 dsPowNonce)))
  have hw1 := length_writeAt' B _ (32 + 32 * s.pending.length) (by rw [hsrc, hBl]; omega)
  have key := congrArg (fun l => l.getD (32 + j) 0) hEq
  rw [getD_writeAt _ _ _ _ (by rw [hw1, hBl, length_wordBytes]),
    ite_eq_right_iff.mpr (fun h => by rw [length_wordBytes] at h; omega), getD_writeAt _ _ _ _ (by rw [hsrc, hBl]; omega),
    hsrc] at key
  rw [getD_append_mid _ _ _ (by rw [hG]) (by rw [hL]; exact hj)] at key
  unfold tmplOf nonced
  rw [← key]
  by_cases hin : 32 * s.pending.length ≤ j ∧ j < 32 * s.pending.length + 32
  · rw [ite_eq_left_iff.mpr (fun h => absurd hin h), ite_eq_left_iff.mpr (fun h => by omega), show 32 + j - (32 + 32 * s.pending.length) =
      j - 32 * s.pending.length by omega]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hin), ite_eq_right_iff.mpr (fun h => by omega)]

/-- The walk's write at byte `j` of the template, the copy at the frame's offset 184 holding `p`
scalars: the zero scalar's limbs at lanes `4 p` to `4 p + 2`, the tag at `4 p + 3`, else the copy's
lane. -/
def tmplW (p j : Nat) : Option (Sym × Nat) :=
  if 4 * p ≤ j / 8 ∧ j / 8 < 4 * p + 3 then some (.lit 0, j % 8)
  else if j / 8 = 4 * p + 3 then some (.lit 4, j % 8)
  else some (.load 0 (216 + 8 * (j / 8)) 8, j % 8)

theorem zero_toBytes_getD {i : Nat} (hi : i < 24) (X : List UInt8) :
    ((0 : E).toBytes ++ X).getD i 0 = 0 := by
  have h : (0 : E).toBytes = List.replicate 24 0 := by decide
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_replicate_of_lt hi]
  rfl

theorem getD_append_right' (a b : List UInt8) {i : Nat} (hi : a.length ≤ i) :
    (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem zero_byte : ∀ t : Fin 8, byteOf (BitVec.ofNat 64 0) t = 0 := by decide

theorem tag_byte : ∀ t : Fin 8, byteOf (BitVec.ofNat 64 4) t = (wordBytes dsPowNonce.toUInt64).getD t 0 := by
  decide

/-- **The template the walk wrote**scalars waiting, and the walk's writes at the template's 200 bytes at 424 `tmplW`: the template is
`tmplOf s`'s lanes. -/
theorem tmpl_at [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b0 : BitVec 64} (hb0 : env.regions[0]? = some (b0, 680)) {s : Sponge}
    (hfs : FsAt env.mem0 (b0 + BitVec.ofNat 64 184) s) {p : Nat} (hp : s.pending.length = p)
    (hp4 : p < 4) (hfw : ∀ j < 200, findWrite 0 (424 + j) S.mem = tmplW p j) :
    BytesAt d.dmem (b0 + BitVec.ofNat 64 424) (lanesBytes (tmplOf s)) := by
  obtain ⟨B, hB, hat⟩ := hfs
  have hBl : B.length = 240 := length_stateBytes hB
  have hbase : env.base 0 = b0 := Env.base_eq hb0
  intro j hj
  have hL := length_lanesBytes (tmplOf s)
  unfold lanesSize at hL
  rw [hL] at hj
  rw [addr_add, hm.mem 0 b0 680 hb0 (424 + j) (by omega), memByte, hfw j hj]
  have hv : (lanesBytes (tmplOf s))[j]'(by rw [hL]; exact hj) = (lanesBytes (tmplOf s)).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
  rw [hv, tmpl_byte hB (by omega) hj, hp]
  have hk := Nat.div_add_mod j 8
  have ht := Nat.mod_lt j (by decide : 8 > 0)
  unfold tmplW
  by_cases h1 : 4 * p ≤ j / 8 ∧ j / 8 < 4 * p + 3
  · have h1' : 32 * p ≤ j ∧ j < 32 * p + 32 := by omega
    simp only [h1, h1', and_self, ↓reduceIte]
    rw [zero_toBytes_getD (by omega)]
    refine congrArg some ?_
    exact zero_byte ⟨j % 8, ht⟩
  · by_cases h2 : j / 8 = 4 * p + 3
    · have h1' : 32 * p ≤ j ∧ j < 32 * p + 32 := by omega
      simp only [h1, ↓reduceIte]
      simp only [h2, h1', and_self, ↓reduceIte]
      rw [getD_append_right' _ _ (by rw [length_toBytes]; unfold scalarSize; omega), length_toBytes,
        show j - 32 * p - scalarSize = j % 8 by unfold scalarSize; omega]
      refine congrArg some ?_
      exact tag_byte ⟨j % 8, ht⟩
    · have h1' : ¬(32 * p ≤ j ∧ j < 32 * p + 32) := by omega
      simp only [h1, h2, h1', ↓reduceIte]
      refine congrArg some ?_
      show byteOf (env.load 0 (216 + 8 * (j / 8)) 8) (j % 8) = _
      rw [byteOf_load ht (by decide), hbase, show 216 + 8 * (j / 8) + j % 8 = 184 + (32 + j) by omega,
        ← addr_add, hat (32 + j) (by omega), Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl

end

end ProverAsm.Transcript.X64Tier.Grind
