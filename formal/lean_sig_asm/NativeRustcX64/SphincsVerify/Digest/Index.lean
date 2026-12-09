module

public import NativeRustcX64.SphincsVerify.Digest.Fields
public import NativeRustcX64.SphincsVerify.Digest.IndexValue

/-!
# `digest_fields`' index and the FORS loop's registers (x86-64)

`b42` computes the index from the digest's bytes `35 .. 38` (`idxSym`), stores it at `10112` and
the word `wordSym` at `136`, and copies the 28 leaves' words to `10120` (`memcpy`): `Indexed` at
`b43`. `b43` stores the index's words (`160`, `152`, `144`, `168`, `132`) and sets the FORS loop's
registers: `AtFors` at `b44`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **At `b43`**: `RBX` the tree's word shifted, `R14` the leaf's byte, `R15` hasher A, the words
at `136` and `10112`, the leaves at `10120`. -/
def Indexed (r : Run) [Labels] (m : MachineData) : Prop :=
  Keep r m ∧ reg m .rbx = ((r.idx >>> (8 : UInt64)) <<< (8 : UInt64)).toBitVec ∧
    reg m .r14 = (r.idx &&& (255 : UInt64)).toBitVec ∧ Run.RegIs m .r15 (r.off 3272) ∧
    (∃ w : UInt64, r.WordAt m 136 w ∧
      (w >>> (16 : UInt64)) &&& (1023 : UInt64) = (r.idx >>> (16 : UInt64)) &&& (1023 : UInt64)) ∧
    r.WordAt m 10112 r.idx ∧
    BytesAt m.dmem (r.off 10120) (wordsBytes (r.leaves.map Nat.toUInt64))

end

public section

/-- A byte of the frame, loaded. -/
theorem frame_load_byte [Labels] {r : Run} {m : MachineData} {ret : BitVec 64} {o : Nat}
    {H : List UInt8} (h : BytesAt m.dmem (r.off o) H) {k o' : Nat} (hk : k < H.length)
    (ho : o + k = o') :
    (r.env m (fun _ ↦ 0) ret).load 0 o' 1 = BitVec.setWidth 64 (H.getD k 0).toBitVec := by
  subst ho
  rw [Env.load_of_bytesAt (n := 1) (bs := [H.getD k 0]) rfl ?_]
  · apply BitVec.eq_of_toNat_eq
    simp [Int.ofBytes]
  · intro i hi
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
    subst hi
    have := h k hk
    rw [Run.off_add] at this
    simpa [Run.off, List.getD_eq_getElem?_getD, hk] using this

variable [Host]

/-- **`b42`**: the index and the leaves copied. -/
theorem idx_spec (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hA : AfterLoop r (hDigest r) m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b43Offset ∧ Indexed r st.data)
      ⟨m, r.pc b42Offset⟩ := by
  obtain ⟨hK, hH, hL⟩ := hA
  have hl := length_hDigest r
  have hLl : (leavesBytes (hDigest r) 28).length = 224 := by rw [length_leavesBytes]
  refine Run.memcpyCall r hp hpre hc b42_in_code (j' := b43Offset) (by decide) run_b42 (by decide)
    (by decide) (a := 10120) (b := 3272) (n := 224) hK (knownOK_nil m _) rfl rfl rfl
    (by unfold Scratch; omega) (by omega) (by omega) hLl
    fun m₁ hm₁ hkb₁ ↦ ⟨hkb₁ 3272 _ (by omega) (by rw [hLl]; decide) hL, fun m₂ hK₂ hS₂ hkc₂ hB₂ ↦ ?_⟩
  have ret := (r.pc b43Offset).toBitVec
  have l35 := frame_load_byte (r := r) (m := m) (ret := (r.pc b43Offset).toBitVec) hH (k := 35)
    (o' := 715) (by omega) rfl
  have l36 := frame_load_byte (r := r) (m := m) (ret := (r.pc b43Offset).toBitVec) hH (k := 36)
    (o' := 716) (by omega) rfl
  have l37 := frame_load_byte (r := r) (m := m) (ret := (r.pc b43Offset).toBitVec) hH (k := 37)
    (o' := 717) (by omega) rfl
  have l38 := frame_load_byte (r := r) (m := m) (ret := (r.pc b43Offset).toBitVec) hH (k := 38)
    (o' := 718) (by omega) rfl
  have hrbx : reg m₁ .rbx = ((r.idx >>> (8 : UInt64)) <<< (8 : UInt64)).toBitVec := by
    rw [show reg m₁ .rbx = ebxSym.eval _ from hm₁.regs .rbx ebxSym rfl, ebx_eval _ _ _ _ l35 l36 l37,
      idx_eq r, tree_eq]
  have hr14 : reg m₁ .r14 = (r.idx &&& (255 : UInt64)).toBitVec := by
    have e : reg m₁ .r14 = (zb 718).eval _ := hm₁.regs .r14 (zb 718) rfl
    simp only [Sym.eval] at e
    rw [e, l38, zext_byte, idx_eq r, low_eq]
  have w136 : BytesAt m₁.dmem (r.off 136) (wordBytes (UInt64.ofBitVec (wordSym.eval
      (r.env m (fun _ ↦ 0) (r.pc b43Offset).toBitVec)))) := by
    rw [← bytes_word]
    exact hm₁.bytesAt_write (r := 0) (o := 136) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := wordSym) (by decide)
  have w10112 : BytesAt m₁.dmem (r.off 10112) (wordBytes r.idx) := by
    have := hm₁.bytesAt_write (r := 0) (o := 10112) (n := 8) (b := r.base) (sz := frameRegion) rfl
      (by decide) (v := idxSym) (by decide)
    rw [idxSym_eval _ _ _ _ _ l35 l36 l37 l38, bytes_word, UInt64.ofBitVec_toBitVec,
      ← idx_eq r] at this
    exact this
  refine .done _ ⟨rfl, hK₂, (hS₂.1 .rbx rfl).trans hrbx, (hS₂.1 .r14 rfl).trans hr14,
    regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .r15) (o := 3272) rfl),
    ⟨_, hkc₂ 136 _ (by rw [NativeRustc.length_wordBytes]; omega)
      (by rw [NativeRustc.length_wordBytes]; omega) w136, ?_⟩,
    hkc₂ 10112 _ (by rw [NativeRustc.length_wordBytes]; omega)
      (by rw [NativeRustc.length_wordBytes]; omega) w10112, by rw [leaves_bytes]; exact hB₂⟩
  rw [word_eval _ _ _ _ _ l35 l36 l37, idx_eq r]

end

end NativeRustcX64.SphincsVerifyProof.Digest
