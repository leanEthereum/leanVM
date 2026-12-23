module

public import ProverAsm.Keccak.X64.HashMany.PartHead

/-!
# The partial word's calls

The values the partial word's walks compute (`pw_slots`: the tail's whole words' end `X = blk + 8 w`,
the inputs' tails, the bytes left), their bounds checks' forms (`pw_atoms`), and the steps of the
partial word: from `p1C` to the padding's head when the tail has no partial word, else to the first
`memcpy`; after each call to the next; after the last to the padding's head.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The tail's whole words' end: `blk + (tail & 248)`. -/
def xS : Sym := .bin .add .W64 blkS (.bin .and .W32 tailS (.lit 248))

/-- The source of call `j`: input `j`'s bytes after its whole words. -/
def srcA (m0 : MachineData) (G j : Nat) : BitVec 64 :=
  reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + (blkN m0 + 8 * wordsN m0))

end

public section

theorem slotV_pw : slotV 1088 = xS ∧ slotV 1072 = .bin .add .W64 xS (.var 3) ∧
    slotV 1064 = .bin .add .W64 xS (.bin .mul .W64 (.var 3) (.lit 2)) ∧
    slotV 1056 = .bin .add .W64 xS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))) ∧
    slotV 1080 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) xS ∧
    slotV 648 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) (.bin .add .W64 xS (.var 3)) ∧
    slotV 640 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4))
      (.bin .add .W64 xS (.bin .mul .W64 (.var 3) (.lit 2))) ∧
    slotV 632 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4))
      (.bin .add .W64 xS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2)))) ∧
    slotV 1136 = .bin .and .W32 (.un .trunc .W32 tailS) (.lit 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem and248 : ∀ y < 136, y &&& 248 = 8 * (y / 8) := by decide +kernel

theorem and7 : ∀ y < 136, y &&& 7 = y % 8 := by decide +kernel

section
variable [Kraken.Labels] {E : Env} {L : Nat}

/-- **The partial word's values** over `len` (`L`): the whole words' end `X`, the inputs' tails
from the group's base, what is left after them. -/
theorem pw_slots (h3 : (E.vars 3).toNat = L) (h4 : 4 * L < 2 ^ 64) :
    let X := 136 * (L / 136) + 8 * (L % 136 / 8)
    (slotV 1088).eval E = BitVec.ofNat 64 X ∧ (slotV 1072).eval E = BitVec.ofNat 64 (X + L) ∧
    (slotV 1064).eval E = BitVec.ofNat 64 (X + 2 * L) ∧
    (slotV 1056).eval E = BitVec.ofNat 64 (X + 3 * L) ∧
    (slotV 1080).eval E = BitVec.ofNat 64 (4 * L - X) ∧
    (slotV 648).eval E = BitVec.ofNat 64 (3 * L - X) ∧
    (slotV 640).eval E = BitVec.ofNat 64 (2 * L - X) ∧
    (slotV 632).eval E = BitVec.ofNat 64 (L - X) ∧
    (slotV 1136).eval E = BitVec.ofNat 64 (L % 136 % 8) := by
  intro X
  have hb := blk_toNat h3
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := slotV_pw
  have hdm := Nat.div_add_mod L 136
  have hml := Nat.mod_lt L (show 136 > 0 by decide)
  have h8 := Nat.div_add_mod (L % 136) 8
  have ht : (tailS.eval E).toNat = L % 136 := by
    simp only [tailS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, h3, hb]
    omega
  have hx : (xS.eval E).toNat = X := by
    simp only [xS, Sym.eval, BinOp.apply, low, ext, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_ofNat, ht, hb, Width.bits]
    rw [Nat.mod_eq_of_lt (show L % 136 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 248 < 2 ^ 32 by omega),
      and248 _ hml]
    have : 8 * (L % 136 / 8) ≤ L % 136 := by omega
    omega
  have hxL : X ≤ L := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply toNat_eq_ofNat
  · rw [e1, hx]
  · rw [e2]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, h3, hx]; omega
  · rw [e3]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e4]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e5]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e6]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e7]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e8]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_mul, BitVec.toNat_ofNat, h3, hx]; omega
  · rw [e9]
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, ht, Width.bits]
    have h32 : L % 136 < 2 ^ 32 := by omega
    have h64 : L % 136 < 2 ^ 64 := by omega
    simp only [Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show 7 < 2 ^ 32 by omega),
      and7 _ hml]
    omega

/-- **The partial word's bounds checks' forms** hold over `len` and the whole words' end. -/
theorem pw_atoms (h3 : (E.vars 3).toNat = L) (h4 : 4 * L < 2 ^ 64) :
    AtomOk pwAtom E L (136 * (L / 136) + 8 * (L % 136 / 8)) := by
  have hs := pw_slots h3 h4
  dsimp only at hs
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hs
  have hdm := Nat.div_add_mod L 136
  have h8 := Nat.div_add_mod (L % 136) 8
  have hml := Nat.mod_lt L (show 136 > 0 by decide)
  intro s f h
  unfold pwAtom at h
  by_cases c1 : s = .var 3
  · simp only [c1, ↓reduceIte] at h; cases h; subst c1; simp only [Lin.val]
    show ((E.vars 3).toNat : Int) = _; rw [h3]; omega
  simp only [c1, ↓reduceIte] at h
  by_cases c2 : s = slotV 1088
  · simp only [c2, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c2, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c2, ↓reduceIte] at h
  by_cases c3 : s = slotV 1072
  · simp only [c3, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c3, e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c3, ↓reduceIte] at h
  by_cases c4 : s = slotV 1064
  · simp only [c4, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c4, e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c4, ↓reduceIte] at h
  by_cases c5 : s = slotV 1056
  · simp only [c5, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c5, e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c5, ↓reduceIte] at h
  by_cases c6 : s = slotV 1080
  · simp only [c6, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c6, e5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c6, ↓reduceIte] at h
  by_cases c7 : s = slotV 648
  · simp only [c7, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c7, e6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c7, ↓reduceIte] at h
  by_cases c8 : s = slotV 640
  · simp only [c8, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c8, e7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c8, ↓reduceIte] at h
  by_cases c9 : s = slotV 632
  · simp only [c9, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c9, e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c9, ↓reduceIte] at h
  by_cases c10 : s = slotV 1136
  · simp only [c10, ↓reduceIte] at h; cases h; simp only [Lin.val]
    rw [c10, e9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [c10, ↓reduceIte] at h
  cases h

omit [Kraken.Labels] in
/-- The eight bytes at `a`, each `bs`'s byte at `o + t`, are the model's word of `bs` at `o`. -/
theorem word_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} {o : Nat}
    (h : ∀ t < 8, d.get? (a + BitVec.ofNat 64 t) = some (bs.getD (o + t) 0)) :
    word d a = (fromLeBytes bs o).toBitVec := by
  unfold word
  rw [loadInt_of_get? d a 8 _ h, Option.getD_some, fromLeBytes, ← laneOf_load]

omit [Kraken.Labels] in
/-- An address in the `n` bytes from `b`, which do not wrap around. -/
theorem inRange_toNat {a b : BitVec 64} {n : Nat} (h : InRange b n a) (hnw : b.toNat + n ≤ 2 ^ 64) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have := a.isLt
  have := b.isLt
  omega

omit [Kraken.Labels] in
theorem add_ofNat_ofNat {a : BitVec 64} {x y z : Nat} (h : x + y = z) :
    BinOp.apply .add .W64 (a + BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = a + BitVec.ofNat 64 z := by
  subst h
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, BitVec.ofNat_add]

omit [Kraken.Labels] in
theorem ofNat_add_ofNat {a : BitVec 64} {x y z : Nat} (h : x + y = z) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 y) (a + BitVec.ofNat 64 x) = a + BitVec.ofNat 64 z := by
  subst h
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, BitVec.ofNat_add]

variable {S : Nat} {m0 : MachineData}

/-- A byte of the entry's stack is data memory. -/
theorem stack_byte (hpre : HashManyPre S m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - hashManyStack S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome := by
  obtain ⟨-, ⟨hnR, -, hmap⟩, -⟩ := hpre
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have := hmap (a.toNat - ((rspOf m0).toNat - hashManyStack S)) (by omega)
  have hlt := a.isLt
  rwa [show rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
      BitVec.ofNat 64 (a.toNat - ((rspOf m0).toNat - hashManyStack S)) = a from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), hRn]; omega)] at this

/-- `memcpy`'s scratch stack below the return address's slot under the aligned frame: in the
callees' stack. -/
theorem scratch_bounds (hpre : HashManyPre S m0) {d : MachineData}
    (ersp : rspOf d = alignedBase m0 - BitVec.ofNat 64 8) {a : BitVec 64}
    (h : ProverAsm.Runtime.scratch d S a) :
    (alignedBase m0).toNat - 8 - S ≤ a.toNat ∧ a.toNat < (alignedBase m0).toNat - 8 := by
  obtain ⟨-, -, hb1, -⟩ := stack_nums hpre
  have hKS : S ≤ max keccakFStack S := Nat.le_max_right _ _
  have eS : (rspOf d - BitVec.ofNat 64 S).toNat = (alignedBase m0).toNat - 8 - S := by
    rw [ersp, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have := inRange_toNat h (by rw [eS]; omega)
  rw [eS] at this
  omega

/-- **A callee's stack** of up to `max keccakFStack S` bytes below the return address's slot under the
aligned frame: data memory, in the entry's stack. -/
theorem stack_ok (hpre : HashManyPre S m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (ersp : rspOf d = alignedBase m0 - BitVec.ofNat 64 8) {T : Nat} (hT : T ≤ max keccakFStack S) :
    StackOk d T := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [ersp, e8]; omega, by rw [ersp, e8]; omega, fun i hi => hk _ ?_⟩
  have eT : (rspOf d - BitVec.ofNat 64 T).toNat = (alignedBase m0).toNat - 8 - T := by
    rw [ersp, BitVec.toNat_sub, e8, BitVec.toNat_ofNat]; omega
  exact stack_byte hpre (by rw [toNat_add_ofNat _ _ (by omega), eT]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega), eT]; omega)

/-- **The partial word copied**: the frame's word at `1280` after `memcpy` (`dm` its result, `d2`
the same above the scratch stack) is partial word `j`: its first `part` bytes the input's, read in
`d1`, the rest zero in `d1`. -/
theorem pw_word (hpre : HashManyPre S m0) {G j : Nat} {d1 dm d2 : DataMem}
    (hin : ∀ o < lenN m0, d1.get? (reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + o)) =
      some ((inputJ m0 G j).getD o 0))
    (hbytes : BytesAt dm (alignedBase m0 + BitVec.ofNat 64 1280)
      (NativeRustcX64.bytesOf d1 (srcA m0 G j) (partN m0)))
    (hsod : SameOutside d1 dm (InRange (alignedBase m0 + BitVec.ofNat 64 1280) (partN m0)))
    (hsc : ∀ a, (alignedBase m0).toNat ≤ a.toNat → d2.get? a = dm.get? a)
    (hz : ∀ t, partN m0 ≤ t → t < 8 →
      d1.get? (alignedBase m0 + BitVec.ofNat 64 (1280 + t)) = some 0) :
    word d2 (alignedBase m0 + BitVec.ofNat 64 1280) = partW m0 G j := by
  obtain ⟨-, -, -, hb2⟩ := stack_nums hpre
  have hXp : blkN m0 + 8 * wordsN m0 + partN m0 = lenN m0 := by
    have := Nat.div_add_mod (lenN m0) 136
    have := Nat.div_add_mod (lenN m0 % 136) 8
    unfold blkN wordsN partN; omega
  have eD : (alignedBase m0 + BitVec.ofNat 64 1280).toNat = (alignedBase m0).toNat + 1280 :=
    toNat_add_ofNat _ _ (by omega)
  refine word_of_bytes fun t ht => ?_
  have eA : (alignedBase m0 + BitVec.ofNat 64 1280 + BitVec.ofNat 64 t).toNat =
      (alignedBase m0).toNat + 1280 + t := by rw [toNat_add_ofNat _ _ (by omega), eD]
  rw [hsc _ (by rw [eA]; omega)]
  by_cases htp : t < partN m0
  · rw [hbytes t (by simp [NativeRustcX64.bytesOf, htp])]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    unfold srcA
    rw [BitVec.add_assoc (reg m0 .rdi), ← BitVec.ofNat_add,
      show 4 * lenN m0 * G + j * lenN m0 + (blkN m0 + 8 * wordsN m0) + t =
        4 * lenN m0 * G + j * lenN m0 + (blkN m0 + 8 * wordsN m0 + t) by omega,
      hin _ (by omega), Option.getD_some]
  · have hnd : ¬InRange (alignedBase m0 + BitVec.ofNat 64 1280) (partN m0)
        (alignedBase m0 + BitVec.ofNat 64 1280 + BitVec.ofNat 64 t) := fun h => by
      have := inRange_toNat h (by rw [eD]; omega)
      rw [eD, eA] at this
      omega
    rw [hsod _ hnd, BitVec.add_assoc, ← BitVec.ofNat_add, hz t (by omega) ht]
    have hlen : (inputJ m0 G j).length ≤ blkN m0 + 8 * wordsN m0 + t := by
      unfold inputJ input
      have := List.length_take_le (lenN m0) ((dataB m0).drop ((4 * G + j) * lenN m0))
      omega
    rw [getD_of_length_le _ hlen]

end

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- Byte `o` of input `l`, as the entry has it. -/
theorem inputL_byte (hpre : HashManyPre S m0) {l o : Nat} (hl : l < outLenN m0 / 32)
    (ho : o < lenN m0) :
    m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (l * lenN m0 + o)) =
      some ((input (dataB m0) (lenN m0) l).getD o 0) := by
  obtain ⟨-, -, -, -, -, hdl, ⟨hmap, -, -⟩, -⟩ := hpre
  have hL : l * lenN m0 + lenN m0 ≤ (reg m0 .rsi).toNat := by
    rw [hdl, show l * lenN m0 + lenN m0 = (l + 1) * lenN m0 by rw [Nat.succ_mul]]
    exact Nat.mul_le_mul_right _ (by unfold outLenN at hl; omega)
  have hidx : l * lenN m0 + o < (reg m0 .rsi).toNat := by omega
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap _ hidx)
  rw [hy]
  congr 1
  unfold input
  rw [getD_take, getD_drop]
  simp only [ho, ↓reduceIte, dataB, NativeRustcX64.bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hidx, Option.map_some, Option.getD_some, hy]

/-- Byte `o` of input `j` of group `G`, as the entry has it. -/
theorem input_byte (hpre : HashManyPre S m0) {G j o : Nat} (hG : G < outLenN m0 / 128) (hj : j < 4)
    (ho : o < lenN m0) :
    m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + o)) =
      some ((inputJ m0 G j).getD o 0) := by
  have h := inputL_byte hpre (l := 4 * G + j) (by unfold outLenN at hG ⊢; omega) ho
  rwa [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm G, ← Nat.mul_assoc] at h

/-- Group `G`'s base, `rdi + 4 len G`. -/
theorem grp_eval (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) {G : Nat} (hG : G < outLenN m0 / 128)
    (hGA : GroupAt m0 g G) :
    grpS.eval (A.envAt k g st.data) = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G) := by
  have ha := pre_arith hpre hG
  have hsl := (reg m0 .rsi).isLt
  have h3 : (g 3).toNat = lenN m0 := by
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hG30 : (g 30).toNat = G := by
    rw [hGA.1, BitVec.toNat_ofNat]; unfold outLenN at hG; have := (reg m0 .r9).isLt; omega
  have e1 : 4 * lenN m0 * G = 4 * (G * lenN m0) := by
    rw [Nat.mul_assoc, Nat.mul_comm (lenN m0)]
  have e2 : G * lenN m0 * 2 ^ 2 = 4 * (G * lenN m0) := Nat.mul_comm _ _
  have hmul : (g 30 * g 3).toNat = G * lenN m0 := by
    rw [BitVec.toNat_mul, hG30, h3, Nat.mod_eq_of_lt (by omega)]
  have hx : BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 30) (g 3)) (BitVec.ofNat 64 2) =
      BitVec.ofNat 64 (4 * lenN m0 * G) := by
    apply toNat_eq_ofNat
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 2) = 2 from rfl,
      BitVec.toNat_shiftLeft, hmul, Nat.shiftLeft_eq, e2, e1]
    exact Nat.mod_eq_of_lt (by omega)
  show BinOp.apply .add .W64 (g 5) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 30) (g 3))
    (BitVec.ofNat 64 2)) = _
  rw [hx, show g 5 = m0.regs.get64 .rdi from hA.fixed.regs .rdi]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **`memcpy`'s precondition** into the frame's bytes at `1280`: `n ≤ 136` bytes of the inputs from
offset `o`; RSP the return address's slot below the frame. -/
theorem cpy_pre (hpre : HashManyPre S m0) {o n : Nat} (hn : n ≤ 136)
    (ho : o + n ≤ (reg m0 .rsi).toNat) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (erdi : reg d .rdi = alignedBase m0 + BitVec.ofNat 64 1280)
    (ersp : rspOf d = alignedBase m0 - BitVec.ofNat 64 8) (erdx : (reg d .rdx).toNat = n)
    (ersi : reg d .rsi = reg m0 .rdi + BitVec.ofNat 64 o) (hdf : d.df = false) :
    MemcpyPre d ∧ StackOk d S ∧ d.df = false ∧
      (∀ q, InRange (reg d .rsi) (reg d .rdx).toNat q ∨ ProverAsm.Runtime.scratchRet d S q →
        hashManyRd S m0 q) ∧
      ∀ q, InRange (reg d .rdi) (reg d .rdx).toNat q ∨ ProverAsm.Runtime.scratch d S q →
        hashManyWr S m0 q := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hn' := hashManyStack_eq S
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, ⟨hdm, hdnw, hdap⟩, -⟩ := hpre'
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold Apart stackOf at hdap
  rw [hRn] at hdap
  unfold NoWrap at hdnw
  have hKS : S ≤ max keccakFStack S := Nat.le_max_right _ _
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have eD : (alignedBase m0 + BitVec.ofNat 64 1280).toNat = (alignedBase m0).toNat + 1280 :=
    toNat_add_ofNat _ _ (by omega)
  have eS : 0 < n → (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o := fun hp0 =>
    toNat_add_ofNat _ _ (by omega)
  have hacc : (∀ q, InRange (reg d .rsi) (reg d .rdx).toNat q ∨
      ProverAsm.Runtime.scratchRet d S q → hashManyRd S m0 q) ∧
      ∀ q, InRange (reg d .rdi) (reg d .rdx).toNat q ∨ ProverAsm.Runtime.scratch d S q →
        hashManyWr S m0 q := by
    rw [ersi, erdi, erdx]
    refine ⟨fun q hq => hq.elim (data_in ho) fun hq => rd_of_wr (callee_wr hpre ersp hKS
      (Nat.le_refl _) hq), fun q hq => hq.elim (frame_wr hpre (by omega)) fun hq =>
      callee_wr hpre ersp hKS (by omega) hq⟩
  refine ⟨?_, stack_ok hpre hk ersp hKS, hdf, hacc⟩
  simp only [MemcpyPre]
  rw [erdi, ersi, erdx, ersp]
  have hsw : NoWrap (reg m0 .rdi + BitVec.ofNat 64 o) n := by
    unfold NoWrap
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [eS h0]; omega
  have hap : Apart (alignedBase m0 + BitVec.ofNat 64 1280) n (reg m0 .rdi + BitVec.ofNat 64 o) n := by
    unfold Apart
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; omega
    · rw [eS h0, eD]; omega
  refine ⟨stack_ok hpre hk ersp (Nat.zero_le _), fun i hi => hk _ (stack_byte hpre ?_ ?_),
    fun i hi => hk _ ?_, by unfold NoWrap; rw [eD]; omega, hsw, hap, by unfold Apart; rw [e8, eD]; omega⟩
  · rw [toNat_add_ofNat _ _ (by omega), eD]; omega
  · rw [toNat_add_ofNat _ _ (by omega), eD]; omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hdm _ (by omega)

/-- **`memcpy`'s precondition** at call `j`: the frame's word at `1280`, the source, the bytes left;
RSP the return address's slot below the frame. -/
theorem pw_pre (hpre : HashManyPre S m0) {G j : Nat} (hG : G < outLenN m0 / 128) (hj : j < 4)
    {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (erdi : reg d .rdi = alignedBase m0 + BitVec.ofNat 64 1280)
    (ersp : rspOf d = alignedBase m0 - BitVec.ofNat 64 8) (erdx : (reg d .rdx).toNat = partN m0)
    (ersi : reg d .rsi = srcA m0 G j) (hdf : d.df = false) :
    MemcpyPre d ∧ StackOk d S ∧ d.df = false ∧
      (∀ q, InRange (reg d .rsi) (reg d .rdx).toNat q ∨ ProverAsm.Runtime.scratchRet d S q →
        hashManyRd S m0 q) ∧
      ∀ q, InRange (reg d .rdi) (reg d .rdx).toNat q ∨ ProverAsm.Runtime.scratch d S q →
        hashManyWr S m0 q := by
  have ha := pre_arith hpre hG
  have hjL : j * lenN m0 ≤ 3 * lenN m0 := Nat.mul_le_mul_right _ (by omega)
  have hXp : blkN m0 + 8 * wordsN m0 + partN m0 = lenN m0 := by
    have := Nat.div_add_mod (lenN m0) 136
    have := Nat.div_add_mod (lenN m0 % 136) 8
    unfold blkN wordsN partN; omega
  have hp8 : partN m0 < 8 := Nat.mod_lt _ (by decide)
  exact cpy_pre hpre (by omega) (by omega) hk erdi ersp erdx ersi hdf

/-- **A leaf at a cut of the partial word**: `A` and `B` over the partial word's regions, dirty
ranges and bounds, under `σ` that keeps the ghosts below 50 and the return address's slot. -/
theorem next_pw {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {S' : SState}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 11 S' pwLim = true)
    (hArs : A.rs = pwRs) (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds)
    (hBrs : B.rs = pwRs) (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hBb : B.bounds = frameC.bounds) (hBal : B.aliases = [(.ptr 9 (-8), 10, 0)])
    (hlow : ∀ j < 50, sv σ j = .var j) (h64 : sv σ 64 = .var 64)
    (h6440 : g 64 = g 40 - BitVec.ofNat 64 8)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out S m0) (outH m0) B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hg : ∀ j, (j < 50 ∨ j = 64) → gOf σ (A.envAt k g st.data) j = g j := fun j hj => by
    rcases hj with hj | rfl
    · simp only [gOf, hlow j hj]; rfl
    · simp only [gOf, h64]; rfl
  have hreg : ∀ r < 11, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[r]? =
      (A.envAt k g st.data).regions[r]? := by
    intro r hr
    show (B.regions _)[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hArs, hBrs, pwRs_eq]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hg _ (by decide)]
  have hbase : ∀ r < 11, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r =
      (A.envAt k g st.data).base r := fun r hr => by unfold Env.base; rw [hreg r hr]
  obtain ⟨-, a9, a10, -⟩ := pw_regions (c := A.toCut) hArs g
  refine hA.next (B := B) hm hpc hok (fresh2_none (by rw [hBrs, pwRs_eq]; decide)) ?_ ?_ ?_ hP
  · intro q hq
    rw [hBal, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [hbase 9 (by decide), hbase 10 (by decide), Env.base_eq a9, Env.base_eq a10, h6440,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    rw [hBb] at hq
    have h0 := hA.m.bounds _ _ (hbd q hq)
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hbase 9 (by decide)]; exact h0
    · rw [hbase 3 (by decide)]; exact h0
    · rw [hbase 4 (by decide)]; exact h0
  · rintro a (h | h)
    · refine .inl (inLim_mono (fun q hq _ => ?_) h)
      simp only [hAd, pwLim, hBd, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by simp, hreg 0 (by decide)⟩
      · exact ⟨by simp, hreg 9 (by decide)⟩
      · exact ⟨by simp, hreg 10 (by decide)⟩
      · exact ⟨by simp, hreg 9 (by decide)⟩
      · exact ⟨by simp, hreg 10 (by decide)⟩
    · exact .inr h

/-- **Input `j`'s byte `o` at a leaf** of the partial word, its writes in the frame and the return
address's slot: the entry's. -/
theorem input_kept (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) {G j o : Nat} (hG : G < outLenN m0 / 128)
    (hj : j < 4) (ho : o < lenN m0) (hArs : A.rs = pwRs)
    (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]) (h40 : g 40 = alignedBase m0)
    (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8) {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st'.data) (hww : writesWithin S' pwLim = true) :
    st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + o)) =
      some ((inputJ m0 G j).getD o 0) := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hn := hashManyStack_eq S
  have ha := pre_arith hpre hG
  have hin := input_byte hpre hG hj ho
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, ⟨-, hdnw, hdap⟩, -, ⟨-, honw, -⟩, hod, -⟩ := hpre'
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold Apart stackOf at hdap
  rw [hRn] at hdap
  unfold Apart at hod
  unfold NoWrap at hdnw honw
  have hjL : j * lenN m0 ≤ 3 * lenN m0 := Nat.mul_le_mul_right _ (by omega)
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ea : (reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + o)).toNat =
      (reg m0 .rdi).toNat + (4 * lenN m0 * G + j * lenN m0 + o) := toNat_add_ofNat _ _ (by omega)
  obtain ⟨r0, r9, r10, -⟩ := pw_regions (c := A.toCut) hArs g
  have hreg : ∀ q ∈ [(0, 0, 48), (9, 0, 3136), (10, 0, 8)], ∀ b sz,
      (A.envAt k g st.data).regions[q.1]? = some (b, sz) →
      (rspOf m0).toNat - hashManyStack S ≤ b.toNat ∧ b.toNat + q.2.2 ≤ (rspOf m0).toNat + 8 := by
    intro q hq b sz hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [show (A.envAt k g st.data).regions[0]? = some (g 17, 56) from r0] at hb
      cases hb
      have h17 := congrArg BitVec.toNat hA.fixed.base
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h17
      have := (g 17).isLt
      dsimp only
      omega
    · rw [show (A.envAt k g st.data).regions[9]? = some (g 40, 3136) from r9, h40] at hb
      cases hb
      dsimp only
      omega
    · rw [show (A.envAt k g st.data).regions[10]? = some (g 64, 8) from r10, h64] at hb
      cases hb
      dsimp only
      rw [e8]
      omega
  have hlim : ∀ l : List (Nat × Nat × Nat), (∀ q ∈ l, q ∈ [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]) →
      ¬InLim (A.envAt k g st.data) l (reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + o)) := by
    rintro l hl ⟨q, hq, b, sz, hb, h1, h2⟩
    obtain ⟨x1, x2⟩ := hreg q (hl q hq) b sz hb
    have := hl q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rw [ea] at h1 h2
    rcases this with rfl | rfl | rfl <;> dsimp only at h1 h2 x2 <;> omega
  have hso := hm.sameOutside_within hA.wf hww
  rw [hso _ (hlim pwLim (by simp [pwLim])), show (A.envAt k g st.data).mem0 = st.data.dmem from rfl,
    hA.frame _ ?_, hin]
  rintro (h | h | h | h)
  · exact hlim A.dirty (by rw [hAd]; simp) h
  · unfold outH InRange at h
    rw [BitVec.toNat_sub, ea] at h
    unfold outLenN at hG h
    have := (reg m0 .r8).isLt
    omega
  · rw [out_iff hnR, ea] at h
    omega
  · unfold Unm at h
    rw [hin] at h
    cases h

/-- A callee's stack, below the return address's slot under the aligned frame, is apart from the
regions of a cut over the partial word's regions. -/
theorem scratch_apart (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hArs : A.rs = pwRs)
    (hlab : A.labels = frameC.labels) (h40 : g 40 = alignedBase m0)
    (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8) {R : BitVec 64 → Prop}
    (hR : ∀ a, R a → (alignedBase m0).toNat - 8 - max keccakFStack S ≤ a.toNat ∧
      a.toNat < (alignedBase m0).toNat - 8) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬R (b + BitVec.ofNat 64 i) := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hn := hashManyStack_eq S
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hfg := frame_ghosts hA (pw_rsE hArs) hlab
  intro r b n hb i hi h
  obtain ⟨x1, x2⟩ := hR _ h
  have hnw := hA.wf.noWrap r b n hb
  rw [toNat_add_ofNat _ _ (by omega)] at x1 x2
  obtain ⟨q, hq, rfl, rfl⟩ := region_of hb
  rw [hArs, pwRs_eq] at hq
  match r, hq with
  | 0, hq =>
    simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    have h17 := congrArg BitVec.toNat hA.fixed.base
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h17
    have := (g 17).isLt
    dsimp only at x1 x2 hi
    omega
  | 9, hq =>
    simp [rsE] at hq
    subst hq
    dsimp only at x1 x2 hi
    rw [h40] at x1 x2
    omega
  | 10, hq =>
    simp [rsE] at hq
    subst hq
    dsimp only at x1 x2 hi
    rw [h64, e8] at x1 x2
    omega
  | 1, hq | 2, hq | 3, hq | 4, hq | 5, hq | 6, hq | 7, hq | 8, hq =>
    obtain ⟨-, hbnw, hbap⟩ := frame_buf hpre (pw_rsE hArs) hfg (by decide) (by decide) hb
    unfold Apart stackOf at hbap
    rw [hRn] at hbap
    omega
  | r + 11, hq => simp [rsE] at hq

/-- **Call `j` of the partial word** (`memcpy` of input `j`'s last `part` bytes into the frame's
word at `1280`, zeroed): after it, at `B` with the partial word `j` at ghost `80 + j`. `σ` keeps
the ghosts but `84` to `87`; before the last call it gives `84` to `86` the first three partial
words. -/
theorem pw_call {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hpre : HashManyPre S m0) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {j r : Nat} (hj : j < 4)
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) {G : Nat} (hb : PwBase m0 g st.data G)
    (hl : ∀ i < 4, g (94 + i) = g (200 + 4 * wordsN m0 + i))
    (hw : ∀ i < j, g (80 + i) = partW m0 G i)
    (hArs : A.rs = pwRs) (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds) (hlab : A.labels = frameC.labels)
    (hBrs : B.rs = pwRs) (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hBb : B.bounds = frameC.bounds) (hBal : B.aliases = [(.ptr 9 (-8), 10, 0)]) (hBi : B.i = r)
    {S' : SState} (hm : Match (A.envAt k g st.data) S' st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call "memcpy" r)) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [(9, 1280, 80 + j)] A B 11 S' pwLim [(9, 1280, 1288)] [] = true)
    (hargs : argsOk j S' = true) (hσ : ∀ i, (i < 84 ∨ 87 < i) → sv σ i = .var i)
    (h4 : j = 3 → ∀ i < 3, (sv σ (84 + i)).eval (A.envAt k g st.data) = g (80 + i))
    (hnn : NoNew m0 st.data) :
    Eventually tr (fun st2 =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) B (McP (j + 1) m0) g' st2 ∧ NoNew m0 st2.data ∧
        g' 30 = g 30) st' := by
  obtain ⟨hdf, h40, h64, hst, ⟨hG, hGA, hout, h78, hlanes⟩, h88⟩ := hb
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, honw, hoap⟩, -⟩ := hpre'
  have hn := hashManyStack_eq S
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold Apart stackOf at hoap
  rw [hRn] at hoap
  unfold NoWrap at honw
  have hKS : S ≤ max keccakFStack S := Nat.le_max_right _ _
  obtain ⟨h4L, -⟩ := len_facts hpre hG
  have hp8 : partN m0 < 8 := Nat.mod_lt _ (by decide)
  have eD : (alignedBase m0 + BitVec.ofNat 64 1280).toNat = (alignedBase m0).toNat + 1280 :=
    toNat_add_ofNat _ _ (by omega)
  -- The environment's regions and values.
  have h3 : ((A.envAt k g st.data).vars 3).toNat = lenN m0 := by
    show (g 3).toNat = _
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hs := pw_slots h3 h4L
  dsimp only at hs
  obtain ⟨e1, e2, e3, e4, -, -, -, -, e9⟩ := hs
  obtain ⟨-, r9, r10, -⟩ := pw_regions (c := A.toCut) hArs g
  have r9' : (A.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  have r10' : (A.envAt k g st.data).regions[10]? =
      some (alignedBase m0 - BitVec.ofNat 64 8, 8) := by
    rw [← h64]; exact r10
  have b9 : (A.envAt k g st.data).base 9 = alignedBase m0 := Env.base_eq r9'
  have hgrp := grp_eval hpre hA hG hGA
  have hsrc : (srcS j).eval (A.envAt k g st.data) = srcA m0 G j := by
    unfold srcA
    match j, hj with
    | 0, _ =>
      show BinOp.apply .add .W64 (grpS.eval _) ((slotV 1088).eval _) = _
      rw [hgrp, e1]
      exact add_ofNat_ofNat (by unfold blkN wordsN; omega)
    | 1, _ =>
      show BinOp.apply .add .W64 ((slotV 1072).eval _) (grpS.eval _) = _
      rw [hgrp, e2]
      exact ofNat_add_ofNat (by unfold blkN wordsN; omega)
    | 2, _ =>
      show BinOp.apply .add .W64 ((slotV 1064).eval _) (grpS.eval _) = _
      rw [hgrp, e3]
      exact ofNat_add_ofNat (by unfold blkN wordsN; omega)
    | 3, _ =>
      show BinOp.apply .add .W64 ((slotV 1056).eval _) (grpS.eval _) = _
      rw [hgrp, e4]
      exact ofNat_add_ofNat (by unfold blkN wordsN; omega)
  -- The call's arguments.
  simp only [argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hargs
  obtain ⟨⟨⟨⟨hrdi, hrsi⟩, hrdx⟩, hrsp⟩, hz⟩ := hargs
  have erdi : reg st'.data .rdi = alignedBase m0 + BitVec.ofNat 64 1280 := by
    show st'.data.regs.get64 .rdi = _
    rw [hm.regs _ _ hrdi]
    show (A.envAt k g st.data).base 9 + BitVec.ofInt 64 1280 = _
    rw [b9]; rfl
  have ersp : rspOf st'.data = alignedBase m0 - BitVec.ofNat 64 8 := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hrsp]
    show (A.envAt k g st.data).base 9 + BitVec.ofInt 64 (-8) = _
    rw [b9, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg]
  have erdx : (reg st'.data .rdx).toNat = partN m0 := by
    show (st'.data.regs.get64 .rdx).toNat = _
    rw [hm.regs _ _ hrdx, e9, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show lenN m0 % 136 % 8 < 2 ^ 64 by omega)]; rfl
  have ersi : reg st'.data .rsi = srcA m0 G j := by
    show st'.data.regs.get64 .rsi = _
    rw [hm.regs _ _ hrsi, hsrc]
  have hk1 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hPc := pw_pre hpre hG hj hk1 erdi ersp erdx ersi (hm.df.trans hdf)
  have hww : writesWithin S' pwLim = true := by
    have hok' := hok
    simp only [callOk2, Bool.and_eq_true] at hok'
    obtain ⟨⟨⟨⟨⟨-, hww⟩, -⟩, -⟩, -⟩, -⟩ := hok'
    exact hww
  have hso01 := hm.sameOutside_within hA.wf hww
  have hdst : ∀ a, InRange (alignedBase m0 + BitVec.ofNat 64 1280) (partN m0) a →
      (alignedBase m0).toNat + 1280 ≤ a.toNat ∧ a.toNat < (alignedBase m0).toNat + 1280 + partN m0 := by
    intro a h
    have := inRange_toNat h (by rw [eD]; omega)
    rw [eD] at this
    exact this
  refine Eventually.monoR (At2.callR (l := "memcpy") (σ := σ) (res := []) (resM := [(9, 1280, 80 + j)])
    (p := 11) (lim := pwLim) (clim := [(9, 1280, 1288)]) (cp := [])
    (Rc := ProverAsm.Runtime.scratch st'.data S)
    (P' := fun g' d => McP (j + 1) m0 g' d ∧ NoNew m0 d ∧ g' 30 = g 30)
    hA hm hpc hR.mc hPc hBi hok fun st2 hq => ?_)
    fun st2 h => ⟨_, h.of_and.1, h.of_and.2⟩
  obtain ⟨⟨⟨d, ⟨-, hbytes, hsod, hsvd⟩, hsc⟩, hkd⟩, hdf2⟩ := hq
  simp only [erdi, ersi, erdx] at hbytes hsod
  have hsoS : SameOutside st'.data.dmem st2.data.dmem (fun a =>
      InRange (alignedBase m0 + BitVec.ofNat 64 1280) (partN m0) a ∨
        ProverAsm.Runtime.scratch st'.data S a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hsod a fun h => ha (.inl h))
  have hnn2 : NoNew m0 st2.data := (hnn.of_match hA.wf rfl hm).of_sameOutside hsoS fun a h => by
    have hb : (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
      rcases h with h | h
      · have := hdst a h; omega
      · have := scratch_bounds hpre ersp h; omega
    exact hk1 a (stack_byte hpre hb.1 hb.2)
  -- The ghosts after the call.
  have hgk0 : ∀ i, i ≠ 80 + j → gC σ [] [(9, 1280, 80 + j)] (A.envAt k g st.data) st2.data i =
      (sv σ i).eval (A.envAt k g st.data) := fun i h1 => by
    have : ([(9, 1280, 80 + j)] : List (Nat × Nat × Nat)).find? (fun q => q.2.2 == i) = none := by
      simp [Ne.symm h1]
    simp only [gC, List.find?_nil, this]
  have hgk : ∀ i, i ≠ 80 + j → (i < 84 ∨ 87 < i) →
      gC σ [] [(9, 1280, 80 + j)] (A.envAt k g st.data) st2.data i = g i := fun i h1 h2 => by
    rw [hgk0 i h1, hσ i h2]; rfl
  have hres : gC σ [] [(9, 1280, 80 + j)] (A.envAt k g st.data) st2.data (80 + j) =
      word st2.data.dmem (alignedBase m0 + BitVec.ofNat 64 1280) := by
    simp [gC, b9]
  have hreg : ∀ r < 11, (B.envAt k (gC σ [] [(9, 1280, 80 + j)] (A.envAt k g st.data) st2.data)
      st2.data).regions[r]? = (A.envAt k g st.data).regions[r]? := by
    intro r hr
    show (B.regions _)[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hArs, hBrs, pwRs_eq]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hgk _ (by omega) (by omega)]
  have hbase : ∀ r < 11, (B.envAt k (gC σ [] [(9, 1280, 80 + j)] (A.envAt k g st.data) st2.data)
      st2.data).base r = (A.envAt k g st.data).base r := fun r hr => by unfold Env.base; rw [hreg r hr]
  -- `out` kept.
  have hout2 : BytesAt st2.data.dmem (reg m0 .r8) (groupsOut m0 G) := by
    have hout1 := bytes_kept hso01 hout fun i hi => out_not_pw hpre r9' (.inr r10') (by
      rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega)
    refine bytes_kept hsoS hout1 fun i hi h => ?_
    rw [groupsOut_length] at hi
    have hi' : i < outLenN m0 := by unfold outLenN at hG ⊢; omega
    unfold outLenN at hi'
    have eo : (reg m0 .r8 + BitVec.ofNat 64 i).toNat = (reg m0 .r8).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rcases h with h | h
    · have := hdst _ h; rw [eo] at this; omega
    · have := scratch_bounds hpre ersp h; rw [eo] at this; omega
  -- The partial word.
  have hword : word st2.data.dmem (alignedBase m0 + BitVec.ofNat 64 1280) = partW m0 G j := by
    refine pw_word hpre (d1 := st'.data.dmem)
      (fun o ho => input_kept hpre hA hG hj ho hArs hAd h40 h64 hm hww) hbytes hsod
      (fun a ha => hsc a fun h => by have := scratch_bounds hpre ersp h; omega) fun t ht1 ht2 => ?_
    rw [← h40, hm.mem 9 (g 40) 3136 r9 (1280 + t) (by omega)]
    unfold memByte
    rw [hz t ht2]
    simp [Sym.eval, byteOf]
  refine ⟨⟨fun a ha => hsoS a fun h => ha (h.elim (fun h => .inl ?_) fun h => .inr (.inl h)),
    fun a h => .inl ?_,
    scratch_apart hpre hA hArs hlab h40 h64 fun a h =>
      have := scratch_bounds hpre ersp h; ⟨by omega, this.2⟩, hkd, fun q hq => hsvd.1 q hq⟩,
    fun c (hc : c ∈ ([] : List (Nat × Nat × Nat))) => absurd hc List.not_mem_nil, fresh2_none (B := B) (p := 11) (by rw [hBrs, pwRs_eq]; decide),
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨x1, x2⟩ := hdst a h
    exact ⟨(9, 1280, 1288), List.mem_singleton_self _, alignedBase m0, 3136, r9', by dsimp only; omega,
      by dsimp only; omega⟩
  · obtain ⟨x1, x2⟩ := scratch_bounds hpre ersp h
    rw [out_iff hnR]
    omega
  · intro q hq
    rw [hBal, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [hbase 9 (by decide), hbase 10 (by decide), Env.base_eq r9', Env.base_eq r10',
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    rw [hBb] at hq
    have h0 := hA.m.bounds _ _ (hbd q hq)
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hbase 9 (by decide)]; exact h0
    · rw [hbase 3 (by decide)]; exact h0
    · rw [hbase 4 (by decide)]; exact h0
  · rintro a (⟨q, hq, b, sz, hbq, h1, h2⟩ | h)
    · simp only [hAd, pwLim, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      have hq1 : q.1 < 11 := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hd : ∀ q' ∈ B.dirty, q'.1 = q.1 → q'.2.1 ≤ q.2.1 → q.2.2 ≤ q'.2.2 →
          InLim (B.envAt k (gC σ [] [(9, 1280, 80 + j)] (A.envAt k g st.data) st2.data) st2.data)
            B.dirty a := fun q' hq' e1 e2 e3 =>
        ⟨q', hq', b, sz, by rw [e1, hreg q.1 hq1]; exact hbq, by omega, by omega⟩
      refine .inl ?_
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hd _ (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (9, 0, 3136) (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (10, 0, 8) (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (9, 0, 3136) (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (10, 0, 8) (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (9, 0, 3136) (by rw [hBd]; simp) rfl (by decide) (by decide)
    · exact .inr (.inl h)
  · refine ⟨?_, hnn2, hgk 30 (by omega) (by omega)⟩
    refine ⟨G, ⟨hdf2, by rw [hgk 40 (by omega) (by omega)]; exact h40,
      by rw [hgk 64 (by omega) (by omega)]; exact h64,
      fun i hi => by rw [hgk _ (by omega) (by omega)]; exact hst i hi,
      ⟨hG, groupAt_of_low (fun i hi => hgk i (by omega) (by omega)) hGA, hout2,
        by rw [hgk 78 (by omega) (by omega)]; exact h78,
        fun i hi j' hj' => by rw [hgk _ (by omega) (by omega)]; exact hlanes i hi j' hj'⟩,
      by rw [hgk 88 (by omega) (by omega)]; exact h88⟩,
      fun i hi => by rw [hgk _ (by omega) (by omega), hgk _ (by omega) (by omega)]; exact hl i hi,
      fun i hi => ?_, fun h i hi => ?_⟩
    · by_cases hij : i = j
      · subst hij; rw [hres, hword]
      · rw [hgk _ (by omega) (by omega)]; exact hw i (by omega)
    · have hj3 : j = 3 := by omega
      subst hj3
      rw [hgk0 _ (by omega), h4 rfl i hi]
      exact hw i (by omega)

end

end

end ProverAsm.Keccak.X64.HashMany
