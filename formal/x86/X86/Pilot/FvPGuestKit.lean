module

public import X86.Pilot.FvPModel

/-!
# `leanvm_fv_prove`'s guest: the image's tables, `Program::from`'s values

The dispatches of `Program::from_bytes` (inlined in `leanvm_fv_prove`): `.LJTI79_0` on an instruction's tag (directive
67, `jt0_img`), `.LJTI79_1` on a hint's tag (directive 198, `jt1_img`), the `DerefMode` and `OutCells` bytes
(`.Lanon...31`, `anon_img`), all read from the loaded image. `gpD_eq`: `g_pow` over the image's tables is `gpI`;
`stackedL_eq`: the stacked bytecode `Program::from` builds over instructions in memory that decode to the model's is
`stackedM`.
-/

namespace X86.Pilot.FvPGuest

open X86 X86.Code X86.Pilot.FvPModel X86.Pilot.IsaFrom

@[expose] public section

/-! ## The dispatch tables -/

def jt0L : Label := ".LJTI79_0"
def jt1L : Label := ".LJTI79_1"
def anonL : Label := ".Lanon.307f68e657721b340738a2325a12f3e9.31"

/-- `.LJTI79_0`'s entry for an instruction's tag `t < 6`. -/
def opLab (t : Nat) : Label :=
  if t = 0 then ".LLeanvm_fv_prove_6" else if t = 1 then ".LLeanvm_fv_prove_11"
  else if t = 2 then ".LLeanvm_fv_prove_8" else if t = 3 then ".LLeanvm_fv_prove_9"
  else if t = 4 then ".LLeanvm_fv_prove_7" else ".LLeanvm_fv_prove_15"

/-- `.LJTI79_1`'s entry for a hint's tag `t < 16`. -/
def hintLab (t : Nat) : Label :=
  if t = 4 then ".LLeanvm_fv_prove_36" else if t = 6 then ".LLeanvm_fv_prove_47"
  else if t = 7 then ".LLeanvm_fv_prove_32" else if t = 8 then ".LLeanvm_fv_prove_46"
  else if t = 9 ∨ t = 10 then ".LLeanvm_fv_prove_30" else if t = 11 then ".LLeanvm_fv_prove_43"
  else if t = 12 then ".LLeanvm_fv_prove_31" else if t = 15 then ".LLeanvm_fv_prove_34"
  else ".LLeanvm_fv_prove_29"

section
variable [XHost]

def jt0T : BitVec 64 := (Labels.label jt0L).toBitVec
def jt1T : BitVec 64 := (Labels.label jt1L).toBitVec
def anonT : BitVec 64 := (Labels.label anonL).toBitVec

theorem jt0_img {m : MachineData} (h : ImageLoaded m) :
    ∀ t < 6, word m.dmem (jt0T + BitVec.ofNat 64 (8 * t)) = (Labels.label (opLab t)).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := jt0L)
    (ds := .label jt0L :: (List.range 6).map fun t => .word 8 (.label (opLab t))) (by decide +kernel)
  have := ImageFacts.DirsAt.words (ls := (List.range 6).map opLab) (by rw [List.map_map]; exact hd) t
    (by simpa using ht)
  simpa [jt0T] using this

theorem jt1_img {m : MachineData} (h : ImageLoaded m) :
    ∀ t < 16, word m.dmem (jt1T + BitVec.ofNat 64 (8 * t)) = (Labels.label (hintLab t)).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := jt1L)
    (ds := .label jt1L :: (List.range 16).map fun t => .word 8 (.label (hintLab t))) (by decide +kernel)
  have := ImageFacts.DirsAt.words (ls := (List.range 16).map hintLab) (by rw [List.map_map]; exact hd) t
    (by simpa using ht)
  simpa [jt1T] using this

/-- The enum bytes: `[0, 1, 2]`. -/
theorem anon_img {m : MachineData} (h : ImageLoaded m) : BytesAt m.dmem anonT [0, 1, 2] :=
  Loaded.bytesAt h (by decide +kernel)

/-! ## `g_pow` -/

omit [XHost] in
/-- A table's word over its bytes. -/
theorem tw_word {d : DataMem} {a : BitVec 64} {t : ByteArray} (h : BytesAt d a t.data.toList) {i : Nat}
    (hi : 8 * i + 8 ≤ t.size) : word d (a + BitVec.ofNat 64 (8 * i)) = tw t i := by
  have hl : t.data.toList.length = t.size := by rw [Array.length_toList]; rfl
  exact ImageFacts.word_of_bytesAt (h.drop (8 * i)) (by rw [List.length_drop]; omega)

/-- **`g_pow` over the image's tables is `gpI`**, at a `u32` exponent. -/
theorem gpD_eq {m : MachineData} (h : ImageLoaded m) {e : Nat} (he : e < 2 ^ 32) : gpD m.dmem e = gpI e := by
  obtain ⟨hl, hh⟩ := ImageFacts.gPow_tables h
  unfold gpD gpI
  split
  · exact tw_word hl (by rw [X86.Tables.gLow_size]; omega)
  · rw [tw_word hl (by rw [X86.Tables.gLow_size]; omega), tw_word hh (by rw [X86.Tables.gHigh_size]; omega)]

end

/-! ## The stacked bytecode -/

theorem encode_gp {gp gp' : Nat → BitVec 64} {op : Op} (h : ∀ x ∈ (parts op).1, gp x = gp' x) :
    encode gp op = encode gp' op := by
  unfold encode
  rw [List.map_congr_left fun x hx => h x (List.mem_of_mem_take hx)]

/-- An instruction's exponents are its words or its tag. -/
theorem parts_lt {w : List Nat} (hw : ∀ i, w.getD i 0 < 2 ^ 32) : ∀ x ∈ (parts (opOfW w)).1, x < 2 ^ 32 := by
  intro x hx
  have h1 := hw 1; have h2 := hw 2; have h3 := hw 3; have h4 := hw 4; have h5 := hw 5; have h6 := hw 6
  have h7 := hw 7; have h8 := hw 8
  unfold opOfW at hx
  dsimp only at hx
  split at hx <;> simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at hx <;> omega

/-- **The stacked bytecode over instructions in memory** that decode to the model's (`u32` words) is `stackedM`. -/
theorem stackedL_eq {d : DataMem} {gp : Nat → BitVec 64} (hg : ∀ e < 2 ^ 32, gp e = gpI e) {p : BitVec 64}
    {ops : List (List Nat)}
    (hops : ∀ pc < ops.length, opAt d (p + BitVec.ofNat 64 (40 * pc)) = opOfW (ops.getD pc []) ∧
      ∀ i, (ops.getD pc []).getD i 0 < 2 ^ 32) :
    stackedL d gp p ops.length = stackedM ops := by
  unfold stackedL stackedM
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < 16 * ops.length := List.mem_range.mp hi
  have hn : 0 < ops.length := by omega
  have hm : i % ops.length < ops.length := Nat.mod_lt _ hn
  unfold stv stvM tupleAt
  split
  · obtain ⟨ho, hb⟩ := hops _ hm
    rw [ho, encode_gp fun x hx => hg x (parts_lt hb x hx)]
  · rfl

end

end X86.Pilot.FvPGuest
