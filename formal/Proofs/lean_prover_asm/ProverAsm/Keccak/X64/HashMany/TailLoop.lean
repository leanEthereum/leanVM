module

public import ProverAsm.Keccak.X64.HashMany.Tail
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Keccak.X64.HashMany.Tail

/-!
# The tail's whole words

From the tail's head (`tailC`) the loop `.LBB203_36` XORs word `c` of the four inputs' tails into
lane `c` of the states, for each of the tail's `(len % 136) / 8` words, then reaches the partial
word's head (`.LBB203_49`, `partC`). The loop has one cut per word (`twC c`, RCX the literal `8 c`):
with a symbolic RCX the executor cannot index the states' array by it. Word `c` of each input is a
new 8-byte region (10 to 13), found through the cut's aliases.

- `iterOk c`: the closed checks of word `c`'s walk (`walkC c`): its bounds-check panics refuted
  (`twAtom`, `X` the whole blocks' bytes, margin `8 (c + 1)`), its two edges, its lanes;
- `tail_spec`: from `tailC` to word 0, or to `partC` with no word;
- `word_spec`: from word `c` to word `c + 1`, or to `partC` after the last word.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The word of `slotWords` at `o`. -/
def slotV (o : Nat) : Sym := ((slotWords.find? (·.off == o)).map (·.v)).getD (.lit 0)

/-- Word `c` of the four inputs' tails: region `10 + j` at input `j`'s tail pointer plus `8 c`. -/
def twAl (c : Nat) : List (Sym × Nat × Int) :=
  [(mkAdd64 (.var 38) (.lit (8 * c)), 10, 0), (mkAdd64 (.var 39) (.lit (8 * c)), 11, 0),
    (mkAdd64 (.var 41) (.lit (8 * c)), 12, 0), (mkAdd64 (.var 31) (.lit (8 * c)), 13, 0)]

/-- **The tail-word loop's head** (`.LBB203_36`), word `c`. -/
def twC (c : Nat) : Cut2 where
  i := 247
  rs := frameC.rs ++ [(60, 8), (61, 8), (62, 8), (63, 8)]
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.rcx, .lit (8 * c)), (.rax, .var 71), (.rdx, .var 72), (.rsi, .var 73), (.r8, .var 74),
    (.r9, .var 75), (.r15, .var 76), (.r10, .var 77), (.r11, .var 31), (.r13, .var 78), (.r14, .var 32)]
  words := tailC.words
  bounds := frameC.bounds
  aliases := twAl c
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro ++ [10, 11, 12, 13]

/-- **The partial word's head** (`.LBB203_49`). -/
def partC : Cut2 where
  i := 285
  rs := frameC.rs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.r11, .var 31), (.r13, .var 78), (.r14, .var 32)]
  words := tailC.words
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro

/-- The loop's counters and tail pointers from the tail's head. -/
def σtw : List (Nat × Sym) :=
  [(60, .var 38), (61, .var 39), (62, .var 41), (63, .var 31), (71, slotV 1152), (72, slotV 1096),
    (73, slotV 1104), (74, slotV 1112), (75, slotV 1120), (76, slotV 1160), (77, slotV 1144),
    (78, slotV 1152)]

/-- From the tail's head to the partial word's, no tail word. -/
def σtp : List (Nat × Sym) := [(78, slotV 1152)]

/-- The tail's words, `32` per word (`1152(%rsp)`). -/
def w32S : Sym := slotV 1152

/-- No tail word: the tail's head's test. -/
def tailCond : SBool := .cmp .eq .W64 (.bin .and .W64 w32S w32S) (.lit 0)

/-- The loop's walk from word `c`. -/
def walkC (c : Nat) : Option (List Leaf) := run code (jumpTable code) [247, 285] 247 (twC c).S

/-- The state of the leaf at directive `i`. -/
def leafAt (lv : List Leaf) (i : Nat) : SState :=
  ((lv.find? (·.stop == .at i)).map (·.S)).getD tailC.S

/-- The lanes of word `c` at a leaf. -/
def laneσ (c : Nat) (S : SState) : List (Nat × Sym) :=
  (List.range 4).map fun j => (200 + 4 * c + j, loadSym S.mem 9 (1472 + 32 * c + 8 * j) 8)

/-- The next word's ghosts. -/
def σnx (c : Nat) (S : SState) : List (Nat × Sym) :=
  [(60, mkAdd64 (.var 38) (.lit (8 * (c + 1)))), (61, mkAdd64 (.var 39) (.lit (8 * (c + 1)))),
    (62, mkAdd64 (.var 41) (.lit (8 * (c + 1)))), (63, mkAdd64 (.var 31) (.lit (8 * (c + 1)))),
    (71, .bin .add .W64 (.lit 18446744073709551584) (.var 71)), (72, .bin .sub .W64 (.var 72) (.lit 8)),
    (73, .bin .sub .W64 (.var 73) (.lit 8)), (74, .bin .sub .W64 (.var 74) (.lit 8)),
    (75, .bin .sub .W64 (.var 75) (.lit 8))] ++ laneσ c S

/-- The loop's condition. -/
def loopCond : SBool :=
  .not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 71)) (.lit 0))

/-- The loop's counters at word `c`, `X` the whole blocks' bytes. -/
def twAtom (c : Nat) (s : Sym) : Option Lin :=
  if s = .var 3 then some ⟨1, 0, 0⟩
  else if s = .var 72 then some ⟨4, -1, -8 * c⟩
  else if s = .var 73 then some ⟨3, -1, -8 * c⟩
  else if s = .var 74 then some ⟨2, -1, -8 * c⟩
  else if s = .var 75 then some ⟨1, -1, -8 * c⟩
  else if s = .var 76 then some ⟨0, 1, 0⟩
  else if s = .var 77 then some ⟨3, 1, 0⟩
  else if s = blkS then some ⟨0, 1, 0⟩
  else none

/-- A leaf of the loop's walk `lv`: refuted, or at a cut with the loop's condition. -/
def iterLeaf (c : Nat) (lv : List Leaf) (lf : Leaf) : Bool :=
  refutes (twAtom c) (8 * (c + 1)) lf ||
    (lf.stop == .at 247 && lf.S == leafAt lv 247 && lf.conds.head? == some (loopCond, true)) ||
    (lf.stop == .at 285 && lf.S == leafAt lv 285 && lf.conds.head? == some (loopCond, false))

/-- The word's lanes at a leaf, `unblend`ed: the inputs' words XORed in. -/
def laneChk (c : Nat) (S : SState) : Bool :=
  (List.range 4).all fun j => unblend (loadSym S.mem 9 (1472 + 32 * c + 8 * j) 8) ==
    .bin .xor .W64 (.load (10 + j) 0 8) (.var (200 + 4 * c + j))

/-- The closed checks of word `c`'s walk `lv`. -/
def iterOk (c : Nat) (lv : List Leaf) : Bool :=
  lv.all (fun lf => noCall lf.stop) && lv.all (iterLeaf c lv) &&
    edgeOkF 60 (σnx c (leafAt lv 247)) (twC c) (twC (c + 1)) 10 (leafAt lv 247) [(9, 0, 3136)] &&
    edgeOkF 60 (laneσ c (leafAt lv 285)) (twC c) partC 10 (leafAt lv 285) [(9, 0, 3136)] &&
    laneChk c (leafAt lv 247) && laneChk c (leafAt lv 285)

/-- State `s` with the first `c` words of `inp` from `off` XORed into its lanes. -/
def xorWords (s : LeanVM.Semantics.KeccakState) (inp : List UInt8) (off c : Nat) :
    LeanVM.Semantics.KeccakState :=
  Vector.ofFn fun i => if i.val < c then s[i] ^^^ fromLeBytes inp (off + 8 * i.val) else s[i]

section
variable [Kraken.Labels]

/-- The tail's whole words. -/
def wordsN (m0 : MachineData) : Nat := lenN m0 % 136 / 8

/-- The whole blocks' bytes. -/
def blkN (m0 : MachineData) : Nat := 136 * (lenN m0 / 136)

/-- State `j` of group `G` after its whole blocks. -/
def tailSt (m0 : MachineData) (G j : Nat) : LeanVM.Semantics.KeccakState :=
  absorbBlocks keccakF (inputJ m0 G j) (lenN m0 / 136) (stW m0)

/-- The group's facts at the tail, its lanes the first `c` words XORed in. -/
def TailAt (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (G c : Nat) : Prop :=
  G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ BytesAt d.dmem (reg m0 .r8) (groupsOut m0 G) ∧
    g 78 = BitVec.ofNat 64 (32 * wordsN m0) ∧
    ∀ i < 25, ∀ j < 4, g (200 + 4 * i + j) =
      laneAt (xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) c) i

/-- **At word `c` of the tail**: the loop's counters, word `c` of each input's tail at ghosts 60 to
63. -/
def TwP (c : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G, TailAt m0 g d G c ∧ c < wordsN m0 ∧
      g 71 = BitVec.ofNat 64 (32 * (wordsN m0 - c)) ∧
      g 72 = BitVec.ofNat 64 (4 * lenN m0 - blkN m0 - 8 * c) ∧
      g 73 = BitVec.ofNat 64 (3 * lenN m0 - blkN m0 - 8 * c) ∧
      g 74 = BitVec.ofNat 64 (2 * lenN m0 - blkN m0 - 8 * c) ∧
      g 75 = BitVec.ofNat 64 (lenN m0 - blkN m0 - 8 * c) ∧ g 76 = BitVec.ofNat 64 (blkN m0) ∧
      g 77 = BitVec.ofNat 64 (blkN m0 + 3 * lenN m0) ∧
      ∀ j < 4, g (60 + j) = reg m0 .rdi +
        BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + blkN m0 + 8 * c)

/-- **At the partial word's head**: every whole word of the tail XORed in. -/
def PartP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G, TailAt m0 g d G (wordsN m0)

end

end

set_option maxHeartbeats 0 in
sym_walk wTail := run code (jumpTable code) [247, 285] tailC.i tailC.S

theorem tail_part_ok : edgeOk2 σtp tailC partC 10 wTail.S0 [(9, 0, 3136)] = true :=
  edgeOk2_of_edgeOkF (k0 := 78) (by decide +kernel)

theorem tail_loop_ok : edgeOk2 σtw tailC (twC 0) 10 wTail.S1 [(9, 0, 3136)] = true :=
  edgeOk2_of_edgeOkF (k0 := 60) (by decide +kernel)

theorem tail_writes : writesWithin wTail.S0 [(9, 0, 3136)] = true ∧
    writesWithin wTail.S1 [(9, 0, 3136)] = true := by decide +kernel

theorem sv_tp_low : ∀ j < 300, j ≠ 78 → sv σtp j = .var j := by decide +kernel

theorem sv_tw_low : ∀ j < 300, (j < 60 ∨ 78 < j) → sv σtw j = .var j := by decide +kernel

theorem and992 : ∀ y < 544, y &&& 992 = 32 * (y / 32) := by decide +kernel

public section

/-! ## The words the head computes -/

theorem slotV_eqs : slotV 1096 = .bin .sub .W64 (.bin .mul .W64 (.var 3) (.lit 4)) blkS ∧
    slotV 1104 = .bin .sub .W64 (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))) blkS ∧
    slotV 1112 = .bin .sub .W64 (.bin .add .W64 (.var 3) (.var 3)) blkS ∧
    slotV 1120 = tailS ∧ slotV 1160 = blkS ∧
    slotV 1144 = .bin .add .W64 blkS (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))) ∧
    slotV 1152 = .bin .and .W32 (.un .trunc .W32 (.bin .mul .W64 tailS (.lit 4))) (.lit 992) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable [Kraken.Labels] {E : Env} {L : Nat}

omit [Kraken.Labels] in
theorem toNat_eq_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; simp

theorem blk_toNat (h3 : (E.vars 3).toNat = L) : (blkS.eval E).toNat = 136 * (L / 136) := by
  rw [blk_eval, h3, BitVec.toNat_ofNat]
  have := (E.vars 3).isLt
  omega

/-- The head's words over `len` and the whole blocks' bytes. -/
theorem heads_eval (h3 : (E.vars 3).toNat = L) (h4 : 4 * L < 2 ^ 64) :
    (slotV 1096).eval E = BitVec.ofNat 64 (4 * L - 136 * (L / 136)) ∧
    (slotV 1104).eval E = BitVec.ofNat 64 (3 * L - 136 * (L / 136)) ∧
    (slotV 1112).eval E = BitVec.ofNat 64 (2 * L - 136 * (L / 136)) ∧
    (slotV 1120).eval E = BitVec.ofNat 64 (L - 136 * (L / 136)) ∧
    (slotV 1160).eval E = BitVec.ofNat 64 (136 * (L / 136)) ∧
    (slotV 1144).eval E = BitVec.ofNat 64 (136 * (L / 136) + 3 * L) ∧
    (slotV 1152).eval E = BitVec.ofNat 64 (32 * (L % 136 / 8)) := by
  have hb := blk_toNat h3
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := slotV_eqs
  have hdm := Nat.div_add_mod L 136
  have hml := Nat.mod_lt L (show 136 > 0 by decide)
  have ht : (tailS.eval E).toNat = L % 136 := by
    simp only [tailS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, h3, hb]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply toNat_eq_ofNat
  · rw [e1]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_mul,
      BitVec.toNat_ofNat, h3, hb]; omega
  · rw [e2]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_mul,
      BitVec.toNat_add, BitVec.toNat_ofNat, h3, hb]; omega
  · rw [e3]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub,
      BitVec.toNat_add, h3, hb]; omega
  · rw [e4, ht]; omega
  · rw [e5, hb]
  · rw [e6]; simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul,
      BitVec.toNat_add, BitVec.toNat_ofNat, h3, hb]; omega
  · rw [e7]
    have h5 : L % 136 * 4 < 544 := by omega
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_mul, BitVec.toNat_ofNat, ht, Width.bits, Nat.mod_eq_of_lt (show L % 136 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show L % 136 * 4 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show L % 136 * 4 < 2 ^ 32 by omega)]
    rw [show 992 % 2 ^ 64 % 2 ^ 32 = 992 from rfl, and992 _ h5,
      Nat.mod_eq_of_lt (show 32 * (L % 136 * 4 / 32) < 2 ^ 64 by omega)]
    omega

end

/-! ## The model's words -/

theorem xorWords_zero (s : LeanVM.Semantics.KeccakState) (inp : List UInt8) (off : Nat) :
    xorWords s inp off 0 = s := by
  simp [xorWords]

theorem laneAt_xorWords_ne (s : LeanVM.Semantics.KeccakState) (inp : List UInt8) (off c i : Nat)
    (h : i ≠ c) : laneAt (xorWords s inp off (c + 1)) i = laneAt (xorWords s inp off c) i := by
  by_cases hi : i < 25
  · simp only [laneAt, xorWords, Vector.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    by_cases h1 : i < c
    · simp [h1, show i < c + 1 by omega]
    · simp [h1, show ¬i < c + 1 by omega]
  · simp [laneAt, xorWords, hi]

theorem laneAt_xorWords_eq (s : LeanVM.Semantics.KeccakState) (inp : List UInt8) (off c : Nat)
    (hc : c < 25) : laneAt (xorWords s inp off (c + 1)) c =
      laneAt (xorWords s inp off c) c ^^^ (fromLeBytes inp (off + 8 * c)).toBitVec := by
  simp [laneAt, xorWords, hc, UInt64.toBitVec_xor]

/-! ## Ghosts below 50 -/

theorem groupAt_of_low {g g' : Nat → BitVec 64} (h : ∀ j < 50, g' j = g j) {G : Nat}
    [Kraken.Labels] {m0 : MachineData} (hG : GroupAt m0 g G) : GroupAt m0 g' G := by
  obtain ⟨h30, h33, h34, h35, h36, h37, h38, h39, h41, h31, h32'⟩ := hG
  exact ⟨by rw [h 30 (by decide)]; exact h30, by rw [h 33 (by decide)]; exact h33,
    by rw [h 34 (by decide)]; exact h34, by rw [h 35 (by decide)]; exact h35,
    by rw [h 36 (by decide)]; exact h36, by rw [h 37 (by decide)]; exact h37,
    by rw [h 38 (by decide)]; exact h38, by rw [h 39 (by decide)]; exact h39,
    by rw [h 41 (by decide)]; exact h41, by rw [h 31 (by decide)]; exact h31,
    by rw [h 32 (by decide)]; exact h32'⟩

theorem twC_rs (c r : Nat) (hr : r < 10) : (twC c).rs[r]? = frameC.rs[r]? :=
  List.getElem?_append_left (by simp [frameC_rs, rsE]; omega)

theorem twC_region (c : Nat) {g : Nat → BitVec 64} {j : Nat} (hj : j < 4) :
    ((twC c).regions g)[10 + j]? = some (g (60 + j), 8) := by
  rw [Cut.regions_get]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [twC, frameC_rs, rsE]

/-- The inputs' tails' offsets, from the group's pointers. -/
theorem tail_bases [Kraken.Labels] {m0 : MachineData} {g : Nat → BitVec 64} {G : Nat}
    (hGA : GroupAt m0 g G) (d : Nat) :
    g 38 + BitVec.ofNat 64 d = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + 0 * lenN m0 + (blkN m0 + d)) ∧
    g 39 + BitVec.ofNat 64 d = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + 1 * lenN m0 + (blkN m0 + d)) ∧
    g 41 + BitVec.ofNat 64 d = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + 2 * lenN m0 + (blkN m0 + d)) ∧
    g 31 + BitVec.ofNat 64 d = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + 3 * lenN m0 + (blkN m0 + d)) := by
  obtain ⟨-, -, -, -, -, -, h38, h39, h41, h31, -⟩ := hGA
  simp only [blkN]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  first
    | (rw [h38]) | (rw [h39]) | (rw [h41]) | (rw [h31])
  all_goals
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega

/-! ## The ghosts of the loop's edges -/

theorem lookup_none {l : List (Nat × Sym)} {j : Nat} (h : ∀ p ∈ l, p.1 ≠ j) : l.lookup j = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, v⟩ := p
    have ha : a ≠ j := h (a, v) List.mem_cons_self
    simp only [List.lookup, show (j == a) = false from by simpa using fun e => ha e.symm]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem mem_laneσ {c : Nat} {S : SState} {p : Nat × Sym} (hp : p ∈ laneσ c S) :
    200 + 4 * c ≤ p.1 ∧ p.1 < 200 + 4 * c + 4 := by
  simp only [laneσ, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  dsimp only
  omega

theorem sv_laneσ_ne (c : Nat) (S : SState) {j : Nat} (h : j < 200 + 4 * c ∨ 200 + 4 * c + 4 ≤ j) :
    sv (laneσ c S) j = .var j := by
  rw [sv, lookup_none (l := laneσ c S) fun p hp => by have := mem_laneσ hp; omega]
  rfl

theorem sv_laneσ_eq (c : Nat) (S : SState) {j : Nat} (hj : j < 4) :
    sv (laneσ c S) (200 + 4 * c + j) = loadSym S.mem 9 (1472 + 32 * c + 8 * j) 8 := by
  simp only [sv, laneσ, show List.range 4 = [0, 1, 2, 3] from rfl, List.map]
  have n1 : (200 + 4 * c + 1 == 200 + 4 * c) = false := by simp
  have n2 : (200 + 4 * c + 2 == 200 + 4 * c) = false := by simp
  have n3 : (200 + 4 * c + 3 == 200 + 4 * c) = false := by simp
  have n21 : (200 + 4 * c + 2 == 200 + 4 * c + 1) = false := by simp
  have n31 : (200 + 4 * c + 3 == 200 + 4 * c + 1) = false := by simp
  have n32 : (200 + 4 * c + 3 == 200 + 4 * c + 2) = false := by simp
  match j, hj with
  | 0, _ => simp [List.lookup]
  | 1, _ => simp [List.lookup, n1]
  | 2, _ => simp [List.lookup, n2, n21]
  | 3, _ => simp [List.lookup, n3, n31, n32]

theorem sv_σnx_ne (c : Nat) (S : SState) {j : Nat} (h1 : j < 60 ∨ (63 < j ∧ j < 71) ∨ 75 < j)
    (h : j < 200 + 4 * c ∨ 200 + 4 * c + 4 ≤ j) : sv (σnx c S) j = .var j := by
  simp only [sv, σnx]
  rw [lookup_none]
  · rfl
  · intro p hp
    simp only [List.cons_append, List.mem_cons, List.nil_append] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp
    all_goals first | (dsimp only; omega) | (have := mem_laneσ hp; omega)

theorem sv_σnx_eq (c : Nat) (S : SState) {j : Nat} (hj : j < 4) :
    sv (σnx c S) (200 + 4 * c + j) = loadSym S.mem 9 (1472 + 32 * c + 8 * j) 8 := by
  rw [← sv_laneσ_eq c S hj]
  simp only [sv, σnx, List.cons_append, List.nil_append, List.lookup]
  simp only [show (200 + 4 * c + j == 60) = false by simp; omega,
    show (200 + 4 * c + j == 61) = false by simp; omega, show (200 + 4 * c + j == 62) = false by simp; omega,
    show (200 + 4 * c + j == 63) = false by simp; omega, show (200 + 4 * c + j == 71) = false by simp; omega,
    show (200 + 4 * c + j == 72) = false by simp; omega, show (200 + 4 * c + j == 73) = false by simp; omega,
    show (200 + 4 * c + j == 74) = false by simp; omega, show (200 + 4 * c + j == 75) = false by simp; omega]

theorem twC_dirty (c : Nat) {j : Nat} (hj : j < 4) : ∀ q ∈ (twC c).dirty, q.1 ≠ 10 + j ∧
    q.1 ∉ (twC c).ro ∧ q.2.2 ≤ sizeAt (twC c).toCut q.1 := by
  intro q hq
  have e2 : (twC c).ro = frameC.ro ++ [10, 11, 12, 13] := rfl
  have e3 : sizeAt (twC c).toCut 0 = 56 := rfl
  have e4 : sizeAt (twC c).toCut 9 = 3136 := rfl
  rw [show (twC c).dirty = [(0, 0, 48), (9, 0, 3136)] from rfl] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨by dsimp only; omega, by rw [e2]; decide, by rw [e3]; decide⟩
  · exact ⟨by dsimp only; omega, by rw [e2]; decide, by rw [e4]; decide⟩

theorem twC_bounds (c : Nat) : ∀ q ∈ frameC.bounds, q ∈ (twC c).S.bounds := fun q hq => by
  simpa [twC, frameC, Cut2.S, init] using hq

/-! ## From the tail's head -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

theorem len_facts (hpre : HashManyPre S m0) {G : Nat} (hG : G < outLenN m0 / 128) :
    4 * lenN m0 < 2 ^ 64 ∧ blkN m0 + 8 * wordsN m0 ≤ lenN m0 := by
  have := pre_arith hpre hG
  have := (reg m0 .rsi).isLt
  have := Nat.div_add_mod (lenN m0) 136
  unfold blkN wordsN
  omega

/-- **From the tail's head**: to word 0 of the tail's loop, or to the partial word's head when the
tail has no whole word. -/
theorem tail_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) tailC (TailP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) (twC 0) (TwP 0 m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) partC (PartP m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 30 = g 30) st := by
  obtain ⟨hdf, h40, hst, G, hG, hGA, hout, hl⟩ := hA.p
  obtain ⟨h4, hwl⟩ := len_facts hpre hG
  have h3 : ((tailC.envAt k g st.data).vars 3).toNat = lenN m0 := by
    show (g 3).toNat = _
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  obtain ⟨v96, v104, v112, v120, v160, v144, v152⟩ := heads_eval h3 h4
  have hreg9 : (tailC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (tailC.regions g)[9]? = _
    rw [Cut.regions_get, show tailC.rs = rsE ++ [(40, 3136)] from frameC_rs]
    simp [rsE, h40]
  have hk : ∀ {st'' : MachineState} {S' : SState}, Match (tailC.envAt k g st.data) S' st''.data →
      Kept m0.dmem st''.data.dmem := fun hm => hA.kept.trans (hm.kept_ro hA.wf)
  have hbd : ∀ q ∈ frameC.bounds, q ∈ tailC.S.bounds := fun q hq => by
    simpa [tailC, frameC, Cut2.S, init] using hq
  refine At2.walkR hR.lift hp hA (cut_in0 hpre hA rfl rfl (by decide) h40)
    wTail (allOf_retOk (by decide +kernel)) ⟨?_, ?_, trivial⟩
  · rintro st' ⟨hm, hc, hpc⟩
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (w32S.eval (tailC.envAt k g st.data))
        (w32S.eval (tailC.envAt k g st.data))) (BitVec.ofNat 64 0) = true := hc.1
    rw [show w32S = slotV 1152 from rfl, v152] at h1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    have hw0 : wordsN m0 = 0 := by
      have := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at this
      unfold wordsN
      omega
    have hso := hm.sameOutside_within hA.wf tail_writes.1
    have hlow : ∀ j < 300, j ≠ 78 → gOf σtp (tailC.envAt k g st.data) j = g j := fun j hj h78 => by
      simp only [gOf, sv_tp_low j hj h78]; rfl
    refine .done _ (.inr ⟨_, next_frame (A := tailC) (B := partC) (σ := σtp) (P := TailP m0)
      (P' := PartP m0) (S' := wTail.S0) hA hm hpc tail_part_ok (fun _ _ => rfl) rfl hbd
      (fun j hj => sv_tp_low j (by omega) (by omega)) (fun _ _ => rfl) rfl rfl
      (fresh2_none (by decide)) (fun q hq => by cases hq) ?_, hn.of_match hA.wf rfl hm,
      hlow 30 (by decide) (by decide)⟩)
    refine ⟨hm.df.trans hdf, by rw [hlow 40 (by decide) (by decide)]; exact h40,
      fun i hi => by rw [hlow _ (by omega) (by omega)]; exact hst i hi, G, hG,
      groupAt_of_low (fun j hj => hlow j (by omega) (by omega)) hGA,
      bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
        rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega), ?_, fun i hi j hj => ?_⟩
    · show (slotV 1152).eval _ = _
      rw [v152]; rfl
    · rw [hlow _ (by omega) (by omega), hl i hi j hj, hw0, xorWords_zero]
      rfl
  · rintro st' ⟨hm, hc, hpc⟩
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (w32S.eval (tailC.envAt k g st.data))
        (w32S.eval (tailC.envAt k g st.data))) (BitVec.ofNat 64 0) = false := hc.1
    rw [show w32S = slotV 1152 from rfl, v152] at h1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne,
      ne_eq] at h1
    have hw0 : 0 < wordsN m0 := by
      refine Nat.pos_of_ne_zero fun h0 => h1 ?_
      unfold wordsN at h0
      rw [h0]
    have hso := hm.sameOutside_within hA.wf tail_writes.2
    have hlow : ∀ j < 300, (j < 60 ∨ 78 < j) → gOf σtw (tailC.envAt k g st.data) j = g j :=
      fun j hj h => by simp only [gOf, sv_tw_low j hj h]; rfl
    have hg17 := hlow 17 (by decide) (by decide)
    have hg40 := hlow 40 (by decide) (by decide)
    obtain ⟨b38, b39, b41, b31⟩ := tail_bases hGA 0
    simp only [BitVec.add_zero, Nat.add_zero] at b38 b39 b41 b31
    have hbase : ∀ j < 4, gOf σtw (tailC.envAt k g st.data) (60 + j) =
        reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + (blkN m0 + 8 * 0)) := by
      intro j hj
      match j, hj with
      | 0, _ => exact b38
      | 1, _ => exact b39
      | 2, _ => exact b41
      | 3, _ => exact b31
    refine .done _ (.inl ⟨_, next_frame (A := tailC) (B := twC 0) (σ := σtw) (P := TailP m0)
      (P' := TwP 0 m0) (S' := wTail.S1) hA hm hpc tail_loop_ok (fun _ _ => rfl) rfl hbd
      (fun j hj => sv_tw_low j (by omega) (by omega)) (twC_rs 0) rfl rfl
      (fresh_inputs hpre (hk hm) (n := 8) (by decide) rfl rfl rfl
        (by rw [hg17]; exact hA.fixed.base) (by rw [hg40]; exact h40) hG (o := blkN m0 + 8 * 0)
        (by omega) hbase) ?_ ?_, hn.of_match hA.wf rfl hm, hlow 30 (by decide) (by decide)⟩)
    · intro q hq
      simp only [twC, twAl, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hb : ∀ j < 4, ((twC 0).envAt k (gOf σtw (tailC.envAt k g st.data)) st'.data).base (10 + j) =
          gOf σtw (tailC.envAt k g st.data) (60 + j) := fun j hj =>
        Env.base_eq (env := (twC 0).envAt k _ st'.data) (twC_region 0 hj)
      have h10 := hb 0 (by decide)
      have h11 := hb 1 (by decide)
      have h12 := hb 2 (by decide)
      have h13 := hb 3 (by decide)
      simp only [Nat.reduceAdd] at h10 h11 h12 h13
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp only [eval_mkAdd64, Sym.eval, BitVec.add_zero, BitVec.ofInt_ofNat, h10, h11, h12, h13] <;>
        exact (BitVec.add_zero _).trans rfl
    · refine ⟨hm.df.trans hdf, by rw [hg40]; exact h40,
        fun i hi => by rw [hlow _ (by omega) (by omega)]; exact hst i hi,
        G, ⟨hG, groupAt_of_low (fun j hj => hlow j (by omega) (by omega)) hGA,
          bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
            rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega), ?_, fun i hi j hj => ?_⟩,
        hw0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbase⟩
      · show (slotV 1152).eval _ = _
        rw [v152]; rfl
      · rw [hlow _ (by omega) (by omega), hl i hi j hj, xorWords_zero]
        rfl
      · show (slotV 1152).eval _ = _
        rw [v152, Nat.sub_zero]; rfl
      · show (slotV 1096).eval _ = _
        rw [v96]; simp [blkN]
      · show (slotV 1104).eval _ = _
        rw [v104]; simp [blkN]
      · show (slotV 1112).eval _ = _
        rw [v112]; simp [blkN]
      · show (slotV 1120).eval _ = _
        rw [v120]; simp [blkN]
      · show (slotV 1160).eval _ = _
        rw [v160]; rfl
      · show (slotV 1144).eval _ = _
        rw [v144]; rfl

/-- The loop's counters at word `c` are `twAtom c`'s forms. -/
theorem tw_atoms {c : Nat} (hA : At2 k m0 48 (Out S m0) (outH m0) (twC c) (TwP c m0) g st)
    (h4 : 4 * lenN m0 < 2 ^ 64) (hwl : blkN m0 + 8 * wordsN m0 ≤ lenN m0) :
    AtomOk (twAtom c) ((twC c).envAt k g st.data) (lenN m0) (blkN m0) := by
  obtain ⟨-, -, -, G, -, hcw, -, h72, h73, h74, h75, h76, h77, -⟩ := hA.p
  have h3 : (((twC c).envAt k g st.data).vars 3).toNat = lenN m0 := by
    show (g 3).toNat = _
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hb := blk_toNat h3
  have hv : ∀ j, ((twC c).envAt k g st.data).vars j = g j := fun _ => rfl
  intro s f h
  unfold twAtom at h
  by_cases e1 : s = .var 3
  · simp only [e1, ↓reduceIte] at h; cases h; subst e1; simp only [Lin.val]
    show ((g 3).toNat : Int) = _; rw [← hv, h3]; omega
  simp only [e1, ↓reduceIte] at h
  by_cases e2 : s = .var 72
  · simp only [e2, ↓reduceIte] at h; cases h; subst e2; simp only [Lin.val]
    show ((g 72).toNat : Int) = _
    rw [h72, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [e2, ↓reduceIte] at h
  by_cases e3 : s = .var 73
  · simp only [e3, ↓reduceIte] at h; cases h; subst e3; simp only [Lin.val]
    show ((g 73).toNat : Int) = _
    rw [h73, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [e3, ↓reduceIte] at h
  by_cases e4 : s = .var 74
  · simp only [e4, ↓reduceIte] at h; cases h; subst e4; simp only [Lin.val]
    show ((g 74).toNat : Int) = _
    rw [h74, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [e4, ↓reduceIte] at h
  by_cases e5 : s = .var 75
  · simp only [e5, ↓reduceIte] at h; cases h; subst e5; simp only [Lin.val]
    show ((g 75).toNat : Int) = _
    rw [h75, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [e5, ↓reduceIte] at h
  by_cases e6 : s = .var 76
  · simp only [e6, ↓reduceIte] at h; cases h; subst e6; simp only [Lin.val]
    show ((g 76).toNat : Int) = _
    rw [h76, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [e6, ↓reduceIte] at h
  by_cases e7 : s = .var 77
  · simp only [e7, ↓reduceIte] at h; cases h; subst e7; simp only [Lin.val]
    show ((g 77).toNat : Int) = _
    rw [h77, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold blkN at *; omega)]; omega
  simp only [e7, ↓reduceIte] at h
  by_cases e8 : s = blkS
  · simp only [e8, ↓reduceIte] at h; cases h; subst e8; simp only [Lin.val]
    rw [hb]; unfold blkN; omega
  simp only [e8, ↓reduceIte] at h
  cases h

/-- A word's lane at a leaf: the input's word XORed into the lane. -/
theorem word_lane {c : Nat} (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) (twC c) (TwP c m0) g st) {G : Nat}
    (hG : G < outLenN m0 / 128) (hcw : c < wordsN m0) (hwl : blkN m0 + 8 * wordsN m0 ≤ lenN m0)
    (h6x : ∀ j < 4, g (60 + j) = reg m0 .rdi +
      BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + blkN m0 + 8 * c))
    (hl : ∀ i < 25, ∀ j < 4, g (200 + 4 * i + j) =
      laneAt (xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) c) i)
    {S' : SState} (hchk : laneChk c S' = true) {j : Nat} (hj : j < 4) :
    (loadSym S'.mem 9 (1472 + 32 * c + 8 * j) 8).eval ((twC c).envAt k g st.data) =
      laneAt (xorWords (tailSt m0 G j) (inputJ m0 G j) (blkN m0) (c + 1)) c := by
  have h := List.all_eq_true.mp hchk j (List.mem_range.mpr hj)
  rw [beq_iff_eq] at h
  have hc25 : c < 25 := by unfold wordsN at hcw; omega
  rw [← eval_unblend, h, laneAt_xorWords_eq _ _ _ _ hc25, ← hl c hc25 j hj]
  show ((twC c).envAt k g st.data).load (10 + j) 0 8 ^^^ g (200 + 4 * c + j) = _
  rw [input_word hpre hA hG (twC_region c hj) (fun h => by simp [twC] at h) (twC_dirty c hj) hj
    (o := blkN m0 + 8 * c) (by rw [h6x j hj, Nat.add_assoc (4 * lenN m0 * G + j * lenN m0)])
    (by decide) (by omega), Nat.add_zero, BitVec.xor_comm]

/-- **A word of the tail's loop**, given its walk's closed checks: to the next word, or to the
partial word's head after the last. -/
theorem word_step {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    {c : Nat} (hp : Placed code k) (hpre : HashManyPre S m0) {lv : List Leaf}
    (hw : walkC c = some lv) (hok : iterOk c lv = true)
    (hA : At2 k m0 48 (Out S m0) (outH m0) (twC c) (TwP c m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) (twC (c + 1)) (TwP (c + 1) m0) g' st' ∧
        NoNew m0 st'.data ∧ g' 30 = g 30) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) partC (PartP m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 30 = g 30) st := by
  obtain ⟨hdf, h40, hst, G, ⟨hG, hGA, hout, h78, hl⟩, hcw, h71, h72, h73, h74, h75, h76, h77, h6x⟩ :=
    hA.p
  obtain ⟨h4, hwl⟩ := len_facts hpre hG
  have hv := tw_atoms hA h4 hwl
  simp only [iterOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hnc, hlv⟩, he1⟩, he2⟩, hc1⟩, hc2⟩ := hok
  replace he1 := edgeOk2_of_edgeOkF he1
  replace he2 := edgeOk2_of_edgeOkF he2
  have hreg9 : ((twC c).envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show ((twC c).regions g)[9]? = _
    rw [Cut.regions_get, twC_rs c 9 (by decide), frameC_rs]
    simp [rsE, h40]
  have h71n : (g 71).toNat = 32 * (wordsN m0 - c) := by
    rw [h71, BitVec.toNat_ofNat]; unfold wordsN at *; omega
  have hin : (twC c).In (hashManyRd S m0) (hashManyWr S m0) g := by
    have ha := pre_arith hpre hG
    have hb : blkN m0 + 8 * c + 8 ≤ lenN m0 := by
      have := Nat.div_add_mod (lenN m0) 136
      unfold blkN wordsN at *
      omega
    refine in_data hpre hA (X := [(60, 8), (61, 8), (62, 8), (63, 8)]) rfl rfl
      (fun _ hr => List.mem_append_left _ hr) h40 fun j p hp => ?_
    have hro : ∀ j < 4, 10 + j ∈ (twC c).ro := fun j hj =>
      List.mem_append_right _ (by simp only [List.mem_cons, List.not_mem_nil]; omega)
    match j, hp with
    | 0, hp => cases hp; exact ⟨hro 0 (by decide), _, h6x 0 (by decide), by omega⟩
    | 1, hp => cases hp; exact ⟨hro 1 (by decide), _, h6x 1 (by decide), by omega⟩
    | 2, hp => cases hp; exact ⟨hro 2 (by decide), _, h6x 2 (by decide), by omega⟩
    | 3, hp => cases hp; exact ⟨hro 3 (by decide), _, h6x 3 (by decide), by omega⟩
    | _ + 4, hp => simp at hp
  refine At2.walkR hR.lift hp hA hin hw (allOf_retOk hnc) (allOf_of_forall fun lf hlf st' hh => ?_)
  have hi := List.all_eq_true.mp hlv lf hlf
  simp only [iterLeaf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi
  rcases hi with (hr | ⟨⟨hs7, hS7⟩, hc7⟩) | ⟨⟨hs8, hS8⟩, hc8⟩
  · exact absurd hh.2.1 (not_condsOk hv (by omega) h4 hr)
  · obtain ⟨hm, hcs, hpc⟩ := hh
    rw [hS7] at hm
    rw [hs7] at hpc
    obtain ⟨rest, hrest⟩ : ∃ rest, lf.conds = (loopCond, true) :: rest := by
      cases h : lf.conds with
      | nil => rw [h] at hc7; cases hc7
      | cons x rest => rw [h] at hc7; cases hc7; exact ⟨rest, rfl⟩
    rw [hrest] at hcs
    have h1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
        (g 71)) (BitVec.ofNat 64 0))) = true := hcs.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] at h1
    have hnext : c + 1 < wordsN m0 := by
      refine Nat.lt_of_le_of_ne hcw fun he => h1 (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_add, h71n, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega
    have hww : writesWithin (leafAt lv 247) [(9, 0, 3136)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at he1
      exact he1.1.1.2
    have hso := hm.sameOutside_within hA.wf hww
    have hg : ∀ j, (j < 60 ∨ (63 < j ∧ j < 71) ∨ 75 < j) → (j < 200 + 4 * c ∨ 200 + 4 * c + 4 ≤ j) →
        gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data) j = g j := fun j h1 h2 => by
      simp only [gOf, sv_σnx_ne c _ h1 h2]; rfl
    have hg38 := hg 38 (by omega) (by omega)
    have hg39 := hg 39 (by omega) (by omega)
    have hg41 := hg 41 (by omega) (by omega)
    have hg31 := hg 31 (by omega) (by omega)
    obtain ⟨b38, b39, b41, b31⟩ := tail_bases hGA (8 * (c + 1))
    have hsv60 : ∀ j < 4, gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data) (60 + j) =
        g ([38, 39, 41, 31].getD j 0) + BitVec.ofNat 64 (8 * (c + 1)) := by
      intro j hj
      match j, hj with
      | 0, _ =>
        show (mkAdd64 (.var 38) (.lit (8 * (c + 1)))).eval ((twC c).envAt k g st.data) = _
        rw [eval_mkAdd64]; rfl
      | 1, _ =>
        show (mkAdd64 (.var 39) (.lit (8 * (c + 1)))).eval ((twC c).envAt k g st.data) = _
        rw [eval_mkAdd64]; rfl
      | 2, _ =>
        show (mkAdd64 (.var 41) (.lit (8 * (c + 1)))).eval ((twC c).envAt k g st.data) = _
        rw [eval_mkAdd64]; rfl
      | 3, _ =>
        show (mkAdd64 (.var 31) (.lit (8 * (c + 1)))).eval ((twC c).envAt k g st.data) = _
        rw [eval_mkAdd64]; rfl
    have hbase : ∀ j < 4, gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data) (60 + j) =
        reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + (blkN m0 + 8 * (c + 1))) := by
      intro j hj
      rw [hsv60 j hj]
      match j, hj with
      | 0, _ => exact b38
      | 1, _ => exact b39
      | 2, _ => exact b41
      | 3, _ => exact b31
    refine .done _ (.inl ⟨_, next_frame (A := twC c) (B := twC (c + 1)) (σ := σnx c (leafAt lv 247))
      (P := TwP c m0) (P' := TwP (c + 1) m0) (S' := leafAt lv 247) hA hm hpc he1 (twC_rs c) rfl
      (twC_bounds c) (fun j hj => sv_σnx_ne c _ (by omega) (by omega)) (twC_rs (c + 1)) rfl rfl
      (fresh_inputs hpre (hA.kept.trans (hm.kept_ro hA.wf)) (n := 8) (by decide) rfl rfl rfl
        (by rw [hg 17 (by omega) (by omega)]; exact hA.fixed.base)
        (by rw [hg 40 (by omega) (by omega)]; exact h40) hG (by omega) hbase) ?_ ?_,
      hn.of_match hA.wf rfl hm, hg 30 (by omega) (by omega)⟩)
    · intro q hq
      simp only [twC, twAl, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hb : ∀ j < 4, ((twC (c + 1)).envAt k (gOf (σnx c (leafAt lv 247))
          ((twC c).envAt k g st.data)) st'.data).base (10 + j) =
          gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data) (60 + j) := fun j hj =>
        Env.base_eq (env := (twC (c + 1)).envAt k _ st'.data) (twC_region (c + 1) hj)
      have h10 := hb 0 (by decide)
      have h11 := hb 1 (by decide)
      have h12 := hb 2 (by decide)
      have h13 := hb 3 (by decide)
      simp only [Nat.reduceAdd] at h10 h11 h12 h13
      have s0 := hsv60 0 (by decide)
      have s1 := hsv60 1 (by decide)
      have s2 := hsv60 2 (by decide)
      have s3 := hsv60 3 (by decide)
      simp only [Nat.reduceAdd] at s0 s1 s2 s3
      rcases hq with rfl | rfl | rfl | rfl <;>
        simp only [eval_mkAdd64, BitVec.ofInt_ofNat, BitVec.add_zero, h10, h11, h12, h13, s0, s1,
          s2, s3] <;>
        first
          | (rw [show Sym.eval ((twC (c + 1)).envAt k (gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data)) st'.data) (.var 38) = g 38 from hg38]; rfl)
          | (rw [show Sym.eval ((twC (c + 1)).envAt k (gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data)) st'.data) (.var 39) = g 39 from hg39]; rfl)
          | (rw [show Sym.eval ((twC (c + 1)).envAt k (gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data)) st'.data) (.var 41) = g 41 from hg41]; rfl)
          | (rw [show Sym.eval ((twC (c + 1)).envAt k (gOf (σnx c (leafAt lv 247)) ((twC c).envAt k g st.data)) st'.data) (.var 31) = g 31 from hg31]; rfl)
    · have hc25 : c < 25 := by unfold wordsN at hcw; omega
      have hsub : ∀ (r : Nat) (n : Nat), g r = BitVec.ofNat 64 n → 8 ≤ n → n < 2 ^ 64 →
          (Sym.bin .sub .W64 (.var r) (.lit 8)).eval ((twC c).envAt k g st.data) =
            BitVec.ofNat 64 (n - 8) := by
        intro r n hr h8 hn
        apply toNat_eq_ofNat
        show (BinOp.apply .sub .W64 (g r) (BitVec.ofNat 64 8)).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, hr, BitVec.toNat_ofNat]
        omega
      refine ⟨hm.df.trans hdf, by rw [hg 40 (by omega) (by omega)]; exact h40,
        fun i hi => by rw [hg _ (by omega) (by omega)]; exact hst i hi,
        G, ⟨hG, groupAt_of_low (fun j hj => hg j (by omega) (by omega)) hGA,
          bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
            rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega),
          by rw [hg 78 (by omega) (by omega)]; exact h78, fun i hi j hj => ?_⟩,
        hnext, ?_, ?_, ?_, ?_, ?_, by rw [hg 76 (by omega) (by omega)]; exact h76,
        by rw [hg 77 (by omega) (by omega)]; exact h77, fun j hj => ?_⟩
      · by_cases hic : i = c
        · subst hic
          simp only [gOf, sv_σnx_eq i _ hj]
          exact word_lane hpre hA hG hcw hwl h6x hl hc1 hj
        · rw [hg _ (by omega) (by omega), hl i hi j hj, laneAt_xorWords_ne _ _ _ _ _ hic]
      · apply toNat_eq_ofNat
        show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 71)).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, h71n, BitVec.toNat_ofNat]
        unfold wordsN at *
        omega
      · exact (hsub 72 _ h72 (by omega) (by omega)).trans (by congr 1)
      · exact (hsub 73 _ h73 (by omega) (by omega)).trans (by congr 1)
      · exact (hsub 74 _ h74 (by omega) (by omega)).trans (by congr 1)
      · exact (hsub 75 _ h75 (by omega) (by omega)).trans (by congr 1)
      · rw [hbase j hj, Nat.add_assoc (4 * lenN m0 * G + j * lenN m0)]
  · obtain ⟨hm, hcs, hpc⟩ := hh
    rw [hS8] at hm
    rw [hs8] at hpc
    obtain ⟨rest, hrest⟩ : ∃ rest, lf.conds = (loopCond, false) :: rest := by
      cases h : lf.conds with
      | nil => rw [h] at hc8; cases hc8
      | cons x rest => rw [h] at hc8; cases hc8; exact ⟨rest, rfl⟩
    rw [hrest] at hcs
    have h1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
        (g 71)) (BitVec.ofNat 64 0))) = false := hcs.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_false', beq_iff_eq] at h1
    have hlast : wordsN m0 = c + 1 := by
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_add, h71n, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl] at this
      omega
    have hww : writesWithin (leafAt lv 285) [(9, 0, 3136)] = true := by
      simp only [edgeOk2, Bool.and_eq_true] at he2
      exact he2.1.1.2
    have hso := hm.sameOutside_within hA.wf hww
    have hg : ∀ j, (j < 200 + 4 * c ∨ 200 + 4 * c + 4 ≤ j) →
        gOf (laneσ c (leafAt lv 285)) ((twC c).envAt k g st.data) j = g j := fun j h2 => by
      simp only [gOf, sv_laneσ_ne c _ h2]; rfl
    refine .done _ (.inr ⟨_, next_frame (A := twC c) (B := partC) (σ := laneσ c (leafAt lv 285))
      (P := TwP c m0) (P' := PartP m0) (S' := leafAt lv 285) hA hm hpc he2 (twC_rs c) rfl
      (twC_bounds c) (fun j hj => sv_laneσ_ne c _ (by omega)) (fun _ _ => rfl) rfl rfl
      (fresh2_none (by decide)) (fun q hq => by cases hq) ?_, hn.of_match hA.wf rfl hm,
      hg 30 (by omega)⟩)
    refine ⟨hm.df.trans hdf, by rw [hg 40 (by omega)]; exact h40,
      fun i hi => by rw [hg _ (by omega)]; exact hst i hi,
      G, hG, groupAt_of_low (fun j hj => hg j (by omega)) hGA,
      bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
        rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega),
      by rw [hg 78 (by omega)]; exact h78, fun i hi j hj => ?_⟩
    rw [hlast]
    by_cases hic : i = c
    · subst hic
      simp only [gOf, sv_laneσ_eq i _ hj]
      exact word_lane hpre hA hG hcw hwl h6x hl hc2 hj
    · rw [hg _ (by omega), hl i hi j hj, laneAt_xorWords_ne _ _ _ _ _ hic]


end

end

end ProverAsm.Keccak.X64.HashMany
