module

public import ProverAsm.Witness.X64.Tramp.Slice.Gather

/-!
# The slice's gather loop

From the gather loop's head (`141`) with R11 `0`, RDI the first row `D`, R10 the first row's lane
(`I + 200·D + o`, the inputs at `I`, `o` the lane's offset in an instance), the loop's 32 turns
(`turn_spec`) leave in the frame's 64 words from `RSP + 256` the rows: word `z` the lane of
instance `D + z` (`rowW`), `0` past the inputs' count `RBX`.

- `GatherOk`: the loop's start;
- `gather_spec`: the machine reaches the loop's end (`161`) with the rows in the frame, RSP, RBX,
  `gKept` and the direction flag kept, memory kept mapped and the same outside the frame's bytes
  `[256, 768)`.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Transpose (FrameRange)

@[expose] public section

/-- Row `z` of the gather from instance `D`: the word at `I + 200·(D + z) + o` of `d`, `0` past the
`b` instances. -/
def rowW (d : DataMem) (I : BitVec 64) (b D o z : Nat) : BitVec 64 :=
  if D + z < b then word d (I + BitVec.ofNat 64 (200 * (D + z) + o)) else 0

/-- **The gather loop's start**: R11 `0`, RDI `D`, RBX `b`, R10 the first row's lane; the frame and
the inputs (`b` instances of 200 bytes at `I`) data memory, not wrapping, apart. -/
structure GatherOk (m : MachineData) (I : BitVec 64) (b D o : Nat) : Prop where
  r11 : reg m .r11 = 0
  rdi : reg m .rdi = BitVec.ofNat 64 D
  rbx : (reg m .rbx).toNat = b
  r10 : reg m .r10 = I + BitVec.ofNat 64 (200 * D + o)
  D_lt : D < 2 ^ 32
  o_le : o ≤ 192
  frame : Mapped m.dmem (rspOf m) frameBytes
  frameNoWrap : NoWrap (rspOf m) frameBytes
  inputs : Mapped m.dmem I (200 * b)
  inputsNoWrap : NoWrap I (200 * b)
  apart : Apart I (200 * b) (rspOf m) frameBytes

/-- **The gather loop's end** from `m0`: the rows in the frame's 64 words from `256`; RSP, RBX,
`gKept` and the direction flag kept; memory kept mapped, the same outside the frame's bytes
`[256, 768)`. -/
def GatherPost [Host] (k : Nat) (m0 : MachineData) (I : BitVec 64) (b D o : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 161) ∧
    (∀ z < 64, word st.data.dmem (rspOf m0 + BitVec.ofNat 64 (256 + 8 * z)) = rowW m0.dmem I b D o z) ∧
    rspOf st.data = rspOf m0 ∧ reg st.data .rbx = reg m0 .rbx ∧
    (∀ r ∈ gKept, reg st.data r = reg m0 r) ∧ st.data.df = m0.df ∧
    Kept m0.dmem st.data.dmem ∧ SameOutside m0.dmem st.data.dmem (FrameRange (rspOf m0) 256 768)

/-- The loop's head after `i` turns from `m0`. -/
structure LoopInv (m0 : MachineData) (I : BitVec 64) (b D o : Nat) (i : Nat) (m : MachineData) :
    Prop where
  r11 : reg m .r11 = BitVec.ofNat 64 (16 * i)
  rdi : reg m .rdi = BitVec.ofNat 64 (D + 2 * i)
  r10 : reg m .r10 = I + BitVec.ofNat 64 (200 * (D + 2 * i) + o)
  rsp : rspOf m = rspOf m0
  rbx : reg m .rbx = reg m0 .rbx
  kept : ∀ r ∈ gKept, reg m r = reg m0 r
  df : m.df = m0.df
  rows : ∀ z < 2 * i, word m.dmem (rspOf m0 + BitVec.ofNat 64 (256 + 8 * z)) = rowW m0.dmem I b D o z
  mem : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (FrameRange (rspOf m0) 256 768)

end

public section

/-- `word` reads only its 8 bytes. -/
theorem word_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    word d' a = word d a := by
  unfold word
  rw [loadInt_congr h]

theorem toNat_add_ofNat' {a : BitVec 64} {x : Nat} (h : a.toNat + x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x).toNat = a.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt h]

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `p` is not in the `n` bytes from `a` when it is below `a` or past them, nothing wrapping. -/
theorem not_inRange {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64)
    (h : p.toNat < a.toNat ∨ a.toNat + n ≤ p.toNat) : ¬ InRange a n p := by
  simp only [InRange, BitVec.toNat_sub]
  have := p.isLt
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + p.toNat = (p.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem inRange_toNat {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) (h : InRange a n p) :
    a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n := by
  simp only [InRange, BitVec.toNat_sub] at h
  have := p.isLt
  by_cases hp : a.toNat ≤ p.toNat
  · rw [show 2 ^ 64 - a.toNat + p.toNat = (p.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

variable {m0 : MachineData} {I : BitVec 64} {b D o : Nat}

theorem gatherOk_inv0 (h : GatherOk m0 I b D o) : LoopInv m0 I b D o 0 m0 where
  r11 := by rw [h.r11]; rfl
  rdi := by simp [h.rdi]
  r10 := by simp [h.r10]
  rsp := rfl
  rbx := rfl
  kept _ _ := rfl
  df := rfl
  rows z hz := absurd hz (by omega)
  mem := Kept.refl _
  same := SameOutside.refl _ _

theorem gBase_eq {i : Nat} {m : MachineData} (hi : LoopInv m0 I b D o i m) :
    gBase m = rspOf m0 + BitVec.ofNat 64 (256 + 8 * (2 * i)) := by
  rw [gBase, hi.rsp, hi.r11, add_ofNat_add]
  congr 2; omega

/-- A byte of the inputs is outside the frame's bytes from `256`. -/
theorem input_out (h : GatherOk m0 I b D o) {j : Nat} (hj : j < 200 * b) :
    ¬ FrameRange (rspOf m0) 256 768 (I + BitVec.ofNat 64 j) := by
  have := h.apart; have := h.inputsNoWrap
  simp only [Apart, NoWrap, FrameRange, frameBytes] at *
  rw [toNat_add_ofNat' (by omega)]
  omega

/-- A row's word is the start's while the frame's bytes from `256` alone change. -/
theorem row_word (h : GatherOk m0 I b D o) {d : DataMem}
    (hs : SameOutside m0.dmem d (FrameRange (rspOf m0) 256 768)) {x : Nat} (hx : x + 8 ≤ 200 * b) :
    word d (I + BitVec.ofNat 64 x) = word m0.dmem (I + BitVec.ofNat 64 x) :=
  word_congr fun j hj ↦ by
    rw [add_ofNat_add]
    exact hs _ (input_out h (by omega))

/-- **The loop's head is a turn's start.** -/
theorem inv_turnOk (h : GatherOk m0 I b D o) {i : Nat} {m : MachineData}
    (hi : LoopInv m0 I b D o i m) (hi32 : i < 32) :
    TurnOk (if D + 2 * i + 1 < b then 208 else if D + 2 * i < b then 8 else 0) m := by
  have hD := h.D_lt
  have hrdi : (reg m .rdi).toNat = D + 2 * i := by rw [hi.rdi, toNat_ofNat_lt (by omega)]
  have hrbx : (reg m .rbx).toNat = b := by rw [hi.rbx, h.rbx]
  have hF := h.frameNoWrap
  have hI := h.inputsNoWrap
  have hap := h.apart
  have ho := h.o_le
  simp only [NoWrap, Apart, frameBytes] at hF hI hap
  have hgb : (gBase m).toNat = (rspOf m0).toNat + (256 + 8 * (2 * i)) := by
    rw [gBase_eq hi, toNat_add_ofNat' (by omega)]
  refine ⟨?_, by omega, fun j hj ↦ ?_, by simp only [NoWrap]; omega, fun hn ↦ ?_⟩
  · rw [hrdi, hrbx]
    unfold CaseOk
    split
    · omega
    · split <;> omega
  · rw [gBase_eq hi, add_ofNat_add]
    exact hi.mem _ (h.frame _ (by simp only [frameBytes]; omega))
  · generalize hN : (if D + 2 * i + 1 < b then 208 else if D + 2 * i < b then 8 else 0) = n at hn ⊢
    have hlen : D + 2 * i < b ∧ 200 * (D + 2 * i) + o + n ≤ 200 * b := by
      by_cases h1 : D + 2 * i + 1 < b
      · simp only [h1, ↓reduceIte] at hN; omega
      · by_cases h2 : D + 2 * i < b
        · simp only [h1, h2, ↓reduceIte] at hN; omega
        · simp only [h1, h2, ↓reduceIte] at hN; omega
    have hr10 : (reg m .r10).toNat = I.toNat + (200 * (D + 2 * i) + o) := by
      rw [hi.r10, toNat_add_ofNat' (by omega)]
    refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
    · rw [hi.r10, add_ofNat_add]
      exact hi.mem _ (h.inputs _ (by omega))
    · simp only [NoWrap]; omega
    · simp only [Apart]; omega

theorem ofNat_add_lit (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) :=
  (BitVec.ofNat_add x y).symm

/-- **After a turn**: the loop's head after one more turn, or its end after the 32nd. -/
theorem inv_next [Host] {k : Nat} (h : GatherOk m0 I b D o) {i : Nat} {m : MachineData}
    (hi : LoopInv m0 I b D o i m) (hi32 : i < 32) {st : MachineState} (hst : TurnPost k m st) :
    (st.pc = Host.addrOf (k + 141) ∧ i + 1 < 32 ∧ LoopInv m0 I b D o (i + 1) st.data) ∨
      (st.pc = Host.addrOf (k + 161) ∧ i + 1 = 32 ∧ GatherPost k m0 I b D o st) := by
  obtain ⟨hpc, hw0, hw1, hrdi, hr11, hr10, hrsp, hrbx, hkept, hdf, hkm, hsame⟩ := hst
  have hD := h.D_lt
  have hF := h.frameNoWrap
  have ho := h.o_le
  simp only [NoWrap, frameBytes] at hF
  have hd : (reg m .rdi).toNat = D + 2 * i := by rw [hi.rdi, toNat_ofNat_lt (by omega)]
  have hb : (reg m .rbx).toNat = b := by rw [hi.rbx, h.rbx]
  rw [hd, hb] at hw0 hw1
  have hgb : (gBase m).toNat = (rspOf m0).toNat + (256 + 8 * (2 * i)) := by
    rw [gBase_eq hi, toNat_add_ofNat' (by omega)]
  have hend : (reg m .r11 + 16#64 = 512#64) ↔ i + 1 = 32 := by
    rw [hi.r11, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add_lit]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat_lt (by omega)] at this
      simp at this; omega
    · intro e
      congr 1; omega
  -- the rows after the turn
  have hrows : ∀ z < 2 * (i + 1),
      word st.data.dmem (rspOf m0 + BitVec.ofNat 64 (256 + 8 * z)) = rowW m0.dmem I b D o z := by
    intro z hz
    rcases (by omega : z < 2 * i ∨ z = 2 * i ∨ z = 2 * i + 1) with hz | rfl | rfl
    · rw [← hi.rows z hz]
      refine word_congr fun j hj ↦ hsame _ (not_inRange (by omega) (.inl ?_))
      rw [add_ofNat_add, toNat_add_ofNat' (by omega), hgb]
      omega
    · rw [← gBase_eq hi, hw0, rowW]
      split
      · rw [hi.r10]; exact row_word h hi.same (by omega)
      · rfl
    · rw [show 256 + 8 * (2 * i + 1) = 256 + 8 * (2 * i) + 8 by omega, ← add_ofNat_add,
        ← gBase_eq hi, show BitVec.ofNat 64 8 = 8#64 from rfl, hw1, rowW,
        show D + (2 * i + 1) = D + 2 * i + 1 by omega]
      split
      · rw [hi.r10, show (200#64 : BitVec 64) = BitVec.ofNat 64 200 from rfl, add_ofNat_add,
          show 200 * (D + 2 * i + 1) + o = 200 * (D + 2 * i) + o + 200 by omega]
        exact row_word h hi.same (by omega)
      · rfl
  have hmem := hi.mem.trans hkm
  have hsm : SameOutside m0.dmem st.data.dmem (FrameRange (rspOf m0) 256 768) :=
    (hi.same.trans hsame).mono fun p hp ↦ by
      rcases hp with hp | hp
      · exact hp
      · have := inRange_toNat (by omega) hp
        simp only [FrameRange]; omega
  rcases hpc with ⟨hpc, hne⟩ | ⟨hpc, he⟩
  · have hlt : i + 1 < 32 := by
      have := mt hend.mpr hne; omega
    refine .inl ⟨hpc, hlt, ⟨?_, ?_, ?_, hrsp.trans hi.rsp, hrbx.trans hi.rbx,
      fun r hr ↦ (hkept r hr).trans (hi.kept r hr), hdf.trans hi.df, hrows, hmem, hsm⟩⟩
    · rw [hr11, hi.r11, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add_lit]
      congr 1; try omega
    · rw [hrdi, hi.rdi, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ofNat_add_lit]
      congr 1; try omega
    · rw [hr10, hi.r10, show (400#64 : BitVec 64) = BitVec.ofNat 64 400 from rfl, add_ofNat_add]
      congr 2; try omega
  · have he' := hend.mp he
    refine .inr ⟨hpc, he', hpc, fun z hz ↦ hrows z (by omega), hrsp.trans hi.rsp,
      hrbx.trans hi.rbx, fun r hr ↦ (hkept r hr).trans (hi.kept r hr), hdf.trans hi.df, hmem, hsm⟩

/-- The loop from the head after `i` turns, `j` turns before the last. -/
theorem gather_loop [Host] {k : Nat} (hp : Placed runCode k) (h : GatherOk m0 I b D o) :
    ∀ j i m, i + j = 31 → LoopInv m0 I b D o i m →
      Eventually (step1 Host.exe) (GatherPost k m0 I b D o) ⟨m, Host.addrOf (k + 141)⟩ := by
  intro j
  induction j with
  | zero =>
    intro i m hij hi
    refine (turn_spec hp (inv_turnOk h hi (by omega))).bind fun st hst ↦ ?_
    rcases inv_next h hi (by omega) hst with ⟨-, hlt, -⟩ | ⟨-, -, hpost⟩
    · omega
    · exact .done _ hpost
  | succ j ih =>
    intro i m hij hi
    refine (turn_spec hp (inv_turnOk h hi (by omega))).bind fun st hst ↦ ?_
    rcases inv_next h hi (by omega) hst with ⟨hpc, -, hi'⟩ | ⟨-, he, -⟩
    · obtain ⟨d, pc⟩ := st
      simp only at hpc
      subst hpc
      exact ih (i + 1) d (by omega) hi'
    · omega

/-- **The gather loop**: from its head with `GatherOk`, the machine reaches its end with the rows in
the frame (`GatherPost`). -/
theorem gather_spec [Host] {k : Nat} (hp : Placed runCode k) (h : GatherOk m0 I b D o) :
    Eventually (step1 Host.exe) (GatherPost k m0 I b D o) ⟨m0, Host.addrOf (k + 141)⟩ :=
  gather_loop hp h 31 0 m0 rfl (gatherOk_inv0 h)

end

end ProverAsm.Witness.X64.Tramp.Slice
