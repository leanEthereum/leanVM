module

public import X86.Pilot.NC18Leaves

/-!
# `build_leaves`' pool task: the model and the contract

The task of `build_leaves`' `map_collect(len.next_multiple_of(BLOCK) / 8, |k| ..)`
(`crates/stable_prover/lean_vm_core/src/leaf.rs`) over its range `lo..hi`: row `k` is `f.leaves(cols, 8k - f.offset)`
for `f = at(8k)` when `f.size ≥ 8`, else leaf `e` is `at(z).leaves(cols, z - offset)[0]` for `z = 8k + e < len` and
`ONE` past `len`; `at(i)` is `formulas[partition_point(|f| f.offset <= i) - 1]`, the partition point as `core` runs
it (`hs`: halve the range, keep the upper half when its first element's offset is at most `i`, then step past the last
such element). The row's eight leaves go to `out[k]`.

Layout (LTO's): the closure holds `&at` (whose word is the formulas' `Vec` header), the columns (ptr, len), `&len`
and the output's base; a `Formula` is 64 bytes (its terms at 8 and 16, `offset` at 24, `size` at 32, `rows` at 40,
`constant` at 48). `leaves` is called with RSP 352 below the entry's, its output 312 below it (`vm`).
-/

namespace X86.Pilot.NC18Model

open X86.Sym

@[expose] public section

/-! ## `partition_point` as `core` runs it -/

/-- The halving loop from `base` over `size` elements, `off` the offsets. -/
def hs (off : Nat → Nat) (i : Nat) : (fuel base size : Nat) → Nat
  | 0, base, _ => base
  | fuel + 1, base, size =>
    if size ≤ 1 then base else hs off i fuel (if i < off (base + size / 2) then base else base + size / 2)
      (size - size / 2)

/-- `partition_point(|f| f.offset <= i) - 1` over `n` formulas. -/
def atF (off : Nat → Nat) (n i : Nat) : Nat :=
  let b := hs off i n 0 n
  b + (if off b ≤ i then 1 else 0) - 1

theorem hs_lt (off : Nat → Nat) (i : Nat) : ∀ fuel base size, 0 < size → base + size ≤ fuel + base + 1 →
    hs off i fuel base size < base + size
  | 0, base, size, h0, _ => by simp only [hs]; omega
  | fuel + 1, base, size, h0, hf => by
    simp only [hs]
    split
    · omega
    · split
      · have := hs_lt off i fuel base (size - size / 2) (by omega) (by omega)
        omega
      · have := hs_lt off i fuel (base + size / 2) (size - size / 2) (by omega) (by omega)
        omega

/-- The base moves only onto an element whose offset is at most `i`. -/
theorem hs_le (off : Nat → Nat) (i : Nat) : ∀ fuel base size, (base = 0 ∨ off base ≤ i) →
    hs off i fuel base size = 0 ∨ off (hs off i fuel base size) ≤ i
  | 0, base, _, h => by simpa only [hs] using h
  | fuel + 1, base, size, h => by
    simp only [hs]
    split
    · exact h
    · split
      · exact hs_le off i fuel base _ h
      · exact hs_le off i fuel _ _ (.inr (by omega))

theorem atF_lt {off : Nat → Nat} {n : Nat} (hn : 0 < n) (i : Nat) : atF off n i < n := by
  unfold atF
  have := hs_lt off i n 0 n hn (by omega)
  simp only
  split <;> omega

/-- With the first offset zero, `at(i)`'s offset is at most `i`. -/
theorem atF_off {off : Nat → Nat} (h0 : off 0 = 0) (n i : Nat) : off (atF off n i) ≤ i := by
  unfold atF
  rcases hs_le off i n 0 n (.inl rfl) with h | h
  · simp only [h, h0, Nat.zero_le, ↓reduceIte, Nat.zero_add, Nat.sub_self]
  · simp only [h, ↓reduceIte, Nat.add_sub_cancel]

/-! ## The task in memory -/

def cloP (m : MachineData) : BitVec 64 := reg m .rdi
def loN (m : MachineData) : Nat := (reg m .rsi).toNat
def hiN (m : MachineData) : Nat := (reg m .rdx).toNat
/-- The closure's word at `o`. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (cloP m + BitVec.ofNat 64 o)
/-- `at`'s word: the formulas' header; the formulas and their count. -/
def atP (m : MachineData) : BitVec 64 := cw m 0
def hdrP (m : MachineData) : BitVec 64 := word m.dmem (atP m)
def fsP (m : MachineData) : BitVec 64 := word m.dmem (hdrP m + BitVec.ofNat 64 8)
def nF (m : MachineData) : Nat := (word m.dmem (hdrP m + BitVec.ofNat 64 16)).toNat
def colsW (m : MachineData) : BitVec 64 := cw m 8
def ncolsW (m : MachineData) : BitVec 64 := cw m 16
def lenP (m : MachineData) : BitVec 64 := cw m 24
def lenN (m : MachineData) : Nat := (word m.dmem (lenP m)).toNat
def outB (m : MachineData) : BitVec 64 := cw m 32

/-- Formula `f`, its offset and size. -/
def fA (m : MachineData) (f : Nat) : BitVec 64 := fsP m + BitVec.ofNat 64 (64 * f)
def off (m : MachineData) (f : Nat) : Nat := (word m.dmem (fA m f + BitVec.ofNat 64 24)).toNat
def size (m : MachineData) (f : Nat) : Nat := (word m.dmem (fA m f + BitVec.ofNat 64 32)).toNat

/-- `at(i)` and the row in it. -/
def fi (m : MachineData) (i : Nat) : Nat := atF (off m) (nF m) i
def zOf (m : MachineData) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (i - off m (fi m i))

/-- The stack: the return address and the 1456 bytes below it (`leaves`' frames, its return address, the task's). -/
def K (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1456

/-- `m` with the registers `rs` set, the first entry for a register winning (`DropCall.setRegs`). -/
def setRegs (m : MachineData) : List (Reg64 × BitVec 64) → MachineData
  | [] => m
  | p :: rs => { setRegs m rs with regs := (setRegs m rs).regs.set64 p.1 p.2 }

theorem setRegs_dmem (m : MachineData) : ∀ rs, (setRegs m rs).dmem = m.dmem
  | [] => rfl
  | _ :: rs => setRegs_dmem m rs

theorem setRegs_df (m : MachineData) : ∀ rs, (setRegs m rs).df = m.df
  | [] => rfl
  | _ :: rs => setRegs_df m rs

theorem reg_setRegs (m : MachineData) (r : Reg64) :
    ∀ rs, reg (setRegs m rs) r = ((rs.find? fun p => decide (p.1 = r)).map Prod.snd).getD (reg m r)
  | [] => rfl
  | p :: rs => by
    show (Reg64s.set64 (setRegs m rs).regs p.1 p.2).get64 r = _
    by_cases h : p.1 = r
    · subst h
      rw [get64_set64_self]
      simp
    · rw [get64_set64_ne _ _ h]
      simp only [List.find?_cons, h, decide_false]
      exact reg_setRegs m r rs

/-- The machine `leaves` starts from for formula `f` at row `z`: `m`'s memory, the call's registers. -/
def vm (m : MachineData) (f : Nat) (z : BitVec 64) : MachineData :=
  setRegs m [(.rdi, rspOf m - BitVec.ofNat 64 312), (.rsi, fA m f), (.rdx, colsW m), (.rcx, ncolsW m), (.r8, z),
    (.rsp, rspOf m - BitVec.ofNat 64 352)]

section
variable [XHostV]

/-- **Leaf `e`'s coefficient `c` of row `k`**, the Rust's value. -/
def rowW (m : MachineData) (k e c : Nat) : BitVec 64 :=
  if 8 ≤ size m (fi m (8 * k)) then LeavesModel.leafW (vm m (fi m (8 * k)) (zOf m (8 * k))) e c
  else if 8 * k + e < lenN m then LeavesModel.leafW (vm m (fi m (8 * k + e)) (zOf m (8 * k + e))) 0 c
  else LeavesModel.oneW c

/-- The range's rows. -/
def outR (m : MachineData) : BitVec 64 := outB m + BitVec.ofNat 64 (128 * loN m)
def outN (m : MachineData) : Nat := 128 * (hiN m - loN m)

/-- What a point of the task may have changed: the stack, the range's rows. -/
def X (m : MachineData) (q : BitVec 64) : Prop := InRange (K m) 1464 q ∨ InRange (outR m) (outN m) q

/-- The precondition: the stack data memory, not wrapping, aligned as at a call, DF clear; the closure, `at`'s word,
the formulas' header and array and `len` data memory, not wrapping, apart from the stack and the rows; the rows data
memory, not wrapping, apart from the stack; `at`'s word, the header and `len` pairwise apart; at least one formula,
the first at offset zero; the rows' first leaf index
below `2 ^ 60`; `leaves`' precondition for every formula at every row from `m`'s memory (`vm`), what it reads missing
the stack and the rows. -/
structure Pre (m : MachineData) : Prop where
  kLo : 1456 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (K m) 1464
  kNw : NoWrap (K m) 1464
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  cMap : Mapped m.dmem (cloP m) 40
  cNw : NoWrap (cloP m) 40
  aMap : Mapped m.dmem (atP m) 8
  aNw : NoWrap (atP m) 8
  hMap : Mapped m.dmem (hdrP m) 24
  hNw : NoWrap (hdrP m) 24
  fMap : Mapped m.dmem (fsP m) (64 * nF m)
  fNw : NoWrap (fsP m) (64 * nF m)
  lMap : Mapped m.dmem (lenP m) 8
  lNw : NoWrap (lenP m) 8
  oMap : Mapped m.dmem (outR m) (outN m)
  oNw : NoWrap (outR m) (outN m)
  oK : Apart (outR m) (outN m) (K m) 1464
  /-- What the task reads, apart from the stack and the rows. -/
  rd : ∀ a ∈ [(cloP m, 40), (atP m, 8), (hdrP m, 24), (fsP m, 64 * nF m), (lenP m, 8)],
    Apart a.1 a.2 (K m) 1464 ∧ Apart a.1 a.2 (outR m) (outN m)
  sep : [(atP m, 8), (hdrP m, 24), (lenP m, 8)].Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  nPos : 0 < nF m
  off0 : off m 0 = 0
  hiLt : 8 * hiN m + 8 < 2 ^ 60
  lv : ∀ f < nF m, ∀ z, LeavesModel.Pre (vm m f z) ∧ NC18Leaves.Avoid (vm m f z) (X m)

/-- The postcondition: row `k` of the range holds its eight leaves; every byte outside the rows and the stack below
the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ k, loN m ≤ k → k < hiN m → ∀ e < 8, ∀ c < 2,
    word m'.dmem (outB m + BitVec.ofNat 64 (128 * k + 16 * e + 8 * c)) = rowW m k e c) ∧
  SameOutside m.dmem m'.dmem (fun q => InRange (outR m) (outN m) q ∨ InRange (K m) 1456 q) ∧ Saved m m'

end

end

end X86.Pilot.NC18Model
