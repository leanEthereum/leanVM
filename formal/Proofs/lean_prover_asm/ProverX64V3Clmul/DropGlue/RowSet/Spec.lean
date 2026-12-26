module

public import ProverX64V3Clmul.DropGlue.RowSet.Exec
public import ProverX64V3Clmul.DropGlue.Contract
public import ProverAsm.Heavy

/-!
# `drop_glue::<RowSet>` meets `RowSetDropSpec` (x86-64)

The drop frees, in order, the addresses `rowSetFree` lists: each `Rows`' chunks' buffers, then its
chunks' `Vec`'s buffer. The caller names the blocks `bl` at those addresses, so the run's blocks
given back are always a prefix of `bl`, `bl.take n` after the first `n` addresses (`take_next`).
What the drop reads of a row's chunks lies in the row's chunks' buffer (`hdr_blk`, from
`RowSetOk`), which the drop frees after them.

`Shim.Drop.Run` proves the frame, the calls of `free` and the end; this module adds the registers
the run keeps (`Inv`), the chunks' loop (`loop_spec`), a row's chunks (`chunks_spec`), the end of
rows `0` to `4` (`outer_spec`), rows `1` to `4` (`rows_spec`) and row `5`'s end (`end_spec`), and
assembles `rowSetDrop_spec`.
-/

namespace ProverX64V3Clmul.DropGlue.RowSet

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.Execute.TraceRowSetRowSet (entryLabel)

/-! ## The addresses in the order the drop frees them -/

@[expose] public section

/-- The lists `f 0` to `f (i - 1)`, in order. -/
def upToL {α : Type} (f : Nat → List α) (i : Nat) : List α := (List.range i).flatMap f

/-- Row `j` of the `RowSet` at `T`. -/
abbrev ra (T : BitVec 64) (j : Nat) : BitVec 64 := T + BitVec.ofNat 64 (32 * j)

/-- Chunk `i`'s `Vec`, in the chunks' buffer of the `Rows` at `a`. -/
abbrev hdr (d : DataMem) (a : BitVec 64) (i : Nat) : BitVec 64 := ptrOf d a 1 + BitVec.ofNat 64 (24 * i)

/-- The buffers of the first `i` chunks of the `Rows` at `a`. -/
def chunksL (d : DataMem) (a : BitVec 64) (i : Nat) : List (BitVec 64) :=
  upToL (fun i ↦ vecFree d (hdr d a i)) i

/-- The addresses the first `j` rows free. -/
def rowsL (d : DataMem) (T : BitVec 64) (j : Nat) : List (BitVec 64) :=
  upToL (fun j ↦ vecVecFree d (ra T j)) j

/-- What the drop needs of the blocks `bl` it frees from the `RowSet` at RDI: at `rowSetFree`'s
addresses, none empty, each row within its capacity, what it reads in them inside one. -/
structure BlOk [Kraken.Labels] (m0 : MachineData) (bl : List Blk) : Prop where
  addrs : bl.map (·.1) = rowSetFree m0.dmem (reg m0 .rdi)
  ok : RowSetOk m0.dmem (reg m0 .rdi)
  pos : ∀ b ∈ bl, 0 < b.2
  reads : ∀ r ∈ rowSetReads m0.dmem (reg m0 .rdi), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2

end

public section

theorem upToL_zero {α : Type} (f : Nat → List α) : upToL f 0 = [] := rfl

theorem upToL_succ {α : Type} (f : Nat → List α) (i : Nat) : upToL f (i + 1) = upToL f i ++ f i := by
  simp [upToL, List.range_succ, List.flatMap_append]

theorem upToL_prefix {α : Type} (f : Nat → List α) {i j : Nat} (h : i ≤ j) : upToL f i <+: upToL f j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => rw [upToL_succ]; exact ih.trans (List.prefix_append _ _)

theorem rowSetFree_eq (d : DataMem) (T : BitVec 64) : rowSetFree d T = rowsL d T 6 := rfl

theorem rowsL_succ (d : DataMem) (T : BitVec 64) (j : Nat) :
    rowsL d T (j + 1) = rowsL d T j ++ chunksL d (ra T j) (fieldOf d (ra T j) 2) ++ vecFree d (ra T j) := by
  rw [rowsL, upToL_succ, List.append_assoc]
  rfl

theorem chunksL_succ (d : DataMem) (a : BitVec 64) (i : Nat) :
    chunksL d a (i + 1) = chunksL d a i ++ vecFree d (hdr d a i) :=
  upToL_succ _ i

theorem vecFree_zero {d : DataMem} {a : BitVec 64} (h : fieldOf d a 0 = 0) : vecFree d a = [] := by
  simp [vecFree, h]

theorem vecFree_ne {d : DataMem} {a : BitVec 64} (h : fieldOf d a 0 ≠ 0) : vecFree d a = [ptrOf d a 1] := by
  simp [vecFree, h]

/-- Row `j`'s field `k`, a word of the `RowSet`. -/
theorem fieldOf_ra (d : DataMem) (T : BitVec 64) (j k : Nat) :
    fieldOf d (ra T j) k = wordOf d (T + BitVec.ofNat 64 (32 * j + 8 * k)) 8 := by
  rw [fieldOf, ra, add_add_ofNat]

theorem wordOf_lt8 (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append]
  have h : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  omega

/-- **The next block**: the addresses freed so far `pre`, then `x`, a prefix of `bl`'s: `x`'s block
`b` follows the blocks of `pre`. -/
theorem take_next {bl : List Blk} {A pre : List (BitVec 64)} {x : BitVec 64} (hA : bl.map (·.1) = A)
    (h : pre ++ [x] <+: A) :
    ∃ b r, bl.take pre.length ++ b :: r = bl ∧ b.1 = x ∧
      bl.take (pre ++ [x]).length = bl.take pre.length ++ [b] := by
  obtain ⟨t, ht⟩ := h
  have hl : bl.length = A.length := by rw [← hA, List.length_map]
  have hn : pre.length < bl.length := by
    rw [hl, ← ht]
    simp
  refine ⟨bl[pre.length], bl.drop (pre.length + 1), ?_, ?_, ?_⟩
  · rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
  · have h1 := congrArg (·[pre.length]?) hA
    simp only [List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some, ← ht] at h1
    simpa using h1
  · rw [List.length_append, List.length_singleton, List.take_add_one, List.getElem?_eq_getElem hn]
    rfl

/-- **`RowSetOk` is satisfiable**: it holds of the empty `RowSet` (`RowSet::new()`, every word `0`),
here memory reading `0` everywhere. -/
theorem rowSetOk_empty (a : BitVec 64) : RowSetOk (∅ : DataMem) a := by
  intro j _
  simp [VecOk, fieldOf, wordOf]

/-- All the blocks. -/
theorem take_all {bl : List Blk} {A : List (BitVec 64)} (hA : bl.map (·.1) = A) : bl.take A.length = bl := by
  rw [← hA, List.length_map]
  exact List.take_of_length_le (Nat.le_refl _)

/-- A block of `bl` after its first `n` is in none of `bl.take m`, `m ≤ n`. -/
theorem not_mem_take {bl : List Blk} (hn : bl.Nodup) {n m : Nat} (hm : m ≤ n) {b : Blk} {r : List Blk}
    (h : bl.take n ++ b :: r = bl) : b ∉ bl.take m := by
  intro hb
  have hb' : b ∈ bl.take n := by
    rw [show m = min m n by omega, ← List.take_take] at hb
    exact List.mem_of_mem_take hb
  exact notin_of_pfx (d := bl.take n) (r := b :: r) ⟨[], by rw [List.append_nil, h]⟩ hn List.mem_cons_self hb'

end

/-! ## Bytes and tests -/

public section

/-- Digit `i` of a little-endian sum of digits below `256`. -/
private theorem digit_sum (f : Nat → Nat) (hf : ∀ j, f j < 256) : ∀ n, ∀ i < n,
    ((List.range n).map fun j ↦ f j * 256 ^ j).sum / 256 ^ i % 256 = f i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    have hlt : ∀ n, ((List.range n).map fun j ↦ f j * 256 ^ j).sum < 256 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, Nat.pow_succ]
        have h1 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
        generalize 256 ^ n = X at *
        generalize f n * X = Y at *
        omega
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hin : i = n
    · subst hin
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)),
        Nat.div_eq_of_lt (hlt i), Nat.zero_add, Nat.mod_eq_of_lt (hf i)]
    · have hi' : i < n := by omega
      have hp : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have hq : f n * 256 ^ n = 256 ^ i * (256 * (256 ^ e * f n)) := by
        rw [hp, he, Nat.pow_succ, Nat.mul_comm (256 ^ e) 256, Nat.mul_comm (f n), Nat.mul_assoc, Nat.mul_assoc 256]
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (n := i) (by decide : 0 < 256)), Nat.add_mul_mod_self_left]
      exact digit_sum f hf n i hi'

/-- The bytes of an 8-byte word `x`. -/
theorem bytes_of_wordAt {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  intro i hi
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  have hw := h.2
  unfold wordOf at hw
  have hd := digit_sum (fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat)
    (fun _ ↦ UInt8.toNat_lt _) 8 i hi
  rw [hw, hb] at hd
  simp only [Option.getD_some] at hd
  rw [hb, Sym.byteOf, Option.some.injEq]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', Nat.pow_mul, ← hd]

/-- A test of a word against zero, by `testq`. -/
theorem tz_eval [Kraken.Labels] {env : Env} {o w : Nat} (hl : env.load 1 o 8 = BitVec.ofNat 64 w) (hw : w < 2 ^ 64) :
    (tz o).eval env = decide (w = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, hl, BitVec.and_self]
  by_cases h : w = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 w ≠ BitVec.ofNat 64 0 := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
      simpa using this)
    rw [decide_eq_false h]
    exact beq_false_of_ne this

/-- A test of a word against zero, by `cmpq $0`. -/
theorem cz_eval [Kraken.Labels] {env : Env} {o w : Nat} (hl : env.load 1 o 8 = BitVec.ofNat 64 w) (hw : w < 2 ^ 64) :
    (cz o).eval env = decide (w = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl]
  by_cases h : w = 0
  · subst h; rfl
  · have : BitVec.ofNat 64 w ≠ BitVec.ofNat 64 0 := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
      simpa using this)
    rw [decide_eq_false h]
    exact beq_false_of_ne this

theorem sl_len {a n : Nat} (h : a + n ≤ rsCode.length) : (sl a n).length = n := by
  simp only [sl, List.length_take, List.length_drop]
  omega

theorem sl_in [Host] {k a n : Nat} (hp : Placed rsCode k) (h : a + n ≤ rsCode.length) (hn : 0 < n) :
    (sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sl a n).IsInfixAt rsCode a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData} {bl : List Blk}

/-- The `RowSet`'s region, the drop's one object. -/
abbrev tObj (m0 : MachineData) : List Blk := [(reg m0 .rdi, 184)]

/-- The environment of the `RowSet`'s blocks: the frame, the `RowSet` and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (reg m0 .rdi, 184), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- The environment of a chunk's `Vec` at `c`. -/
abbrev lEnv (m0 m : MachineData) (c ret : BitVec 64) : Env := Env.ofMachine m [frm tF m0, (c, 24)] (fun _ ↦ 0) ret

/-- The environment of the frame alone. -/
abbrev nEnv (m0 m : MachineData) : Env := Env.ofMachine m [frm tF m0] (fun _ ↦ 0) 0

/-- Row `j`'s chunks' buffer. -/
abbrev cpJ (m0 : MachineData) (j : Nat) : BitVec 64 := ptrOf m0.dmem (ra (reg m0 .rdi) j) 1

/-- Row `j`'s number of chunks. -/
abbrev ncJ (m0 : MachineData) (j : Nat) : Nat := fieldOf m0.dmem (ra (reg m0 .rdi) j) 2

/-- The number of blocks given back before row `j`'s chunk `i`. -/
abbrev nAt (m0 : MachineData) (j i : Nat) : Nat :=
  (rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) i).length

/-- The number of blocks given back before row `j`. -/
abbrev nRow (m0 : MachineData) (j : Nat) : Nat := (rowsL m0.dmem (reg m0 .rdi) j).length

/-- **The run's invariant**: `Tail` with the first `n` blocks given back, the `RowSet` in RBX, RBP
kept. -/
structure Inv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (n : Nat)
    (st : MachineState) : Prop where
  tail : Tail tF rt S σ bl m0 mp (bl.take n) st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

section
variable (V : Pre tF rt S σ (tObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
include V

omit V [Host] in
theorem tObj_mem : (reg m0 .rdi, 184) ∈ tObj m0 := List.mem_singleton_self _

theorem tWithin {o n : Nat} (h : o + n ≤ 184) (hn : 0 < n) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) 184 :=
  within_add (V.obj _ tObj_mem).2.1 h hn

theorem got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

/-- The `RowSet`'s environment is well formed. -/
theorem tEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) (ret : BitVec 64) :
    (tEnv m0 m ret).WF := by
  have hW : Within (reg m0 .rdi) 184 (reg m0 .rdi) 184 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := V.area_obj (st := ⟨m, 0⟩) hk tObj_mem hW (by decide)
  have hg := V.area_got (st := ⟨m, 0⟩) hk
  refine wf_of_list (fun x hx ↦ ?_)
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ho.1
    · exact hg.1
  · rcases List.mem_cons.mp he with rfl | he
    · exact ho.2
    · rw [List.mem_singleton] at he
      subst he
      exact hg.2
  · rw [List.mem_singleton] at he
    subst he
    exact V.apart_og tObj_mem hW (by simp)

/-- A chunk's environment is well formed. -/
theorem lEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) {b : Blk} (hb : b ∈ bl)
    (hbd : b ∉ d) {c : BitVec 64} (hc : Within c 24 b.1 b.2) (ret : BitVec 64) :
    (lEnv m0 m c ret).WF := by
  have ha := V.area_blk (st := ⟨m, 0⟩) hk hb hbd hc (by decide)
  refine wf_of_list (fun x hx ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ha.1
  · rw [List.mem_singleton] at he
    subst he
    exact ha.2

/-- The frame's environment is well formed. -/
theorem nEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) : (nEnv m0 m).WF :=
  wf_of_list (fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩)
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

/-- **The block that holds what row `j`'s drop reads**, when it has chunks: its chunks' buffer
`bo`, the block after the row's chunks', in none of the blocks given back before. -/
theorem hdr_blk (hB : BlOk m0 bl) {j : Nat} (hj : j < 6) (hnc : 0 < ncJ m0 j) :
    ∃ bo r, bl.take (nAt m0 j (ncJ m0 j)) ++ bo :: r = bl ∧ bo.1 = cpJ m0 j ∧
      Within (cpJ m0 j) (24 * ncJ m0 j) bo.1 bo.2 ∧ ∀ i ≤ ncJ m0 j, bo ∉ bl.take (nAt m0 j i) := by
  have hcap : fieldOf m0.dmem (ra (reg m0 .rdi) j) 0 ≠ 0 := by
    have h : fieldOf m0.dmem (ra (reg m0 .rdi) j) 2 ≤ fieldOf m0.dmem (ra (reg m0 .rdi) j) 0 := hB.ok j hj
    have hn : 0 < fieldOf m0.dmem (ra (reg m0 .rdi) j) 2 := hnc
    omega
  have hpfx : rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++ [cpJ m0 j] <+:
      rowSetFree m0.dmem (reg m0 .rdi) := by
    rw [← vecFree_ne hcap, ← rowsL_succ, rowSetFree_eq]
    exact upToL_prefix _ (by omega)
  obtain ⟨bo, r, he, h1, -⟩ := take_next hB.addrs hpfx
  -- The block the reads lie in is `bo`: both live and contain the buffer's first byte.
  have hmem : (cpJ m0 j, 24 * ncJ m0 j) ∈ rowSetReads m0.dmem (reg m0 .rdi) :=
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by
      have hne : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (32 * j)) 2 ≠ 0 := Nat.pos_iff_ne_zero.mp hnc
      simp only [vecVecReads, hne, ↓reduceIte]
      exact List.mem_singleton_self _⟩
  obtain ⟨b, hb, hW⟩ := hB.reads _ hmem
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hbb : b = bo := by
    by_contra hne
    have hap := apart_of_pairwise V.pre.2.2.1.2.1 (V.live b hb) (V.live bo hbo) hne
    have := hB.pos bo hbo
    unfold Within at hW
    unfold Apart at hap
    dsimp only at hW
    rw [h1] at hap
    omega
  subst hbb
  refine ⟨b, r, he, h1, hW, fun i hi ↦ not_mem_take V.nodup ?_ he⟩
  have h := (show chunksL m0.dmem (ra (reg m0 .rdi) j) i <+: chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) from
    upToL_prefix _ hi).length_le
  simp only [nAt, List.length_append]
  omega

omit V in
theorem match_t {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 .rbx = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv m0 m ret) tS m := by
  have hm := match_ofMachine (m := m) (regions := [frm tF m0, (reg m0 .rdi, 184), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [56, 184, 8])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using hg i hi

omit V in
theorem match_l {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) {c ret : BitVec 64}
    (h12 : m.regs.get64 .r12 = c + BitVec.ofInt 64 8) (h13 : m.regs.get64 .r13 = (Kraken.label! "free").toBitVec) :
    Match (lEnv m0 m c ret) lS m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, h12, h13, trivial⟩ trivial trivial trivial

omit V in
theorem match_n {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) : Match (nEnv m0 m) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

section
variable {n : Nat} {st : MachineState}

include P in
/-- The GOT slot of `free` at a state of the run. -/
theorem Inv.got (I : Inv rt S σ bl m0 mp n st) : ∀ i < 8, st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (I.tail.get_got V P hi).trans ((got0 V) i hi)

include P in
theorem Inv.match_t (I : Inv rt S σ bl m0 mp n st) (ret : BitVec 64) : Match (tEnv m0 st.data ret) tS st.data :=
  ProverX64V3Clmul.DropGlue.RowSet.match_t I.tail.rsp I.rbx (I.got V P) ret

include P in
/-- A word of the `RowSet` at a state of the run: its entry value. -/
theorem Inv.tload (I : Inv rt S σ bl m0 mp n st) {o : Nat} (ho : o + 8 ≤ 184) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) := by
  have hW := (tWithin V) ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P tObj_mem hW⟩
  exact (V.area_obj (I.tail.kept P) tObj_mem hW (by decide)).1.1

include P in
/-- Row `j`'s field `f` at a state of the run. -/
theorem Inv.rload (I : Inv rt S σ bl m0 mp n st) {j f : Nat} (hj : 32 * j + 8 * f + 8 ≤ 184) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 (32 * j + 8 * f) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (ra (reg m0 .rdi) j) f) := by
  rw [I.tload V P hj ret, fieldOf_ra]

include P in
/-- A word of a block not given back at a state of the run: its entry value. -/
theorem Inv.lload (I : Inv rt S σ bl m0 mp n st) {b : Blk} (hb : b ∈ bl) (hbd : b ∉ bl.take n)
    {c : BitVec 64} (hc : Within c 24 b.1 b.2) {o : Nat} (ho : o + 8 ≤ 24) (ret : BitVec 64) :
    (lEnv m0 st.data c ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (c + BitVec.ofNat 64 o) 8) := by
  have hb2 := (V.blk hb).2.2
  have hW : Within (c + BitVec.ofNat 64 o) 8 b.1 b.2 := by
    have h1 := within_add (hc.noWrap hb2) ho (by decide)
    unfold Within at h1 hc ⊢
    omega
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_blk V P hb hbd hW⟩
  exact (V.area_blk (I.tail.kept P) hb hbd hW (by decide)).1.1

end
end

/-! ## The chunks' loop, a row, the rows, the end -/

section
variable (hp : Placed rsCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre tF rt S σ (tObj m0) bl m0) (P : Pushed tF rt S σ m0 mp) (hB : BlOk m0 bl)

omit [Host] in
/-- A register a block keeps (`Same`). -/
theorem kept_of_same [Kraken.Labels] {env : Env} {S0 S' : SState} {m m' : MachineData} {rs : List Reg64}
    (hm : Match env S0 m) (hm' : Match env S' m') (hs : Same rs S0 S') {r : Reg64} (hr : r ∈ rs) :
    m'.regs.get64 r = m.regs.get64 r :=
  reg_kept hm hm' (hs r hr).1 (hs r hr).2

/-- **In the chunks' loop** of row `j`, at chunk `i`: `Inv` with the blocks before chunk `i` given
back, R12 eight bytes into chunk `i`'s `Vec`, R13 `free`, R14 the chunks' buffer, R15 the chunks
left. -/
structure LoopInv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (j i : Nat)
    (st : MachineState) : Prop extends Inv rt S σ bl m0 mp (nAt m0 j i) st where
  r12 : st.data.regs.get64 .r12 = hdr m0.dmem (ra (reg m0 .rdi) j) i + BitVec.ofInt 64 8
  r13 : st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec
  r14 : st.data.regs.get64 .r14 = cpJ m0 j
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (ncJ m0 j - i)
  il : i < ncJ m0 j

/-- The end of row `j`'s chunks' loop, at its end's test. -/
abbrev LoopDone (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (k j : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + (rs j + 19)) ∧ Inv rt S σ bl m0 mp (nAt m0 j (ncJ m0 j)) st ∧
    st.data.regs.get64 .r14 = cpJ m0 j

include hp hdk hfree hSf V P hB in
/-- **The chunks' loop of row `j`**, from chunk `i` on: every chunk's buffer given back. -/
theorem loop_spec {j : Nat} (hj : j < 6) : ∀ n i st, ncJ m0 j - i = n →
    LoopInv rt S σ bl m0 mp j i st → st.pc = Host.addrOf (k + (rs j + 13)) →
    Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k j) st := by
  obtain ⟨hlen, l9, l13, l19, -, -, htest, hcall, hjmp, hinc, -⟩ := rows j hj
  have hnc : ncJ m0 j < 2 ^ 64 := wordOf_lt8 _ _
  intro n
  induction n with
  | zero => intro i st hn L; exact absurd L.il (by omega)
  | succ n ih =>
  intro i st hn L hpc
  have hil := L.il
  obtain ⟨bo, r, he, hbo1, hW, hbod⟩ := (hdr_blk V) hB hj (by omega)
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  have hbod' : bo ∉ bl.take (nAt m0 j i) := hbod i (by omega)
  have hc : Within (hdr m0.dmem (ra (reg m0 .rdi) j) i) 24 bo.1 bo.2 := by
    have hnw := (V.blk hbo).2.2
    have h1 := within_add (hW.noWrap hnw) (n := 24) (o := 24 * i) (by omega) (by decide)
    show Within (cpJ m0 j + BitVec.ofNat 64 (24 * i)) 24 bo.1 bo.2
    unfold Within at h1 hW ⊢
    omega
  -- The move on (`+9`), from chunk `i` done.
  have inc : ∀ st5, Inv rt S σ bl m0 mp (nAt m0 j (i + 1)) st5 →
      st5.data.regs.get64 .r12 = hdr m0.dmem (ra (reg m0 .rdi) j) i + BitVec.ofInt 64 8 →
      st5.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec → st5.data.regs.get64 .r14 = cpJ m0 j →
      st5.data.regs.get64 .r15 = BitVec.ofNat 64 (ncJ m0 j - i) → st5.pc = Host.addrOf (k + (rs j + 9)) →
      Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k j) st5 := by
    intro st5 I5 h12 h13 h14 h15 hpc5
    obtain ⟨S', x, hx, rfl, hmem, hsame, h15', h12'⟩ := hinc
    have hm := match_n (m0 := m0) I5.tail.rsp
    refine I5.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((nEnv_wf V) (I5.tail.kept P)) hm rfl hmem
      (hsame .rsp (by simp)) hpc5 fun st6 B6 hm6 _ hpc6 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r13, .r14], st6.data.regs.get64 r = st5.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm6 hsame hr
    have I6 : Inv rt S σ bl m0 mp (nAt m0 j (i + 1)) st6 :=
      ⟨B6, (kp .rbx (by simp)).trans I5.rbx, (kp .rbp (by simp)).trans I5.rbp⟩
    have hcond : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)).eval (nEnv m0 st5.data) =
        decide (i + 1 = ncJ m0 j) := by
      simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
      rw [show ncJ m0 j - i = (ncJ m0 j - (i + 1)) + 1 by omega, BitVec.ofNat_add]
      simp only [BitVec.add_sub_cancel]
      by_cases h : i + 1 = ncJ m0 j
      · simp [h]
      · have : BitVec.ofNat 64 (ncJ m0 j - (i + 1)) ≠ 0#64 := fun e ↦ by
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        simp [h, this]
    rw [hcond] at hpc6
    by_cases hend : i + 1 = ncJ m0 j
    · simp only [hend, decide_true, ↓reduceIte] at hpc6
      refine .done _ ⟨by rw [hpc6]; exact hp.label l19, ?_, (kp .r14 (by simp)).trans h14⟩
      rw [← hend]
      exact I6
    · simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
      refine ih (i + 1) st6 (by omega)
        { toInv := I6
          r12 := by
            rw [hm6.regs .r12 _ h12']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h12]
            show BitVec.ofNat 64 24 + (cpJ m0 j + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 8) =
              cpJ m0 j + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofInt 64 8
            rw [show 24 * (i + 1) = 24 * i + 24 by omega, BitVec.ofNat_add]
            generalize BitVec.ofNat 64 (24 * i) = y
            generalize BitVec.ofInt 64 8 = z
            generalize BitVec.ofNat 64 24 = w
            generalize cpJ m0 j = c
            bv_omega
          r13 := (kp .r13 (by simp)).trans h13
          r14 := (kp .r14 (by simp)).trans h14
          r15 := by
            rw [hm6.regs .r15 _ h15']
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h15]
            rw [show ncJ m0 j - i = (ncJ m0 j - (i + 1)) + 1 by omega, BitVec.ofNat_add]
            simp
          il := by omega } ?_
      rw [hpc6, sl_len (by omega), show k + (rs j + 9) + 4 = k + (rs j + 13) by omega]
  -- Chunk `i`'s capacity's test (`+13`).
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := match_l (m0 := m0) (ret := 0) L.tail.rsp L.r12 L.r13
  have hcap0 : (lEnv m0 st.data (hdr m0.dmem (ra (reg m0 .rdi) j) i) 0).load 1 0 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 0) :=
    L.lload V P hbo hbod' hc (o := 0) (by decide) 0
  refine L.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((lEnv_wf V) (L.tail.kept P) hbo hbod' hc 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ lRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp (nAt m0 j i) st1 :=
    ⟨B1, (kp .rbx (by simp)).trans L.rbx, (kp .rbp (by simp)).trans L.rbp⟩
  rw [cz_eval hcap0 (wordOf_lt8 _ _)] at hpc1
  have hch := chunksL_succ m0.dmem (ra (reg m0 .rdi) j) i
  by_cases hz : fieldOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 0 = 0
  · -- No buffer: on to the move.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hn : nAt m0 j (i + 1) = nAt m0 j i := by
      simp only [nAt, hch, vecFree_zero hz, List.append_nil]
    exact inc st1 (by rw [hn]; exact I1) ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
      ((kp .r14 (by simp)).trans L.r14) ((kp .r15 (by simp)).trans L.r15) (by rw [hpc1]; exact hp.label l9)
  · -- The buffer given back (`+16`), then the jump (`+18`) to the move.
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    have hpre : rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) i ++
        [ptrOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 1] <+: rowSetFree m0.dmem (reg m0 .rdi) := by
      rw [List.append_assoc, ← vecFree_ne hz, ← hch, rowSetFree_eq]
      have h1 : chunksL m0.dmem (ra (reg m0 .rdi) j) (i + 1) <+: chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) :=
        upToL_prefix _ (by omega)
      have h2 : rowsL m0.dmem (reg m0 .rdi) (j + 1) <+: rowsL m0.dmem (reg m0 .rdi) 6 := upToL_prefix _ (by omega)
      rw [rowsL_succ] at h2
      exact (((List.prefix_append_right_inj _).mpr h1).trans (List.prefix_append _ _)).trans h2
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB.addrs hpre
    have hn1 : (rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) i ++
        [ptrOf m0.dmem (hdr m0.dmem (ra (reg m0 .rdi) j) i) 1]).length = nAt m0 j (i + 1) := by
      simp only [nAt, hch, vecFree_ne hz, List.append_assoc]
    rw [hn1] at hbt
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hcall
    have hm1' := match_l (m0 := m0) (ret := (Host.addrOf (k + (rs j + 16) + (sl (rs j + 16) 2).length)).toBitVec)
      B1.rsp ((kp .r12 (by simp)).trans L.r12) ((kp .r13 (by simp)).trans L.r13)
    have hdv : (Sym.load 1 8 8).eval (lEnv m0 st1.data (hdr m0.dmem (ra (reg m0 .rdi) j) i)
        (Host.addrOf (k + (rs j + 16) + (sl (rs j + 16) 2).length)).toBitVec) = b.1 := by
      rw [hb1]
      exact I1.lload V P hbo hbod' hc (o := 8) (by decide) _
    refine B1.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx' ((lEnv_wf V) (B1.kept P) hbo hbod' hc _) rfl
      hm1' rfl rfl hmem' hrsp' hkeep' hrdi' hdv
      (by rw [hpc1, show k + (rs j + 13) + 3 = k + (rs j + 16) by omega]) (r := rr)
      ⟨[], by rw [List.append_nil, hbe]⟩ fun st3 B3 hpc3 hsv3 _ ↦ ?_
    have kc : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (hsv3 r hr).trans (kp r (by cases r <;> simp_all [calleeSaved, lRegs]))
    obtain ⟨S3, x3, hx3, rfl, hmem3, hsame3⟩ := hjmp
    have hm3 := match_n (m0 := m0) B3.rsp
    refine B3.jump hdk (sl_in hp (by omega) (by decide)) hx3 ((nEnv_wf V) (B3.kept P)) hm3 rfl hmem3
      (hsame3 .rsp (by simp))
      (by rw [hpc3, sl_len (by omega), show k + (rs j + 16) + 2 = k + (rs j + 18) by omega])
      fun st4 B4 hm4 _ hpc4 ↦ ?_
    have k4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (kept_of_same hm3 hm4 hsame3 (by cases r <;> simp_all [calleeSaved, lRegs])).trans (kc r hr)
    refine inc st4 ⟨by rw [hbt]; exact B4, (k4 .rbx rfl).trans L.rbx, (k4 .rbp rfl).trans L.rbp⟩
      ((k4 .r12 rfl).trans L.r12) ((k4 .r13 rfl).trans L.r13) ((k4 .r14 rfl).trans L.r14) ((k4 .r15 rfl).trans L.r15)
      (by rw [hpc4]; exact hp.label l9)

include hp hdk hfree hSf V P hB in
/-- **Row `j`'s chunks**, from its head's branch: their buffers given back. -/
theorem chunks_spec {j : Nat} (hj : j < 6) (st : MachineState)
    (I : Inv rt S σ bl m0 mp (nRow m0 j) st) (h14 : st.data.regs.get64 .r14 = cpJ m0 j)
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (ncJ m0 j))
    (hpc : st.pc = if ncJ m0 j = 0 then Host.addrOf (k + (rs j + 19)) else Host.addrOf (k + (rs j + 5))) :
    Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k j) st := by
  obtain ⟨hlen, -, l13, -, -, hsetup, -⟩ := rows j hj
  by_cases hz : ncJ m0 j = 0
  · simp only [hz, ↓reduceIte] at hpc
    refine .done _ ⟨hpc, ?_, h14⟩
    have : nAt m0 j (ncJ m0 j) = nRow m0 j := by simp only [nAt, nRow, hz, chunksL, upToL_zero, List.append_nil]
    rw [this]
    exact I
  · simp only [hz, ↓reduceIte] at hpc
    obtain ⟨S', x, hx, rfl, hmem, hsame, h12', h13'⟩ := hsetup
    have hm := I.match_t V P 0
    refine I.tail.jump hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
      (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm1 hsame hr
    have hn0 : nAt m0 j 0 = nRow m0 j := by simp only [nAt, nRow, chunksL, upToL_zero, List.append_nil]
    exact loop_spec hp hdk hfree hSf V P hB hj _ 0 st1 rfl
      { toInv := ⟨by rw [hn0]; exact B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
        r12 := by
          rw [hm1.regs .r12 _ h12']
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h14]
          show cpJ m0 j + BitVec.ofNat 64 8 = cpJ m0 j + BitVec.ofNat 64 (24 * 0) + BitVec.ofInt 64 8
          rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, Nat.mul_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        r13 := by rw [hm1.regs .r13 _ h13']; rfl
        r14 := (kp .r14 (by simp)).trans h14
        r15 := (kp .r15 (by simp)).trans h15
        il := Nat.pos_of_ne_zero hz } (by rw [hpc1]; exact hp.label l13)

include hp hdk hfree hSf V P hB in
/-- **Row `j`'s head** (`0 < j`): its chunks. -/
theorem head_spec {j : Nat} (hj0 : 0 < j) (hj : j < 6) (st : MachineState)
    (I : Inv rt S σ bl m0 mp (nRow m0 j) st) (hpc : st.pc = Host.addrOf (k + rs j)) :
    Eventually (step1 Host.exe) (LoopDone rt S σ bl m0 mp k j) st := by
  obtain ⟨hlen, -, -, l19, hhead, -⟩ := rows j hj
  obtain ⟨S', x, hx, rfl, hmem, hsame, h14', h15'⟩ := hhead hj0
  have hm := I.match_t V P 0
  have e8 : (tEnv m0 st.data 0).load 1 (ro j + 8) 8 = cpJ m0 j := I.rload V P (f := 1) (by omega) 0
  have e16 : (tEnv m0 st.data 0).load 1 (ro j + 16) 8 = BitVec.ofNat 64 (ncJ m0 j) :=
    I.rload V P (f := 2) (by omega) 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  rw [tz_eval e16 (wordOf_lt8 _ _), sl_len (by omega)] at hpc1
  refine chunks_spec hp hdk hfree hSf V P hB hj st1
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
    (by rw [hm1.regs .r14 _ h14']; exact e8) (by rw [hm1.regs .r15 _ h15']; exact e16) ?_
  rw [hpc1]
  by_cases hz : ncJ m0 j = 0
  · simp only [hz, decide_true, ↓reduceIte]
    exact hp.label l19
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]

include hp hdk hfree hSf V P hB in
/-- **The end of row `j`** (`j < 5`, `+19`): its chunks' `Vec`'s buffer given back, on to the next
row. -/
theorem outer_spec {j : Nat} (hj : j < 5) (st : MachineState) (hst : LoopDone rt S σ bl m0 mp k j st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + rs (j + 1)) ∧
      Inv rt S σ bl m0 mp (nRow m0 (j + 1)) st') st := by
  obtain ⟨hlen, -, -, -, -, -, -, -, -, -, hotest⟩ := rows j (by omega)
  obtain ⟨l24, hocall⟩ := outers j hj
  obtain ⟨hpc, I, h14⟩ := hst
  have hrow := rowsL_succ m0.dmem (reg m0 .rdi) j
  have hrs : rs j + 24 = rs (j + 1) := by simp only [rs]; omega
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hotest
  have hm := I.match_t V P 0
  have hcap : (tEnv m0 st.data 0).load 1 (ro j) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (ra (reg m0 .rdi) j) 0) :=
    I.rload V P (f := 0) (by omega) 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp (nAt m0 j (ncJ m0 j)) st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
  rw [cz_eval hcap (wordOf_lt8 _ _)] at hpc1
  by_cases hz : fieldOf m0.dmem (ra (reg m0 .rdi) j) 0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    refine .done _ ⟨by rw [hpc1, hp.label l24, hrs], ?_⟩
    have : nRow m0 (j + 1) = nAt m0 j (ncJ m0 j) := by simp only [nRow, nAt, hrow, vecFree_zero hz, List.append_nil]
    rw [this]
    exact I1
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    have hpre : rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++ [cpJ m0 j] <+:
        rowSetFree m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz, ← hrow, rowSetFree_eq]
      exact upToL_prefix _ (by omega)
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB.addrs hpre
    have hn1 : (rowsL m0.dmem (reg m0 .rdi) j ++ chunksL m0.dmem (ra (reg m0 .rdi) j) (ncJ m0 j) ++
        [cpJ m0 j]).length = nRow m0 (j + 1) := by
      simp only [nRow, hrow, vecFree_ne hz]
    rw [hn1] at hbt
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hocall
    refine B1.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx' ((tEnv_wf V) (B1.kept P) _) rfl
      (I1.match_t V P _) rfl rfl hmem' hrsp' hkeep' hrdi'
      (by show st1.data.regs.get64 .r14 = b.1; rw [hb1]; exact (kp .r14 (by simp)).trans h14)
      (by rw [hpc1, show k + (rs j + 19) + 3 = k + (rs j + 22) by omega])
      (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩
      fun st3 B3 hpc3 hsv3 _ ↦ .done _ ⟨?_, ?_, (hsv3 .rbx rfl).trans I1.rbx, (hsv3 .rbp rfl).trans I1.rbp⟩
    · rw [hpc3, sl_len (by omega), show k + (rs j + 22) + 2 = k + rs (j + 1) by simp only [rs]; omega]
    · rw [hbt]
      exact B3

include hp hdk hfree hSf V P hB in
/-- **Rows `j` to `4`**, from row `j`'s head (`0 < j`). -/
theorem rows_spec : ∀ n j st, 5 - j = n → 0 < j → j ≤ 5 →
    Inv rt S σ bl m0 mp (nRow m0 j) st → st.pc = Host.addrOf (k + rs j) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + rs 5) ∧
      Inv rt S σ bl m0 mp (nRow m0 5) st') st := by
  intro n
  induction n with
  | zero =>
    intro j st hn _ hj5 I hpc
    have : j = 5 := by omega
    subst this
    exact .done _ ⟨hpc, I⟩
  | succ n ih =>
  intro j st hn hj0 hj5 I hpc
  exact Eventually.bind (head_spec hp hdk hfree hSf V P hB hj0 (by omega) st I hpc) fun st2 h2 ↦
    Eventually.bind (outer_spec hp hdk hfree hSf V P hB (by omega) st2 h2) fun st3 ⟨hpc3, I3⟩ ↦
      ih (j + 1) st3 (by omega) (by omega) (by omega) I3 hpc3

include hp hdk hfree hSf V P hB in
/-- **The end** (row `5`'s, `145`): its chunks' `Vec`'s buffer given back by a tail call of `free`,
or the return. -/
theorem end_spec (st : MachineState) (hst : LoopDone rt S σ bl m0 mp k 5 st) :
    Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  obtain ⟨hlen, -, -, -, -, -, -, -, -, -, hetest⟩ := rows 5 (by decide)
  obtain ⟨hlen', -, l155, -, hcall, hret⟩ := ends
  obtain ⟨hpc, I, h14⟩ := hst
  have hrow : rowsL m0.dmem (reg m0 .rdi) 6 = rowsL m0.dmem (reg m0 .rdi) 5 ++
      chunksL m0.dmem (ra (reg m0 .rdi) 5) (ncJ m0 5) ++ vecFree m0.dmem (ra (reg m0 .rdi) 5) :=
    rowsL_succ _ _ 5
  have hall := take_all hB.addrs
  rw [rowSetFree_eq] at hall
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hetest
  have hm := I.match_t V P 0
  have hcap : (tEnv m0 st.data 0).load 1 (ro 5) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (ra (reg m0 .rdi) 5) 0) :=
    I.rload V P (j := 5) (f := 0) (by decide) 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx ((tEnv_wf V) (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r14], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp (nAt m0 5 (ncJ m0 5)) st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .rbp (by simp)).trans I.rbp⟩
  have hcov : ∀ {Sx : SState}, Sx.reg .rbp = some (.reg .rbp) → Cover tF m0 st1 Sx := by
    intro Sx hbp
    refine Cover.of fun r hr ↦ ?_
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inr ⟨I1.rbp, hbp⟩
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  rw [cz_eval hcap (wordOf_lt8 _ _)] at hpc1
  by_cases hz : fieldOf m0.dmem (ra (reg m0 .rdi) 5) 0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hd : bl.take (nAt m0 5 (ncJ m0 5)) = bl := by
      rw [show nAt m0 5 (ncJ m0 5) = (rowsL m0.dmem (reg m0 .rdi) 6).length by
        simp only [nAt, hrow, vecFree_zero hz, List.append_nil]]
      exact hall
    have B1' := B1
    rw [hd] at B1'
    obtain ⟨SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hbpR⟩ := hret
    exact ret_done V P hdk B1' (rest := [(reg m0 .rdi, 184), (gotAddr "free", 8)]) (sl_in hp (by omega) (by decide))
      hxR ((tEnv_wf V) (B1.kept P) 0) (I1.match_t V P 0) hmemR hrspR hsvR (hcov hbpR)
      (by rw [hpc1]; exact hp.label l155)
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    have hpre : rowsL m0.dmem (reg m0 .rdi) 5 ++ chunksL m0.dmem (ra (reg m0 .rdi) 5) (ncJ m0 5) ++ [cpJ m0 5] <+:
        rowSetFree m0.dmem (reg m0 .rdi) := by
      rw [← vecFree_ne hz, ← hrow, rowSetFree_eq]
    obtain ⟨b, -, -, hb1, hbt⟩ := take_next hB.addrs hpre
    have hend : bl.take (nAt m0 5 (ncJ m0 5)) ++ [b] = bl := by
      rw [← hbt, show (rowsL m0.dmem (reg m0 .rdi) 5 ++ chunksL m0.dmem (ra (reg m0 .rdi) 5) (ncJ m0 5) ++
        [cpJ m0 5]).length = (rowsL m0.dmem (reg m0 .rdi) 6).length by simp only [hrow, vecFree_ne hz]]
      exact hall
    obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hbpC, hrdiC⟩ := hcall
    refine free_done V P hdk hSf hfree hend B1 (rest := [(reg m0 .rdi, 184), (gotAddr "free", 8)])
      (sl_in hp (by omega) (by decide)) hxC ((tEnv_wf V) (B1.kept P) 0) (I1.match_t V P 0) hmemC hrspC hsvC
      (hcov hbpC) hrdiC ?_ (by rw [hpc1, show k + (rs 5 + 19) + 3 = k + 148 by unfold rs; omega])
    show st1.data.regs.get64 .r14 = b.1
    rw [hb1]
    exact (kp .r14 (by simp)).trans h14

end

/-! ## The contract -/

section

/-- The drop's precondition from `RowSetDropSpec`'s, its stack `S - 48` for `free`. -/
theorem pre_of {S : Nat} (hS : 48 ≤ S)
    (h : GluePre rt S σ [(reg m0 .rdi, 184)] (rowSetFree m0.dmem (reg m0 .rdi))
      (rowSetReads m0.dmem (reg m0 .rdi)) bl m0) :
    Pre tF rt (S - 48) σ (tObj m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  obtain ⟨hmap, hnw, hown⟩ := hobj _ List.mem_cons_self
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  rw [List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hnw, fun i hi ↦ by rw [eS]; exact hown i hi, hga _ List.mem_cons_self⟩

/-- **`drop_glue::<RowSet>` meets `RowSetDropSpec`**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 48` bytes of stack. -/
theorem rowSetDrop_spec (hp : Placed rsCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) :
    RowSetDropSpec rt S := by
  intro σ bl m0 ⟨hok, hpre⟩
  have V := pre_of (by omega) hpre
  have hB : BlOk m0 bl := ⟨hpre.2.2.2.2.1, hok, fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2, hpre.2.2.2.2.2.2.2.2⟩
  have hSf : Sf ≤ S - 48 := by omega
  have eSS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  obtain ⟨hlen, l0, -, hent, -, -⟩ := ends
  obtain ⟨-, -, -, l19, -⟩ := rows 0 (by decide)
  rw [hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done tF rt (S - 48) σ bl m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost⟩
  -- The prologue (`0` to `11`): the pushes, the `RowSet` in RBX, row `0`'s head.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrbx1, hrbp1, h14', h15'⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm tF m0, (reg m0 .rdi, 184)] (fun _ ↦ 0) 0
  have hW8 := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) tObj_mem (tWithin (o := 8) (n := 8) V (by decide) (by decide)) (by decide)
  have hW16 := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) tObj_mem (tWithin (o := 16) (n := 8) V (by decide) (by decide))
    (by decide)
  have hT : Within (reg m0 .rdi) 184 (reg m0 .rdi) 184 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hTa := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) tObj_mem hT (by decide)
  have hwf : env0.WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h), V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 184)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e8 : env0.load 1 8 8 = cpJ m0 0 := by
    show _ = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (32 * 0) + BitVec.ofNat 64 (8 * 1)) 8)
    rw [add_add_ofNat]
    exact LibcWitness.load_of_wordAt ⟨hW8.1.1, rfl⟩
  have e16 : env0.load 1 16 8 = BitVec.ofNat 64 (ncJ m0 0) := by
    show _ = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (32 * 0) + BitVec.ofNat 64 (8 * 2)) 8)
    rw [add_add_ofNat]
    exact LibcWitness.load_of_wordAt ⟨hW16.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (tz 16) (lEnd 0)) (Host.addrOf (k + 0 + (sl 0 11).length)) st)
    (sl_in hp (by omega) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv rt (S - 48) σ bl m0 st1.data (nRow m0 0) st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩,
      by rw [hm1.regs .rbx _ hrbx1]; exact BitVec.add_zero _, by rw [hm1.regs .rbp _ hrbp1]; rfl⟩
  simp only [PcOk] at hpc1
  rw [tz_eval e16 (wordOf_lt8 _ _), sl_len (by omega)] at hpc1
  refine Eventually.bind (chunks_spec hp hdk hfree hSf V P hB (j := 0) (by decide) st1 I0
    (by rw [hm1.regs .r14 _ h14']; exact e8) (by rw [hm1.regs .r15 _ h15']; exact e16) ?_)
    fun st2 h2 ↦ Eventually.bind (outer_spec hp hdk hfree hSf V P hB (j := 0) (by decide) st2 h2)
      fun st3 ⟨hpc3, I3⟩ ↦ Eventually.bind (rows_spec hp hdk hfree hSf V P hB _ 1 st3 rfl (by decide)
        (by decide) I3 hpc3) fun st4 ⟨hpc4, I4⟩ ↦ Eventually.bind
          (head_spec hp hdk hfree hSf V P hB (j := 5) (by decide) (by decide) st4 I4 hpc4)
          fun st5 h5 ↦ end_spec hp hdk hfree hSf V P hB st5 h5
  rw [hpc1]
  by_cases hz : ncJ m0 0 = 0
  · simp only [hz, decide_true, ↓reduceIte]
    exact hp.label l19
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show k + 0 + 11 = k + (rs 0 + 5) by unfold rs; omega]

end

end

#guard_axioms rowSetDrop_spec

end ProverX64V3Clmul.DropGlue.RowSet
