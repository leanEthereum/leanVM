module

public import NativeRustcVmX64.Program.BlockValue.Exec
public import NativeRustcVmX64.Spec.Program
public import NativeRustcVm.Arrays.ReadLemmas

/-!
# `block_value`: its layout, its values, its reads (x86-64)

From the entry state `m0` (`out` RDI, the words RSI, RDX, the cursor RCX, `low` R8, R9): the
windows a block reads besides the cursor and `out` (`rsW j`: word `j`; `rsL j`: `low`'s element
`j`), their layouts (`lay0`, `layW`, `layL`), the template variables' values (`vv` of a record of
the loop's values `St`), the reads of a window (`loadW`, `loadL0`, `loadL1`, `loadL2`), and the memory the
loops keep: the cursor (`cellAt`) and `out`'s element (`outAt`).
-/

namespace NativeRustcVmX64.Program.BlockValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm (wordOf wordsOf ewOf ewsOf WordAt EWAt)

@[expose] public section

/-- The stack `block_value` uses. -/
abbrev NB : Nat := programBlockValueStack

/-- The arguments. -/
abbrev wA (m0 : MachineData) : BitVec 64 := reg m0 .rsi
abbrev wN (m0 : MachineData) : Nat := (reg m0 .rdx).toNat
abbrev cA (m0 : MachineData) : BitVec 64 := reg m0 .rcx
abbrev lA (m0 : MachineData) : BitVec 64 := reg m0 .r8
abbrev lN (m0 : MachineData) : Nat := (reg m0 .r9).toNat
abbrev oA (m0 : MachineData) : BitVec 64 := reg m0 .rdi

/-- The program, `low`, the result. -/
abbrev prog (m0 : MachineData) : NativeVm.Model.Program := progOf m0 (reg m0 .rsi) (reg m0 .rdx)
abbrev lowOf (m0 : MachineData) : Array EW := slice m0 (reg m0 .r8) (reg m0 .r9)
abbrev res (m0 : MachineData) : Option (EW × Nat) := programBlockValueRes m0

/-- The values of the loops' variables (`Exec`'s variables `6`, `7`, `14` to `27`). -/
structure St where
  r6 : BitVec 64 := 0
  r7 : BitVec 64 := 0
  a : BitVec 64 := 0
  cnt : BitVec 64 := 0
  i : BitVec 64 := 0
  b0 : BitVec 64 := 0
  b1 : BitVec 64 := 0
  b2 : BitVec 64 := 0
  v : BitVec 64 := 0
  left : BitVec 64 := 0
  s0 : BitVec 64 := 0
  s1 : BitVec 64 := 0
  s2 : BitVec 64 := 0
  r30 : BitVec 64 := 0
  p : BitVec 64 := 0
  n : BitVec 64 := 0
  k : BitVec 64 := 0
  idx : BitVec 64 := 0
  a1 : BitVec 64 := 0

/-- The variables' values: the pushed registers, the arguments, then `s`'s. -/
def vv (m0 : MachineData) (s : St) : Nat → BitVec 64
  | 0 => reg m0 .rbp
  | 1 => reg m0 .r15
  | 2 => reg m0 .r14
  | 3 => reg m0 .r13
  | 4 => reg m0 .r12
  | 5 => reg m0 .rbx
  | 6 => s.r6
  | 7 => s.r7
  | 8 => reg m0 .rsi
  | 9 => reg m0 .rdx
  | 10 => reg m0 .rcx
  | 11 => reg m0 .r8
  | 12 => reg m0 .r9
  | 13 => reg m0 .rdi
  | 14 => s.a
  | 15 => s.cnt
  | 16 => s.i
  | 17 => s.b0
  | 18 => s.b1
  | 19 => s.v
  | 20 => s.left
  | 21 => s.s0
  | 22 => s.s1
  | 23 => s.p
  | 24 => s.n
  | 25 => s.k
  | 26 => s.idx
  | 27 => s.a1
  | 28 => s.b2
  | 29 => s.s2
  | 30 => s.r30
  | _ => 0

/-- The cursor and `out`, both writable. -/
abbrev rs0 (m0 : MachineData) : List (BitVec 64 × Nat) := [(cA m0, 8), (oA m0, 32)]
/-- And word `j`. -/
abbrev rsW (m0 : MachineData) (j : Nat) : List (BitVec 64 × Nat) :=
  [(cA m0, 8), (oA m0, 32), (wA m0 + BitVec.ofNat 64 (8 * j), 8)]
/-- And `low`'s element `j`. -/
abbrev rsL (m0 : MachineData) (j : Nat) : List (BitVec 64 × Nat) :=
  [(cA m0, 8), (oA m0, 32), (lA m0 + BitVec.ofNat 64 (24 * j), 24)]

/-- The entry's environment of `vals` in the state `m`, the windows `rs`. -/
abbrev envB (m0 m : MachineData) (rs : List (BitVec 64 × Nat)) (s : St) (ret : BitVec 64) : Env :=
  envS m0 m 144 rs (vv m0 s) ret

end

-- `vv`'s equation lemmas, generated here once rather than in each importer that unfolds it.
attribute [local simp] vv

public section

variable {m0 : MachineData}


/-! ## The model, step by step -/

/-- The weights of `k` positions packed in `P` from its low 16 bits (`low`'s elements), added to
`s`: the loop over a word's positions. -/
@[expose] def wordSum (low : Array EW) (P : UInt64) : Nat → EW → Option EW
  | 0, s => some s
  | k + 1, s => (low[(P &&& 0xffff).toNat]?).bind fun w ↦ wordSum low (P >>> 16) k (s + w)

theorem wordSum_zero (low : Array EW) (P : UInt64) (s : EW) : wordSum low P 0 s = some s := rfl

theorem wordSum_succ (low : Array EW) (P : UInt64) (k : Nat) (s : EW) :
    wordSum low P (k + 1) s =
      (low[(P &&& 0xffff).toNat]?).bind fun w ↦ wordSum low (P >>> 16) k (s + w) := rfl

theorem shr16 (P : UInt64) {j : Nat} (hj : j < 3) :
    (P >>> (16 * j).toUInt64) >>> 16 = P >>> (16 * (j + 1)).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat]
  rw [← Nat.shiftRight_add]
  congr 1
  interval_cases j <;> rfl

theorem foldlM_inner (low : Array EW) (P : UInt64) : ∀ (n j : Nat) (s : EW), j + n ≤ 4 →
    (List.range' j n).foldlM (fun sum k ↦
      (low[((P >>> (16 * k).toUInt64) &&& 0xffff).toNat]?).bind fun weight ↦ some (sum + weight)) s =
      wordSum low (P >>> (16 * j).toUInt64) n s
  | 0, _, _, _ => rfl
  | n + 1, j, s, h => by
    rw [List.range'_succ, List.foldlM_cons]
    simp only [wordSum]
    cases hw : low[((P >>> (16 * j).toUInt64) &&& 0xffff).toNat]? with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]
      refine (foldlM_inner low P n (j + 1) (s + w) (by omega)).trans ?_
      cases n with
      | zero => rfl
      | succ n => rw [shr16 P (by omega)]

/-- **A word of positions**: its weights, then the positions left. -/
theorem positionsSum_succ (p : NativeVm.Model.Program) (low : Array EW) {left : Nat} (hl : left ≠ 0)
    (start : Nat) (sum : EW) :
    p.positionsSum low left start sum = (p.words[start]?).bind fun packed ↦
      (wordSum low packed (min left 4) sum).bind fun s ↦
        p.positionsSum low (left - min left 4) (start + 1) s := by
  rw [NativeVm.Model.Program.positionsSum, dite_eq_right_of_eq_false (eq_false hl)]
  cases p.words[start]? with
  | none => rfl
  | some packed =>
    have e := foldlM_inner low packed (min left packedPositions) 0 sum
      (by simp only [packedPositions]; omega)
    rw [Nat.mul_zero, Nat.toUInt64_eq, ← List.range_eq_range',
      show packed >>> UInt64.ofNat 0 = packed from UInt64.shiftRight_zero] at e
    exact congrArg (fun o ↦ o.bind fun s ↦ p.positionsSum low (left - min left 4) (start + 1) s) e

theorem positionsSum_zero (p : NativeVm.Model.Program) (low : Array EW) (start : Nat) (sum : EW) :
    p.positionsSum low 0 start sum = some (sum, start) := by
  rw [NativeVm.Model.Program.positionsSum, dite_eq_left_of_eq_true (eq_self 0)]

/-- The program's word `j`: the entry's word at `8 j`, for `j` below the count. -/
theorem getW (j : Nat) : (prog m0).words[j]? =
    if j < wN m0 then some (wordOf m0.dmem (wA m0 + BitVec.ofNat 64 (8 * j))) else none := by
  simp only [prog, progOf, List.getElem?_toArray, wordsOf, List.getElem?_map]
  by_cases h : j < (reg m0 .rdx).toNat
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [wN, h]
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
    simp [wN, h]

/-- `low`'s element `j`. -/
theorem getL (j : Nat) : (lowOf m0)[j]? =
    if j < lN m0 then some (ewOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * j))) else none := by
  simp only [lowOf, slice, List.getElem?_toArray, NativeRustcVm.ewsOf, List.getElem?_map]
  by_cases h : j < (reg m0 .r9).toNat
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [lN, h]
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
    simp [lN, h]

/-! ## Windows -/

/-- A window of `l` bytes at `o` inside an area of `n` bytes. -/
theorem window {a : BitVec 64} {n o l : Nat} (hm : Mapped m0.dmem a n) (hw : NoWrap a n)
    (hl : o + l ≤ n) (h0 : 0 < l) :
    Mapped m0.dmem (a + BitVec.ofNat 64 o) l ∧ NoWrap (a + BitVec.ofNat 64 o) l ∧
      (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  unfold NoWrap at hw
  have ht : (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  refine ⟨fun j hj ↦ ?_, by unfold NoWrap; omega, ht⟩
  rw [NativeRustcVm.addr_add]
  exact hm _ (by omega)

/-- A window is apart from what its area is apart from. -/
theorem window_apart {a b : BitVec 64} {n o l M : Nat} (h : Apart a n b M)
    (ht : (a + BitVec.ofNat 64 o).toNat = a.toNat + o) (hl : o + l ≤ n) :
    Apart (a + BitVec.ofNat 64 o) l b M := by
  unfold Apart at *; omega

theorem lay0 (h : ProgramBlockValuePre m0) : Lay m0 144 NB (rs0 m0) := by
  obtain ⟨hst, -, -, ⟨hc, hcs⟩, ⟨ho, hos⟩, hco, -⟩ := h
  exact ⟨hst, by native_decide, by native_decide, ⟨⟨hc.1, hc.2, hcs⟩, ⟨ho.1, ho.2, hos⟩, trivial⟩,
    List.pairwise_pair.mpr hco⟩

theorem layW (h : ProgramBlockValuePre m0) {j : Nat} (hj : j < wN m0) : Lay m0 144 NB (rsW m0 j) := by
  have hj' : j < (reg m0 .rdx).toNat := hj
  obtain ⟨hst, ⟨hw, hws⟩, -, ⟨hc, hcs⟩, ⟨ho, hos⟩, hco, hcw, -, how, -⟩ := h
  obtain ⟨hm, hnw, ht⟩ := window (m0 := m0) hw.1 hw.2 (o := 8 * j) (l := 8) (by omega) (by native_decide)
  refine ⟨hst, by native_decide, by native_decide, ⟨⟨hc.1, hc.2, hcs⟩, ⟨ho.1, ho.2, hos⟩,
    ⟨hm, hnw, window_apart hws ht (by omega)⟩, trivial⟩, ?_⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hco
    · exact (window_apart (NativeRustcVm.Apart.symm hcw) ht (by omega)).symm
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact (window_apart (NativeRustcVm.Apart.symm how) ht (by omega)).symm

theorem layL (h : ProgramBlockValuePre m0) {j : Nat} (hj : j < lN m0) : Lay m0 144 NB (rsL m0 j) := by
  have hj' : j < (reg m0 .r9).toNat := hj
  obtain ⟨hst, -, ⟨hl, hls⟩, ⟨hc, hcs⟩, ⟨ho, hos⟩, hco, -, hcl, -, hol⟩ := h
  obtain ⟨hm, hnw, ht⟩ := window (m0 := m0) hl.1 hl.2 (o := 24 * j) (l := 24) (by omega)
    (by native_decide)
  refine ⟨hst, by native_decide, by native_decide, ⟨⟨hc.1, hc.2, hcs⟩, ⟨ho.1, ho.2, hos⟩,
    ⟨hm, hnw, window_apart hls ht (by omega)⟩, trivial⟩, ?_⟩
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hco
    · exact (window_apart (NativeRustcVm.Apart.symm hcl) ht (by omega)).symm
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact (window_apart (NativeRustcVm.Apart.symm hol) ht (by omega)).symm


/-! ## Reads of a window -/

theorem inRange_le {a q : BitVec 64} {k k' : Nat} (h : InRange a k q) (hk : k ≤ k') :
    InRange a k' q := by
  unfold InRange at h ⊢
  omega

section
variable [Labels] {rs : List (BitVec 64 × Nat)} {T : SState} {vals : Nat → BitVec 64}
  {m : MachineData}

/-- **A read-only window's bytes** between blocks are the entry's. -/
theorem win_same (hL : Lay m0 144 NB rs) (hB : Bnd m0 144 NB rs wr T vals m) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : rs[r]? = some (b, sz)) (hw : wr (r + 1) = false) {j : Nat}
    (hj : j < sz) : m.dmem.get? (b + BitVec.ofNat 64 j) = m0.dmem.get? (b + BitVec.ofNat 64 j) := by
  have he := mem_of_allOf hL.arr (List.mem_of_getElem? hr)
  obtain ⟨-, hnw, hap⟩ := he
  refine hB.same _ fun hq ↦ hq.elim (fun hs ↦ ?_) fun ⟨i, e, hwi, hei, hin⟩ ↦ ?_
  · exact NativeRustcVm.Apart.not_inRange_add hap hnw (noWrap_stackBelow hL.ok) hj
      (inRange_le hs (Nat.le_add_right _ _))
  · have hir : i ≠ r := fun h ↦ by subst h; rw [hw] at hwi; cases hwi
    have hpw := List.pairwise_iff_getElem.mp hL.disj
    obtain ⟨hr', hre⟩ := List.getElem?_eq_some_iff.mp hr
    obtain ⟨hi', hie⟩ := List.getElem?_eq_some_iff.mp hei
    have hap' : Apart b sz e.1 e.2 := by
      rcases Nat.lt_or_gt_of_ne hir with h | h
      · have := hpw i r hi' hr' h
        rw [hre, hie] at this
        exact NativeRustcVm.Apart.symm this
      · have := hpw r i hr' hi' h
        rwa [hre, hie] at this
    have hnw' := (mem_of_allOf hL.arr (List.mem_of_getElem? hei)).2.1
    exact NativeRustcVm.Apart.not_inRange_add hap' hnw hnw' hj hin

/-- **Word `j` read** from its window. -/
theorem loadW (h : ProgramBlockValuePre m0) {j : Nat} (hj : j < wN m0)
    (hB : Bnd m0 144 NB (rsW m0 j) wr T vals m) {vals' : Nat → BitVec 64} (ret : BitVec 64) :
    (envS m0 m 144 (rsW m0 j) vals' ret).load 3 0 8 =
      (wordOf m0.dmem (wA m0 + BitVec.ofNat 64 (8 * j))).toBitVec := by
  rw [load_eq_wordOf]
  show (wordOf m.dmem (wA m0 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 0)).toBitVec = _
  rw [NativeRustcVm.addr_add_zero]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_congr fun i hi ↦
    win_same (layW h hj) hB (r := 2) (j := i) rfl rfl (by omega))

/-- **`low`'s element `j`**, its limb `0`. -/
theorem loadL0 (h : ProgramBlockValuePre m0) {j : Nat} (hj : j < lN m0)
    (hB : Bnd m0 144 NB (rsL m0 j) wr T vals m) {vals' : Nat → BitVec 64} (ret : BitVec 64) :
    (envS m0 m 144 (rsL m0 j) vals' ret).load 3 0 8 =
      (ewOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * j))).c0.toBitVec := by
  rw [load_eq_wordOf]
  show (wordOf m.dmem (lA m0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 0)).toBitVec = _
  rw [NativeRustcVm.addr_add_zero]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_congr fun i hi ↦
    win_same (layL h hj) hB (r := 2) (j := i) rfl rfl (by omega))

/-- **`low`'s element `j`**, its limb `1`. -/
theorem loadL1 (h : ProgramBlockValuePre m0) {j : Nat} (hj : j < lN m0)
    (hB : Bnd m0 144 NB (rsL m0 j) wr T vals m) {vals' : Nat → BitVec 64} (ret : BitVec 64) :
    (envS m0 m 144 (rsL m0 j) vals' ret).load 3 8 8 =
      (ewOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * j))).c1.toBitVec := by
  rw [load_eq_wordOf]
  show (wordOf m.dmem (lA m0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 8)).toBitVec =
    (wordOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 8)).toBitVec
  refine congrArg UInt64.toBitVec (NativeRustcVm.wordOf_congr fun i hi ↦ ?_)
  rw [NativeRustcVm.addr_add_add]
  exact win_same (layL h hj) hB (r := 2) (j := 8 + i) rfl rfl (by omega)

/-- **`low`'s element `j`**, its limb `2`. -/
theorem loadL2 (h : ProgramBlockValuePre m0) {j : Nat} (hj : j < lN m0)
    (hB : Bnd m0 144 NB (rsL m0 j) wr T vals m) {vals' : Nat → BitVec 64} (ret : BitVec 64) :
    (envS m0 m 144 (rsL m0 j) vals' ret).load 3 16 8 =
      (ewOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * j))).c2.toBitVec := by
  rw [load_eq_wordOf]
  show (wordOf m.dmem (lA m0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16)).toBitVec =
    (wordOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16)).toBitVec
  refine congrArg UInt64.toBitVec (NativeRustcVm.wordOf_congr fun i hi ↦ ?_)
  rw [NativeRustcVm.addr_add_add]
  exact win_same (layL h hj) hB (r := 2) (j := 16 + i) rfl rfl (by omega)

end

/-! ## The cursor -/

section
variable [Labels] {env : Env} {S : SState} {m' : MachineData} {c : BitVec 64}

/-- **The cursor kept** by a block that does not write it. -/
theorem cell_keep (hm : Match env S m') (hb : env.regions[1]? = some (c, 8))
    (hno : S.mem.all (fun w ↦ w.r != 1) = true) {w : UInt64} (h : WordAt env.mem0 c w) :
    WordAt m'.dmem c w := by
  intro i hi
  rw [hm.mem 1 c 8 hb i (by simpa [NativeRustcVm.length_wordBytes] using hi), memByte]
  have : findWrite 1 i S.mem = none := by
    cases hf : findWrite 1 i S.mem with
    | none => rfl
    | some vt =>
      obtain ⟨w', hw', hr, -⟩ := findWrite_spec hf
      have := List.all_eq_true.mp hno w' hw'
      rw [hr] at this
      cases this
  rw [this]
  exact h i hi

/-- **The cursor written** by a block: its word. -/
theorem cell_write (hm : Match env S m') (hb : env.regions[1]? = some (c, 8)) {v : Sym}
    (hw : ∀ i < 8, findWrite 1 i S.mem = some (v, i)) :
    WordAt m'.dmem c (UInt64.ofBitVec (v.eval env)) := by
  have := NativeRustcVmX64.Transcript.wordAt_write hm (o := 0) hb (by native_decide)
    fun i hi ↦ by rw [Nat.zero_add]; exact hw i hi
  rwa [NativeRustcVm.Transcript.off, NativeRustcVm.addr_add_zero] at this

end

/-- **The cursor kept by a callee** below the frame. -/
theorem cell_callee (h : ProgramBlockValuePre m0) {mc m' : MachineData}
    (hsp : rspOf mc = stackBelow m0 144) {S : Nat} (hS : 144 + S ≤ NB)
    (hq : SameOutside mc.dmem m'.dmem (InRange (stackBelow mc S) S)) {w : UInt64}
    (hc : WordAt mc.dmem (cA m0) w) : WordAt m'.dmem (cA m0) w := by
  have hcs := h.2.2.2.1
  refine NativeRustcVm.BytesAt.of_sameOutside hc hq fun i hi hin ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hi
  exact NativeRustcVm.Apart.not_inRange_add hcs.2 hcs.1.2 (noWrap_stackBelow h.1) hi
    (inRange_le ((lay0 h).stack_in hS hsp hin)
      (Nat.le_add_right _ _))



theorem ev_var [Labels] {F : Nat} {rs : List (BitVec 64 × Nat)} {vals : Nat → BitVec 64}
    {m : MachineData} {ret : BitVec 64} (i : Nat) :
    (Sym.var i).eval (envS m0 m F rs vals ret) = vals i := rfl

theorem ev_lit [Labels] {env : Env} (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

/-! ## Aliases -/


variable {m : MachineData} {s : St} {ret : BitVec 64} {rest : List (BitVec 64 × Nat)}

/-- The cursor's and `out`'s aliases (`alB`), regions `1` and `2`. -/
theorem alB_ok [Labels] : ∀ x r o, alB.lookup x = some (r, o) →
    x.eval (envS m0 m 144 ((cA m0, 8) :: (oA m0, 32) :: rest) (vv m0 s) ret) =
      (envS m0 m 144 ((cA m0, 8) :: (oA m0, 32) :: rest) (vv m0 s) ret).base r +
        BitVec.ofInt 64 o :=
  alOk_cons (by simp [Sym.eval, Env.base]; rfl) (alOk_cons (by simp [Sym.eval, Env.base]; rfl) alOk_nil)

/-- And word `j`'s window (`wAddr`, at `s.a = j`). -/
theorem alW_ok [Labels] {j : Nat} (ha : s.a = BitVec.ofNat 64 j) :
    ∀ x r o, ((wAddr, 3, 0) :: alB).lookup x = some (r, o) →
      x.eval (envS m0 m 144 (rsW m0 j) (vv m0 s) ret) =
        (envS m0 m 144 (rsW m0 j) (vv m0 s) ret).base r + BitVec.ofInt 64 o := by
  refine alOk_cons ?_ alB_ok
  show ext .W64 (low .W64 (reg m0 .rsi) + low .W64 (ext .W64 (low .W64 s.a * low .W64 8#64))) =
    wA m0 + BitVec.ofNat 64 (8 * j) + BitVec.ofInt 64 0
  rw [ha]
  simp only [low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_comm, Nat.mod_mul_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]


/-- And word `j + 1`'s window (`wAddr8`, at `s.a = j`). -/
theorem alW8_ok [Labels] {j : Nat} (ha : s.a = BitVec.ofNat 64 j) :
    ∀ x r o, ((wAddr8, 3, 0) :: alB).lookup x = some (r, o) →
      x.eval (envS m0 m 144 (rsW m0 (j + 1)) (vv m0 s) ret) =
        (envS m0 m 144 (rsW m0 (j + 1)) (vv m0 s) ret).base r + BitVec.ofInt 64 o := by
  refine alOk_cons ?_ alB_ok
  show ext .W64 (low .W64 (ext .W64 (low .W64 (reg m0 .rsi) +
      low .W64 (ext .W64 (low .W64 s.a * low .W64 8#64)))) + low .W64 (BitVec.ofNat 64 8)) =
    wA m0 + BitVec.ofNat 64 (8 * (j + 1)) + BitVec.ofInt 64 0
  rw [ha]
  simp only [low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- And `low`'s element `j` (`lAddr`, at `s.idx = j`). -/
theorem alL_ok [Labels] {j : Nat} (hi : s.idx = BitVec.ofNat 64 j) :
    ∀ x r o, ((lAddr, 3, 0) :: alB).lookup x = some (r, o) →
      x.eval (envS m0 m 144 (rsL m0 j) (vv m0 s) ret) =
        (envS m0 m 144 (rsL m0 j) (vv m0 s) ret).base r + BitVec.ofInt 64 o := by
  refine alOk_cons ?_ alB_ok
  show reg m0 .r8 + (s.idx + s.idx * 2#64) * 8#64 =
    lA m0 + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 0
  rw [hi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  omega


/-! ## Values the blocks compute -/

theorem ult_eq (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem eq_eq (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.toNat_inj]
  rfl

theorem add_ofNat (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp [BinOp.apply, BitVec.ofNat_add]

theorem sub_ofNat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) h]

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply]

theorem xor_eq (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp [BinOp.apply]

theorem zext16 (x : BitVec 64) :
    UnOp.apply (.zext .W16) .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, ext, low, Width.bits]

theorem shr16v (P : UInt64) :
    BinOp.apply .shr .W64 P.toBitVec (BitVec.ofNat 64 16) = (P >>> 16).toBitVec := by
  simp [BinOp.apply, shiftCount, shiftMask, low]

/-- `cmp $4`, `cmovb`: the positions a word holds. -/
theorem ite_min {left : Nat} (hl : left < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 left) (BitVec.ofNat 64 4) = true
      then BitVec.ofNat 64 left else BitVec.ofNat 64 4) = BitVec.ofNat 64 (min left 4) := by
  rw [ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  by_cases h : left < 4
  · simp only [decide_eq_true h, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]

theorem idx_eq (P : UInt64) : (P &&& 0xffff).toNat = P.toNat % 2 ^ 16 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem ite_dt {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if decide p = true then a else b) = a := by simp [h]

theorem ite_df {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬p) :
    (if decide p = true then a else b) = b := by simp [h]

/-- The words are at most `2^61`, `low`'s elements at most `2^60`. -/
theorem wN_le (h : ProgramBlockValuePre m0) : wN m0 ≤ 2 ^ 61 := by
  have := h.2.1.1.2
  unfold NoWrap at this
  show (reg m0 .rdx).toNat ≤ _
  omega

theorem lN_le (h : ProgramBlockValuePre m0) : lN m0 ≤ 2 ^ 60 := by
  have := h.2.2.1.1.2
  unfold NoWrap at this
  show (reg m0 .r9).toNat ≤ _
  omega


/-- **A value**: its word, its count of positions, their sum, the next values. -/
theorem valuesSum_succ (p : NativeVm.Model.Program) (low : Array EW) (count start : Nat)
    (block : EW) :
    p.valuesSum low (count + 1) start block = (p.words[start]?).bind fun value ↦
      (p.words[start + 1]?).bind fun left ↦
        (p.positionsSum low left.toNat (start + 2) 0).bind fun x ↦
          p.valuesSum low count x.2 (block + EW.scale value x.1) := by
  rw [NativeVm.Model.Program.valuesSum]
  cases p.words[start]? with
  | none => rfl
  | some value =>
    cases p.words[start + 1]? with
    | none => rfl
    | some left =>
      cases p.positionsSum low left.toNat (start + 2) 0 with
      | none => rfl
      | some x => rfl

theorem valuesSum_zero (p : NativeVm.Model.Program) (low : Array EW) (start : Nat) (block : EW) :
    p.valuesSum low 0 start block = some (block, start) := by
  rw [NativeVm.Model.Program.valuesSum]

theorem ewArg_c (x : EW) : ewArg x.c0.toBitVec x.c1.toBitVec x.c2.toBitVec = x := rfl


/-- **The cursor loaded** (region `1`). -/
theorem cell_load [Labels] {rest : List (BitVec 64 × Nat)} {vals : Nat → BitVec 64}
    {m : MachineData} {ret : BitVec 64} {w : UInt64} (hc : WordAt m.dmem (cA m0) w) :
    (envS m0 m 144 ((cA m0, 8) :: rest) vals ret).load 1 0 8 = w.toBitVec := by
  rw [load_eq_wordOf]
  show (wordOf m.dmem (cA m0 + BitVec.ofNat 64 0)).toBitVec = _
  rw [NativeRustcVm.addr_add_zero, NativeRustcVm.wordOf_of_wordAt hc]

/-- The links' values, each by `rfl`; what `rfl` does not close is left. -/
macro "wl" : tactic => `(tactic|
  (simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
   try and_intros
   all_goals (first
     | exact fun _ h ↦ nomatch h
     | rfl
     | skip)))

end


end NativeRustcVmX64.Program.BlockValue

/-- The links' values: the variables' and literals' unfolded (`vv`), so that the kept ones close;
the others are left for the caller. -/
macro "wv" : tactic => `(tactic|
  (simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, forall_const, eq_self, and_true, true_and, implies_true,
      NativeRustcVmX64.Program.BlockValue.ev_var, NativeRustcVmX64.Program.BlockValue.ev_lit,
      NativeRustcVmX64.Program.BlockValue.vv]
   try and_intros
   all_goals (first
     | exact fun _ h ↦ nomatch h
     | trivial
     | rfl
     | skip)))
