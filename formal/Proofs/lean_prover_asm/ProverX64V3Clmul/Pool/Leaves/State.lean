module

public import ProverX64V3Clmul.Pool.Leaves.Copy
public import ProverAsm.Runtime.Order
public import Elf.X64.Sym.Run

/-!
# `build_leaves`' trampoline: the model's state along a task, and its bytes

Task `t` of the job (`task`, its group `grpOf`, its chunk's length `lenOf`, its chunks' starts
`z0Of`) runs `runTask` a chunk at a time and a block at a time. The model's state before chunk
`ci` is `stC`, before block `j` of it `stB`; after the last chunk the levels are the task's
(`taskLv_eq`).

What the machine's memory holds of a state:

- `LvAt y d0 lv d`: the output's bytes are those of the levels `lv` written over `d0`
  (`lvWrite`), `d0` the memory before the task (`before`);
- `SlotsAt` (`Contract.Bus.Callees`) of the three stages in the frame.

`lvAt_copy`: a written part's bytes copied into one buffer of the levels, the output's other bytes
those of the levels, give `LvAt` of the levels with that buffer written (`writeAt`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Bus.Leaves
open ProverAsm.Contract.Bus.BalanceCallees

@[expose] public section

section
variable (y : LeavesJob)

/-- The columns as the model takes them. -/
def colsA : Array (Array K) := (y.cols.map List.toArray).toArray

/-- Task `t`: its group, start and end. -/
def task (t : Nat) : Nat × Nat × Nat := y.tasks.getD t (0, 0, 0)

/-- Task `t`'s group's blocks. -/
def grpOf (t : Nat) : List LeafBlock := y.groups.getD (task y t).1 []

/-- Task `t`'s chunk length, `min CHUNK rows`. -/
def lenOf (t : Nat) : Nat := min chunk ((task y t).2.2 - (task y t).2.1)

/-- Task `t`'s chunk count, `⌈rows / CHUNK⌉`. -/
def nchOf (t : Nat) : Nat := ((task y t).2.2 - (task y t).2.1 + chunk - 1) / chunk

/-- Chunk `ci`'s first row. -/
def z0Of (t ci : Nat) : Nat := (task y t).2.1 + chunk * ci

/-- A task's fresh stages. -/
def fresh : Stages := (Array.replicate chunk none, Array.replicate (chunk / 4) none, Array.replicate (chunk / 16) none)

/-- One chunk of task `t` at `z0`: the group's blocks in order. -/
def chunkStep (t : Nat) (st : Levels × Stages) (z0 : Nat) : Levels × Stages :=
  (grpOf y t).foldl (chunkBlock (colsA y) z0 (lenOf y t)) st

/-- **The state before chunk `ci`** of task `t`. -/
def stC (t ci : Nat) : Levels × Stages :=
  ((List.range' (task y t).2.1 (nchOf y t) chunk).take ci).foldl (chunkStep y t) (noLevels y.lens, fresh)

/-- **The state before block `j`** of chunk `ci` of task `t`. -/
def stB (t ci j : Nat) : Levels × Stages :=
  ((grpOf y t).take j).foldl (chunkBlock (colsA y) (z0Of y t ci) (lenOf y t)) (stC y t ci)

/-- The memory before task `t` of a claim from `start`, its earlier tasks run on `d`. -/
def before (start t : Nat) (d : DataMem) : DataMem :=
  (List.range' start (t - start)).foldl (fun d i ↦ leavesTask y i d) d

/-- **The output's bytes are those of the levels `lv`** written over `d0`. -/
def LvAt (d0 : DataMem) (lv : Levels) (d : DataMem) : Prop :=
  ∀ p, y.Out p → d.get? p = (lvWrite y.bases lv d0).get? p

end

/-- The values of slots, `0` for an unwritten one. -/
def vals (a : Array (Option E)) : List E := a.toList.map (·.getD 0)

end

public section

variable {y : LeavesJob}

/-! ## The model's states -/

theorem stC_zero (t : Nat) : stC y t 0 = (noLevels y.lens, fresh) := rfl

theorem stB_zero (t ci : Nat) : stB y t ci 0 = stC y t ci := rfl

theorem stB_succ {t ci j : Nat} (hj : j < (grpOf y t).length) :
    stB y t ci (j + 1) = chunkBlock (colsA y) (z0Of y t ci) (lenOf y t) (stB y t ci j) (grpOf y t)[j] := by
  unfold stB
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem stC_succ {t ci : Nat} (hci : ci < nchOf y t) :
    stC y t (ci + 1) = stB y t ci (grpOf y t).length := by
  unfold stC stB
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hci), Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.take_length, List.getElem_range']
  rfl

/-- **After the last chunk, the task's levels.** -/
theorem taskLv_eq (t : Nat) : taskLv y t = (stC y t (nchOf y t)).1 := by
  unfold stC taskLv
  rw [List.take_of_length_le (by simp)]
  rfl

theorem stageOk_stC (t ci : Nat) : StageOk (lenOf y t) (stC y t ci).2 :=
  stageOk_chunks _ _ _ _ (stageOk_fresh _)

theorem stageOk_group {z0 len : Nat} : ∀ (grp : List LeafBlock) {st : Levels × Stages}, StageOk len st.2 →
    StageOk len (grp.foldl (chunkBlock (colsA y) z0 len) st).2
  | [], _, h => h
  | b :: bs, _, h => stageOk_group bs (stageOk_chunkBlock _ z0 len b h)

theorem stageOk_stB (t ci j : Nat) : StageOk (lenOf y t) (stB y t ci j).2 :=
  stageOk_group _ (stageOk_stC t ci)

/-- **Every block's parts are written**, its group's first block not `onto`. -/
theorem parts_stB (hf : LeavesFilled y) {t ci j : Nat} (hj : j < (grpOf y t).length) :
    PartsWritten (lenOf y t)
      (chunkParts (colsA y) (z0Of y t ci) (lenOf y t) (stB y t ci j) (grpOf y t)[j]) := by
  have hg : GroupFilled (grpOf y t) := by
    unfold grpOf
    rw [List.getD_eq_getElem?_getD]
    cases h : y.groups[(task y t).1]? with
    | none => intro b hb; simp at hb
    | some grp => exact hf grp (List.mem_of_getElem? h)
  exact group_written _ _ _ hg (stageOk_stC t ci) j hj

theorem size_stC (t ci l s : Nat) : ((stC y t ci).1.get l s).size = ((noLevels y.lens).get l s).size := by
  unfold stC
  exact size_chunks _ _ _ l s _ _

theorem size_stB (t ci j l s : Nat) : ((stB y t ci j).1.get l s).size = ((noLevels y.lens).get l s).size := by
  unfold stB
  rw [size_group]
  exact size_stC t ci l s

/-! ## The memory before a task -/

theorem before_self (start : Nat) (d : DataMem) : before y start start d = d := by
  simp [before]

theorem before_succ {start t : Nat} (h : start ≤ t) (d : DataMem) :
    before y start (t + 1) d = leavesTask y t (before y start t d) := by
  unfold before
  rw [show t + 1 - start = (t - start) + 1 by omega, List.range'_1_concat, List.foldl_append,
    List.foldl_cons, List.foldl_nil, show start + (t - start) = t by omega]

/-- A claim's effect is the memory before its end. -/
theorem leavesEff_eq (c : Claim) (d : DataMem) : leavesEff y c d = before y c.start c.stop d := rfl

/-! ## Bytes of the levels -/

theorem eLen (v : E) : v.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- The nine buffers' pairs, in `lvSlots`' order. -/
def pairs9 : List (Nat × Nat) := [(2, 2), (1, 2), (0, 2), (2, 1), (1, 1), (0, 1), (2, 0), (1, 0), (0, 0)]

theorem lvSlots_eq (bases : Nat → Nat → BitVec 64) (lv : Levels) (p : BitVec 64) :
    lvSlots bases lv p = pairs9.map fun q ↦ slotByte (bases q.1 q.2) (lv.get q.1 q.2) p := by
  simp only [lvSlots, pairs9, List.map, Levels.get]

theorem mem_pairs9 {q : Nat × Nat} (h : q ∈ pairs9) : q.1 < 3 ∧ q.2 < 3 := by
  simp only [pairs9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pairs9_mem {l s : Nat} (hl : l < 3) (hs : s < 3) : (l, s) ∈ pairs9 := by
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  all_goals obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  all_goals decide

theorem foldr_or_one {α : Type} {b : α} (x : Option α) :
    ∀ {L : List (Option α)}, (∀ a ∈ L, a = none ∨ a = some b) → some b ∈ L → L.foldr Option.or x = some b
  | [], _, h => absurd h List.not_mem_nil
  | a :: L, hall, hm => by
    rw [List.foldr_cons]
    rcases hall a List.mem_cons_self with rfl | rfl
    · rw [Option.none_or]
      rcases List.mem_cons.mp hm with h | h
      · cases h
      · exact foldr_or_one x (fun a ha ↦ hall a (List.mem_cons_of_mem _ ha)) h
    · rfl

theorem lvWrite_get? (hf : ∀ l < 3, ∀ s < 3, NoWrap (y.bases l s) (24 * y.levelLen l s)) {lv : Levels}
    (hsz : ∀ l < 3, ∀ s < 3, (lv.get l s).size = y.levelLen l s) (d0 : DataMem) (p : BitVec 64) :
    (lvWrite y.bases lv d0).get? p = (lvSlots y.bases lv p).foldr Option.or (d0.get? p) :=
  get?_lvWrite _ _ _ _ fun l hl s hs ↦ by
    rw [hsz l hl s hs]; have := hf l hl s hs; unfold NoWrap at this; omega

/-- **A copy into one buffer of the levels**: the `n` written slots of `src`, their bytes, in
buffer `(l, s)` from slot `pos`, the output's other bytes those of `lv` over `d0`: `LvAt` of `lv'`,
`lv` with that buffer written. -/
theorem lvAt_copy (hf : ∀ l < 3, ∀ s < 3, NoWrap (y.bases l s) (24 * y.levelLen l s))
    (hap : ∀ l < 3, ∀ s < 3, ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') →
      Apart (y.bases l s) (24 * y.levelLen l s) (y.bases l' s') (24 * y.levelLen l' s'))
    {lv lv' : Levels} {l s pos : Nat} {src : Array (Option E)} (hl : l < 3) (hs : s < 3)
    (hsz : ∀ l < 3, ∀ s < 3, (lv.get l s).size = y.levelLen l s)
    (hother : ∀ l' < 3, ∀ s' < 3, (l', s') ≠ (l, s) → lv'.get l' s' = lv.get l' s')
    (hset : lv'.get l s = writeAt (lv.get l s) pos src) (hpos : pos + src.size ≤ y.levelLen l s)
    (hw : Written src src.size) {d0 d' : DataMem}
    (hout : ∀ p, y.Out p → ¬ InRange (y.bases l s + BitVec.ofNat 64 (24 * pos)) (24 * src.size) p →
      d'.get? p = (lvWrite y.bases lv d0).get? p)
    (hbytes : ∀ q < src.size, ∀ v, src[q]? = some (some v) → ∀ r < 24,
      d'.get? (y.bases l s + BitVec.ofNat 64 (24 * pos) + BitVec.ofNat 64 (24 * q + r)) = some (eByte v r)) :
    LvAt y d0 lv' d' := by
  have hsz' : ∀ l < 3, ∀ s < 3, (lv'.get l s).size = y.levelLen l s := fun l1 hl1 s1 hs1 ↦ by
    by_cases he : (l1, s1) = (l, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [hset, size_writeAt, hsz l1 hl1 s1 hs1]
    · rw [hother l1 hl1 s1 hs1 he, hsz l1 hl1 s1 hs1]
  have hnw := hf l hl s hs
  unfold NoWrap at hnw
  set X := y.bases l s + BitVec.ofNat 64 (24 * pos) with hX
  intro p hp
  rw [lvWrite_get? hf hsz']
  by_cases hin : (p - X).toNat < 24 * src.size
  · -- a copied byte: the part's
    have hXn : X.toNat = (y.bases l s).toNat + 24 * pos := by
      rw [hX, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := (y.bases l s).isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hin' := (inRange_iff (by omega)).mp hin
    set o := p.toNat - X.toNat with ho
    obtain ⟨v, hv⟩ := hw (o / 24) (by omega)
    have hpe : p = X + BitVec.ofNat 64 (24 * (o / 24) + o % 24) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * (o / 24) + o % 24) (by omega)]
      have := p.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hbyte := hbytes (o / 24) (by omega) v hv (o % 24) (Nat.mod_lt _ (by decide))
    rw [← hpe] at hbyte
    rw [hbyte]
    have hinB : (p - y.bases l s).toNat < 24 * y.levelLen l s := by
      have := (inRange_iff (x := y.bases l s) (a := p) hnw).mpr ⟨by omega, by omega⟩
      exact this
    have hslot : slotByte (y.bases l s) (lv'.get l s) p = some (eByte v (o % 24)) := by
      rw [hset, slotByte_writeAt _ (by rw [hsz l hl s hs]; exact hpos)
        (by rw [hsz l hl s hs]; omega), ← hX, ite_t hin]
      unfold slotByte
      have hpX : (p - X).toNat = o := by
        rw [BitVec.toNat_sub]; have := p.isLt; have := X.isLt; omega
      rw [ite_t (by rw [hpX]; omega), hpX, List.getD_eq_getElem?_getD, Array.getElem?_toList, hv]
      rfl
    symm
    refine foldr_or_one _ (fun a ha ↦ ?_) ?_
    · rw [lvSlots_eq] at ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hq1, hq2⟩ := mem_pairs9 hq
      by_cases he : (q.1, q.2) = (l, s)
      · obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [e1, e2, hslot]; exact .inr rfl
      · left
        apply slotByte_out
        rw [hsz' q.1 hq1 q.2 hq2]
        have hapq := hap l hl s hs q.1 hq1 q.2 hq2 (fun h ↦ he h.symm)
        have hnq := hf q.1 hq1 q.2 hq2
        unfold NoWrap at hnq
        unfold Apart at hapq
        intro hlt
        have := (inRange_iff (x := y.bases q.1 q.2) (a := p) hnq).mp hlt
        omega
    · rw [lvSlots_eq]
      exact List.mem_map.mpr ⟨(l, s), pairs9_mem hl hs, hslot⟩
  · -- elsewhere: as before
    rw [hout p hp hin, lvWrite_get? hf hsz]
    congr 1
    rw [lvSlots_eq, lvSlots_eq]
    refine List.map_congr_left fun q hq ↦ ?_
    obtain ⟨hq1, hq2⟩ := mem_pairs9 hq
    by_cases he : (q.1, q.2) = (l, s)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj he
      rw [e1, e2, hset, slotByte_writeAt _ (by rw [hsz l hl s hs]; exact hpos)
        (by rw [hsz l hl s hs]; omega), ← hX, ite_f hin]
    · rw [hother q.1 hq1 q.2 hq2 he]

/-- **Fresh levels write nothing.** -/
theorem lvAt_none (hf : ∀ l < 3, ∀ s < 3, NoWrap (y.bases l s) (24 * y.levelLen l s)) {d0 d : DataMem}
    (h : ∀ p, y.Out p → d.get? p = d0.get? p) : LvAt y d0 (noLevels y.lens) d := fun p hp ↦ by
  rw [h p hp, lvWrite_get? hf fun l hl s _ ↦ size_noLevels y.lens hl s]
  exact (foldr_or_none fun a ha ↦ by
    rw [lvSlots_eq] at ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact slotByte_noLevels _ (mem_pairs9 hq).1 _ _ _).symm

end

end ProverX64V3Clmul.Pool.Leaves
