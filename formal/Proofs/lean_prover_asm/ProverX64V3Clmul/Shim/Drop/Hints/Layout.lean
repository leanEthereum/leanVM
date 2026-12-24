module

public import ProverX64V3Clmul.Shim.Drop.Hints.Exec
public import ProverX64V3Clmul.Shim.Drop.Hints.Model
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Pool.Basic

/-!
# The hint map's drop: its context and the table's layout

`Cx`: what the run of `drop_glue::<HashMap<u32, Vec<RHint>>>` holds after its pushes: `Pre` for the
map at `h` (`objs`: its 32 bytes and the jump table) and its blocks, `Pushed`, the code placed,
`free`'s contract, the table well formed (`HintsTableOk`) and not the empty singleton. From it, the
table's block and the areas the drop reads in it (`Cx.group_in`, `Cx.bucket_in`), each full
bucket's `Vec<RHint>` and its elements (`Cx.elem_in`), and the blocks in the order the drop frees
them (`Cx.all_eq`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaRHintHashMap

@[expose] public section

/-- The jump table's address. -/
abbrev jtA [Kraken.Labels] : BitVec 64 := (Kraken.label! hintsJtLabel).toBitVec

/-- The drop's objects: the map's 32 bytes and the jump table. -/
abbrev objs [Kraken.Labels] (h : BitVec 64) : List Blk := [(h, 32), (jtA, 64)]

/-- **What the drop needs besides `Pre`**: the map at RDI, its blocks `all`, its table well formed,
the jump table's. -/
def HX [Kraken.Labels] (h : BitVec 64) (all : List Blk) (m : MachineData) : Prop :=
  reg m .rdi = h ∧ all = hintsBlocks m.dmem h ∧ HintsTableOk m.dmem h ∧ HintsJtAt m.dmem

/-- The control bytes' address. -/
abbrev ctl (m0 : MachineData) (h : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (fieldOf m0.dmem h 0)

/-- The bucket mask. -/
abbrev msk (m0 : MachineData) (h : BitVec 64) : Nat := fieldOf m0.dmem h 1

/-- The items. -/
abbrev itm (m0 : MachineData) (h : BitVec 64) : Nat := fieldOf m0.dmem h 3

/-- The frame's base. -/
abbrev fb [Kraken.Labels] (m0 : MachineData) : BitVec 64 := stackBelow m0 (hF.P + 8)

/-- The `t`th full bucket's address. -/
abbrev bk (m0 : MachineData) (h : BitVec 64) (t : Nat) : BitVec 64 :=
  bkt (ctl m0 h) (fiAt m0.dmem (ctl m0 h) (msk m0 h) t)

/-- The `t`th full bucket's `Vec<RHint>`: capacity, buffer, length. -/
abbrev vcap (m0 : MachineData) (h : BitVec 64) (t : Nat) : Nat := fieldOf m0.dmem (bk m0 h t) 1
abbrev vptr (m0 : MachineData) (h : BitVec 64) (t : Nat) : Nat := fieldOf m0.dmem (bk m0 h t) 2
abbrev vlen (m0 : MachineData) (h : BitVec 64) (t : Nat) : Nat := fieldOf m0.dmem (bk m0 h t) 3

/-- The `j`th `RHint` of the `t`th full bucket. -/
abbrev elem (m0 : MachineData) (h : BitVec 64) (t j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (vptr m0 h t) + BitVec.ofNat 64 (40 * j)

/-- The blocks of the `t`th full bucket's `RHint`s. -/
abbrev rbk (m0 : MachineData) (h : BitVec 64) (t j : Nat) : List Blk := rhintBlocks m0.dmem (elem m0 h t j)

/-- The blocks of the first `t` full buckets. -/
abbrev pre (m0 : MachineData) (h : BitVec 64) (t : Nat) : List Blk :=
  ups (bblk m0.dmem (ctl m0 h) (msk m0 h)) t

/-- The `t`th full bucket's `Vec`'s buffer. -/
abbrev vblk (m0 : MachineData) (h : BitVec 64) (t : Nat) : List Blk := vecBlock 40 (vcap m0 h t) (vptr m0 h t)

/-- **The run's context after the pushes.** -/
structure Cx [Host] (k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (h : BitVec 64)
    (m0 mp : MachineData) : Prop where
  V : Pre hF rt S σ (objs h) (hintsBlocks m0.dmem h) m0
  P : Pushed hF rt S σ m0 mp
  hp : Placed code k
  hdk : DfKept
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  rdi : reg m0 .rdi = h
  tab : HintsTableOk m0.dmem h
  jt : HintsJtAt m0.dmem
  mask : msk m0 h ≠ 0

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {h : BitVec 64} {m0 mp : MachineData}

omit [Host] in
theorem hF_ok : hF.Ok where
  saved := by decide
  loc := by decide

omit [Host] in
theorem bblk_eq (t : Nat) :
    bblk m0.dmem (ctl m0 h) (msk m0 h) t = ups (rbk m0 h t) (vlen m0 h t) ++ vblk m0 h t := rfl

omit [Host] in
/-- The blocks given back up to the `t`th full bucket's buffer. -/
theorem pfx_vec (t : Nat) :
    pre m0 h t ++ ups (rbk m0 h t) (vlen m0 h t) ++ vblk m0 h t = pre m0 h (t + 1) := by
  simp only [pre, ups_succ, bblk_eq, List.append_assoc]

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

theorem Cx.fi_len : (fi m0.dmem (ctl m0 h) (msk m0 h)).length = itm m0 h := (C.tab C.mask).2.2.1

theorem Cx.all_eq : hintsBlocks m0.dmem h = pre m0 h (itm m0 h) ++ [table (ctl m0 h) (msk m0 h)] :=
  hintsBlocks_eq C.mask C.fi_len

theorem Cx.table_mem : table (ctl m0 h) (msk m0 h) ∈ hintsBlocks m0.dmem h := by
  rw [C.all_eq]; exact List.mem_append_right _ List.mem_cons_self

/-- The blocks given back before the table's do not include it. -/
theorem Cx.table_not {d : List Blk} (hd : d <+: pre m0 h (itm m0 h)) : table (ctl m0 h) (msk m0 h) ∉ d := by
  have hn := C.V.nodup
  rw [C.all_eq, List.nodup_append] at hn
  exact fun hm ↦ hn.2.2 _ (hd.subset hm) _ List.mem_cons_self rfl

/-- **The table's block**: below the control bytes by the buckets' bytes, not wrapping around. -/
theorem Cx.table_nat :
    (table (ctl m0 h) (msk m0 h)).1.toNat + 32 * (msk m0 h + 1) = (ctl m0 h).toNat ∧
      (ctl m0 h).toNat + msk m0 h + 17 ≤ 2 ^ 64 := by
  have hnw := (C.V.blk C.table_mem).2.2
  unfold NoWrap table at hnw
  unfold table
  simp only at hnw ⊢
  have h1 : 32 * (msk m0 h + 1) < 2 ^ 64 := by omega
  have := BitVec.toNat_sub (ctl m0 h) (BitVec.ofNat 64 (32 * (msk m0 h + 1)))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at this
  rw [this] at hnw ⊢
  have := (ctl m0 h).isLt
  constructor <;> omega

/-- Group `g`'s 16 control bytes, `16 g` at most the mask, in the table's block. -/
theorem Cx.group_in {g : Nat} (hg : 16 * g ≤ msk m0 h) :
    Within (ctl m0 h + BitVec.ofNat 64 (16 * g)) 16 (table (ctl m0 h) (msk m0 h)).1
      (table (ctl m0 h) (msk m0 h)).2 := by
  obtain ⟨h1, h2⟩ := C.table_nat
  unfold Within
  rw [toNat_add_of_lt (by omega)]
  unfold table at h1 ⊢
  simp only at h1 ⊢
  omega

/-- Bucket `i`'s 32 bytes, `i` at most the mask, in the table's block. -/
theorem Cx.bucket_in {i : Nat} (hi : i ≤ msk m0 h) :
    Within (bkt (ctl m0 h) i) 32 (table (ctl m0 h) (msk m0 h)).1 (table (ctl m0 h) (msk m0 h)).2 ∧
      (bkt (ctl m0 h) i).toNat + 32 * (i + 1) = (ctl m0 h).toNat := by
  obtain ⟨h1, h2⟩ := C.table_nat
  unfold bkt Within
  unfold table at h1 ⊢
  simp only at h1 ⊢
  rw [KeccakGkr.toNat_sub_of_le (S := 32 * (i + 1)) (by omega)]
  omega

/-- The `t`th full bucket: at most the mask, full. -/
theorem Cx.fiAt_le {t : Nat} (ht : t < itm m0 h) :
    fiAt m0.dmem (ctl m0 h) (msk m0 h) t ≤ msk m0 h ∧
      bucketFull m0.dmem (ctl m0 h) (fiAt m0.dmem (ctl m0 h) (msk m0 h) t) = true := by
  have ht' : t < (fi m0.dmem (ctl m0 h) (msk m0 h)).length := by rw [C.fi_len]; exact ht
  unfold fiAt
  rw [List.getD_eq_getElem _ _ ht']
  exact fi_getElem_mem ht'

/-- **The `t`th full bucket's `Vec<RHint>`**: no longer than its capacity, each `RHint`'s tag below
`16`. -/
theorem Cx.vec {t : Nat} (ht : t < itm m0 h) :
    vlen m0 h t ≤ vcap m0 h t ∧ ∀ j < vlen m0 h t, wordOf m0.dmem (elem m0 h t j) 4 < 16 := by
  have ht' : t < (fi m0.dmem (ctl m0 h) (msk m0 h)).length := by rw [C.fi_len]; exact ht
  have hmem : fiAt m0.dmem (ctl m0 h) (msk m0 h) t ∈
      fullBuckets m0.dmem (ctl m0 h) (msk m0 h) (itm m0 h) := by
    rw [fullBuckets, ← fi, ← C.fi_len, List.take_length]
    unfold fiAt
    rw [List.getD_eq_getElem _ _ ht']
    exact List.getElem_mem ht'
  exact (C.tab C.mask).2.2.2 _ hmem

/-- The blocks given back up to the `j`th `RHint` of the `t`th full bucket. -/
theorem Cx.pfx_elem {t j : Nat} (ht : t < itm m0 h) (hj : j ≤ vlen m0 h t) :
    pre m0 h t ++ ups (rbk m0 h t) j <+: hintsBlocks m0.dmem h := by
  rw [C.all_eq]
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  refine List.IsPrefix.trans ?_ (ups_prefix _ (show t + 1 ≤ itm m0 h by omega))
  rw [ups_succ, bblk_eq]
  exact (List.prefix_append_right_inj _).mpr ((ups_prefix _ hj).trans (List.prefix_append _ _))

/-- The blocks given back up to the `t`th full bucket, the table's last. -/
theorem Cx.pfx_pre {t : Nat} (ht : t ≤ itm m0 h) : pre m0 h t <+: hintsBlocks m0.dmem h := by
  rw [C.all_eq]
  exact (ups_prefix _ ht).trans (List.prefix_append _ _)

/-- **The `t`th full bucket's buffer**, when it holds an `RHint`: a block of the map's, given back
after the `RHint`s'. -/
theorem Cx.vec_blk {t : Nat} (ht : t < itm m0 h) (hl : 0 < vlen m0 h t) :
    vcap m0 h t ≠ 0 ∧ (BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t) ∈ hintsBlocks m0.dmem h ∧
      ∀ j ≤ vlen m0 h t, (BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t) ∉ pre m0 h t ++ ups (rbk m0 h t) j := by
  have hc : vcap m0 h t ≠ 0 := by have := (C.vec ht).1; omega
  have hv : vblk m0 h t = [(BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t)] := by
    simp [vecBlock, hc]
  have hp : pre m0 h (t + 1) <+: hintsBlocks m0.dmem h := C.pfx_pre (by omega)
  refine ⟨hc, hp.subset (by rw [← pfx_vec, hv]; simp), fun j hj ↦ ?_⟩
  obtain ⟨r, hr⟩ := ups_prefix (rbk m0 h t) hj
  refine notin_of_pfx (r := r ++ vblk m0 h t) ?_ C.V.nodup (by rw [hv]; simp)
  rw [← List.append_assoc, List.append_assoc (pre m0 h t), hr, pfx_vec]
  exact hp

/-- **The `j`th `RHint`'s 40 bytes**, in its bucket's buffer. -/
theorem Cx.elem_in {t j : Nat} (ht : t < itm m0 h) (hj : j < vlen m0 h t) :
    Within (elem m0 h t j) 40 (BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t).1
      (BitVec.ofNat 64 (vptr m0 h t), 40 * vcap m0 h t).2 := by
  obtain ⟨-, hm, -⟩ := C.vec_blk ht (by omega)
  have hnw := (C.V.blk hm).2.2
  have hle := (C.vec ht).1
  unfold NoWrap at hnw
  simp only at hnw ⊢
  unfold Within
  have : 40 * j + 40 ≤ 40 * vcap m0 h t := by omega
  rw [toNat_add_of_lt (by omega)]
  omega

/-- An `RHint`'s blocks are the map's. -/
theorem Cx.rbk_mem {t j : Nat} (ht : t < itm m0 h) (hj : j < vlen m0 h t) {b : Blk} (hb : b ∈ rbk m0 h t j) :
    b ∈ hintsBlocks m0.dmem h :=
  (C.pfx_elem ht (show j + 1 ≤ vlen m0 h t by omega)).subset (by
    rw [ups_succ]; exact List.mem_append_right _ (List.mem_append_right _ hb))

end

end

end ProverX64V3Clmul.Shim.Drop.Hints
