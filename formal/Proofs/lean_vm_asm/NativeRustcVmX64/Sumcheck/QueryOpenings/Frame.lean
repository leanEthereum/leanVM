module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Exec
public import NativeRustcVmX64.Sumcheck.QueryOpenings.Model
public import NativeRustcVmX64.Sumcheck.Ctx
public import NativeRustcVm.MemLemmas
public meta import NativeRustcVmX64.Spec.Sumcheck

/-!
# `TState::query_openings`: the frame, the layout, a block's step (x86-64)

The function changes the output, the `TState`, the `MerkleW` and its stack only (`Chg`, its
postcondition's), keeping the 208-byte frame below the entry's RSP (`QF`). The precondition's
areas as numbers (`Lay`): every question of whether a byte lies in an area is then `omega`'s
(`inR`). A block without writes keeps the memory (`stepR`); a block with writes in the frame
or one more region (`step1`) keeps `QF` where the region is the function's to change; a call
keeps it where its changes miss the pushed registers (`QF.call`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript

@[expose] public section

/-- The frame. -/
abbrev fQ (m0 : MachineData) : BitVec 64 := stackBelow m0 208
/-- The `TState`, the output, the queries, their count, the `MerkleW`, the root's index. -/
abbrev tQ (m0 : MachineData) : BitVec 64 := reg m0 .rsi
abbrev outQ (m0 : MachineData) : BitVec 64 := reg m0 .rdi
abbrev posQ (m0 : MachineData) : BitVec 64 := reg m0 .rcx
abbrev nQ (m0 : MachineData) : Nat := (reg m0 .r8).toNat
abbrev mwQ (m0 : MachineData) : BitVec 64 := reg m0 .r9
abbrev iQ (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- A word of the frame. -/
abbrev FW (m0 d : MachineData) (o : Nat) (w : UInt64) : Prop :=
  NativeRustcVm.WordAt d.dmem (off (fQ m0) o) w

section
variable [Labels]

/-- What the function changes: the output, the `TState`, the `MerkleW`, the stack. -/
def Chg (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (outQ m0) rowsBytes q ∨ NativeRustcVm.InRange (tQ m0) tstateBytes q ∨
    NativeRustcVm.InRange (mwQ m0) merkleBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 queryOpeningsStack) queryOpeningsStack q

/-- **The function's frame**, RSP at offset `o`, the memory changed only where it may be. -/
structure QF (m0 : MachineData) (o : Nat) (d : MachineData) : Prop where
  frame : Frame m0 208 slots o d
  same : NativeRustcVm.SameOutside m0.dmem d.dmem (Chg m0)

/-- The precondition's areas as numbers: the stack below RSP (and the return address), the
`TState`, the output, the `MerkleW`, the proof area, the queries, the round constants, each not
wrapping, apart from each other where the function needs it. -/
structure Lay (m0 : MachineData) (a : NativeRustcVm.Region) : Prop where
  sp : 1184 ≤ (rspOf m0).toNat
  sp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  nwT : (tQ m0).toNat + 728 ≤ 2 ^ 64
  nwO : (outQ m0).toNat + 48 ≤ 2 ^ 64
  nwM : (mwQ m0).toNat + 19888 ≤ 2 ^ 64
  nwA : a.addr.toNat + a.size ≤ 2 ^ 64
  nwP : (posQ m0).toNat + 8 * nQ m0 ≤ 2 ^ 64
  nwRc : rcAddr.toNat + 192 ≤ 2 ^ 64
  sT : (tQ m0).toNat + 728 ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ (tQ m0).toNat
  sO : (outQ m0).toNat + 48 ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ (outQ m0).toNat
  sM : (mwQ m0).toNat + 19888 ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ (mwQ m0).toNat
  sA : a.addr.toNat + a.size ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ a.addr.toNat
  sP : (posQ m0).toNat + 8 * nQ m0 ≤ (rspOf m0).toNat - 1184 ∨
    (rspOf m0).toNat + 8 ≤ (posQ m0).toNat
  sRc : rcAddr.toNat + 192 ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ rcAddr.toNat
  tO : (tQ m0).toNat + 728 ≤ (outQ m0).toNat ∨ (outQ m0).toNat + 48 ≤ (tQ m0).toNat
  tM : (tQ m0).toNat + 728 ≤ (mwQ m0).toNat ∨ (mwQ m0).toNat + 19888 ≤ (tQ m0).toNat
  tA : (tQ m0).toNat + 728 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (tQ m0).toNat
  tRc : (tQ m0).toNat + 728 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (tQ m0).toNat
  oM : (outQ m0).toNat + 48 ≤ (mwQ m0).toNat ∨ (mwQ m0).toNat + 19888 ≤ (outQ m0).toNat
  oA : (outQ m0).toNat + 48 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (outQ m0).toNat
  oRc : (outQ m0).toNat + 48 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (outQ m0).toNat
  mA : (mwQ m0).toNat + 19888 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ (mwQ m0).toNat
  mRc : (mwQ m0).toNat + 19888 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (mwQ m0).toNat
  pM : (posQ m0).toNat + 8 * nQ m0 ≤ (mwQ m0).toNat ∨
    (mwQ m0).toNat + 19888 ≤ (posQ m0).toNat

end

/-- The environment of a block in the body: the frame, and the regions `rest`. -/
abbrev envQ (m0 d : MachineData) (rest : List (BitVec 64 × Nat)) (ret : BitVec 64 := 0) : Env :=
  frameEnv m0 d 208 rest (fun _ ↦ 0) ret

end

public section

theorem stack_eq : queryOpeningsStack = 1184 := rfl

theorem le_insD : 208 + insDStack ≤ queryOpeningsStack := by native_decide
theorem le_leaf : 208 + keccak256WordsLeafStack ≤ queryOpeningsStack := by native_decide
theorem le_climb : 208 + climbLevelStack ≤ queryOpeningsStack := by native_decide

theorem fQ_toNat {m0 : MachineData} (h : 208 ≤ (rspOf m0).toNat) :
    (fQ m0).toNat = (rspOf m0).toNat - 208 := stackBelow_toNat h

/-- **Bytes of an area**, when it does not wrap: an interval of addresses. -/
theorem inR {x q : BitVec 64} {n : Nat} (h : x.toNat + n ≤ 2 ^ 64) :
    NativeRustcVm.InRange x n q ↔ x.toNat ≤ q.toNat ∧ q.toNat < x.toNat + n :=
  inRange_iff' h

/-- Offset `j` of an area, as a number. -/
theorem off_toNat {x : BitVec 64} {j : Nat} (h : x.toNat + j < 2 ^ 64) :
    (off x j).toNat = x.toNat + j := toNat_off h

/-- Bytes kept where the changes miss the area they lie in. -/
theorem bytes_keep {d d' : Mem 64} {x : BitVec 64} {bs : List UInt8} {R : BitVec 64 → Prop}
    (h : NativeRustcVm.BytesAt d x bs) (hs : NativeRustcVm.SameOutside d d' R)
    (hnw : x.toNat + bs.length ≤ 2 ^ 64)
    (hR : ∀ q, R q → ¬ (x.toNat ≤ q.toNat ∧ q.toNat < x.toNat + bs.length)) :
    NativeRustcVm.BytesAt d' x bs :=
  NativeRustcVm.BytesAt.of_sameOutside h hs fun i hi hq ↦ hR _ hq (by
    rw [show x + BitVec.ofNat 64 i = off x i from rfl, toNat_off (by omega)]
    omega)

theorem word_keep {d d' : Mem 64} {x : BitVec 64} {w : UInt64} {R : BitVec 64 → Prop}
    (h : NativeRustcVm.WordAt d x w) (hs : NativeRustcVm.SameOutside d d' R)
    (hnw : x.toNat + 8 ≤ 2 ^ 64) (hR : ∀ q, R q → ¬ (x.toNat ≤ q.toNat ∧ q.toNat < x.toNat + 8)) :
    NativeRustcVm.WordAt d' x w :=
  bytes_keep h hs hnw hR

theorem words_keep {d d' : Mem 64} {x : BitVec 64} {ws : List UInt64} {R : BitVec 64 → Prop}
    (h : NativeRustcVm.WordsAt d x ws) (hs : NativeRustcVm.SameOutside d d' R)
    (hnw : x.toNat + 8 * ws.length ≤ 2 ^ 64)
    (hR : ∀ q, R q → ¬ (x.toNat ≤ q.toNat ∧ q.toNat < x.toNat + 8 * ws.length)) :
    NativeRustcVm.WordsAt d' x ws :=
  bytes_keep h hs (by rw [length_flatMap_wordBytes]; omega)
    (by rw [length_flatMap_wordBytes]; exact hR)

theorem node_keep {d d' : Mem 64} {x : BitVec 64} {n : NodeW} {R : BitVec 64 → Prop}
    (h : NodeAt d x n) (hs : NativeRustcVm.SameOutside d d' R) (hnw : x.toNat + 40 ≤ 2 ^ 64)
    (hR : ∀ q, R q → ¬ (x.toNat ≤ q.toNat ∧ q.toNat < x.toNat + 40)) : NodeAt d' x n := by
  refine ⟨word_keep h.1 hs (by omega) fun q hq h' ↦ hR q hq (by omega), ?_⟩
  have hx8 : (off x 8).toNat = x.toNat + 8 := toNat_off (by omega)
  refine words_keep h.2 hs (by rw [hx8]; simp; omega) fun q hq h' ↦ hR q hq ?_
  rw [hx8] at h'
  simp at h'
  omega

theorem nodes_keep {d d' : Mem 64} {x : BitVec 64} {ns : List NodeW} {R : BitVec 64 → Prop}
    (h : NodesAt d x ns) (hs : NativeRustcVm.SameOutside d d' R)
    (hnw : x.toNat + 40 * ns.length ≤ 2 ^ 64)
    (hR : ∀ q, R q → ¬ (x.toNat ≤ q.toNat ∧ q.toNat < x.toNat + 40 * ns.length)) :
    NodesAt d' x ns := by
  intro i hi
  have hxi : (off x (nodeBytes * i)).toNat = x.toNat + 40 * i := by
    rw [toNat_off (by unfold nodeBytes; omega)]; rfl
  refine node_keep (h i hi) hs (by rw [hxi]; omega) fun q hq h' ↦ hR q hq ?_
  rw [hxi] at h'
  omega

/-- The rows kept where the changes miss their record, their bytes in the proof area and their
positions. -/
theorem rows_keep {d d' : Mem 64} {r : BitVec 64} {a : NativeRustcVm.Region} {m : BitVec 64}
    {rows : RowsW} {R : BitVec 64 → Prop} (h : RowsAt d r a m rows)
    (hs : NativeRustcVm.SameOutside d d' R) (hr : r.toNat + 48 ≤ 2 ^ 64)
    (ha : a.addr.toNat + a.size ≤ 2 ^ 64) (hm : m.toNat + 1808 ≤ 2 ^ 64)
    (hR : ∀ q, R q → ¬ (r.toNat ≤ q.toNat ∧ q.toNat < r.toNat + 48) ∧
      ¬ (a.addr.toNat ≤ q.toNat ∧ q.toNat < a.addr.toNat + a.size) ∧
      ¬ (m.toNat ≤ q.toNat ∧ q.toNat < m.toNat + 1808)) : RowsAt d' r a m rows := by
  have hw : ∀ o, o + 8 ≤ 48 → ∀ {w : UInt64}, NativeRustcVm.WordAt d (off r o) w →
      NativeRustcVm.WordAt d' (off r o) w := fun o ho w hw' ↦ by
    have ho' : (off r o).toNat = r.toNat + o := toNat_off (by omega)
    exact word_keep hw' hs (by omega) fun q hq h' ↦ (hR q hq).1 (by omega)
  obtain ⟨q0, hq0, hp, hl, hb, hin⟩ := h.bytes
  have hpos := h.positions
  refine ⟨⟨q0, hq0, ?_, ?_, ?_, hin⟩, hw 16 (by omega) h.positions_ptr,
    hw 24 (by omega) h.positions_len, ⟨hpos.1, ?_⟩, hw 32 (by omega) h.row,
    hw 40 (by omega) h.zeros, h.width_le, h.bytes_len⟩
  · have := hw 0 (by omega) (w := UInt64.ofBitVec q0) (by rwa [off_zero]); rwa [off_zero] at this
  · exact hw 8 (by omega) hl
  · rcases Nat.eq_zero_or_pos rows.bytes.length with h0 | h0
    · intro i hi; omega
    · obtain ⟨h1, h2⟩ := hin h0
      exact bytes_keep hb hs (by omega) fun q hq h' ↦ (hR q hq).2.1 (by omega)
  · have hl : 8 * rows.positions.toList.length ≤ 1808 := by
      have := hpos.1; unfold queryCap at this; omega
    exact words_keep hpos.2 hs (by omega) fun q hq h' ↦ (hR q hq).2.2 (by omega)

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

theorem pre_stack (h : QueryOpeningsPre a s Q m0) : StackOk m0 queryOpeningsStack := h.1
theorem pre_rc (h : QueryOpeningsPre a s Q m0) : RcAt m0 queryOpeningsStack := h.2.1
theorem pre_ts (h : QueryOpeningsPre a s Q m0) : TStateAt m0.dmem (tQ m0) a s := h.2.2.1
theorem pre_tok (h : QueryOpeningsPre a s Q m0) : TStateOk m0 (tQ m0) a queryOpeningsStack :=
  h.2.2.2.1
theorem pre_width (h : QueryOpeningsPre a s Q m0) :
    ∀ root, s.roots[iQ m0]? = some root → root.width ≤ maxLeafWords := h.2.2.2.2.1
theorem pre_size (h : QueryOpeningsPre a s Q m0) : Q.size = nQ m0 := h.2.2.2.2.2.1
theorem pre_cap (h : QueryOpeningsPre a s Q m0) : Q.size ≤ queryCap := h.2.2.2.2.2.2.1
theorem pre_qs (h : QueryOpeningsPre a s Q m0) : NativeRustcVm.WordsAt m0.dmem (posQ m0) Q.toList :=
  h.2.2.2.2.2.2.2.1
theorem pre_out (h : QueryOpeningsPre a s Q m0) : OutOk m0 (tQ m0) a (outQ m0) rowsBytes queryOpeningsStack :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem pre_mw (h : QueryOpeningsPre a s Q m0) : OutOk m0 (tQ m0) a (mwQ m0) merkleBytes queryOpeningsStack :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pre_got (h : QueryOpeningsPre a s Q m0) :
    GotAt m0 queryOpeningsStack [(tQ m0, tstateBytes), (a.addr, a.size), (outQ m0, rowsBytes),
      (mwQ m0, merkleBytes), (rcAddr, 192)] ["memcpy", "memset"] :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ctx (h : QueryOpeningsPre a s Q m0) : Ctx m0 (tQ m0) a queryOpeningsStack 208 :=
  ⟨pre_stack h, pre_rc h, pre_tok h, (pre_ts h).footprint, by decide⟩

-- One `simp only` set unfolds each of the precondition's area facts.
set_option linter.unusedSimpArgs false in
/-- **The layout** the precondition gives. -/
theorem lay (h : QueryOpeningsPre a s Q m0) : Lay m0 a := by
  have hs : (stackBelow m0 1184).toNat = (rspOf m0).toNat - 1184 :=
    stackBelow_toNat (by have := (pre_stack h).1; rw [stack_eq] at this; exact this)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- `sp`
    have hx : queryOpeningsStack ≤ (rspOf m0).toNat := (pre_stack h).1
    rw [stack_eq] at hx
    omega
  · -- `sp8`
    exact (pre_stack h).2.1
  · -- `nwT`
    have hx := (pre_ts h).footprint.1.2
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `nwO`
    have hx := (pre_out h).2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `nwM`
    have hx := (pre_mw h).2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `nwA`
    have hx := (pre_ts h).footprint.2.1.2
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `nwP`
    have hx : NativeRustcVm.NoWrap (posQ m0) (8 * nQ m0) := h.2.2.2.2.2.2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `nwRc`
    have hx := (pre_rc h).2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `sT`
    have hx := (pre_tok h).1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `sO`
    have hx := (pre_out h).2.2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `sM`
    have hx := (pre_mw h).2.2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `sA`
    have hx := (pre_tok h).2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `sP`
    have hx : NativeRustcVm.Apart (posQ m0) (8 * nQ m0) (stackBelow m0 queryOpeningsStack) (queryOpeningsStack + 8) := h.2.2.2.2.2.2.2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `sRc`
    have hx := (pre_rc h).2.2
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `tO`
    have hx := (pre_out h).2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `tM`
    have hx := (pre_mw h).2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `tA`
    have hx := (pre_ts h).footprint.2.2
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `tRc`
    have hx := (pre_tok h).2.2
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `oM`
    have hx : NativeRustcVm.Apart (outQ m0) rowsBytes (mwQ m0) merkleBytes := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `oA`
    have hx := (pre_out h).2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `oRc`
    have hx := (pre_out h).2.2.2.2.2
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `mA`
    have hx := (pre_mw h).2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `mRc`
    have hx := (pre_mw h).2.2.2.2.2
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
  · -- `pM`
    have hx : NativeRustcVm.Apart (posQ m0) (8 * nQ m0) (mwQ m0) merkleBytes := h.2.2.2.2.2.2.2.2.2.2.1
    simp only [NativeRustcVm.Apart, NativeRustcVm.NoWrap, NativeRustcX64.NoWrap, NativeRustcX64.Apart, tstateBytes, rowsBytes, merkleBytes, queryCap, nodeBytes, stack_eq, hs] at hx
    omega
end

end

end NativeRustcVmX64.Sumcheck.QueryOpenings
