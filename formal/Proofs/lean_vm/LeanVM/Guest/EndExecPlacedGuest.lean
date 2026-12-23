/-
  LeanVM.Guest.EndExecPlacedGuest

  The placed writes' fresh cells on the deployed guest: a cell the frame walk does not know written holds, on the
  reference, a canonical value slot.
-/

module

public import LeanVM.Guest.EndExecPlaced
public import LeanVM.Guest.EndExecX
public import LeanVM.Guest.CoreMode.FrameFresh
public import LeanVM.Guest.B1.Sig.PlacedZeroFns
public import LeanVM.Guest.Memory.DeadGuest
import all LeanVM.Guest.CoreMode.Gen.FrameTab
import LeanVM.Guest.Bridge.StepRule
import LeanVM.Guest.Bridge.PairEvery
import LeanVM.Guest.Bridge.FrameMap
import LeanVM.Guest.Bridge.JumpCellsPack
import LeanVM.Guest.EndExecEntry
import LeanVM.Guest.EndExecPro
import LeanVM.Guest.SoundBase
public import LeanVM.Guest.JumpTable
import LeanVM.Guest.Bytecode
import LeanVM.Guest.B2C.B2
import LeanVM.Prover.ExecuteComplete

/-!
# The placed writes' fresh cells

At a state of the tracks at an offset of a function on the core route whose instruction is a placed `KECCAK`, the
tree track's top frame (`trackAt_X`) is an honest instance of the function (`RefOk.frames`), with the `KECCAK`'s atom
among its events left, its outputs at the frame's cells from the instruction's `out` (`Bridge.keccak_atom_at`). A cell
`out + k` the frame walk does not know written is one of the function's fresh cells (`CoreMode.knownW_fresh`, the
walk being the one core data at the function's entry carries, `CoreMode.frameOf`); the checks on those (`FreshOk`)
put it in `main_loop2`, `main_loop3` or `sp_layer`, within the frame, on no hint-only cell and on no output
`B1.Sig.PlacedZero.badList` excludes but the dead values (`badNonDead`). So the output is at byte `0`, its second
cell a canonical slot (`B1.Sig.PlacedZero.placedZero_insts`; for a dead value `Memory.atomDeadOk` gives the byte and
the reference tree's canonical dead values, `Ref.Ok.dead`, the slot), and the frame holds it at the cell
(`FrameHolds.val`): `placedZeroRef_X`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (FnAl ProgAl entOf alOf alignA fnAl ctxOf extraOf)
open LeanVM.Guest.B2C (idxOf entryOf fsN fn_of_idx cellJ namedOf)
open LeanVM.Guest.B1.Sig.PlacedZero (badList)
open LeanVM.Guest.Value.Keccak (SlotTail)
open LeanVM.Prover.Exec

@[expose] public section

/-! ## A placed write's slot -/

/-- A write at byte `0` leaves no byte of its first cell past its value. -/
theorem pastZero_zero_zero (w : E) : PastZero 0 0 w := fun _ _ hout ↦
  (hout ⟨by omega, by unfold keccakValueBytes; omega⟩).elim

/-- The bytes `4` to `7` of a lane below `2^32`. -/
theorem wordBytes_hi {L : UInt64} (h : L >>> 32 = 0) {q : ℕ} (hq : 4 ≤ q) (hq8 : q < 8) :
    (Protocol.KeccakHash.wordBytes L)[q]? = some 0 := by
  have hL : L.toNat < 2 ^ 32 := by
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_shiftRight] at this
    simp only [UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp (by simpa using this)
  simp only [Protocol.KeccakHash.wordBytes, List.getElem?_map, List.getElem?_range hq8, Option.map_some,
    Option.some.injEq]
  have hz : L >>> (8 * q).toUInt64 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have h64 : (8 * q).toUInt64.toNat % 64 = 8 * q := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    rw [h64, UInt64.toNat_zero, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    calc L.toNat < 2 ^ 32 := hL
      _ ≤ 2 ^ (8 * q) := Nat.pow_le_pow_right (by native_decide) (by omega)
  rw [hz]
  rfl

/-- **A write at byte `0` whose second cell is a canonical slot** leaves zero past its value there. -/
theorem pastZero_zero_one {w : E} (h : SlotTail w) : PastZero 0 1 w := by
  intro p hp hout
  have h2 : 4 ≤ p := by unfold keccakValueBytes at hout; omega
  rw [Value.Keccak.cellBytes, h.2]
  have hl : (K.toBytes (w.limb 0)).length = 8 := by simp [K.toBytes, Protocol.KeccakHash.wordBytes]
  by_cases h8 : p < 8
  · rw [List.getElem?_append_left (by rw [hl]; exact h8)]
    exact wordBytes_hi h.1 h2 h8
  · rw [List.getElem?_append_right (by rw [hl]; omega), hl]
    have h0 : K.toBytes 0 = List.replicate 8 0 := by native_decide
    rw [h0, List.getElem?_replicate, ite_eq_left (by omega)]

/-! ## The fresh cells' checks -/

/-- **The bad values that are not dead** (`Memory.deadList`): the dead ones are canonical on the reference tree
(`Ref.Ok.dead`), so their certificate cells need no check. -/
def badNonDead (f : FnId) : List V := (badList f).filter (· ∉ deadList f)

/-- **The checks on the frame walks' fresh cells**: each of `main_loop2`, `main_loop3` or `sp_layer`, within the
frame past its header, on no hint-only cell, and on no certificate cell of an output of `badNonDead`. -/
def FreshOk : Prop :=
  ∀ j < nFns, ∀ o ∈ CoreMode.freshOf j,
    ((coreOf j).id = fn_idx% «main_loop2» ∨ (coreOf j).id = fn_idx% «main_loop3» ∨
      (coreOf j).id = fn_idx% «sp_layer») ∧ 2 ≤ o ∧ o < fsN j ∧ (∀ p ∈ extraOf j, p.2 ≠ o) ∧
    ∀ v ∈ badNonDead (coreOf j).id, v.idx < 2 ^ 30 ∧ (certOf j).locs.getD v.idx 0 ≠ o

/-- A compiled function is the one at its entry. -/
theorem fn_eq_of_entry {fc : CompiledFunction} (hf : fc ∈ Data.functions) {j : ℕ} (hj : j < nFns)
    (he : fc.entryPc = (fnOf j).entryPc) : fc = fnOf j := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hf
  have hl := End.functions_length
  have hnf : fnOf n = Data.functions[n] := by
    unfold fnOf
    rw [Check.nth_eq (by omega)]
  have : n = j := fnOf_entry_inj (by omega) hj (by rw [hnf]; exact he)
  subst this
  exact hnf.symm

theorem mem_of_lookup {l : List (ℕ × ℕ)} {a b : ℕ} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- A cell of the certificate is below `2^20`. -/
theorem getD_lt {locs : List ℕ} (h : ∀ c ∈ locs, Nat.blt c (2 ^ Bridge.cellBits) = true) (i : ℕ) :
    locs.getD i 0 < 2 ^ Bridge.cellBits := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : locs[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hi)

/-- **The fresh cells' checks of function `j`**, its fresh cells the bits of `s`, for the kernel: none, or `j` one
of the three functions, no cell below `2` or from the frame's size on, no hint-only cell and no `badNonDead` output's
certificate cell among them. -/
noncomputable def freshChk (j s : ℕ) : Bool :=
  Nat.beq s 0 ||
    ((coreOf j).id == fn_idx% «main_loop2» || (coreOf j).id == fn_idx% «main_loop3» ||
        (coreOf j).id == fn_idx% «sp_layer») &&
      Nat.beq (s >>> fsN j) 0 && Nat.beq (s &&& 3) 0 && (extraOf j).all (fun p ↦ !s.testBit p.2) &&
      (badNonDead (coreOf j).id).all fun v ↦ Nat.blt v.idx (2 ^ 30) && !s.testBit ((certOf j).locs.getD v.idx 0)

/-- **The checks of every function on the core route**, in one pass over the frame walks' table: a function
without fresh cells stops at `Nat.beq s 0`. -/
theorem freshChk_tab :
    (CoreMode.frameTab.zipIdx.all fun p ↦ p.1.elim true fun Fn ↦ freshChk p.2 Fn.fresh) = true := by
  native_decide

theorem freshOk_of_chk {j o s : ℕ} (hc : freshChk j s = true) (ho : s.testBit o = true) :
    ((coreOf j).id = fn_idx% «main_loop2» ∨ (coreOf j).id = fn_idx% «main_loop3» ∨
      (coreOf j).id = fn_idx% «sp_layer») ∧ 2 ≤ o ∧ o < fsN j ∧ (∀ p ∈ extraOf j, p.2 ≠ o) ∧
    ∀ v ∈ badNonDead (coreOf j).id, v.idx < 2 ^ 30 ∧ (certOf j).locs.getD v.idx 0 ≠ o := by
  simp only [freshChk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, List.all_eq_true,
    Bool.not_eq_true', Nat.blt_eq] at hc
  rcases hc with h0 | ⟨⟨⟨⟨hid, hsh⟩, h3⟩, hx⟩, hbad⟩
  · subst h0; simp at ho
  refine ⟨or_assoc.mp hid, ?_, ?_, fun p hp he ↦ ?_, fun v hv ↦ ⟨(hbad v hv).1, fun he ↦ ?_⟩⟩
  · by_contra hlt
    have h := congrArg (Nat.testBit · o) h3
    simp only [Nat.testBit_and, ho, Bool.true_and, Nat.zero_testBit] at h
    rcases (by omega : o = 0 ∨ o = 1) with rfl | rfl <;> exact absurd h (by native_decide)
  · by_contra hge
    have h := congrArg (Nat.testBit · (o - fsN j)) hsh
    simp only [Nat.testBit_shiftRight, Nat.add_sub_cancel' (Nat.le_of_not_lt hge), ho, Nat.zero_testBit] at h
    exact absurd h (by native_decide)
  · have := hx p hp
    rw [he, ho] at this
    exact absurd this (by native_decide)
  · have := (hbad v hv).2
    rw [he, ho] at this
    exact absurd this (by native_decide)

/-- **The fresh cells' checks hold** on the deployed guest. -/
theorem freshOk_guest : FreshOk := by
  intro j _ o ho
  unfold CoreMode.freshOf at ho
  cases hF : CoreMode.frameOf j with
  | none => rw [hF] at ho; cases ho
  | some Fn =>
    rw [hF] at ho
    have hs : Fn.fresh.testBit o = true := (List.mem_filter.mp ho).2
    have hmem : (some Fn, j) ∈ CoreMode.frameTab.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      unfold CoreMode.frameOf at hF
      rw [List.getD_eq_getElem?_getD] at hF
      cases ht : CoreMode.frameTab[j]? with
      | none => rw [ht] at hF; cases hF
      | some x => rw [ht] at hF; simp only [Option.getD_some] at hF; rw [hF]
    have hc := List.all_eq_true.mp freshChk_tab _ hmem
    exact freshOk_of_chk hc hs

/-! ## The route -/

/-- **A placed write's cells the frame walk does not know written are zero past its value on the reference**, on
the deployed alignment, given the checks on the fresh cells. -/
theorem placedZeroRef_X {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} {Y : Ref → St → Prop}
    (certs : ModeCerts Ks Km E0) (hKs : ∀ K ∈ Ks, K.F.entry ≠ 0)
    (hP : ProgAl guestProgram coreProgram alignA) (hmain : entOf alignA fn_idx% «main» = End.mainEntry)
    (hJ : JumpCellsAt alignA) (hL : AlLayout alignA) (hfr : FreshOk) :
    PlacedZeroRef Ks (XOf Y) := by
  intro r hr K hK Cf hCf hent s i hon hi hpc hacc m0 m1 m2 m3 tail b8 cap out x0 x1 f c hcode hc k hk hkw
  obtain ⟨fc, hf, hcodeK, hentry, -⟩ := certs.fn K hK
  have hif : i < fc.instructionCount := by
    rw [← CompiledFunction.length_code (CompiledFunction.wellChunked_of_mem hf), ← hcodeK]; exact hi
  have hge : proLen ≤ s.steps := by
    rcases hon.1.1 with ⟨hlt, hpcs, -⟩ | ⟨hge, -⟩
    · have := consecutive_entry functions_consecutive _ f0_mem fc hf (by rw [f0_entry']; omega)
        (by rw [f0_entry']; show fc.entryPc < 0 + proLen; omega)
      rw [f0_entry'] at this
      exact absurd (hentry.trans this) (hKs K hK)
    · exact hge
  have hpcf := guest_pc_lt hf hif
  obtain ⟨done, e, st, htr⟩ := trackAt_X hP hmain hJ hL hr hon hge (by omega)
  obtain ⟨e', st', hst, hE, hfp, hat⟩ := htr.top
  obtain ⟨rfl, rfl⟩ := List.cons.inj hst
  obtain ⟨rd, hH, hXh⟩ := hr.honest
  obtain ⟨hI, j, bufs, kids, vs, hj, hIt, hfn, hw, hF⟩ :=
    htr.frames hr.name hH hXh.covers e List.mem_cons_self
  -- the frame's function is `K`'s
  have hentK : entryOf e.I.t.name = K.F.entry := by
    obtain ⟨off, hpcoff, p, hal, -⟩ := hat
    obtain ⟨cf, hcf, hcent, hcentry, hlen⟩ := hL _ _ hE.find
    obtain ⟨ins, hins⟩ := hP.code_at hE.find hal
    have hoff : off < cf.instructionCount := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hins).1 hlen
    rw [hcent] at hpcoff
    have heq : cf.entryPc = fc.entryPc := by
      rcases le_total cf.entryPc fc.entryPc with h1 | h1
      · exact (consecutive_entry functions_consecutive cf hcf fc hf h1 (by omega)).symm
      · exact consecutive_entry functions_consecutive fc hf cf hcf h1 (by omega)
    rw [hcentry, heq, hentry]
  obtain ⟨i0, rfl, hi0, hid, hfind0, hc0, -, -, -, hjn⟩ := fn_of_idx hj
  have hfj : (fnOf (i0 + 1)).entryPc = K.F.entry := by rw [← B2C.entryOf_of hj, hentK]
  have hfc : fc = fnOf (i0 + 1) := fn_eq_of_entry hf hjn (by rw [← hentry, hfj])
  -- the core data's certificate cells
  obtain ⟨j0, hj0, he0, -, hfr0, -, hb0, -⟩ := hCf
  have hjj : i0 + 1 = j0 := fnOf_entry_inj hjn hj0 (by rw [hfj, ← hent, he0])
  subst hjj
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb0
  obtain ⟨⟨⟨hb0, -⟩, -⟩, -⟩ := hb0
  simp only [CoreMode.honB, CoreMode.honAt, CoreMode.stmtsAll_eq, Bool.and_eq_true, List.all_eq_true] at hb0
  obtain ⟨⟨⟨⟨⟨⟨⟨hlocs, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb0
  -- the cell is a fresh one
  rw [hcodeK, hfc] at hcode hkw hacc
  have hfresh := CoreMode.knownW_fresh hfr0 hacc hcode hc hk hkw
  obtain ⟨hfn3, hlo, hhi, hex, hbad⟩ := hfr _ hjn _ hfresh
  -- the `KECCAK`'s atom on the frame's path
  have hA : alignA e.I.t.name = fnAl (i0 + 1) := Bridge.alignA_of hj
  have hins : (alignA e.I.t.name).code[s.pc - entOf alignA e.I.t.name]? =
      some (.keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f) := by
    have he1 : entOf alignA e.I.t.name = (fnOf (i0 + 1)).entryPc := by rw [entOf, hA]; rfl
    rw [he1, hpc, hfj, Nat.add_sub_cancel_left, hA]
    exact hcode
  obtain ⟨ins, outs, hmem, hlen, hloc⟩ := Bridge.keccak_atom_at hP htr hins
  have hkl : k < outs.length := by
    rw [hlen]
    simpa [Core.keccakOutCount, KeccakFlagBits.written, hc] using hk
  have hlock : (ctxOf (i0 + 1)).locAt outs[k].idx = out + k := by
    have := hloc k hkl
    rwa [hA] at this
  have hname : (coreOf (i0 + 1)).id = e.I.t.name := by rw [hc0]; exact hid
  -- no hint-only cell
  have hx : (extraOf (i0 + 1)).lookup outs[k].idx = none := by
    cases hlk : (extraOf (i0 + 1)).lookup outs[k].idx with
    | none => rfl
    | some c' =>
      have hl' : (ctxOf (i0 + 1)).locAt outs[k].idx = c' := by
        simp only [Bridge.AlignCtx.locAt, ctxOf, Bridge.AlignCtx.ofData] at hlock ⊢
        rw [hlk]; rfl
      exact absurd (hl'.symm.trans hlock) (hex _ (mem_of_lookup hlk))
  -- its slot, on the honest tree
  have hmes : Ev.atom (.keccak ins outs f) ∈ e.pre ++ e.es := List.mem_append_right _ hmem
  have hev : Ev.atom (.keccak ins outs f) ∈ e.I.t.events coreProgram := by
    rw [hIt, events_node hE.find hw]
    exact hmes
  have hcell' : outs[k].idx < 2 ^ 30 → cellJ (i0 + 1) outs[k] = out + k := fun hidx ↦
    (Bridge.locAt_ofData (List.all_eq_true.mpr hlocs) hx hidx).symm.trans hlock
  -- the dead outputs are canonical on the reference tree, the others fresh slots
  have hdead : outs[k] ∈ deadList e.I.t.name → c.val = 0 ∧ (k = 1 → SlotTail (e.σ outs[k])) := fun hd ↦ by
    have hok := atomDeadOk_of_walk (D := deadList) deadOk_guest hE.find hw hmes
    simp only [atomDeadOk] at hok
    have h1 := List.all_eq_true.mp hok _ hd
    rw [Bool.and_eq_true] at h1
    have h2 := h1.2
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · have hout : outs.contains outs[k] = true := List.elem_eq_true_of_mem (List.getElem_mem hkl)
      rw [hout] at h2
      exact absurd h2 (by native_decide)
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h2
      have hc' : c = 0 := Option.some.inj (hc.symm.trans (beq_iff_eq.mp h2.1.1.1))
      refine ⟨by rw [hc']; rfl, fun _ ↦ ?_⟩
      exact Bridge.every_insts _ _ _ hr.dead e.I hI _ _ _ _ hIt _ hd
  have hok : c.val = 0 ∧ (k = 1 → SlotTail (e.σ outs[k])) ∧ cellJ (i0 + 1) outs[k] = out + k := by
    by_cases hd : outs[k] ∈ deadList e.I.t.name
    · obtain ⟨h0, h1⟩ := hdead hd
      exact ⟨h0, h1, hcell' (deadList_idx _ _ hd)⟩
    · have hnb : outs[k] ∉ badList e.I.t.name := fun hv ↦ by
        obtain ⟨hlt, hne⟩ := hbad _ (by rw [hname]; exact List.mem_filter.mpr ⟨hv, by simpa using hd⟩)
        exact hne ((Bridge.locAt_ofData (List.all_eq_true.mpr hlocs) hx hlt).symm.trans hlock)
      obtain ⟨hc0', h1, hidx⟩ := B1.Sig.PlacedZero.placedZero_insts hH.valid hr.name
        B1.Sig.PlacedZero.spCallers_guest B2C.fs B2C.H (0, r.T.block B2C.fs coreProgram.loop) r.hdr e.I hI _ _ _ _
        hIt (hname ▸ hfn3) ins outs f c hev hc k hkl hnb
      exact ⟨hc0', h1, hcell' hidx⟩
  obtain ⟨hc0', h1, hcell⟩ := hok
  -- the frame holds it at the cell
  have hnamed : outs[k] ∈ namedOf (coreOf (i0 + 1)).params (e.pre ++ e.es) vs :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_, List.mem_append_right _ hmem, by simp [Ev.uses, atomUses]⟩))
  have hrd := hF.val outs[k] hnamed (by rw [hcell]; exact hlo) (by rw [hcell]; exact hhi)
  have hlt : out + k < 2 ^ Bridge.cellBits := by rw [← hcell]; exact getD_lt hlocs _
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  rw [hcell, hfp] at hrd
  have hfpl := hon.2.1.fp
  have hval : refMem r.img (s.fp + (out + k)) = e.σ outs[k] :=
    (refRd_img hκ r.img _ _ (by unfold maxCells at hfpl; unfold Bridge.cellBits at hlt; omega)
      (by simpa [addressOfIndex] using hrd)).2
  rw [hval, hc0']
  have hk2 : k < 2 := by simpa [placedCells, placedCellsAt, hc0', keccakValueBytes] using hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · exact pastZero_zero_zero _
  · exact pastZero_zero_one (h1 rfl)

end

end LeanVM.Guest.EndExec
