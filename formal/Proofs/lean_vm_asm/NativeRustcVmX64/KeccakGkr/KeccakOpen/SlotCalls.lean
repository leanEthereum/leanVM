module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Rows
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Body
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.EntrySqueeze
public import Bridge.NativeRustcVmX64.Code.Vm.SlotWeights.Names
public import NativeRustcVmX64.Sumcheck.Common
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecE
public meta import Bridge.NativeRustcVmX64.Code.Vm.SlotWeights.Names

/-! # The two slot-row calls and the window-loop entry -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 hiding InRange NoWrap Apart SameOutside Mapped
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.KeccakGkr

set_option linter.concreteInstances false

open NativeRustcVm (Region InRange NoWrap Apart SameOutside Mapped EWsAt InAny)
open NativeRustcVm.Layout (Same)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes weightsOff eqOff rowsOff outBytes KeccakOutAt)
open NativeVm.Model LeanVM.Protocol.Verifier

set_option Elab.async false

sym_block slot_call1 := exec b12 (argsS [] [])
sym_block slot_check1 := exec b13 midS
sym_block slot_call2 := exec b14 (argsS [] [])
sym_block slot_check2 := exec b15 midS
sym_block slot_window := exec b16 midS

@[expose] public section

abbrev rowsR (m : MachineData) : Region := ⟨inputsA m, 3072⟩
abbrev slotsR (m : MachineData) : Region := ⟨slotsA m, 1536⟩

end

/-- A fixed slice of a mapped non-wrapping region. -/
private theorem region_sub {d : DataMem} {p : Region} {o n : Nat} (h : p.Ok d)
    (hle : o + n ≤ p.size) : (Region.mk (off p.addr o) n).Ok d :=
  ⟨mapped_off h.1 hle, h.2.sub hle⟩

private theorem sub_apart {p r : Region} {o l u n : Nat} (hap : Apart p.addr p.size r.addr r.size)
    (hp : NoWrap p.addr p.size) (hr : NoWrap r.addr r.size)
    (hle : o + l ≤ p.size) (hge : u + n ≤ r.size) (hl : 0 < l) (hn : 0 < n) :
    Apart (off p.addr o) l (off r.addr u) n := by
  unfold NoWrap at hp hr
  apply hap.mono <;> simp only [toNat_off (by omega : p.addr.toNat + o < 2 ^ 64),
    toNat_off (by omega : r.addr.toNat + u < 2 ^ 64)] <;> omega

private theorem stack_sub {m0 d : MachineData} {r : Region} (hs : StackOk m0 N) (hb : BodyAt m0 0 d)
    (h : Apart (stackBelow m0 N) (N + 8) r.addr r.size) :
    Apart (stackBelow d slotWeightsStack) (slotWeightsStack + 8) r.addr r.size := by
  have hle : F + slotWeightsStack ≤ N := by decide
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  rw [stackBelow_callee hsp (by have := hs.1; omega)]
  apply h.mono <;> try omega
  all_goals
    simp only [stackBelow_toNat (by have := hs.1; omega : F + slotWeightsStack ≤ (rspOf m0).toNat), stackBelow_toNat hs.1]
    omega

private def rowOffset (committed : Bool) : Nat := if committed then 1536 else 0
private def slotFirst (committed : Bool) : Nat := if committed then 25 else 0

private abbrev rowRegion (m : MachineData) (committed : Bool) : Region :=
  ⟨off (inputsA m) (rowOffset committed), 1536⟩

private theorem rows_mem {m : MachineData} : rowsR m ∈ openWrites m :=
  .tail _ (.tail _ (.tail _ (.head _)))

private theorem slots_mem {m : MachineData} : slotsR m ∈ openWrites m := by
  simp [openWrites, ewsRegion, NativeVm.Math.Keccak.qkeccakSlotBits_eq]

private theorem slots_rows_apart [Labels] {a : Region} {s : TState} {inst iw : Array EW}
    {first claim : KeccakClaimW} {m : MachineData} (h : PreOk a s inst first claim iw m) :
    Apart (slotsA m) 1536 (inputsA m) 3072 := by
  have hd := h.areas.2.1
  have ha := List.rel_of_pairwise_cons (List.Pairwise.of_cons (List.Pairwise.of_cons
    (List.Pairwise.of_cons hd))) (List.mem_cons_self (a := rowsR m))
  simpa only [NativeVm.Math.Keccak.qkeccakSlotBits_eq, ewsRegion, show 24 * 2 ^ 6 = 1536 by decide] using ha

private theorem row_slots_size {inst : Array EW} {x : OpenData}
    (hp : x.pt.size = inst.size + qkeccakSlotBits) : (x.slotWeights inst).size = 64 := by
  rw [OpenData.slotWeights, NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, hp,
    NativeVm.Math.Keccak.qkeccakSlotBits_eq]
  simp

private theorem ews_extract {d : DataMem} {b : BitVec 64} {xs : Array EW}
    (h : EWsAt d b xs.toList) (i j : Nat) :
    EWsAt d (off b (24 * i)) (xs.extract i j).toList := by
  rw [Array.toList_extract]
  simpa only [List.extract] using (h.drop i).take (j - i)

section
variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 d d' : MachineData} {x : OpenData}

private abbrev chosen (b : Bool) (first claim : KeccakClaimW) : KeccakClaimW :=
  if b then first else claim

private abbrev claimBase (b : Bool) (m : MachineData) : BitVec 64 :=
  if b then reg m .rcx else reg m .r8

private abbrev weightsBase (b : Bool) (m : MachineData) : BitVec 64 :=
  if b then openScratch m else off (openScratch m) weightsOff

private abbrev segOffset (inst : Array EW) : Nat := 424 + 24 * (inst.size - 4)
private abbrev seg (b : Bool) (inst : Array EW) (first claim : KeccakClaimW) : Array EW :=
  (chosen b first claim).point.extract (inst.size - 4) (chosen b first claim).point.size
private abbrev sls (b : Bool) (x : OpenData) (inst : Array EW) : Array EW :=
  (x.slotWeights inst).extract (slotFirst b) 50

private structure RowArgs (b : Bool) (inst : Array EW) (m d : MachineData) : Prop where
  segment : reg d .rdi = off (claimBase b m) (segOffset inst)
  segCount : reg d .rsi = 1#64
  weights : reg d .rdx = weightsBase b m
  slots : reg d .rcx = off (slotsA m) (24 * slotFirst b)
  slotCount : reg d .r8 = BitVec.ofNat 64 (50 - slotFirst b)
  row : reg d .r9 = (rowRegion m b).addr

private theorem row_external (h : PreOk a s inst first claim iw m0) (b : Bool) {q : BitVec 64}
    (hq : (rowRegion m0 b).Holds q) : Out m0 q ∧ ¬ InRange (fbA m0) (F + 8) q :=
  external_out h rows_mem (off_in (Areas.ok h.areas (List.mem_append_left _ rows_mem)).2
    (by cases b <;> decide : rowOffset b + 1536 ≤ 3072) hq)

private theorem row_pre (h : PreOk a s inst first claim iw m0) (b : Bool) (hb : BodyAt m0 0 d)
    (hr : RowArgs b inst m0 d) (hp : x.pt.size = inst.size + qkeccakSlotBits)
    (hs : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList) :
    SlotWeightsPre (seg b inst first claim) (chosen b first claim).weights (sls b x inst) d := by
  let c := chosen b first claim
  let cp : Region := ⟨claimBase b m0, claimBytes⟩
  let wp : Region := ⟨weightsBase b m0, weightsBytes⟩
  let row := rowRegion m0 b
  let sp : Region := ⟨off cp.addr (segOffset inst), 24⟩
  let sl : Region := ⟨off (slotsA m0) (24 * slotFirst b), 24 * (50 - slotFirst b)⟩
  have cpMem : cp ∈ reads a inst m0 := by cases b <;> simp [cp, reads]
  have wpMem : wp ∈ reads a inst m0 := by cases b <;> simp [wp, reads]
  have cpOk := Areas.ok h.areas (List.mem_append_right _ cpMem)
  have wpOk := Areas.ok h.areas (List.mem_append_right _ wpMem)
  have eqOk := Areas.ok h.areas (List.mem_append_left _ slots_mem)
  have rowOk := Areas.ok h.areas (List.mem_append_left _ rows_mem)
  have rle : rowOffset b + 1536 ≤ 3072 := by cases b <;> decide
  have hmin := h.instMin
  have hmax := h.instMax
  have sle : segOffset inst + 24 ≤ claimBytes := by unfold claimBytes segOffset; omega
  have ele : 24 * slotFirst b + 24 * (50 - slotFirst b) ≤ 1536 := by cases b <;> decide
  have hsz : c.point.size = inst.size - 4 + 1 := by cases b; exact h.claimSize; exact h.firstSize
  have hss : (seg b inst first claim).size = 1 := by
    change (c.point.extract _ _).size = _
    rw [Array.size_extract, Nat.min_self, hsz]
    omega
  have hsl : (sls b x inst).size = 50 - slotFirst b := by
    rw [Array.size_extract, row_slots_size hp]
    simp
  have cAt : NativeRustcVm.KeccakGkr.ClaimAt m0.dmem cp.addr c :=
    by cases b; exact h.claimAt; exact h.firstAt
  have wAt : NativeRustcVm.KeccakGkr.WeightsAt m0.dmem wp.addr c :=
    by cases b; exact h.claimWeights; exact h.firstWeights
  have spAt : EWsAt d.dmem sp.addr (seg b inst first claim).toList := by
    have he := ews_extract cAt.2.2.2.2 (inst.size - 4) c.point.size
    change EWsAt m0.dmem (off (off (off cp.addr 416) 8) (24 * (inst.size - 4))) _ at he
    rw [off_off, off_off, ← Nat.add_assoc] at he
    refine bytesAt_congr he fun i hi ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hss] at hi
    rw [off_add]
    exact read_kept h hb.same cpMem (inRange_off_self (by change segOffset inst + i < claimBytes; omega)
      (by have := cpOk.2; unfold NoWrap at *; omega))
  have wpAt : EWsAt d.dmem wp.addr c.weights.toList := by
    refine bytesAt_congr wAt.2 fun i hi ↦ read_kept h hb.same wpMem ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, wAt.1] at hi
    exact inRange_off_self (by exact hi) (by have := wpOk.2; unfold NoWrap at *; omega)
  have rowStack : Apart (stackBelow m0 N) (N + 8) row.addr row.size := by
    have ha := (Areas.apart_stack h.areas rows_mem).symm
    have hn : (inputsA m0).toNat + 3072 ≤ 2 ^ 64 := rowOk.2
    have e := toNat_off (b := inputsA m0) (j := rowOffset b) (by omega)
    change Apart (stackBelow m0 N) (N + 8) (off (inputsA m0) (rowOffset b)) 1536
    exact ha.mono_right (by change (inputsA m0).toNat ≤ _; rw [e]; omega) (by change _ ≤ (inputsA m0).toNat + 3072; rw [e]; omega)
  have subRight {r : Region} {o n : Nat} (ha : Apart (stackBelow m0 N) (N + 8) r.addr r.size)
      (hn : NoWrap r.addr r.size) (ho : o + n ≤ r.size) (hn' : 0 < n) :
      Apart (stackBelow m0 N) (N + 8) (off r.addr o) n := by
    have hh : r.addr.toNat + r.size ≤ 2 ^ 64 := hn
    have e := toNat_off (b := r.addr) (j := o) (by omega)
    exact ha.mono_right (by rw [e]; omega) (by rw [e]; omega)
  have ep : 0 < 24 * (50 - slotFirst b) := by cases b <;> decide
  have haSp : Apart row.addr row.size sp.addr sp.size :=
    sub_apart (p := rowsR m0) (r := cp) (Areas.apart_read h.areas rows_mem cpMem) rowOk.2 cpOk.2 rle sle (show 0 < 1536 by decide) (show 0 < 24 by decide)
  have haWp : Apart row.addr row.size wp.addr wp.size := by
    suffices ha : Apart row.addr row.size (off wp.addr 0) wp.size by simpa only [off_zero] using ha
    exact sub_apart (p := rowsR m0) (r := wp) (u := 0) (Areas.apart_read h.areas rows_mem wpMem) rowOk.2 wpOk.2 rle
      (Nat.zero_add _).le (show 0 < 1536 by decide) (show 0 < weightsBytes by decide)
  have haSl : Apart row.addr row.size sl.addr sl.size :=
    sub_apart (p := rowsR m0) (r := slotsR m0) (slots_rows_apart h).symm rowOk.2 eqOk.2 rle ele
      (show 0 < 1536 by decide) ep
  unfold SlotWeightsPre
  rw [hr.segment, hr.segCount, hr.weights, hr.slots, hr.slotCount, hr.row, hss, hsl]
  refine ⟨hb.callStack h.stack (by decide), rfl, rfl, wAt.1, ?_, ?_, spAt, wpAt,
    ews_extract hs (slotFirst b) 50, ?_⟩
  · cases b <;> decide
  · cases b <;> decide
  change Areas d slotWeightsStack [row] [sp, wp, sl]
  refine ⟨?_, List.pairwise_pair.mpr (stack_sub h.stack hb rowStack), ?_⟩
  · intro r hr
    have hOk : r.Ok m0.dmem := by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact region_sub (p := rowsR m0) rowOk rle
      · exact region_sub (p := cp) cpOk sle
      · exact wpOk
      · exact region_sub (p := slotsR m0) eqOk ele
    exact ⟨Mapped.keeps hOk.1 hb.fr.kept, hOk.2⟩
  · intro u hu r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hr
    rcases hu with rfl | rfl <;> rcases hr with rfl | rfl | rfl
    · exact stack_sub (r := sp) h.stack hb (subRight (r := cp) (Areas.stack_read h.areas cpMem) cpOk.2 sle (show 0 < 24 by decide))
    · exact stack_sub h.stack hb (Areas.stack_read h.areas wpMem)
    · exact stack_sub (r := sl) h.stack hb (subRight (r := slotsR m0) (Areas.apart_stack h.areas slots_mem).symm eqOk.2 ele ep)
    · exact haSp
    · exact haWp
    · exact haSl

omit [Labels] in
private theorem row_value (b : Bool) (hp : x.pt.size = inst.size + qkeccakSlotBits) :
    NativeRustcVm.KeccakGkr.slotRow (seg b inst first claim) (chosen b first claim).weights
      (sls b x inst) =
      (if b then x.committedRow inst first else x.inputsRow inst claim) := by
  have hs := row_slots_size hp
  cases b
  · exact (NativeRustcVm.KeccakGkr.keccakSlotRow_eq inst.size claim 0 keccakSegments _
      (by rw [hs]; decide)).symm
  · exact (NativeRustcVm.KeccakGkr.keccakSlotRow_eq inst.size first 1 (keccakSegments - 1) _
      (by rw [hs]; decide)).symm

omit [Labels] in
private theorem row_apart {r : Region} (b : Bool) (hr : Apart (inputsA m0) 3072 r.addr r.size)
    (hn : NoWrap (inputsA m0) 3072) : Apart (rowRegion m0 b).addr 1536 r.addr r.size := by
  have hb : rowOffset b + 1536 ≤ 3072 := by cases b <;> decide
  have hn' : (inputsA m0).toNat + 3072 ≤ 2 ^ 64 := hn
  have e := toNat_off (b := inputsA m0) (j := rowOffset b) (by omega)
  exact (hr.symm.mono_right (by rw [e]; omega) (by rw [e]; omega)).symm

private abbrev RowWrite (m : MachineData) (b : Bool) (q : BitVec 64) : Prop :=
  InRange (stackBelow m N) N q ∨ (rowRegion m b).Holds q

omit [Labels] in
private theorem same_trans {b : Bool} {d'' : MachineData}
    (h₁ : SameOutside d.dmem d'.dmem (RowWrite m0 b))
    (h₂ : SameOutside d'.dmem d''.dmem (RowWrite m0 b)) :
    SameOutside d.dmem d''.dmem (RowWrite m0 b) :=
  fun q hq ↦ (h₂ q hq).trans (h₁ q hq)

private theorem call_same {b : Bool} (h : PreOk a s inst first claim iw m0)
    (hb : BodyAt m0 0 d)
    (hm : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (stackBelow d slotWeightsStack) slotWeightsStack q ∨ (rowRegion m0 b).Holds q)) :
    SameOutside d.dmem d'.dmem (RowWrite m0 b) := by
  have hp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  exact hm.mono fun q hq ↦ hq.elim
    (fun hs ↦ Or.inl (inRange_callee hp h.stack.2.1 h.stack.1 (by decide) hs).1) Or.inr

omit [Labels] in
private theorem same_region {R : BitVec 64 → Prop} {r : Region}
    (hm : SameOutside d.dmem d'.dmem R) (hn : NoWrap r.addr r.size)
    (hr : ∀ q, R q → ¬ r.Holds q) : Same d.dmem d'.dmem r.addr r.size := by
  have hn' : r.addr.toNat + r.size ≤ 2 ^ 64 := hn
  exact fun i hi ↦ hm _ (fun h ↦ hr _ h (inRange_off_self hi (by omega)))

private theorem away_row {r : Region} {b : Bool} (h : PreOk a s inst first claim iw m0)
    (hn : NoWrap r.addr r.size)
    (ha : Apart (inputsA m0) 3072 r.addr r.size)
    (hs : Apart (stackBelow m0 N) (N + 8) r.addr r.size) :
    ∀ q, RowWrite m0 b q → ¬ r.Holds q := by
  have hrow := (Areas.ok h.areas (List.mem_append_left _ rows_mem)).2
  have hrl : rowOffset b + 1536 ≤ 3072 := by cases b <;> decide
  intro q hq
  rcases hq with hq | hq
  · exact not_inRange_of_apart hs (noWrap_stackBelow h.stack) hn
      (inRange_mono hq (Nat.le_add_right N 8))
  · exact not_inRange_of_apart (row_apart b ha hrow) (hrow.sub hrl) hn hq

private theorem block_same {ret : BitVec 64} {rest : List (BitVec 64 × Nat)} {S : SState}
    (h : PreOk a s inst first claim iw m0)
    (hwf : (frameEnv m0 d F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d') (hw : FrameOnly S)
    {b : Bool} : SameOutside d.dmem d'.dmem (RowWrite m0 b) :=
  fun q hq ↦ hm.get?_mem0 hwf fun hw' ↦ hq (Or.inl
    (inRange_frame_stack h.stack.2.1 h.stack.1 (by decide) (written_frame hwf hw hw')))

private theorem block_word {ret v : BitVec 64} {rest : List (BitVec 64 × Nat)} {S : SState}
    {os : List Nat} {o : Nat}
    (hwf : (frameEnv m0 d F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d')
    (hin : writesIn S = true)
    (hw : ∀ w ∈ S.mem, w.n = 8 ∧ w.off ∈ os)
    (ho : o + 16 ≤ F + 8) (hne : ∀ j ∈ os, j + 8 ≤ o + 8 ∨ o + 16 ≤ j)
    (hword : frameWord m0 d o v) : frameWord m0 d' o v :=
  frame_block_keep hwf hm hin ho (fun w hmem _ ↦ by
    obtain ⟨hl, hm⟩ := hw w hmem
    rw [hl]
    exact hne _ hm) hword

private theorem slot_same {b : Bool} (h : PreOk a s inst first claim iw m0)
    (hm : SameOutside d.dmem d'.dmem (RowWrite m0 b))
    (hp : x.pt.size = inst.size + qkeccakSlotBits)
    (hs : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList) :
    EWsAt d'.dmem (slotsA m0) (x.slotWeights inst).toList := by
  have hn := (Areas.ok h.areas (List.mem_append_left _ slots_mem)).2
  have ha := away_row (b := b) h hn (slots_rows_apart h).symm (Areas.apart_stack h.areas slots_mem).symm
  apply NativeRustcVm.Tables.EWsAt.of_same hs (same_region (r := slotsR m0) hm hn ha)
  rw [Array.length_toList, row_slots_size hp]

private theorem kept_live {b : Bool} (h : PreOk a s inst first claim iw m0)
    (hm : SameOutside d.dmem d'.dmem (RowWrite m0 b)) (hk : Keeps d.dmem d'.dmem)
    (ht : TStateAt d.dmem (tA m0) a x.state) (ho : KeccakOutAt d.dmem (oA m0) x.pt x.sl) :
    TStateAt d'.dmem (tA m0) a x.state ∧ KeccakOutAt d'.dmem (oA m0) x.pt x.sl := by
  have pair := List.Pairwise.of_cons h.areas.2.1
  have htr := (List.rel_of_pairwise_cons pair (by simp [rowsR] :
    rowsR m0 ∈ [oRegion m0, ewsRegion (slotsA m0) (2 ^ qkeccakSlotBits), rowsR m0])).symm
  have hor := (List.rel_of_pairwise_cons (List.Pairwise.of_cons pair) (by simp :
    rowsR m0 ∈ [ewsRegion (slotsA m0) (2 ^ qkeccakSlotBits), rowsR m0])).symm
  have htN := (Areas.ok h.areas (List.mem_append_left _ t_mem)).2
  have hoN := (Areas.ok h.areas (List.mem_append_left _ o_mem)).2
  have haN := (Areas.ok h.areas (List.mem_append_right _ (.head _ : a ∈ reads a inst m0))).2
  have ht' := away_row (r := tRegion m0) (b := b) h htN htr (Areas.apart_stack h.areas t_mem).symm
  have ho' := away_row (r := oRegion m0) (b := b) h hoN hor (Areas.apart_stack h.areas o_mem).symm
  have haMem : a ∈ reads a inst m0 := .head _
  have har := Areas.apart_read h.areas (w := rowsR m0) rows_mem haMem
  have has := Areas.stack_read h.areas haMem
  have ha' := away_row (r := a) (b := b) h haN har has
  have hoSame : Same d.dmem d'.dmem (oA m0) outBytes :=
    same_region (r := oRegion m0) hm hoN ho'
  exact ⟨ht.frame hk (fun q hq ↦ ⟨ht' q hq, ha' q hq⟩) hm,
    NativeRustcVm.Top.KeccakOutAt.of_same ho hoSame⟩

private theorem first_row_same (h : PreOk a s inst first claim iw m0)
    (hm : SameOutside d.dmem d'.dmem (RowWrite m0 true))
    (hx : EWsAt d.dmem (inputsA m0) (x.inputsRow inst claim).toList) :
    EWsAt d'.dmem (inputsA m0) (x.inputsRow inst claim).toList := by
  have hN := (Areas.ok h.areas (List.mem_append_left _ rows_mem)).2
  have hn : (inputsA m0).toNat + 3072 ≤ 2 ^ 64 := hN
  have e := toNat_off (b := inputsA m0) (j := 1536) (by omega)
  let r : Region := ⟨inputsA m0, 1536⟩
  have hr : NoWrap r.addr r.size := by change (inputsA m0).toNat + 1536 ≤ _; omega
  have ha : Apart (rowRegion m0 true).addr 1536 r.addr r.size := by
    change Apart (off (inputsA m0) 1536) 1536 (inputsA m0) 1536
    unfold Apart; rw [e]; omega
  have hs : Apart (stackBelow m0 N) (N + 8) r.addr r.size :=
    (Areas.apart_stack h.areas rows_mem).symm.mono_right (by rfl) (by change (inputsA m0).toNat + 1536 ≤ (inputsA m0).toNat + 3072; omega)
  refine NativeRustcVm.Tables.EWsAt.of_same hx (same_region (r := r) hm hr (fun q hq ↦ ?_)) ?_
  · rcases hq with hq | hq
    · exact not_inRange_of_apart hs (noWrap_stackBelow h.stack) hr
        (inRange_mono hq (Nat.le_add_right N 8))
    · have hrow : NoWrap (off (inputsA m0) 1536) 1536 := by unfold NoWrap; rw [e]; omega
      exact not_inRange_of_apart ha hrow hr (show InRange (off (inputsA m0) 1536) 1536 q from hq)
  · rw [Array.length_toList, NativeVm.Math.Keccak.slotRow_size]

private theorem test_false {ret : BitVec 64} (h : OkAl d true) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (frameEnv m0 d F [] (fun _ ↦ 0) ret) = false := by
  change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax)) 0#64 = false
  rw [NativeRustcVmX64.Sumcheck.testAl_eq]
  unfold OkAl boolRet at h
  rw [h]
  decide


private structure RowReturn (b : Bool) (x : OpenData) (inst : Array EW)
    (first claim : KeccakClaimW) (m0 d d' : MachineData) : Prop where
  body : Body m0 d'
  ok : OkAl d' true
  row : EWsAt d'.dmem (rowRegion m0 b).addr
    (if b then x.committedRow inst first else x.inputsRow inst claim).toList
  saved : Saved d d'
  same : SameOutside d.dmem d'.dmem (RowWrite m0 b)
  fw : ∀ {o : Nat} {v : BitVec 64}, o + 16 ≤ F + 8 → frameWord m0 d o v → frameWord m0 d' o v

private theorem row_post (h : PreOk a s inst first claim iw m0) (b : Bool)
    (hb : BodyAt m0 0 d) (hr : RowArgs b inst m0 d) (hp : x.pt.size = inst.size + qkeccakSlotBits)
    (hsp : rspOf d' = rspOf d + 8#64)
    (hpost : SlotWeightsPost (seg b inst first claim) (chosen b first claim).weights (sls b x inst) d d') :
    RowReturn b x inst first claim m0 d d' := by
  obtain ⟨hok, hrw, hs, hsv⟩ := hpost
  rw [hr.row, row_value b hp] at hrw
  have hso : SameOutside d.dmem d'.dmem (fun q ↦
      InRange (stackBelow d slotWeightsStack) slotWeightsStack q ∨ (rowRegion m0 b).Holds q) := by
    unfold Writes at hs
    rw [hr.row] at hs
    intro q hq
    exact hs q (by simpa only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false, Region.Holds, ewsRegion, show 24 * kBits = 1536 by decide] using hq)
  refine ⟨call_external h hb (by decide) hsv hsp hso (fun q hq ↦ row_external h b hq),
    hok, hrw, hsv, call_same h hb hso, ?_⟩
  intro o v ho hw
  have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap h.stack (by decide)
  exact frame_call_keep h.stack hb (by decide) hso ho
    (fun j hj hj' hq ↦ (row_external h b hq).2 (inRange_off_self (by omega) (by omega))) hw

end


private abbrev condSlot : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

private abbrev callS := argsS [] []
private abbrev less4 : Sym := .bin .add .W64 (.reg .r15) (.lit 18446744073709551612)
private abbrev pack3 : Sym := .bin .add .W64 less4 (.bin .mul .W64 less4 (.lit 2))
private abbrev row1 : Sym := .bin .add .W64 (.load 1 8 8) (.lit 162816)
private abbrev row2 : Sym := .bin .add .W64 (.load 1 8 8) (.lit 164352)
private abbrev packs : Sym := .bin .add .W64 (.lit 104) (.load 0 112 8)
private abbrev inputWeightsPtr : Sym := .bin .add .W64 (.lit 167400) (.reg .rbx)

private theorem writes12 : ∀ w ∈ (after b12 callS).mem, w.n = 8 ∧ w.off ∈ ([0,184,192] : List Nat) :=
  by decide +kernel
private theorem writes14 : ∀ w ∈ (after b14 callS).mem, w.n = 8 ∧ w.off ∈ ([0,64] : List Nat) :=
  by decide +kernel
private theorem writes16 : ∀ w ∈ (after b16 midS).mem, w.n = 8 ∧ w.off ∈ ([112,176,208] : List Nat) :=
  by decide +kernel

private theorem call12 : exec b12 callS =
    some (after b12 callS, .call NativeRustcVmX64.Vm.SlotWeights.entryLabel) :=
  slot_call1.trans (by rw [after_eq slot_call1])

private theorem call14 : exec b14 callS =
    some (after b14 callS, .call NativeRustcVmX64.Vm.SlotWeights.entryLabel) :=
  slot_call2.trans (by rw [after_eq slot_call2])

private theorem b12_nonempty : b12 ≠ [] := by decide +kernel
private theorem b14_nonempty : b14 ≠ [] := by decide +kernel

private theorem b12_frame : FrameOnly (after b12 callS) := by unfold FrameOnly; decide +kernel
private theorem b12_layout : MidOk F 0 slots (after b12 callS) = true := by decide +kernel
private theorem b12_writesIn : writesIn (after b12 callS) = true := by decide +kernel
private theorem b12_rdi : (after b12 callS).reg .rdi = some (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 pack3 (.lit 8))) := by decide +kernel
private theorem b12_rsi : (after b12 callS).reg .rsi = some (.reg .r12) := by decide +kernel
private theorem b12_rdx : (after b12 callS).reg .rdx = some (.bin .add .W64 (.load 1 8 8) (.lit 38400)) := by decide +kernel
private theorem b12_rcx : (after b12 callS).reg .rcx = some (.load 0 72 8) := by decide +kernel
private theorem b12_r8 : (after b12 callS).reg .r8 = some (.lit 50) := by decide +kernel
private theorem b12_r9 : (after b12 callS).reg .r9 = some (row1) := by decide +kernel
private theorem b12_r12 : (after b12 callS).reg .r12 = some (.load 0 72 8) := by decide +kernel
private theorem b12_r14 : (after b12 callS).reg .r14 = some pack3 := by decide +kernel
private theorem b12_r15 : (after b12 callS).reg .r15 = some (.reg .r15) := by decide +kernel
private theorem b12_rbx : (after b12 callS).reg .rbx = some (.reg .rbx) := by decide +kernel
private theorem b12_rbp : (after b12 callS).reg .rbp = some (.reg .rbp) := by decide +kernel
private theorem b12_r13 : (after b12 callS).reg .r13 = some (.reg .r13) := by decide +kernel
private theorem b12_word176 : ∀ i < 8, findWrite 0 (176 + 8 + i) (after b12 callS).mem = some (row1, i) := by decide +kernel
private theorem b12_word184 : ∀ i < 8, findWrite 0 (184 + 8 + i) (after b12 callS).mem = some (.reg .r14, i) := by decide +kernel

private theorem b14_frame : FrameOnly (after b14 callS) := by unfold FrameOnly; decide +kernel
private theorem b14_layout : MidOk F 0 slots (after b14 callS) = true := by decide +kernel
private theorem b14_writesIn : writesIn (after b14 callS) = true := by decide +kernel
private theorem b14_rdi : (after b14 callS).reg .rdi = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r14) (.lit 8))) := by decide +kernel
private theorem b14_rsi : (after b14 callS).reg .rsi = some (.reg .rbp) := by decide +kernel
private theorem b14_rdx : (after b14 callS).reg .rdx = some (.load 1 8 8) := by decide +kernel
private theorem b14_rcx : (after b14 callS).reg .rcx = some (.bin .add .W64 (.load 1 8 8) (.lit 161880)) := by decide +kernel
private theorem b14_r8 : (after b14 callS).reg .r8 = some (.lit 25) := by decide +kernel
private theorem b14_r9 : (after b14 callS).reg .r9 = some (row2) := by decide +kernel
private theorem b14_r12 : (after b14 callS).reg .r12 = some (.reg .r12) := by decide +kernel
private theorem b14_rbx : (after b14 callS).reg .rbx = some (.load 1 8 8) := by decide +kernel
private theorem b14_r13 : (after b14 callS).reg .r13 = some (.reg .r13) := by decide +kernel
private theorem b14_word56 : ∀ i < 8, findWrite 0 (56 + 8 + i) (after b14 callS).mem = some (row2, i) := by decide +kernel

private theorem b16_frame : FrameOnly (after b16 midS) := by unfold FrameOnly; decide +kernel
private theorem b16_layout : MidOk F 8 slots (after b16 midS) = true := by decide +kernel
private theorem b16_writesIn : writesIn (after b16 midS) = true := by decide +kernel
private theorem b16_rbx : (after b16 midS).reg .rbx = some (inputWeightsPtr) := by decide +kernel
private theorem b16_r12 : (after b16 midS).reg .r12 = some (.reg .r12) := by decide +kernel
private theorem b16_r14 : (after b16 midS).reg .r14 = some (.lit 0) := by decide +kernel
private theorem b16_word104 : ∀ i < 8, findWrite 0 (104 + 8 + i) (after b16 midS).mem = some (packs, i) := by decide +kernel
private theorem b16_word168 : ∀ i < 8, findWrite 0 (168 + 8 + i) (after b16 midS).mem = some (.reg .r13, i) := by decide +kernel
private theorem b16_word200 : ∀ i < 8, findWrite 0 (200 + 8 + i) (after b16 midS).mem = some (inputWeightsPtr, i) := by decide +kernel

private theorem b13_empty : (after b13 midS).mem = [] := by decide +kernel
private theorem b13_regs (r : Reg64) (hn : r ≠ .rsp) : (after b13 midS).reg r = some (.reg r) := by
  cases r <;> first | contradiction | decide +kernel
private theorem b13_layout : MidOk F 8 slots (after b13 midS) = true := by decide +kernel

private theorem b15_empty : (after b15 midS).mem = [] := by decide +kernel
private theorem b15_regs (r : Reg64) (hn : r ≠ .rsp) : (after b15 midS).reg r = some (.reg r) := by
  cases r <;> first | contradiction | decide +kernel
private theorem b15_layout : MidOk F 8 slots (after b15 midS) = true := by decide +kernel


private theorem branch13 : exec b13 midS = some (after b13 midS, .cond condSlot label_9) :=
  slot_check1.trans (by rw [after_eq slot_check1])
private theorem branch15 : exec b15 midS = some (after b15 midS, .cond condSlot label_9) :=
  slot_check2.trans (by rw [after_eq slot_check2])

private theorem pack3_value (n : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 n * 2#64 = BitVec.ofNat 64 (3 * n) := by
  have h : n + n * 2 = 3 * n := by omega
  rw [← h, BitVec.ofNat_add, BitVec.ofNat_mul]

private theorem pack3_bytes (n : Nat) :
    BitVec.ofNat 64 (3 * n) * 8#64 = BitVec.ofNat 64 (24 * n) := by
  rw [← BitVec.ofNat_mul]
  congr 1
  omega

private abbrev FrameKeep (m0 d d' : MachineData) (writes : List Nat) : Prop :=
  ∀ {o : Nat} {v : BitVec 64}, o + 16 ≤ F + 8 →
    (∀ j ∈ writes, j + 8 ≤ o + 8 ∨ o + 16 ≤ j) →
    frameWord m0 d o v → frameWord m0 d' o v

private theorem reg_eq [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (r : Reg64) (v : Sym) (h : S.reg r = some v) : reg d r = v.eval env :=
  hm.regs r v h

private theorem gamma_keep {m0 d d' : MachineData} {v : EW}
    (h : NativeRustcVm.EWAt d.dmem (off (fbA m0) 256) v)
    (keep : ∀ {o : Nat} {x : BitVec 64}, o = 248 ∨ o = 256 ∨ o = 264 →
      frameWord m0 d o x → frameWord m0 d' o x) :
    NativeRustcVm.EWAt d'.dmem (off (fbA m0) 256) v := by
  rw [NativeRustcVm.ewAt_iff] at h ⊢
  have h0 := keep (o := 248) (x := v.c0.toBitVec) (by decide) (by simpa only [UInt64.ofBitVec_toBitVec] using h.1)
  have h1 := keep (o := 256) (x := v.c1.toBitVec) (by decide) (by
    change NativeRustcVm.WordAt _ (off (fbA m0) 264) _
    have h' := h.2.1
    change NativeRustcVm.WordAt _ (off (off (fbA m0) 256) 8) _ at h'
    rw [off_off] at h'
    simpa only [UInt64.ofBitVec_toBitVec] using h')
  have h2 := keep (o := 264) (x := v.c2.toBitVec) (by decide) (by
    change NativeRustcVm.WordAt _ (off (fbA m0) 272) _
    have h' := h.2.2
    change NativeRustcVm.WordAt _ (off (off (fbA m0) 256) 16) _ at h'
    rw [off_off] at h'
    simpa only [UInt64.ofBitVec_toBitVec] using h')
  refine ⟨by simpa only [UInt64.ofBitVec_toBitVec] using h0, ?_, ?_⟩
  · change NativeRustcVm.WordAt _ (off (off (fbA m0) 256) 8) _
    rw [off_off]; simpa only [UInt64.ofBitVec_toBitVec] using h1
  · change NativeRustcVm.WordAt _ (off (off (fbA m0) 256) 16) _
    rw [off_off]; simpa only [UInt64.ofBitVec_toBitVec] using h2

section
variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW}
  {first claim : KeccakClaimW} {m0 : MachineData} {x : OpenData}

private abbrev SlotSpec :=
  ∀ sp wt sl, Spec (Labels.label NativeRustcVmX64.Vm.SlotWeights.entryLabel)
    (SlotWeightsPre sp wt sl) (SlotWeightsPost sp wt sl)

private theorem slot_branch {st : MachineState} {b : List Directive} {j : Nat} {S : SState}
    {R : MachineState → Prop} (hp : Placed code k) (h : StackOk m0 N)
    (hin : b.IsInfixAt code j) (hne : b ≠ []) (hpc : st.pc = Host.addrOf (k + j))
    (hx : exec b midS = some (S, .cond condSlot label_9))
    (hm : S.mem = []) (hk : ∀ r, r ≠ .rsp → S.reg r = some (.reg r))
    (hbody : Body m0 st.data) (hok : OkAl st.data true)
    (cont : ∀ u, u.pc = Host.addrOf (k + j + b.length) →
      u.data.dmem = st.data.dmem → (∀ r, r ≠ .rsp → reg u.data r = reg st.data r) →
      Body m0 u.data → Eventually (step1 Host.exe) R u)
    (hmid : MidOk F 8 slots S = true) : Eventually (step1 Host.exe) R st := by
  have hwf := frame_only_wf h hbody.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of hin hne hp) hx hwf nofun hpc (mid_match hbody) fun u hu hpu ↦ ?_
  simp only [PcOk, test_false hok, Bool.false_eq_true, ↓reduceIte] at hpu
  exact cont u hpu (hu.dmem_eq hwf hm) (fun r hr ↦ hu.regs r _ (hk r hr))
    (hbody.frameBlock h hwf hu hmid (by simp [hm]))

private structure InputsPass (a : Region) (inst : Array EW) (claim : KeccakClaimW)
    (x : OpenData) (m0 start d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : KeccakOutAt d.dmem (oA m0) x.pt x.sl
  row : EWsAt d.dmem (inputsA m0) (x.inputsRow inst claim).toList
  sls : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList
  keep : FrameKeep m0 start d [0,184,192]
  value0 : frameWord m0 d 184 x.value.c0.toBitVec
  rowPtr : frameWord m0 d 176 (inputsA m0)
  r14 : reg d .r14 = BitVec.ofNat 64 (3 * (inst.size - 4))
  r12 : reg d .r12 = slotsA m0
  rbx : reg d .rbx = off (reg m0 .rcx) 424
  rbp : reg d .rbp = 1#64
  r13 : reg d .r13 = x.value.c2.toBitVec

omit [Host] in
/-- The evaluation rules for a sum and a product, over arbitrary operands: the kernel never evaluates them. -/
private theorem eval_add [Labels] (E : Env) (x y : Sym) : (Sym.bin .add .W64 x y).eval E = x.eval E + y.eval E := rfl

omit [Host] in
private theorem eval_mul [Labels] (E : Env) (x y : Sym) : (Sym.bin .mul .W64 x y).eval E = x.eval E * y.eval E := rfl

omit [Host] in
private theorem less4_value {n : Nat} (h : 4 ≤ n) :
    BitVec.ofNat 64 n + 18446744073709551612#64 = BitVec.ofNat 64 (n - 4) := by
  rw [show n = n - 4 + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    show (4#64 : BitVec 64) + 18446744073709551612#64 = 0 by decide, Nat.add_sub_cancel]
  exact BitVec.add_zero _

set_option maxRecDepth 65536 in
private theorem inputs_pass (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsw : SlotSpec) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hI : SlotsInput a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b14Offset) ∧
      InputsPass a inst claim x m0 st.data u.data) st := by
  let rt := (Host.addrOf (k + b12Offset + b12.length)).toBitVec
  let env := frameEnv m0 st.data F (argPairs m0) (fun _ ↦ 0) rt
  have wf : env.WF := args_wf h hI.body
  have ha : env.load 1 8 8 = openScratch m0 :=
    args_load h hI.body rfl rfl (i := 1) (by decide)
  have h4 : less4.eval env = BitVec.ofNat 64 (inst.size - 4) := by
    rw [less4, eval_add, show (Sym.reg .r15).eval env = BitVec.ofNat 64 inst.size from hI.r15]
    exact less4_value h.instMin
  have hscale : pack3.eval env = BitVec.ofNat 64 (3 * (inst.size - 4)) := by
    rw [pack3, eval_add, eval_mul, h4]
    exact pack3_value _
  refine exec_at (infix_of b12_in_code b12_nonempty hp) call12 wf (fun _ _ ↦ rfl)
    hpc (args_match hI.body) fun u hu pc ↦ ?_
  have honly : FrameOnly (after b12 callS) := b12_frame
  have hb : BodyAt m0 0 u.data := hI.body.frameBlock h.stack wf hu b12_layout honly
  have same := block_same h wf hu honly (b := false)
  have hcopy : FrameKeep m0 st.data u.data [0,184,192] :=
    fun ho hmiss hw ↦ block_word wf hu b12_writesIn writes12 ho hmiss hw
  have hsl : env.load 0 72 8 = slotsA m0 := frame_load hI.slotsPtr
  have hr : RowArgs false inst m0 u.data := by
    constructor
    · rw [reg_eq hu .rdi (.bin .add .W64 (.load 0 120 8) (.bin .mul .W64 pack3 (.lit 8))) b12_rdi]
      rw [eval_add, eval_mul, show (Sym.load 0 120 8).eval env = off (reg m0 .r8) 424 from
          frame_load hI.claimPoint, hscale, show (Sym.lit 8).eval env = 8#64 from rfl, pack3_bytes]
      exact off_off _ _ _
    · exact (hu.regs .rsi (.reg .r12) b12_rsi).trans hI.r12
    · rw [reg_eq hu .rdx (.bin .add .W64 (.load 1 8 8) (.lit 38400)) b12_rdx]
      change env.load 1 8 8 + 38400#64 = _
      rw [ha]; rfl
    · simpa only [slotFirst, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, off_zero] using
        (hu.regs .rcx (.load 0 72 8) b12_rcx).trans hsl
    · exact hu.regs .r8 (.lit 50) b12_r8
    · rw [reg_eq hu .r9 row1 b12_r9]
      change env.load 1 8 8 + 162816#64 = off (inputsA m0) 0
      rw [ha, off_zero]; rfl
  have f0 : frameWord m0 u.data 184 x.value.c0.toBitVec := by
    have hw := frame_store hu (o := 184) (by decide) (.reg .r14) b12_word184
    change frameWord m0 u.data 184 (reg st.data .r14) at hw
    rwa [hI.r14] at hw
  have fr : frameWord m0 u.data 176 (inputsA m0) := by
    have w := frame_store hu (o := 176) (by decide) row1 b12_word176
    change frameWord m0 u.data 176 (env.load 1 8 8 + 162816#64) at w
    rwa [ha] at w
  have hs := slot_same h same hI.ptSize hI.slotsAt
  refine call_then pc (hsw _ _ _) (row_pre h false hb hr hI.ptSize hs) fun v pv sp post ↦ ?_
  have ret := row_post h false hb hr hI.ptSize sp post
  have hs' := slot_same h ret.same hI.ptSize hs
  have live := kept_live h (same_trans same ret.same) (kept_trans (hu.kept wf) ret.saved.2) hI.ts hI.out
  rw [Nat.add_assoc, b12_next] at pv
  refine slot_branch hp h.stack b13_in_code (by simp [b13]) pv branch13 b13_empty
    b13_regs ret.body ret.ok
    (hmid := b13_layout) fun w pw hd regs bw ↦ ?_
  have keep {r : Reg64} (hc : calleeSaved r = true) (hn : r ≠ .rsp) :
      reg w.data r = reg u.data r := (regs r hn).trans (ret.saved.1 r hc)
  have carry {o : Nat} {z : BitVec 64} (ho : o + 16 ≤ F + 8) (hh : frameWord m0 u.data o z) :
      frameWord m0 w.data o z := by
    change NativeRustcVm.WordAt w.data.dmem _ _
    rw [hd]
    exact ret.fw ho hh
  have hrw : EWsAt v.data.dmem (off (inputsA m0) 0) (x.inputsRow inst claim).toList := ret.row
  rw [off_zero] at hrw
  refine .done _ ⟨by rwa [Nat.add_assoc, b13_next] at pw, ?_⟩
  exact {
    body := bw
    ts := by simpa only [hd] using live.1
    out := by simpa only [hd] using live.2
    row := by simpa only [hd] using hrw
    sls := by simpa only [hd] using hs'
    keep := fun ho hn hh ↦ carry ho (hcopy ho hn hh)
    value0 := carry (by decide) f0
    rowPtr := carry (by decide) fr
    r14 := (keep (by decide) (by decide)).trans ((hu.regs .r14 pack3 b12_r14).trans hscale)
    r12 := (keep (by decide) (by decide)).trans ((hu.regs .r12 (.load 0 72 8) b12_r12).trans hsl)
    rbx := (keep (by decide) (by decide)).trans ((hu.regs .rbx (.reg .rbx) b12_rbx).trans hI.rbx)
    rbp := (keep (by decide) (by decide)).trans ((hu.regs .rbp (.reg .rbp) b12_rbp).trans hI.rbp)
    r13 := (keep (by decide) (by decide)).trans ((hu.regs .r13 (.reg .r13) b12_r13).trans hI.r13) }

private structure RowsBuilt (a : Region) (inst : Array EW) (first claim : KeccakClaimW)
    (x : OpenData) (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : KeccakOutAt d.dmem (oA m0) x.pt x.sl
  ptSize : x.pt.size = inst.size + qkeccakSlotBits
  inputs : EWsAt d.dmem (inputsA m0) (x.inputsRow inst claim).toList
  slotsAt : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList
  committed : EWsAt d.dmem (committedA m0) (x.committedRow inst first).toList
  ptPtr : frameWord m0 d 120 (off (oA m0) 8)
  committedPtr : frameWord m0 d 56 (committedA m0)
  packSize : frameWord m0 d 192 (BitVec.ofNat 64 (inst.size - 4))
  claimPoint : frameWord m0 d 112 (off (reg m0 .r8) 424)
  gamma : NativeRustcVm.EWAt d.dmem (off (fbA m0) 256) x.gamma
  claimPtr : frameWord m0 d 128 (reg m0 .r8)
  inputsPtr : frameWord m0 d 176 (inputsA m0)
  slicesPtr : frameWord m0 d 224 (off (oA m0) 872)
  instSize : frameWord m0 d 136 (BitVec.ofNat 64 inst.size)
  instPtr : frameWord m0 d 240 (reg m0 .rsi)
  value0 : frameWord m0 d 184 x.value.c0.toBitVec
  value1 : frameWord m0 d 232 x.value.c1.toBitVec
  outPtr : frameWord m0 d 104 (oA m0)
  slotsPtr : frameWord m0 d 64 (slotsA m0)
  r12 : reg d .r12 = slotsA m0
  rbx : reg d .rbx = openScratch m0
  r13 : reg d .r13 = x.value.c2.toBitVec

set_option maxRecDepth 65536 in
private theorem committed_pass (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsw : SlotSpec) {st w : MachineState} (hw : w.pc = Host.addrOf (k + b14Offset))
    (hI : SlotsInput a inst x m0 st.data) (p : InputsPass a inst claim x m0 st.data w.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b16Offset) ∧
      RowsBuilt a inst first claim x m0 u.data) w := by
  have ip := hI.ptSize
  let rt := (Host.addrOf (k + b14Offset + b14.length)).toBitVec
  let env := frameEnv m0 w.data F (argPairs m0) (fun _ ↦ 0) rt
  have wf : env.WF := args_wf h p.body
  have ha : env.load 1 8 8 = openScratch m0 := args_load h p.body rfl rfl (i := 1) (by decide)
  refine exec_at (infix_of b14_in_code b14_nonempty hp) call14 wf (fun _ _ ↦ rfl)
    hw (args_match p.body) fun u hu pc ↦ ?_
  have honly : FrameOnly (after b14 callS) := b14_frame
  have hb : BodyAt m0 0 u.data := p.body.frameBlock h.stack wf hu b14_layout honly
  have same := block_same h wf hu honly (b := true)
  have keep2 : FrameKeep m0 w.data u.data [0,64] :=
    fun ho hn hh ↦ block_word wf hu b14_writesIn writes14 ho hn hh
  have hr : RowArgs true inst m0 u.data := by
    constructor
    · rw [reg_eq hu .rdi (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r14) (.lit 8))) b14_rdi]
      change reg w.data .rbx + reg w.data .r14 * 8#64 = _
      rw [p.rbx, p.r14, pack3_bytes]
      exact off_off _ _ _
    · exact (hu.regs .rsi (.reg .rbp) b14_rsi).trans p.rbp
    · exact (hu.regs .rdx (.load 1 8 8) b14_rdx).trans ha
    · rw [reg_eq hu .rcx (.bin .add .W64 (.load 1 8 8) (.lit 161880)) b14_rcx]
      change env.load 1 8 8 + 161880#64 = off (off (openScratch m0) eqOff) 600
      rw [ha, off_off]; rfl
    · exact hu.regs .r8 (.lit 25) b14_r8
    · rw [reg_eq hu .r9 row2 b14_r9]
      change env.load 1 8 8 + 164352#64 = off (off (openScratch m0) rowsOff) 1536
      rw [ha, off_off]; rfl
  have fr : frameWord m0 u.data 56 (committedA m0) := by
    have wr := frame_store hu (o := 56) (by decide) row2 b14_word56
    change frameWord m0 u.data 56 (env.load 1 8 8 + 164352#64) at wr
    rwa [ha] at wr
  have hs := slot_same h same hI.ptSize p.sls
  refine call_then pc (hsw _ _ _) (row_pre h true hb hr hI.ptSize hs) fun v pv sp post ↦ ?_
  have ret := row_post h true hb hr hI.ptSize sp post
  rw [Nat.add_assoc, b14_next] at pv
  refine slot_branch hp h.stack b15_in_code (by simp [b15]) pv branch15 b15_empty
    b15_regs ret.body ret.ok
    (hmid := b15_layout) fun z pz hd regs bz ↦ ?_
  have keep {r : Reg64} (hc : calleeSaved r = true) (hn : r ≠ .rsp) :
      reg z.data r = reg u.data r := (regs r hn).trans (ret.saved.1 r hc)
  have carry {o : Nat} {v' : BitVec 64} (ho : o + 16 ≤ F + 8) (hh : frameWord m0 u.data o v') :
      frameWord m0 z.data o v' := by
    change NativeRustcVm.WordAt z.data.dmem _ _
    rw [hd]; exact ret.fw ho hh
  have zr12 : reg z.data .r12 = slotsA m0 := (keep (by decide) (by decide)).trans
    ((hu.regs .r12 (.reg .r12) b14_r12).trans p.r12)
  have zbx : reg z.data .rbx = openScratch m0 := (keep (by decide) (by decide)).trans
    ((hu.regs .rbx (.load 1 8 8) b14_rbx).trans ha)
  have z13 : reg z.data .r13 = x.value.c2.toBitVec := (keep (by decide) (by decide)).trans
    ((hu.regs .r13 (.reg .r13) b14_r13).trans p.r13)
  have full : SameOutside w.data.dmem z.data.dmem (RowWrite m0 true) := by
    rw [hd]; exact same_trans same ret.same
  have live := kept_live h full
    (by rw [hd]; exact kept_trans (hu.kept wf) ret.saved.2) p.ts p.out
  have rows := first_row_same h full p.row
  have commit : EWsAt z.data.dmem (committedA m0) (x.committedRow inst first).toList := by
    rw [hd, show committedA m0 = off (inputsA m0) 1536 from (off_off ..).symm]
    exact ret.row
  have saved {o : Nat} {v' : BitVec 64} (ho : o + 16 ≤ F + 8)
      (h0 : ∀ j ∈ ([0,184,192] : List Nat), j + 8 ≤ o + 8 ∨ o + 16 ≤ j)
      (h1 : ∀ j ∈ ([0,64] : List Nat), j + 8 ≤ o + 8 ∨ o + 16 ≤ j)
      (hh : frameWord m0 st.data o v') : frameWord m0 z.data o v' :=
    carry ho (keep2 ho h1 (p.keep ho h0 hh))
  refine .done _ ⟨by rwa [Nat.add_assoc, b15_next] at pz, ?_⟩
  exact {
    body := bz
    ts := live.1
    out := live.2
    ptSize := ip
    inputs := rows
    slotsAt := slot_same h full ip p.sls
    committed := commit
    ptPtr := saved (by decide) (by decide) (by decide) hI.ptPtr
    committedPtr := carry (by decide) fr
    packSize := saved (by decide) (by decide) (by decide) hI.packSize
    claimPoint := saved (by decide) (by decide) (by decide) hI.claimPoint
    gamma := gamma_keep hI.gamma fun {o} {_} hm0 hh ↦ by
      rcases hm0 with he | he | he <;> subst o <;> exact saved (by decide) (by decide) (by decide) hh
    claimPtr := saved (by decide) (by decide) (by decide) hI.claimPtr
    inputsPtr := carry (by decide) (keep2 (by decide) (by decide) p.rowPtr)
    slicesPtr := saved (by decide) (by decide) (by decide) hI.slicesPtr
    instSize := saved (by decide) (by decide) (by decide) hI.instSize
    instPtr := saved (by decide) (by decide) (by decide) hI.instPtr
    value0 := carry (by decide) (keep2 (by decide) (by decide) p.value0)
    value1 := saved (by decide) (by decide) (by decide) hI.value1
    outPtr := saved (by decide) (by decide) (by decide) hI.outPtr
    slotsPtr := saved (by decide) (by decide) (by decide) hI.slotsPtr
    r12 := zr12
    rbx := zbx
    r13 := z13 }

private theorem window_entry (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    {z : MachineState} (pz : z.pc = Host.addrOf (k + b16Offset))
    (p : RowsBuilt a inst first claim x m0 z.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b18Offset) ∧
      WindowInput a inst first claim x m0 u.data) z := by
  let env := frameEnv m0 z.data F [] (fun _ ↦ 0) 0
  have wf : env.WF := frame_only_wf h.stack p.body.fr.kept
  refine exec_at (infix_of b16_in_code (by simp [b16]) hp) slot_window wf nofun pz
    (mid_match p.body) fun fin hm pf ↦ ?_
  rw [← after_eq slot_window] at hm
  have bf : Body m0 fin.data := p.body.frameBlock h.stack wf hm b16_layout b16_frame
  have keep : FrameKeep m0 z.data fin.data [112,176,208] :=
    fun ho hn hh ↦ block_word wf hm b16_writesIn writes16 ho hn hh
  have same := block_same h wf hm b16_frame (b := true)
  have live := kept_live h same (hm.kept wf) p.ts p.out
  have inputs := first_row_same h same p.inputs
  have commit : EWsAt fin.data.dmem (committedA m0) (x.committedRow inst first).toList := by
    have sm : SameOutside z.data.dmem fin.data.dmem (InRange (fbA m0) F) :=
      fun q hn ↦ hm.get?_mem0 wf fun hw' ↦ hn (written_frame wf b16_frame hw')
    have hn := (Areas.ok h.areas (List.mem_append_left _ rows_mem)).2
    let r := rowRegion m0 true
    have hrow : NoWrap r.addr r.size := hn.sub (by decide : 1536 + 1536 ≤ 3072)
    have away : ∀ q, InRange (fbA m0) F q → ¬ r.Holds q :=
      fun q hfr hq ↦ (row_external h true hq).2 (inRange_mono hfr (by omega))
    have row : EWsAt z.data.dmem r.addr (x.committedRow inst first).toList := by
      change EWsAt z.data.dmem (off (inputsA m0) 1536) _
      rw [off_off]; exact p.committed
    rw [show committedA m0 = off (inputsA m0) 1536 from (off_off ..).symm]
    refine NativeRustcVm.Tables.EWsAt.of_same row (same_region (r := r) sm hrow away) ?_
    rw [Array.length_toList, NativeVm.Math.Keccak.slotRow_size]
  have rbxf : reg fin.data .rbx = inputWeightsA m0 := by
    rw [reg_eq hm .rbx inputWeightsPtr b16_rbx]
    change 167400#64 + reg z.data .rbx = _
    rw [p.rbx, BitVec.add_comm]; rfl
  have r12f : reg fin.data .r12 = slotsA m0 :=
    (hm.regs .r12 (.reg .r12) b16_r12).trans p.r12
  have packPtr : frameWord m0 fin.data 104 (off (oA m0) 104) := by
    have hh := frame_store hm (o := 104) (by decide) packs b16_word104
    have hw : (frameEnv m0 z.data F [] (fun _ ↦ 0) 0).load 0 112 8 = oA m0 := frame_load p.outPtr
    change frameWord m0 fin.data 104 (104#64 + (frameEnv m0 z.data F [] (fun _ ↦ 0) 0).load 0 112 8) at hh
    rwa [hw, BitVec.add_comm] at hh
  have value2 : frameWord m0 fin.data 168 x.value.c2.toBitVec := by
    have hh := frame_store hm (o := 168) (by decide) (.reg .r13) b16_word168
    change frameWord m0 fin.data 168 (reg z.data .r13) at hh
    rwa [p.r13] at hh
  have weightsPtr : frameWord m0 fin.data 200 (inputWeightsA m0) := by
    have hh := frame_store hm (o := 200) (by decide) inputWeightsPtr b16_word200
    have e := (hm.regs .rbx inputWeightsPtr b16_rbx).symm.trans rbxf
    rwa [e] at hh
  refine .done _ ⟨pf.trans ((hp.label label_13_at).trans (by rfl)), ?_⟩
  exact {
    ready := {
      body := bf
      ts := live.1
      out := live.2
      ptSize := p.ptSize
      inputs := inputs
      ptPtr := keep (by decide) (by decide) p.ptPtr
      committedPtr := keep (by decide) (by decide) p.committedPtr
      packSize := keep (by decide) (by decide) p.packSize
      packPtr := packPtr
      claimPoint := keep (by decide) (by decide) p.claimPoint
      gamma := gamma_keep p.gamma fun {o} {_} he hh ↦ by
        rcases he with he | he | he <;> subst o <;> exact keep (by decide) (by decide) hh
      claimPtr := keep (by decide) (by decide) p.claimPtr
      inputsPtr := keep (by decide) (by decide) p.inputsPtr
      slicesPtr := keep (by decide) (by decide) p.slicesPtr
      instSize := keep (by decide) (by decide) p.instSize
      instPtr := keep (by decide) (by decide) p.instPtr
      value0 := keep (by decide) (by decide) p.value0
      value1 := keep (by decide) (by decide) p.value1
      value2 := value2 }
    slotsAt := slot_same h same p.ptSize p.slotsAt
    committed := commit
    slotsPtr := keep (by decide) (by decide) p.slotsPtr
    inputWeightsPtr := weightsPtr
    r14 := hm.regs .r14 (.lit 0) b16_r14
    rbx := rbxf
    r12 := r12f }

public section

/-- Both slot rows are written, with the live inputs ready for the window loop. -/
theorem slots_run (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsw : ∀ sp wt sl, Spec (Labels.label NativeRustcVmX64.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre sp wt sl) (SlotWeightsPost sp wt sl))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hI : SlotsInput a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b18Offset) ∧
      WindowInput a inst first claim x m0 u.data) st :=
  (inputs_pass hp h hsw hpc hI).bind fun _ ⟨hw, p⟩ ↦
    (committed_pass hp h hsw hw hI p).bind fun _ ⟨hz, q⟩ ↦ window_entry hp h hz q

end
end
end NativeRustcVmX64.KeccakGkr.KeccakOpen

