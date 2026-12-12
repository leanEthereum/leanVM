module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Rows
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Body
public import NativeRustcVmX64.Code.Vm.SlotWeights.Names
public import NativeRustcVmX64.Sumcheck.Common
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecE
public meta import NativeRustcVmX64.Code.Vm.SlotWeights.Names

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

sym_block slot_call1 := exec b15 midS
sym_block slot_check1 := exec b16 midS
sym_block slot_call2 := exec b17 midS
sym_block slot_check2 := exec b18 midS
sym_block slot_window := exec b19 midS

@[expose] public section

abbrev rowsR (m : MachineData) : Region := ⟨inputsA m, 2048⟩
abbrev slotsR (m : MachineData) : Region := ⟨slotsA m, 1024⟩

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

private def rowOffset (committed : Bool) : Nat := if committed then 1024 else 0
private def slotFirst (committed : Bool) : Nat := if committed then 25 else 0

private abbrev rowRegion (m : MachineData) (committed : Bool) : Region :=
  ⟨off (inputsA m) (rowOffset committed), 1024⟩

private theorem rows_mem {m : MachineData} : rowsR m ∈ openWrites m :=
  .tail _ (.tail _ (.tail _ (.head _)))

private theorem slots_mem {m : MachineData} : slotsR m ∈ openWrites m := by
  simp [openWrites, ewsRegion, NativeVm.Math.Keccak.qkeccakSlotBits_eq]

private theorem slots_rows_apart [Labels] {a : Region} {s : TState} {inst iw : Array EW}
    {first claim : KeccakClaimW} {m : MachineData} (h : PreOk a s inst first claim iw m) :
    Apart (slotsA m) 1024 (inputsA m) 2048 := by
  have hd := h.areas.2.1
  have ha := List.rel_of_pairwise_cons (List.Pairwise.of_cons (List.Pairwise.of_cons
    (List.Pairwise.of_cons hd))) (List.mem_cons_self (a := rowsR m))
  simpa only [NativeVm.Math.Keccak.qkeccakSlotBits_eq, ewsRegion, show 16 * 2 ^ 6 = 1024 by decide] using ha

private theorem row_slots_size {inst : Array EW} {x : OpenData}
    (hp : x.pt.size = inst.size + qkeccakSlotBits) : (x.slotWeights inst).size = 64 := by
  rw [OpenData.slotWeights, NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, hp,
    NativeVm.Math.Keccak.qkeccakSlotBits_eq]
  simp

private theorem ews_extract {d : DataMem} {b : BitVec 64} {xs : Array EW}
    (h : EWsAt d b xs.toList) (i j : Nat) :
    EWsAt d (off b (16 * i)) (xs.extract i j).toList := by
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

private abbrev segOffset (inst : Array EW) : Nat := 288 + 16 * (inst.size - 4)
private abbrev seg (b : Bool) (inst : Array EW) (first claim : KeccakClaimW) : Array EW :=
  (chosen b first claim).point.extract (inst.size - 4) (chosen b first claim).point.size
private abbrev sls (b : Bool) (x : OpenData) (inst : Array EW) : Array EW :=
  (x.slotWeights inst).extract (slotFirst b) 50

private structure RowArgs (b : Bool) (inst : Array EW) (m d : MachineData) : Prop where
  segment : reg d .rdi = off (claimBase b m) (segOffset inst)
  segCount : reg d .rsi = 1#64
  weights : reg d .rdx = weightsBase b m
  slots : reg d .rcx = off (slotsA m) (16 * slotFirst b)
  slotCount : reg d .r8 = BitVec.ofNat 64 (50 - slotFirst b)
  row : reg d .r9 = (rowRegion m b).addr

private theorem row_external (h : PreOk a s inst first claim iw m0) (b : Bool) {q : BitVec 64}
    (hq : (rowRegion m0 b).Holds q) : Out m0 q ∧ ¬ InRange (fbA m0) (F + 8) q :=
  external_out h rows_mem (off_in (Areas.ok h.areas (List.mem_append_left _ rows_mem)).2
    (by cases b <;> decide : rowOffset b + 1024 ≤ 2048) hq)

private theorem row_pre (h : PreOk a s inst first claim iw m0) (b : Bool) (hb : BodyAt m0 0 d)
    (hr : RowArgs b inst m0 d) (hp : x.pt.size = inst.size + qkeccakSlotBits)
    (hs : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList) :
    SlotWeightsPre (seg b inst first claim) (chosen b first claim).weights (sls b x inst) d := by
  let c := chosen b first claim
  let cp : Region := ⟨claimBase b m0, claimBytes⟩
  let wp : Region := ⟨weightsBase b m0, weightsBytes⟩
  let row := rowRegion m0 b
  let sp : Region := ⟨off cp.addr (segOffset inst), 16⟩
  let sl : Region := ⟨off (slotsA m0) (16 * slotFirst b), 16 * (50 - slotFirst b)⟩
  have cpMem : cp ∈ reads a inst m0 := by cases b <;> simp [cp, reads]
  have wpMem : wp ∈ reads a inst m0 := by cases b <;> simp [wp, reads]
  have cpOk := Areas.ok h.areas (List.mem_append_right _ cpMem)
  have wpOk := Areas.ok h.areas (List.mem_append_right _ wpMem)
  have eqOk := Areas.ok h.areas (List.mem_append_left _ slots_mem)
  have rowOk := Areas.ok h.areas (List.mem_append_left _ rows_mem)
  have rle : rowOffset b + 1024 ≤ 2048 := by cases b <;> decide
  have hmin := h.instMin
  have hmax := h.instMax
  have sle : segOffset inst + 16 ≤ claimBytes := by unfold claimBytes segOffset; omega
  have ele : 16 * slotFirst b + 16 * (50 - slotFirst b) ≤ 1024 := by cases b <;> decide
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
    change EWsAt m0.dmem (off (off (off cp.addr 280) 8) (16 * (inst.size - 4))) _ at he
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
    have hn : (inputsA m0).toNat + 2048 ≤ 2 ^ 64 := rowOk.2
    have e := toNat_off (b := inputsA m0) (j := rowOffset b) (by omega)
    change Apart (stackBelow m0 N) (N + 8) (off (inputsA m0) (rowOffset b)) 1024
    exact ha.mono_right (by change (inputsA m0).toNat ≤ _; rw [e]; omega) (by change _ ≤ (inputsA m0).toNat + 2048; rw [e]; omega)
  have subRight {r : Region} {o n : Nat} (ha : Apart (stackBelow m0 N) (N + 8) r.addr r.size)
      (hn : NoWrap r.addr r.size) (ho : o + n ≤ r.size) (hn' : 0 < n) :
      Apart (stackBelow m0 N) (N + 8) (off r.addr o) n := by
    have hh : r.addr.toNat + r.size ≤ 2 ^ 64 := hn
    have e := toNat_off (b := r.addr) (j := o) (by omega)
    exact ha.mono_right (by rw [e]; omega) (by rw [e]; omega)
  have ep : 0 < 16 * (50 - slotFirst b) := by cases b <;> decide
  have haSp : Apart row.addr row.size sp.addr sp.size :=
    sub_apart (p := rowsR m0) (r := cp) (Areas.apart_read h.areas rows_mem cpMem) rowOk.2 cpOk.2 rle sle (show 0 < 1024 by decide) (show 0 < 16 by decide)
  have haWp : Apart row.addr row.size wp.addr wp.size := by
    suffices ha : Apart row.addr row.size (off wp.addr 0) wp.size by simpa only [off_zero] using ha
    exact sub_apart (p := rowsR m0) (r := wp) (u := 0) (Areas.apart_read h.areas rows_mem wpMem) rowOk.2 wpOk.2 rle
      (Nat.zero_add _).le (show 0 < 1024 by decide) (show 0 < weightsBytes by decide)
  have haSl : Apart row.addr row.size sl.addr sl.size :=
    sub_apart (p := rowsR m0) (r := slotsR m0) (slots_rows_apart h).symm rowOk.2 eqOk.2 rle ele
      (show 0 < 1024 by decide) ep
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
    · exact stack_sub (r := sp) h.stack hb (subRight (r := cp) (Areas.stack_read h.areas cpMem) cpOk.2 sle (show 0 < 16 by decide))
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
private theorem row_apart {r : Region} (b : Bool) (hr : Apart (inputsA m0) 2048 r.addr r.size)
    (hn : NoWrap (inputsA m0) 2048) : Apart (rowRegion m0 b).addr 1024 r.addr r.size := by
  have hb : rowOffset b + 1024 ≤ 2048 := by cases b <;> decide
  have hn' : (inputsA m0).toNat + 2048 ≤ 2 ^ 64 := hn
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
    (ha : Apart (inputsA m0) 2048 r.addr r.size)
    (hs : Apart (stackBelow m0 N) (N + 8) r.addr r.size) :
    ∀ q, RowWrite m0 b q → ¬ r.Holds q := by
  have hrow := (Areas.ok h.areas (List.mem_append_left _ rows_mem)).2
  have hrl : rowOffset b + 1024 ≤ 2048 := by cases b <;> decide
  intro q hq
  rcases hq with hq | hq
  · exact not_inRange_of_apart hs (noWrap_stackBelow h.stack) hn
      (inRange_mono hq (Nat.le_add_right N 8))
  · exact not_inRange_of_apart (row_apart b ha hrow) (hrow.sub hrl) hn hq

private theorem block_same {ret : BitVec 64} {S : SState} (h : PreOk a s inst first claim iw m0)
    (hwf : (frameEnv m0 d F [] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F [] (fun _ ↦ 0) ret) S d') (hw : FrameOnly S)
    {b : Bool} : SameOutside d.dmem d'.dmem (RowWrite m0 b) :=
  fun q hq ↦ hm.get?_mem0 hwf fun hw' ↦ hq (Or.inl
    (inRange_frame_stack h.stack.2.1 h.stack.1 (by decide) (written_frame hwf hw hw')))

private theorem block_word {ret v : BitVec 64} {S : SState} {os : List Nat} {o : Nat}
    (hwf : (frameEnv m0 d F [] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F [] (fun _ ↦ 0) ret) S d')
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
  have hn : (inputsA m0).toNat + 2048 ≤ 2 ^ 64 := hN
  have e := toNat_off (b := inputsA m0) (j := 1024) (by omega)
  let r : Region := ⟨inputsA m0, 1024⟩
  have hr : NoWrap r.addr r.size := by change (inputsA m0).toNat + 1024 ≤ _; omega
  have ha : Apart (rowRegion m0 true).addr 1024 r.addr r.size := by
    change Apart (off (inputsA m0) 1024) 1024 (inputsA m0) 1024
    unfold Apart; rw [e]; omega
  have hs : Apart (stackBelow m0 N) (N + 8) r.addr r.size :=
    (Areas.apart_stack h.areas rows_mem).symm.mono_right (by rfl) (by change (inputsA m0).toNat + 1024 ≤ (inputsA m0).toNat + 2048; omega)
  refine NativeRustcVm.Tables.EWsAt.of_same hx (same_region (r := r) hm hr (fun q hq ↦ ?_)) ?_
  · rcases hq with hq | hq
    · exact not_inRange_of_apart hs (noWrap_stackBelow h.stack) hr
        (inRange_mono hq (Nat.le_add_right N 8))
    · have hrow : NoWrap (off (inputsA m0) 1024) 1024 := by unfold NoWrap; rw [e]; omega
      exact not_inRange_of_apart ha hrow hr (show InRange (off (inputsA m0) 1024) 1024 q from hq)
  · rw [Array.length_toList, NativeVm.Math.Keccak.slotRow_size]

private theorem test_false {ret : BitVec 64} (h : OkAl d true) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (frameEnv m0 d F [] (fun _ ↦ 0) ret) = false := by
  change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax)) 0#64 = false
  rw [NativeRustcVmX64.Sumcheck.testAl_eq]
  unfold OkAl boolRet at h
  rw [h]
  decide

omit [Labels] in
private theorem shl16 (u : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 u) 4#64 = BitVec.ofNat 64 (16 * u) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low_W64, ext_W64, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show shiftCount .W64 4#64 = 4 from rfl]
  omega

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
    exact hs q (by simpa only [NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false, Region.Holds, ewsRegion, show 16 * kBits = 1024 by decide] using hq)
  refine ⟨call_external h hb (by decide) hsv hsp hso (fun q hq ↦ row_external h b hq),
    hok, hrw, hsv, call_same h hb hso, ?_⟩
  intro o v ho hw
  have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap h.stack (by decide)
  exact frame_call_keep h.stack hb (by decide) hso ho
    (fun j hj hj' hq ↦ (row_external h b hq).2 (inRange_off_self (by omega) (by omega))) hw

end


private abbrev condSlot : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

private theorem b15_r14 : (after b15 midS).reg .r14 = some (.bin .shl .W64 (.load 0 56 8) (.lit 4)) := by decide +kernel
private theorem b15_rdi : (after b15 midS).reg .rdi = some (.bin .add .W64 (.load 0 80 8) (.bin .shl .W64 (.load 0 56 8) (.lit 4))) := by decide +kernel
private theorem b15_rsi : (after b15 midS).reg .rsi = some (.reg .r15) := by decide +kernel
private theorem b15_rdx : (after b15 midS).reg .rdx = some (.bin .add .W64 (.reg .r12) (.lit 25600)) := by decide +kernel
private theorem b15_rcx : (after b15 midS).reg .rcx = some (.reg .r14) := by decide +kernel
private theorem b15_r8 : (after b15 midS).reg .r8 = some (.lit 50) := by decide +kernel
private theorem b15_r9 : (after b15 midS).reg .r9 = some (.bin .add .W64 (.reg .r12) (.lit 140288)) := by decide +kernel
private theorem b15_r12 : (after b15 midS).reg .r12 = some (.reg .r12) := by decide +kernel
private theorem b15_r15 : (after b15 midS).reg .r15 = some (.bin .add .W64 (.reg .r12) (.lit 140288)) := by decide +kernel
private theorem b15_rbx : (after b15 midS).reg .rbx = some (.reg .rbx) := by decide +kernel
private theorem b15_rbp : (after b15 midS).reg .rbp = some (.reg .rbp) := by decide +kernel
private theorem b15_r13 : (after b15 midS).reg .r13 = some (.reg .r13) := by decide +kernel
private theorem b17_rdi : (after b17 midS).reg .rdi = some (.bin .add .W64 (.reg .r14) (.reg .rbx)) := by decide +kernel
private theorem b17_rsi : (after b17 midS).reg .rsi = some (.load 0 32 8) := by decide +kernel
private theorem b17_rdx : (after b17 midS).reg .rdx = some (.reg .r12) := by decide +kernel
private theorem b17_rcx : (after b17 midS).reg .rcx = some (.bin .add .W64 (.reg .r12) (.lit 107920)) := by decide +kernel
private theorem b17_r8 : (after b17 midS).reg .r8 = some (.lit 25) := by decide +kernel
private theorem b17_r9 : (after b17 midS).reg .r9 = some (.bin .add .W64 (.reg .r12) (.lit 141312)) := by decide +kernel
private theorem b17_r12 : (after b17 midS).reg .r12 = some (.reg .r12) := by decide +kernel
private theorem b17_r15 : (after b17 midS).reg .r15 = some (.reg .r15) := by decide +kernel
private theorem b17_rbp : (after b17 midS).reg .rbp = some (.reg .rbp) := by decide +kernel
private theorem b17_r13 : (after b17 midS).reg .r13 = some (.reg .r13) := by decide +kernel
private theorem b19_rax : (after b19 midS).reg .rax = some (.lit 0) := by decide +kernel
private theorem b19_rcx : (after b19 midS).reg .rcx = some (.bin .add .W64 (.lit 143104) (.reg .r12)) := by decide +kernel
private theorem b19_rbx : (after b19 midS).reg .rbx = some (.label NativeRustcVmX64.Vm.Symbols.rodata1Label) := by decide +kernel


private theorem b15_body : MidOk F 0 slots (after b15 midS) = true := by decide +kernel
private theorem b15_only : FrameOnly (after b15 midS) := by unfold FrameOnly; decide +kernel
private theorem b15_writes : writesIn (after b15 midS) = true := by decide +kernel
private theorem b15_words : ∀ w ∈ (after b15 midS).mem, w.n = 8 ∧ w.off ∈ ([0,64] : List Nat) := by decide +kernel
private theorem b17_body : MidOk F 0 slots (after b17 midS) = true := by decide +kernel
private theorem b17_only : FrameOnly (after b17 midS) := by unfold FrameOnly; decide +kernel
private theorem b17_writes : writesIn (after b17 midS) = true := by decide +kernel
private theorem b17_words : ∀ w ∈ (after b17 midS).mem, w.n = 8 ∧ w.off ∈ ([0,48] : List Nat) := by decide +kernel
private theorem b19_body : MidOk F 8 slots (after b19 midS) = true := by decide +kernel
private theorem b19_only : FrameOnly (after b19 midS) := by unfold FrameOnly; decide +kernel
private theorem b19_writes : writesIn (after b19 midS) = true := by decide +kernel
private theorem b19_words : ∀ w ∈ (after b19 midS).mem, w.n = 8 ∧ w.off ∈ ([72,120,128,136,144] : List Nat) := by decide +kernel
private theorem b15_word56 : ∀ i < 8, findWrite 0 (56 + 8 + i) (after b15 midS).mem = some ((.reg .r14), i) := by decide +kernel
private theorem b17_word40 : ∀ i < 8, findWrite 0 (40 + 8 + i) (after b17 midS).mem = some ((.bin .add .W64 (.reg .r12) (.lit 141312)), i) := by decide +kernel
private theorem b19_word64 : ∀ i < 8, findWrite 0 (64 + 8 + i) (after b19 midS).mem = some ((.bin .add .W64 (.lit 72) (.load 0 72 8)), i) := by decide +kernel
private theorem b19_word112 : ∀ i < 8, findWrite 0 (112 + 8 + i) (after b19 midS).mem = some ((.reg .r15), i) := by decide +kernel
private theorem b19_word120 : ∀ i < 8, findWrite 0 (120 + 8 + i) (after b19 midS).mem = some ((.bin .add .W64 (.lit 143104) (.reg .r12)), i) := by decide +kernel
private theorem b19_word128 : ∀ i < 8, findWrite 0 (128 + 8 + i) (after b19 midS).mem = some ((.reg .rbp), i) := by decide +kernel
private theorem b19_word136 : ∀ i < 8, findWrite 0 (136 + 8 + i) (after b19 midS).mem = some ((.reg .r13), i) := by decide +kernel

private theorem b16_body : MidOk F 8 slots (after b16 midS) = true := by decide +kernel
private theorem b16_empty : (after b16 midS).mem = [] := by decide +kernel
private theorem b16_regs (r : Reg64) (hn : r ≠ .rsp) : (after b16 midS).reg r = some (.reg r) := by
  cases r <;> first | contradiction | decide +kernel
private theorem b16_branch : exec b16 midS = some (after b16 midS, .cond condSlot label_3) :=
  slot_check1.trans (by rw [after_eq slot_check1])
private theorem b18_body : MidOk F 8 slots (after b18 midS) = true := by decide +kernel
private theorem b18_empty : (after b18 midS).mem = [] := by decide +kernel
private theorem b18_regs (r : Reg64) (hn : r ≠ .rsp) : (after b18 midS).reg r = some (.reg r) := by
  cases r <;> first | contradiction | decide +kernel
private theorem b18_branch : exec b18 midS = some (after b18 midS, .cond condSlot label_3) :=
  slot_check2.trans (by rw [after_eq slot_check2])

section
variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW}
  {first claim : KeccakClaimW} {m0 : MachineData} {x : OpenData}



private theorem slot_branch {st : MachineState} {b : List Directive} {j : Nat} {S : SState}
    {R : MachineState → Prop} (hp : Placed code k) (h : StackOk m0 N)
    (hin : b.IsInfixAt code j) (hne : b ≠ []) (hpc : st.pc = Host.addrOf (k + j))
    (hx : exec b midS = some (S, .cond condSlot label_3))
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

private theorem reg_eq {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (r : Reg64) (v : Sym) (h : S.reg r = some v) : reg d r = v.eval env :=
  hm.regs r v h

omit [Host] in

private theorem saved_reg {d d' : MachineData} (h : Saved d d') {r : Reg64}
    (hr : calleeSaved r = true) : reg d' r = reg d r := h.1 r hr

omit [Host] in

private theorem seg_addr (a : BitVec 64) (inst : Array EW) :
    off a 288 + BitVec.ofNat 64 (16 * (inst.size - 4)) = off a (segOffset inst) :=
  off_off _ _ _

public section

private structure InputsPass (a : Region) (inst : Array EW) (claim : KeccakClaimW)
    (x : OpenData) (m0 start d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : KeccakOutAt d.dmem (oA m0) x.pt x.sl
  row : EWsAt d.dmem (inputsA m0) (x.inputsRow inst claim).toList
  sls : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList
  frame : ∀ {o : Nat} {v : BitVec 64}, o + 16 ≤ F + 8 →
    (16 ≤ o + 8 ∧ (72 ≤ o + 8 ∨ o + 16 ≤ 64)) → frameWord m0 start o v → frameWord m0 d o v
  slotPtr : frameWord m0 d 56 (slotsA m0)
  r14 : reg d .r14 = BitVec.ofNat 64 (16 * (inst.size - 4))
  r12 : reg d .r12 = openScratch m0
  r15 : reg d .r15 = inputsA m0
  rbx : reg d .rbx = off (reg m0 .rcx) 288
  rbp : reg d .rbp = x.value.c0.toBitVec
  r13 : reg d .r13 = x.value.c1.toBitVec




set_option maxRecDepth 65536 in
private theorem inputs_pass (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsw : ∀ sp wt sl, Spec (Labels.label NativeRustcVmX64.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre sp wt sl) (SlotWeightsPost sp wt sl))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b15Offset))
    (hI : SlotsInput a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b17Offset) ∧
      InputsPass a inst claim x m0 st.data u.data) st := by
  let rt15 := (Host.addrOf (k + b15Offset + b15.length)).toBitVec
  let env15 := frameEnv m0 st.data F [] (fun _ ↦ 0) rt15
  have hwf15 : env15.WF := frame_only_wf h.stack hI.body.fr.kept
  refine exec_at (infix_of b15_in_code (by simp [b15]) hp) slot_call1 hwf15 (fun _ _ ↦ rfl) hpc
    (mid_match hI.body) fun u hu hpu ↦ ?_
  rw [← after_eq slot_call1] at hu
  have hb15 : BodyAt m0 0 u.data := hI.body.frameBlock h.stack hwf15 hu b15_body b15_only
  have hsame15 := block_same h hwf15 hu b15_only (b := false)
  have hf15 {o : Nat} {v : BitVec 64} (ho : o + 16 ≤ F + 8)
      (hne : 16 ≤ o + 8 ∧ (72 ≤ o + 8 ∨ o + 16 ≤ 64))
      (hh : frameWord m0 st.data o v) : frameWord m0 u.data o v :=
    block_word (os := [0,64]) hwf15 hu b15_writes b15_words ho
      (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl; all_goals omega) hh
  have r14u : reg u.data .r14 = BitVec.ofNat 64 (16 * (inst.size - 4)) := by
    rw [reg_eq hu .r14 (.bin .shl .W64 (.load 0 56 8) (.lit 4)) b15_r14]
    change BinOp.apply .shl .W64 (env15.load 0 56 8) 4#64 = _
    rw [frame_load hI.packSize]
    exact shl16 _
  have hr15 : RowArgs false inst m0 u.data := by
    constructor
    · rw [reg_eq hu .rdi (.bin .add .W64 (.load 0 80 8) (.bin .shl .W64 (.load 0 56 8) (.lit 4))) b15_rdi]
      change BinOp.apply .add .W64 (env15.load 0 80 8) (BinOp.apply .shl .W64 (env15.load 0 56 8) 4#64) = _
      rw [frame_load hI.claimPoint, frame_load hI.packSize, shl16 _]
      simpa only [BinOp.apply, low_W64, ext_W64, claimBase, Bool.false_eq_true, ↓reduceIte] using seg_addr (reg m0 .r8) inst
    · exact (hu.regs .rsi (.reg .r15) b15_rsi).trans hI.r15
    · rw [reg_eq hu .rdx (.bin .add .W64 (.reg .r12) (.lit 25600)) b15_rdx]
      change (reg st.data .r12 + 25600#64) = _
      rw [hI.r12]; rfl
    · rw [reg_eq hu .rcx (.reg .r14) b15_rcx]
      change reg st.data .r14 = off (slotsA m0) 0
      rw [off_zero]; exact hI.r14
    · exact hu.regs .r8 (.lit 50) b15_r8
    · rw [reg_eq hu .r9 (.bin .add .W64 (.reg .r12) (.lit 140288)) b15_r9]
      change reg st.data .r12 + 140288#64 = off (inputsA m0) 0
      rw [hI.r12, off_zero]; rfl
  have hf56 : frameWord m0 u.data 56 (slotsA m0) := by
    have hh := frame_store (ret := rt15) hu (o := 56) (by decide) (.reg .r14) b15_word56
    change frameWord m0 u.data 56 (reg st.data .r14) at hh
    rwa [hI.r14] at hh
  have hs15 := slot_same h hsame15 hI.ptSize hI.slotsAt
  refine call_then hpu (hsw _ _ _) (row_pre h false hb15 hr15 hI.ptSize hs15)
    fun v hv hsp hpost ↦ ?_
  have hret := row_post h false hb15 hr15 hI.ptSize hsp hpost
  have hs16 := slot_same h hret.same hI.ptSize hs15
  have ht16 := kept_live h (same_trans hsame15 hret.same) (kept_trans (hu.kept hwf15) hret.saved.2) hI.ts hI.out
  rw [Nat.add_assoc, b15_next] at hv
  refine slot_branch hp h.stack b16_in_code (by simp [b16]) hv b16_branch
    b16_empty b16_regs hret.body hret.ok (hmid := b16_body) fun w hw hdw hrw hbw ↦ ?_
  have from15 {o : Nat} {z : BitVec 64} (ho : o + 16 ≤ F + 8)
      (hne : 16 ≤ o + 8 ∧ (72 ≤ o + 8 ∨ o + 16 ≤ 64))
      (hh : frameWord m0 st.data o z) : frameWord m0 w.data o z := by
    change NativeRustcVm.WordAt w.data.dmem _ _
    rw [hdw]
    exact hret.fw ho (hf15 ho hne hh)
  have fromV {r : Reg64} (hr : calleeSaved r = true) : reg w.data r = reg u.data r :=
    (hrw r (by intro he; subst he; contradiction)).trans (saved_reg hret.saved hr)
  have y14 := (fromV (r := .r14) (by decide)).trans r14u
  have y12 := (fromV (r := .r12) (by decide)).trans
    ((hu.regs .r12 (.reg .r12) b15_r12).trans hI.r12)
  have y15 : reg w.data .r15 = inputsA m0 := by
    rw [fromV (by decide), reg_eq hu .r15 (.bin .add .W64 (.reg .r12) (.lit 140288)) b15_r15]
    change reg st.data .r12 + 140288#64 = _
    rw [hI.r12]; rfl
  have ybx := (fromV (r := .rbx) (by decide)).trans
    ((hu.regs .rbx (.reg .rbx) b15_rbx).trans hI.rbx)
  have ybp := (fromV (r := .rbp) (by decide)).trans
    ((hu.regs .rbp (.reg .rbp) b15_rbp).trans hI.rbp)
  have y13 := (fromV (r := .r13) (by decide)).trans
    ((hu.regs .r13 (.reg .r13) b15_r13).trans hI.r13)
  have hrow : EWsAt w.data.dmem (inputsA m0) (x.inputsRow inst claim).toList := by
    have hr : EWsAt v.data.dmem (off (inputsA m0) 0) (x.inputsRow inst claim).toList := hret.row
    rw [off_zero] at hr
    rw [hdw]
    exact hr
  have hslot : frameWord m0 w.data 56 (slotsA m0) := by
    change NativeRustcVm.WordAt w.data.dmem _ _
    rw [hdw]; exact hret.fw (by decide) hf56
  exact .done _ ⟨by rwa [Nat.add_assoc, b16_next] at hw, hbw, by simpa only [hdw] using ht16.1, by simpa only [hdw] using ht16.2,
    hrow, by simpa only [hdw] using hs16, from15, hslot, y14, y12, y15, ybx, ybp, y13⟩

set_option maxRecDepth 65536 in
private theorem committed_pass (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsw : ∀ sp wt sl, Spec (Labels.label NativeRustcVmX64.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre sp wt sl) (SlotWeightsPost sp wt sl))
    {st w : MachineState} (hw : w.pc = Host.addrOf (k + b17Offset))
    (hI : SlotsInput a inst x m0 st.data) (hP : InputsPass a inst claim x m0 st.data w.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b23Offset) ∧
      WindowInput a inst first claim x m0 u.data) w := by
  let rt17 := (Host.addrOf (k + b17Offset + b17.length)).toBitVec
  let env17 := frameEnv m0 w.data F [] (fun _ ↦ 0) rt17
  have hwf17 : env17.WF := frame_only_wf h.stack hP.body.fr.kept
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) slot_call2 hwf17 (fun _ _ ↦ rfl)
    hw (mid_match hP.body) fun u2 hm2 hpu2 ↦ ?_
  rw [← after_eq slot_call2] at hm2
  have hb17 : BodyAt m0 0 u2.data := hP.body.frameBlock h.stack hwf17 hm2 b17_body b17_only
  have hs17 := block_same h hwf17 hm2 b17_only (b := true)
  have hf17 {o : Nat} {z : BitVec 64} (ho : o + 16 ≤ F + 8)
      (hne : 16 ≤ o + 8 ∧ (56 ≤ o + 8 ∨ o + 16 ≤ 48))
      (hh : frameWord m0 w.data o z) : frameWord m0 u2.data o z :=
    block_word (os := [0,48]) hwf17 hm2 b17_writes b17_words ho
      (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl; all_goals omega) hh
  have hr17 : RowArgs true inst m0 u2.data := by
    constructor
    · rw [reg_eq hm2 .rdi (.bin .add .W64 (.reg .r14) (.reg .rbx)) b17_rdi]
      change reg w.data .r14 + reg w.data .rbx = _
      rw [hP.r14, hP.rbx, BitVec.add_comm]
      exact seg_addr (reg m0 .rcx) inst
    · exact (hm2.regs .rsi (.load 0 32 8) b17_rsi).trans (frame_load (hP.frame (by decide) (by decide) hI.firstLen))
    · exact (hm2.regs .rdx (.reg .r12) b17_rdx).trans hP.r12
    · rw [reg_eq hm2 .rcx (.bin .add .W64 (.reg .r12) (.lit 107920)) b17_rcx]
      change reg w.data .r12 + 107920#64 = _
      rw [hP.r12, off_off]; rfl
    · exact hm2.regs .r8 (.lit 25) b17_r8
    · rw [reg_eq hm2 .r9 (.bin .add .W64 (.reg .r12) (.lit 141312)) b17_r9]
      change reg w.data .r12 + 141312#64 = off (off (openScratch m0) rowsOff) 1024
      rw [hP.r12, off_off]; rfl
  have hf40 : frameWord m0 u2.data 40 (committedA m0) := by
    have hh := frame_store hm2 (o := 40) (by decide) (.bin .add .W64 (.reg .r12) (.lit 141312)) b17_word40
    change frameWord m0 u2.data 40 (reg w.data .r12 + 141312#64) at hh
    rwa [hP.r12] at hh
  have hslotw := hP.sls
  have hs17' := slot_same h hs17 hI.ptSize hslotw
  refine call_then hpu2 (hsw _ _ _) (row_pre h true hb17 hr17 hI.ptSize hs17')
    fun v2 hv2 hsp2 hpost2 ↦ ?_
  have hret2 := row_post h true hb17 hr17 hI.ptSize hsp2 hpost2
  rw [Nat.add_assoc, b17_next] at hv2
  refine slot_branch hp h.stack b18_in_code (by simp [b18]) hv2 b18_branch
    b18_empty b18_regs hret2.body hret2.ok (hmid := b18_body) fun w2 hw2 hdw2 hrw2 hbw2 ↦ ?_
  have from17 {o : Nat} {z : BitVec 64} (ho : o + 16 ≤ F + 8)
      (hne : 16 ≤ o + 8 ∧ (56 ≤ o + 8 ∨ o + 16 ≤ 48))
      (hh : frameWord m0 w.data o z) : frameWord m0 w2.data o z := by
    change NativeRustcVm.WordAt w2.data.dmem _ _
    rw [hdw2]
    exact hret2.fw ho (hf17 ho hne hh)
  have keep172 {r : Reg64} (hr : calleeSaved r = true) :
      reg w2.data r = reg u2.data r := (hrw2 r (by intro he; subst he; contradiction)).trans (saved_reg hret2.saved hr)
  have z12 := (keep172 (r := .r12) (by decide)).trans ((hm2.regs .r12 (.reg .r12) b17_r12).trans hP.r12)
  have z15 := (keep172 (r := .r15) (by decide)).trans ((hm2.regs .r15 (.reg .r15) b17_r15).trans hP.r15)
  have zbp := (keep172 (r := .rbp) (by decide)).trans ((hm2.regs .rbp (.reg .rbp) b17_rbp).trans hP.rbp)
  have z13 := (keep172 (r := .r13) (by decide)).trans ((hm2.regs .r13 (.reg .r13) b17_r13).trans hP.r13)
  have hwf19 := frame_only_wf h.stack hbw2.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) slot_window hwf19 nofun
    (by rwa [Nat.add_assoc, b18_next] at hw2) (mid_match hbw2) fun fin hm19 hpc19 ↦ ?_
  rw [← after_eq slot_window] at hm19
  have hb19 : Body m0 fin.data := hbw2.frameBlock h.stack hwf19 hm19 b19_body b19_only
  have hs19 := block_same h hwf19 hm19 b19_only (b := true)
  have last {o : Nat} {z : BitVec 64} (ho : o + 16 ≤ F + 8)
      (hne : ∀ j ∈ ([72,120,128,136,144] : List Nat), j + 8 ≤ o + 8 ∨ o + 16 ≤ j)
      (hh : frameWord m0 w2.data o z) : frameWord m0 fin.data o z :=
    block_word hwf19 hm19 b19_writes b19_words ho hne hh
  have hsAll : SameOutside w.data.dmem fin.data.dmem (RowWrite m0 true) := by
    apply same_trans hs17 (same_trans hret2.same _)
    intro q hq
    rw [← hdw2]
    exact hs19 q hq
  have ht19 := kept_live h hsAll
    (kept_trans (hm2.kept hwf17) (kept_trans hret2.saved.2 (by rw [← hdw2]; exact hm19.kept hwf19)))
    hP.ts hP.out
  have hin19 := first_row_same h hsAll (x := x) hP.row
  have hcom19 : EWsAt fin.data.dmem (committedA m0) (x.committedRow inst first).toList := by
    have hs : SameOutside w2.data.dmem fin.data.dmem (InRange (fbA m0) F) :=
      fun q hq ↦ hm19.get?_mem0 hwf19 fun hw ↦ hq (written_frame hwf19 b19_only hw)
    have hn := (Areas.ok h.areas (List.mem_append_left _ rows_mem)).2
    have hrow : NoWrap (off (inputsA m0) 1024) 1024 := hn.sub (by decide : 1024 + 1024 ≤ 2048)
    let r := rowRegion m0 true
    have hmiss : ∀ q, InRange (fbA m0) F q → ¬ r.Holds q :=
      fun q hfr hq ↦ (row_external h true hq).2 (inRange_mono hfr (by omega))
    have hv : EWsAt v2.data.dmem r.addr (x.committedRow inst first).toList := hret2.row
    have hr : EWsAt w2.data.dmem r.addr (x.committedRow inst first).toList := by
      rw [hdw2]; exact hv
    rw [show committedA m0 = off (inputsA m0) 1024 from (off_off ..).symm]
    refine NativeRustcVm.Tables.EWsAt.of_same hr (same_region (r := r) hs hrow hmiss) ?_
    rw [Array.length_toList, NativeVm.Math.Keccak.slotRow_size]
  have hf64 := from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.outPtr)
  have hpack : frameWord m0 fin.data 64 (off (oA m0) 72) := by
    have hh := frame_store hm19 (o := 64) (by decide) (.bin .add .W64 (.lit 72) (.load 0 72 8)) b19_word64
    change frameWord m0 fin.data 64 (72#64 + (frameEnv m0 w2.data F [] (fun _ ↦ 0) 0).load 0 72 8) at hh
    rwa [frame_load hf64, BitVec.add_comm] at hh
  have hs56 := hP.slotPtr
  have hs40 : frameWord m0 w2.data 40 (committedA m0) := by
    change NativeRustcVm.WordAt w2.data.dmem _ _
    rw [hdw2]; exact hret2.fw (by decide) hf40
  refine .done _ ⟨hpc19.trans (hp.label label_17_at), ?_⟩
  refine ⟨⟨hb19, ht19.1, ht19.2, hI.ptSize, hin19, ?_, ?_, ?_, hpack, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    slot_same h hsAll hI.ptSize hslotw, hcom19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.ptPtr))
  · exact last (by decide) (by decide) hs40
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.packSize))
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.claimPoint))
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.gamma1))
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.gamma0))
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.claimPtr))
  · exact (z15 ▸ frame_store hm19 (o := 112) (by decide) (.reg .r15) b19_word112)
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.slicesPtr))
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) hs56)
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.instSize))
  · have hh := frame_store hm19 (o := 120) (by decide) (.bin .add .W64 (.lit 143104) (.reg .r12)) b19_word120
    change frameWord m0 fin.data 120 (143104#64 + reg w2.data .r12) at hh
    rwa [z12, BitVec.add_comm] at hh
  · exact zbp ▸ frame_store hm19 (o := 128) (by decide) (.reg .rbp) b19_word128
  · exact z13 ▸ frame_store hm19 (o := 136) (by decide) (.reg .r13) b19_word136
  · exact last (by decide) (by decide) (from17 (by decide) (by decide) (hP.frame (by decide) (by decide) hI.instPtr))
  · exact hm19.regs .rax (.lit 0) b19_rax
  · rw [reg_eq hm19 .rcx (.bin .add .W64 (.lit 143104) (.reg .r12)) b19_rcx]
    change 143104#64 + reg w2.data .r12 = _
    rw [z12, BitVec.add_comm]; rfl
  · exact hm19.regs .rbx (.label NativeRustcVmX64.Vm.Symbols.rodata1Label) b19_rbx

/-- Both slot rows are written, with the live inputs ready for the window loop. -/
theorem slots_run (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (hsw : ∀ sp wt sl, Spec (Labels.label NativeRustcVmX64.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre sp wt sl) (SlotWeightsPost sp wt sl))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b15Offset))
    (hI : SlotsInput a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b23Offset) ∧
      WindowInput a inst first claim x m0 u.data) st :=
  Eventually.bind (inputs_pass hp h hsw hpc hI) fun _ ⟨hw, hP⟩ ↦ committed_pass hp h hsw hw hI hP

end
end
end NativeRustcVmX64.KeccakGkr.KeccakOpen

