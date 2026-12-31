module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Data
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Exec

/-! # Framing the window updates -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding InRange NoWrap Apart SameOutside Mapped
open NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript hiding rowsBytes
open NativeRustcVm (Region InRange NoWrap Apart SameOutside Mapped EWAt EWsAt WordAt length_ewsBytes)
open NativeVm.Model
open NativeRustcVm.KeccakGkr (rowsBytes outBytes)
open LeanVM.Protocol.Verifier (keccakInputWords)

@[expose] public section

abbrev rowR (m0 : MachineData) : Region := ⟨inputsA m0, rowsBytes⟩
abbrev eqR (m0 : MachineData) : Region := ⟨slotsA m0, 1536⟩
abbrev rhoR (m0 : MachineData) : Region := ⟨inputWeightsA m0, 24 * keccakInputWords⟩
abbrev outR (m0 : MachineData) : Region := ⟨oA m0, outBytes⟩
abbrev tR (m0 : MachineData) : Region := ⟨tA m0, tstateBytes⟩

/-- The window routine changes the committed row, its temporary words, and the multiplication stack. -/
abbrev StackChanged (m0 : MachineData) (os : List Nat) (q : BitVec 64) : Prop :=
  (∃ o ∈ os, InRange (off (fbA m0) o) 8 q) ∨
    InRange (stackBelow m0 N) N q ∧ ¬ InRange (fbA m0) (F + 8) q

abbrev Changed (m0 : MachineData) (os : List Nat) (q : BitVec 64) : Prop :=
  InRange (committedA m0) 1536 q ∨ StackChanged m0 os q

def temporaries : List Nat := [0, 16, 24, 32, 40, 48, 80, 88, 96, 104, 152, 160, 168, 216, 224]

end

public section
set_option linter.concreteInstances false


variable [Labels] {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m0 d d' : MachineData} {x : OpenData} {o : Nat}

variable (h : PreOk a s inst first claim rho m0)

omit [Labels] in
private theorem row_mem : rowR m0 ∈ openWrites m0 := by simp [openWrites]
omit [Labels] in
private theorem eq_mem : eqR m0 ∈ openWrites m0 := by simp [openWrites, ewsRegion, NativeVm.Math.Keccak.qkeccakSlotBits_eq]
omit [Labels] in
private theorem out_mem : outR m0 ∈ openWrites m0 := by simp [openWrites]
omit [Labels] in
private theorem t_mem : tR m0 ∈ openWrites m0 := by simp [openWrites]
private theorem rho_mem : rhoR m0 ∈ reads a inst m0 := by simp [ewsRegion, wordCount]
private theorem tab_mem : inputWindowsRegion ∈ reads a inst m0 := by simp

include h in
private theorem wr_ok {r : Region} (hr : r ∈ openWrites m0) : r.Ok m0.dmem :=
  Areas.ok h.areas (List.mem_append_left _ hr)

include h in
private theorem rd_ok {r : Region} (hr : r ∈ reads a inst m0) : r.Ok m0.dmem :=
  Areas.ok h.areas (List.mem_append_right _ hr)

include h in
theorem row_ok : (rowR m0).Ok m0.dmem := wr_ok h row_mem
include h in
theorem slots_ok : (eqR m0).Ok m0.dmem := wr_ok h eq_mem
include h in
theorem windows_ok : inputWindowsRegion.Ok m0.dmem := rd_ok h tab_mem
include h in
theorem weights_ok : (rhoR m0).Ok m0.dmem := rd_ok h rho_mem

include h in
theorem row_noWrap : NoWrap (committedA m0) 1536 := by
  have hn := (row_ok h).2
  rw [show committedA m0 = off (inputsA m0) 1536 from (off_off ..).symm]
  exact hn.sub (by decide : 1536 + 1536 ≤ rowsBytes)

include h in
private theorem apart_frame {r : Region} (hr : Apart (stackBelow m0 N) (N + 8) r.addr r.size) :
    Apart (fbA m0) (F + 8) r.addr r.size := by
  have hS := h.stack.1
  have hFN : F ≤ N := by decide
  have hF := hFN.trans hS
  apply hr.mono _ _ (Nat.le_refl _) (Nat.le_refl _)
  · rw [stackBelow_toNat hS, stackBelow_toNat hF]
    omega
  · rw [stackBelow_toNat hS, stackBelow_toNat hF]
    omega

include h in
private theorem fr_ok (hb : BodyAt m0 o d) :
    Mapped d.dmem (fbA m0) (F + 8) ∧ NoWrap (fbA m0) (F + 8) :=
  ⟨Mapped.keeps (frame_mapped h.stack (by decide)) hb.fr.kept, frame_noWrap h.stack (by decide)⟩

include h in
theorem wf_table (hb : Body m0 d) {v : Nat} (hv : v < 100) {ret : BitVec 64} :
    (frameEnv m0 d F [(tableA v, 64)] (fun _ ↦ 0) ret).WF := by
  have hr := windows_ok h
  have hn : inputWindowsRegion.addr.toNat + 6400 ≤ 2 ^ 64 := hr.2
  have hl : 64 * v + 64 ≤ 6400 := by omega
  have e := toNat_off (b := inputWindowsRegion.addr) (j := 64 * v) (by omega)
  apply frame_wf (fr_ok h hb)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨Mapped.keeps (mapped_off hr.1 hl) hb.fr.kept, hr.2.sub hl⟩
  · apply List.pairwise_pair.mpr
    have ha := apart_frame h (Areas.stack_read h.areas tab_mem)
    change Apart (fbA m0) 456 inputWindowsRegion.addr 6400 at ha
    exact ha.mono_right (by rw [e]; omega) (by rw [e]; omega)

include h in
theorem windows_kept (hb : BodyAt m0 o d) : InputWindowsAt d := by
  apply bytesAt_congr h.windows
  intro i hi
  have hlen : (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length = 6400 := by decide +kernel
  rw [hlen] at hi
  have hn : inputWindowsRegion.addr.toNat + 6400 ≤ 2 ^ 64 := (windows_ok h).2
  have hq : InRange inputWindowsRegion.addr 6400 (off inputWindowsRegion.addr i) :=
    inRange_off_self hi (by omega)
  exact read_kept h hb.same tab_mem hq

include h in
theorem weights_kept (hb : BodyAt m0 o d) : EWsAt d.dmem (inputWeightsA m0) rho.toList := by
  apply bytesAt_congr h.inputAt
  intro i hi
  rw [length_ewsBytes, Array.length_toList, h.inputSize, wordCount] at hi
  have hn : (inputWeightsA m0).toNat + 24 * keccakInputWords ≤ 2 ^ 64 := (weights_ok h).2
  have hq : InRange (inputWeightsA m0) (24 * keccakInputWords) (off (inputWeightsA m0) i) :=
    inRange_off_self hi (by omega)
  exact read_kept h hb.same rho_mem hq

omit [Labels] in
/-- A fixed frame word evaluates to its value, in any of the window environments. -/
theorem load_frame {os : List (BitVec 64 × Nat)} {ret v : BitVec 64} {o : Nat}
    (hw : frameWord m0 d o v) : (frameEnv m0 d F os (fun _ ↦ 0) ret).load 0 (o + 8) 8 = v := by
  rw [load_of_wordAt hw, UInt64.toBitVec_ofBitVec]

/-- The writes of a frame block are confined to its declared temporary offsets. -/
theorem frame_stack_writes {os : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {W : List Nat}
    (hwf : (frameEnv m0 d F os (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F os (fun _ ↦ 0) ret) S d') (hw : writesOnly S W)
    (hle : ∀ o ∈ W, o + 8 ≤ 456) : SameOutside d.dmem d'.dmem (StackChanged m0 W) := by
  intro q hq
  apply hm.get?_mem0 hwf
  intro hh
  obtain ⟨w, hw', b, sz, hb, j, hj, hj', rfl⟩ := written_off hwf hh
  obtain ⟨hr, hn, ho⟩ := hw _ hw'
  rw [hr] at hb
  change some (fbA m0, 456) = some (b, sz) at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  have hN : (fbA m0).toNat + 456 ≤ 2 ^ 64 := hwf.noWrap 0 (fbA m0) 456 rfl
  have hO := hle _ ho
  apply hq (Or.inl ⟨w.off, ho, ?_⟩)
  rw [show j = w.off + (j - w.off) by omega, ← off_off]
  exact inRange_off_self (by omega) (by decide)

include h in
theorem call_stack_writes {W : List Nat} (hb : BodyAt m0 0 d) {C : Nat} (hC : F + C ≤ N)
    (hs : SameOutside d.dmem d'.dmem (InRange (stackBelow d C) C)) :
    SameOutside d.dmem d'.dmem (StackChanged m0 W) := by
  have he : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  exact hs.mono fun _ hq ↦ Or.inr (inRange_callee he h.stack.2.1 h.stack.1 hC hq)

include h in
theorem call_body (hb : BodyAt m0 0 d) {C : Nat} (hC : F + C ≤ N) (hsv : Saved d d')
    (hrsp : rspOf d' = rspOf d + 8#64)
    (hs : SameOutside d.dmem d'.dmem (InRange (stackBelow d C) C)) : Body m0 d' :=
  hb.call h.stack hC hsv hrsp (W := fun _ ↦ False) (hs.mono fun _ ↦ Or.inl) (fun _ hq ↦ hq.elim)

include h in
theorem mul_body (hb : BodyAt m0 0 d) {o : Nat} (ho : o + 24 ≤ 400)
    (hsv : Saved d d') (hrsp : rspOf d' = rspOf d + 8#64)
    (hs : SameOutside d.dmem d'.dmem
      (fun p ↦ InRange (off (fbA m0) o) 24 p ∨ InRange (stackBelow d ewMulStack) ewMulStack p)) :
    Body m0 d' := by
  have hn : NoWrap (fbA m0) (F + 8) := frame_noWrap h.stack (by decide)
  refine hb.call h.stack (by decide : F + ewMulStack ≤ N) hsv hrsp (hs.mono fun _ hp ↦ hp.symm) ?_
  intro p hp
  refine ⟨frame_inside h.stack (off_in (hn.mono (by decide)) (ho.trans (by decide)) hp), ?_⟩
  have hno : (fbA m0).toNat + 456 ≤ 2 ^ 64 := hn
  have hna := hn.sub (show o + 24 ≤ F + 8 from ho.trans (by decide))
  rw [inRange_iff' hna, toNat_off (by omega)] at hp
  intro hp'
  have hnb := hn.sub (show 400 + 56 ≤ F + 8 by decide)
  rw [inRange_iff' hnb, toNat_off (by omega)] at hp'
  omega

include h in
theorem mul_changes (hb : BodyAt m0 0 d) {o : Nat} {W : List Nat} (ho : o + 24 ≤ 400)
    (hW : o ∈ W ∧ o + 8 ∈ W ∧ o + 16 ∈ W)
    (hs : SameOutside d.dmem d'.dmem
      (fun p ↦ InRange (off (fbA m0) o) 24 p ∨ InRange (stackBelow d ewMulStack) ewMulStack p)) :
    SameOutside d.dmem d'.dmem (StackChanged m0 W) := by
  have hn : NoWrap (fbA m0) (F + 8) := frame_noWrap h.stack (by decide)
  have hno : (fbA m0).toNat + 456 ≤ 2 ^ 64 := hn
  have he : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  refine hs.mono fun p hp ↦ ?_
  rcases hp with hp | hp
  · rw [inRange_iff' (hn.sub (show o + 24 ≤ F + 8 from ho.trans (by decide))), toNat_off (by omega)] at hp
    have cell (i : Nat) (hi : o + i ∈ W) (hlo : (fbA m0).toNat + (o + i) ≤ p.toNat)
        (hhi : p.toNat < (fbA m0).toNat + (o + i) + 8) : StackChanged m0 W p := by
      refine Or.inl ⟨o + i, hi, ?_⟩
      have hlt : o + i + 8 ≤ 456 := by omega
      rw [inRange_iff' (hn.sub hlt), toNat_off (by omega)]
      exact ⟨hlo, hhi⟩
    by_cases hlt0 : p.toNat < (fbA m0).toNat + o + 8
    · exact cell 0 (by simpa using hW.1) (by omega) (by omega)
    by_cases hlt1 : p.toNat < (fbA m0).toNat + o + 16
    · exact cell 8 hW.2.1 (by omega) (by omega)
    · exact cell 16 hW.2.2 (by omega) (by omega)
  · exact Or.inr (inRange_callee he h.stack.2.1 h.stack.1 (by decide : F + ewMulStack ≤ N) hp)

include h in
theorem keep_word {W : List Nat} (hs : SameOutside d.dmem d'.dmem (Changed m0 W))
    (hle : ∀ i ∈ W, i + 8 ≤ F + 8)
    {o : Nat} (ho : o + 16 ≤ F + 8) (hmiss : ∀ i ∈ W, i + 8 ≤ o + 8 ∨ o + 16 ≤ i)
    {v : BitVec 64} (hw : frameWord m0 d o v) : frameWord m0 d' o v := by
  have hn := frame_noWrap h.stack (F := F) (by decide)
  have hN : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := hn
  have ha := apart_frame h (Areas.apart_stack h.areas row_mem).symm
  apply bytesAt_congr hw
  intro i hi
  rw [length_wordBytes] at hi
  rw [off_add]
  have hq : InRange (fbA m0) (F + 8) (off (fbA m0) (o + 8 + i)) := inRange_off_self (by omega) (by omega)
  apply hs
  rintro (hc | ⟨j, hj, hqj⟩ | ⟨_, hh⟩)
  · apply not_inRange_of_apart ha hn (row_ok h).2 hq
    apply off_in (row_ok h).2 (show 1536 + 1536 ≤ rowsBytes by decide)
    simpa only [off_off] using hc
  · have hj' := hmiss j hj
    have hji := hle j hj
    rw [inRange_off_iff (by omega) (by omega)] at hqj
    omega
  · exact hh hq

include h in
/-- Preserve a local cubic value when the writes avoid all three of its words. -/
theorem keep_local_ew {W : List Nat} (hs : SameOutside d.dmem d'.dmem (Changed m0 W))
    (hW : ∀ i ∈ W, i + 8 ≤ F + 8) {o : Nat} (ho : o + 32 ≤ F + 8)
    (hmiss : ∀ i ∈ W, i + 8 ≤ o + 8 ∨ o + 32 ≤ i) {v : EW}
    (hw : EWAt d.dmem (off (fbA m0) (o + 8)) v) : EWAt d'.dmem (off (fbA m0) (o + 8)) v := by
  obtain ⟨hl, hh, ht⟩ := NativeRustcVm.ewAt_iff.mp hw
  have hl' : frameWord m0 d o v.c0.toBitVec := by
    simpa only [frameWord, UInt64.ofBitVec_toBitVec] using hl
  have hh' : frameWord m0 d (o + 8) v.c1.toBitVec := by
    change WordAt d.dmem (off (off (fbA m0) (o + 8)) 8) v.c1 at hh
    rw [off_off] at hh
    simpa only [frameWord, UInt64.ofBitVec_toBitVec] using hh
  have ht' : frameWord m0 d (o + 16) v.c2.toBitVec := by
    change WordAt d.dmem (off (off (fbA m0) (o + 8)) 16) v.c2 at ht
    rw [off_off, show o + 8 + 16 = o + 16 + 8 by omega] at ht
    simpa only [frameWord, UInt64.ofBitVec_toBitVec] using ht
  have el := keep_word h hs hW (by omega) (fun i hi ↦ (hmiss i hi).imp id (by omega)) hl'
  have eh := keep_word h hs hW (by omega) (fun i hi ↦ (hmiss i hi).imp (by omega) (by omega)) hh'
  have et := keep_word h hs hW (by omega) (fun i hi ↦ (hmiss i hi).imp (by omega) (by omega)) ht'
  rw [NativeRustcVm.ewAt_iff]
  change WordAt d'.dmem (off (fbA m0) (o + 8)) v.c0 ∧ WordAt d'.dmem (off (off (fbA m0) (o + 8)) 8) v.c1 ∧
    WordAt d'.dmem (off (off (fbA m0) (o + 8)) 16) v.c2
  simp only [off_off, show o + 8 + 16 = o + 16 + 8 by omega]
  simpa only [frameWord, UInt64.ofBitVec_toBitVec] using And.intro el (And.intro eh et)

omit [Labels] in
theorem stack_widen {W V : List Nat} (hs : SameOutside d.dmem d'.dmem (StackChanged m0 W))
    (hW : ∀ i ∈ W, i ∈ V) : SameOutside d.dmem d'.dmem (StackChanged m0 V) :=
  hs.mono fun _ hq ↦ hq.elim (fun ⟨i, hi, hq⟩ ↦ Or.inl ⟨i, hW i hi, hq⟩) Or.inr

omit [Labels] in
theorem stack_changed {W : List Nat} (hs : SameOutside d.dmem d'.dmem (StackChanged m0 W)) :
    SameOutside d.dmem d'.dmem (Changed m0 W) := hs.mono fun _ ↦ Or.inr

omit [Labels] in
theorem widen {W : List Nat} (hs : SameOutside d.dmem d'.dmem (Changed m0 W))
    (hW : ∀ i ∈ W, i ∈ temporaries) : SameOutside d.dmem d'.dmem (Changed m0 temporaries) :=
  hs.mono fun _ hq ↦ hq.elim Or.inl fun hs ↦ Or.inr
    (hs.elim (fun ⟨i, hi, hq⟩ ↦ Or.inl ⟨i, hW i hi, hq⟩) Or.inr)

omit [Labels] in
theorem temp_miss : ∀ i ∈ temporaries, i + 8 ≤ 456 := by decide

include h in
theorem keep_fixed (hs : SameOutside d.dmem d'.dmem (Changed m0 temporaries))
    {o : Nat} (ho : o + 16 ≤ F + 8) (hmiss : ∀ i ∈ temporaries, i + 8 ≤ o + 8 ∨ o + 16 ≤ i)
    {v : BitVec 64} (hw : frameWord m0 d o v) : frameWord m0 d' o v :=
  keep_word h hs temp_miss ho hmiss hw

include h in
theorem outside_stack {W : List Nat} (hW : ∀ i ∈ W, i + 8 ≤ F) {q : BitVec 64}
    (hq : StackChanged m0 W q) : InRange (stackBelow m0 N) (N + 8) q := by
  rcases hq with ⟨i, hi, hq⟩ | ⟨hq, _⟩
  · exact inRange_mono (inRange_frame_stack h.stack.2.1 h.stack.1 (by decide)
      (off_in ((frame_noWrap h.stack (F := F) (by decide)).mono (by omega)) (hW i hi) hq)) (by omega)
  · exact inRange_mono hq (by omega)

include h in
theorem keep_row {W : List Nat} {row : Array EW} (hW : ∀ i ∈ W, i + 8 ≤ F)
    (hs : SameOutside d.dmem d'.dmem (StackChanged m0 W)) (hsize : row.size = 64)
    (hw : EWsAt d.dmem (committedA m0) row.toList) : EWsAt d'.dmem (committedA m0) row.toList := by
  have ha := Areas.apart_stack h.areas row_mem
  apply bytesAt_congr hw
  intro i hi
  rw [length_ewsBytes, Array.length_toList, hsize] at hi
  have hq : InRange (committedA m0) 1536 (off (committedA m0) i) := inRange_off_self hi (by decide)
  have hq' : InRange (inputsA m0) rowsBytes (off (committedA m0) i) := by
    apply off_in (row_ok h).2 (show 1536 + 1536 ≤ rowsBytes by decide)
    simpa only [off_off] using hq
  exact hs _ fun hh ↦ not_inRange_of_apart ha (row_ok h).2 (noWrap_stackBelow h.stack) hq'
    (outside_stack h hW hh)

include h in
theorem keep_external {r : Region} (hn : r.Ok m0.dmem)
    (hst : Apart (stackBelow m0 N) (N + 8) r.addr r.size)
    (hrow : Apart (committedA m0) 1536 r.addr r.size)
    (hs : SameOutside d.dmem d'.dmem (Changed m0 temporaries)) {q : BitVec 64} (hq : r.Holds q) :
    d'.dmem.get? q = d.dmem.get? q := by
  apply hs
  intro hc
  rcases hc with hc | hc
  · exact not_inRange_of_apart hrow (row_noWrap h) hn.2 hc hq
  · exact not_inRange_of_apart hst (noWrap_stackBelow h.stack) hn.2
      (outside_stack h (by decide : ∀ i ∈ temporaries, i + 8 ≤ F) hc) hq

include h in
private theorem row_sub {p : BitVec 64} {n : Nat} (ha : Apart (inputsA m0) rowsBytes p n) :
    Apart (committedA m0) 1536 p n := by
  have hn : (inputsA m0).toNat + 3072 ≤ 2 ^ 64 := (row_ok h).2
  have e : (committedA m0).toNat = (inputsA m0).toNat + 1536 := by
    rw [show committedA m0 = off (inputsA m0) 1536 from (off_off ..).symm, toNat_off (by omega)]
  have hl : (inputsA m0).toNat ≤ (committedA m0).toNat := by rw [e]; omega
  have hu : (committedA m0).toNat + 1536 ≤ (inputsA m0).toNat + rowsBytes := by
    rw [e, show rowsBytes = 3072 from rfl, Nat.add_assoc]
  exact ha.mono hl hu (Nat.le_refl _) (Nat.le_refl _)

include h in
theorem keep_slots (hs : SameOutside d.dmem d'.dmem (Changed m0 temporaries)) {xs : Array EW}
    (hn : xs.size = 64) (hx : EWsAt d.dmem (slotsA m0) xs.toList) : EWsAt d'.dmem (slotsA m0) xs.toList := by
  have hp := List.Pairwise.of_cons h.areas.2.1
  have ha := List.rel_of_pairwise_cons (List.Pairwise.of_cons (List.Pairwise.of_cons hp)) (List.mem_cons_self (a := rowR m0))
  apply bytesAt_congr hx
  intro i hi
  rw [length_ewsBytes, Array.length_toList, hn] at hi
  exact keep_external h (slots_ok h) (Areas.apart_stack h.areas eq_mem).symm
    (row_sub h ha.symm) hs (inRange_off_self hi (by decide : 1536 ≤ 2 ^ 64))

include h in
theorem keep_ready (h0 : Ready a inst claim x m0 d) (hb : Body m0 d')
    (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (Changed m0 temporaries)) : Ready a inst claim x m0 d' := by
  have hp := List.Pairwise.of_cons h.areas.2.1
  have htr := List.rel_of_pairwise_cons hp (by exact .tail _ (.tail _ (.head _)))
  have hor := List.rel_of_pairwise_cons (List.Pairwise.of_cons hp) (by exact .tail _ (.head _))
  have hta : Apart (inputsA m0) rowsBytes (tA m0) tstateBytes := htr.symm
  have hoa : Apart (inputsA m0) rowsBytes (oA m0) outBytes := hor.symm
  have ha_mem : a ∈ reads a inst m0 := .head _
  have hproof := Areas.apart_read h.areas row_mem ha_mem
  have ex (q : BitVec 64) (hc : Changed m0 temporaries q) {r : Region} (hn : r.Ok m0.dmem)
      (hst : Apart (stackBelow m0 N) (N + 8) r.addr r.size)
      (hr : Apart (committedA m0) 1536 r.addr r.size) : ¬ r.Holds q := by
    rcases hc with hc | hc
    · exact not_inRange_of_apart hr (row_noWrap h) hn.2 hc
    · exact not_inRange_of_apart hst (noWrap_stackBelow h.stack) hn.2
        (outside_stack h (by decide : ∀ i ∈ temporaries, i + 8 ≤ F) hc)
  have ht := h0.ts.frame hk (fun q hq ↦
    ⟨ex q hq (wr_ok h t_mem) (Areas.apart_stack h.areas t_mem).symm (row_sub h hta),
      ex q hq (rd_ok h ha_mem) (Areas.stack_read h.areas ha_mem) (row_sub h hproof)⟩) hs
  have keepOut {offst : Nat} {bs : List UInt8}
      (hw : NativeRustcVm.BytesAt d.dmem (off (oA m0) offst) bs) (hle : offst + bs.length ≤ outBytes) :
      NativeRustcVm.BytesAt d'.dmem (off (oA m0) offst) bs := by
    apply bytesAt_congr hw
    intro i hi
    rw [off_add]
    have hi' : i < bs.length := hi
    have hr : InRange (oA m0) outBytes (off (oA m0) (offst + i)) :=
      inRange_off_self (by omega) (by decide)
    exact keep_external h (wr_ok h out_mem) (Areas.apart_stack h.areas out_mem).symm (row_sub h hoa) hs hr
  obtain ⟨⟨hp0, hp1, hp2⟩, hsl, hslAt⟩ := h0.out
  have ho : NativeRustcVm.KeccakGkr.KeccakOutAt d'.dmem (oA m0) x.pt x.sl := by
    refine ⟨⟨hp0, ?_, ?_⟩, hsl, ?_⟩
    · rw [← off_zero (oA m0)] at hp1 ⊢
      exact keepOut hp1 (by rw [length_wordBytes]; decide)
    · exact keepOut hp2 (by rw [length_ewsBytes]; change _ ≤ 2408; change _ ≤ 36 at hp0; omega)
    · exact keepOut hslAt (by rw [length_ewsBytes, Array.length_toList, hsl]; decide)
  have hinputs : EWsAt d'.dmem (inputsA m0) (x.inputsRow inst claim).toList := by
    apply bytesAt_congr h0.inputs
    intro i hi
    rw [length_ewsBytes, Array.length_toList, NativeVm.Math.Keccak.slotRow_size] at hi
    have hq : InRange (inputsA m0) rowsBytes (off (inputsA m0) i) :=
      inRange_off_self (by change i < 3072; omega) (by decide)
    apply hs
    intro hh
    rcases hh with hh | hh
    · have hlt : i < 1536 := hi
      have hj := (inRange_off_iff (b := inputsA m0) (o := 1536) (n := 1536) (j := i)
        (by omega) (by decide)).mp (show InRange (off (inputsA m0) 1536) 1536 _ from
          by simpa only [off_off] using hh)
      omega
    · exact not_inRange_of_apart (Areas.apart_stack h.areas row_mem) (row_ok h).2
        (noWrap_stackBelow h.stack) hq (outside_stack h (by decide : ∀ i ∈ temporaries, i + 8 ≤ F) hh)
  have keep {o : Nat} {w : BitVec 64} (ho : o + 16 ≤ F + 8)
      (hm : ∀ i ∈ temporaries, i + 8 ≤ o + 8 ∨ o + 16 ≤ i) (hw : frameWord m0 d o w) : frameWord m0 d' o w :=
    keep_fixed h hs ho hm hw
  exact {
    body := hb
    ts := ht
    out := ho
    ptSize := h0.ptSize
    inputs := hinputs
    ptPtr := keep (by decide) (by decide) h0.ptPtr
    committedPtr := keep (by decide) (by decide) h0.committedPtr
    packSize := keep (by decide) (by decide) h0.packSize
    packPtr := keep (by decide) (by decide) h0.packPtr
    claimPoint := keep (by decide) (by decide) h0.claimPoint
    gamma := keep_local_ew h hs temp_miss (o := 248) (by decide) (by decide) h0.gamma
    claimPtr := keep (by decide) (by decide) h0.claimPtr
    inputsPtr := keep (by decide) (by decide) h0.inputsPtr
    slicesPtr := keep (by decide) (by decide) h0.slicesPtr
    instSize := keep (by decide) (by decide) h0.instSize
    instPtr := keep (by decide) (by decide) h0.instPtr
    value0 := keep (by decide) (by decide) h0.value0
    value1 := keep (by decide) (by decide) h0.value1
    value2 := keep (by decide) (by decide) h0.value2 }

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
