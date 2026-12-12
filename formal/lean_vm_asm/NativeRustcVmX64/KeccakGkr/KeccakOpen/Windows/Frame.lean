module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Data
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Exec

/-! # Framing the window updates -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding InRange NoWrap Apart SameOutside Mapped
open NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript hiding rowsBytes
open NativeRustcVm (Region InRange NoWrap Apart SameOutside Mapped EWsAt length_ewsBytes)
open NativeVm.Model
open NativeRustcVm.KeccakGkr (rowsBytes outBytes)

@[expose] public section

abbrev rowR (m0 : MachineData) : Region := ⟨inputsA m0, rowsBytes⟩
abbrev eqR (m0 : MachineData) : Region := ⟨slotsA m0, 1024⟩
abbrev rhoR (m0 : MachineData) : Region := ⟨inputWeightsA m0, 336⟩
abbrev outR (m0 : MachineData) : Region := ⟨oA m0, outBytes⟩
abbrev tR (m0 : MachineData) : Region := ⟨tA m0, tstateBytes⟩

/-- The window routine changes the committed row, its temporary words, and the multiplication stack. -/
abbrev StackChanged (m0 : MachineData) (os : List Nat) (q : BitVec 64) : Prop :=
  (∃ o ∈ os, InRange (off (fbA m0) o) 8 q) ∨
    InRange (stackBelow m0 N) N q ∧ ¬ InRange (fbA m0) (F + 8) q

abbrev Changed (m0 : MachineData) (os : List Nat) (q : BitVec 64) : Prop :=
  InRange (committedA m0) 1024 q ∨ StackChanged m0 os q

def temporaries : List Nat := [0, 24, 32, 152, 160, 168, 176]

end

public section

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
theorem row_noWrap : NoWrap (committedA m0) 1024 := by
  have hn := (row_ok h).2
  rw [show committedA m0 = off (inputsA m0) 1024 from (off_off ..).symm]
  exact hn.sub (by decide : 1024 + 1024 ≤ rowsBytes)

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
theorem wf_weight (hb : Body m0 d) {v : Nat} (hv : v < 21) {ret : BitVec 64} :
    (frameEnv m0 d F [(off (inputWeightsA m0) (16 * v), 16)] (fun _ ↦ 0) ret).WF := by
  have hr := weights_ok h
  have hn : (inputWeightsA m0).toNat + 336 ≤ 2 ^ 64 := hr.2
  have e := toNat_off (b := inputWeightsA m0) (j := 16 * v) (by omega)
  apply frame_wf (fr_ok h hb)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    have hl : 16 * v + 16 ≤ 336 := by omega
    exact ⟨Mapped.keeps (mapped_off hr.1 hl) hb.fr.kept, hr.2.sub hl⟩
  · apply List.pairwise_pair.mpr
    have ha := apart_frame h (Areas.stack_read h.areas rho_mem)
    change Apart (fbA m0) 280 (inputWeightsA m0) 336 at ha
    exact ha.mono_right (by rw [e]; omega) (by rw [e]; omega)

include h in
theorem wf_table (hb : Body m0 d) {v : Nat} (hv : v < 21) {ret : BitVec 64} :
    (frameEnv m0 d F [(tableA v, 64)] (fun _ ↦ 0) ret).WF := by
  have hr := windows_ok h
  have hn : inputWindowsRegion.addr.toNat + 1344 ≤ 2 ^ 64 := hr.2
  have hl : 64 * v + 64 ≤ 1344 := by omega
  have e := toNat_off (b := inputWindowsRegion.addr) (j := 64 * v) (by omega)
  apply frame_wf (fr_ok h hb)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨Mapped.keeps (mapped_off hr.1 hl) hb.fr.kept, hr.2.sub hl⟩
  · apply List.pairwise_pair.mpr
    have ha := apart_frame h (Areas.stack_read h.areas tab_mem)
    change Apart (fbA m0) 280 inputWindowsRegion.addr 1344 at ha
    exact ha.mono_right (by rw [e]; omega) (by rw [e]; omega)

include h in
theorem wf_scale (hb : Body m0 d) {v : Nat} (hv : v < 21) {ret : BitVec 64} :
    (frameEnv m0 d F [(tableA v, 64), (slotsA m0, 1024)] (fun _ ↦ 0) ret).WF := by
  have ht := windows_ok h
  have hn : inputWindowsRegion.addr.toNat + 1344 ≤ 2 ^ 64 := ht.2
  have hl : 64 * v + 64 ≤ 1344 := by omega
  have e := toNat_off (b := inputWindowsRegion.addr) (j := 64 * v) (by omega)
  have sub {p : BitVec 64} {n : Nat} (hh : Apart p n inputWindowsRegion.addr 1344) :
      Apart p n (tableA v) 64 := hh.mono_right (by rw [e]; omega) (by rw [e]; omega)
  have hft := apart_frame h (Areas.stack_read h.areas tab_mem)
  have hfe := apart_frame h (Areas.apart_stack h.areas eq_mem).symm
  have het := Areas.apart_read h.areas eq_mem tab_mem
  change Apart (fbA m0) 280 inputWindowsRegion.addr 1344 at hft
  change Apart (slotsA m0) 1024 inputWindowsRegion.addr 1344 at het
  have hrests := rest2_ok (x := (tableA v, 64)) (y := (slotsA m0, 1024))
    ⟨mapped_off ht.1 hl, ht.2.sub hl⟩ (slots_ok h) hb.fr.kept
  exact frame_wf (fr_ok h hb) hrests (pairwise3 (sub hft) hfe (sub het).symm)

include h in
theorem windows_kept (hb : BodyAt m0 o d) : InputWindowsAt d := by
  apply bytesAt_congr h.windows
  intro i hi
  have hlen : (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length = 1344 := by decide +kernel
  rw [hlen] at hi
  have hn : inputWindowsRegion.addr.toNat + 1344 ≤ 2 ^ 64 := (windows_ok h).2
  have hq : InRange inputWindowsRegion.addr 1344 (off inputWindowsRegion.addr i) :=
    inRange_off_self hi (by omega)
  exact read_kept h hb.same tab_mem hq

include h in
theorem weights_kept (hb : BodyAt m0 o d) : EWsAt d.dmem (inputWeightsA m0) rho.toList := by
  apply bytesAt_congr h.inputAt
  intro i hi
  rw [length_ewsBytes, Array.length_toList, h.inputSize, wordCount] at hi
  have hn : (inputWeightsA m0).toNat + 336 ≤ 2 ^ 64 := (weights_ok h).2
  have hq : InRange (inputWeightsA m0) 336 (off (inputWeightsA m0) i) :=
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
    (hle : ∀ o ∈ W, o + 8 ≤ 280) : SameOutside d.dmem d'.dmem (StackChanged m0 W) := by
  intro q hq
  apply hm.get?_mem0 hwf
  intro hh
  obtain ⟨w, hw', b, sz, hb, j, hj, hj', rfl⟩ := written_off hwf hh
  obtain ⟨hr, hn, ho⟩ := hw _ hw'
  rw [hr] at hb
  change some (fbA m0, 280) = some (b, sz) at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  have hN : (fbA m0).toNat + 280 ≤ 2 ^ 64 := hwf.noWrap 0 (fbA m0) 280 rfl
  have hO := hle _ ho
  apply hq (Or.inl ⟨w.off, ho, ?_⟩)
  rw [show j = w.off + (j - w.off) by omega, ← off_off]
  exact inRange_off_self (by omega) (by decide)

theorem frame_writes {os : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {W : List Nat}
    (hwf : (frameEnv m0 d F os (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F os (fun _ ↦ 0) ret) S d') (hw : writesOnly S W)
    (hle : ∀ o ∈ W, o + 8 ≤ 280) : SameOutside d.dmem d'.dmem (Changed m0 W) :=
  (frame_stack_writes hwf hm hw hle).mono (fun _ ↦ Or.inr)

include h in
theorem call_stack_writes {W : List Nat} (hb : BodyAt m0 0 d)
    (hs : SameOutside d.dmem d'.dmem (InRange (stackBelow d ewMulStack) ewMulStack)) :
    SameOutside d.dmem d'.dmem (StackChanged m0 W) := by
  have he : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  exact hs.mono fun _ hq ↦ Or.inr (inRange_callee he h.stack.2.1 h.stack.1 (by decide) hq)

include h in
theorem call_writes {o : Nat} (hb : BodyAt m0 0 d)
    (hs : SameOutside d.dmem d'.dmem (InRange (stackBelow d ewMulStack) ewMulStack)) :
    SameOutside d.dmem d'.dmem (Changed m0 [o]) :=
  (call_stack_writes h hb hs).mono (fun _ ↦ Or.inr)

include h in
theorem call_body (hb : BodyAt m0 0 d) (hsv : Saved d d') (hrsp : rspOf d' = rspOf d + 8#64)
    (hs : SameOutside d.dmem d'.dmem (InRange (stackBelow d ewMulStack) ewMulStack)) : Body m0 d' :=
  hb.call h.stack (by decide) hsv hrsp (W := fun _ ↦ False) (hs.mono fun _ ↦ Or.inl) (fun _ hq ↦ hq.elim)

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
    apply off_in (row_ok h).2 (show 1024 + 1024 ≤ rowsBytes by decide)
    simpa only [off_off] using hc
  · have hj' := hmiss j hj
    have hji := hle j hj
    rw [inRange_off_iff (by omega) (by omega)] at hqj
    omega
  · exact hh hq

omit [Labels] in
theorem widen {W : List Nat} (hs : SameOutside d.dmem d'.dmem (Changed m0 W))
    (hW : ∀ i ∈ W, i ∈ temporaries) : SameOutside d.dmem d'.dmem (Changed m0 temporaries) :=
  hs.mono fun _ hq ↦ hq.elim Or.inl fun hs ↦ Or.inr
    (hs.elim (fun ⟨i, hi, hq⟩ ↦ Or.inl ⟨i, hW i hi, hq⟩) Or.inr)

omit [Labels] in
theorem temp_miss : ∀ i ∈ temporaries, i + 8 ≤ 280 := by decide

include h in
theorem keep_fixed (hs : SameOutside d.dmem d'.dmem (Changed m0 temporaries))
    {o : Nat} (ho : o + 16 ≤ F + 8) (hmiss : ∀ i ∈ temporaries, i + 8 ≤ o + 8 ∨ o + 16 ≤ i)
    {v : BitVec 64} (hw : frameWord m0 d o v) : frameWord m0 d' o v :=
  keep_word h hs temp_miss ho hmiss hw

include h in
private theorem outside_stack {W : List Nat} (hW : ∀ i ∈ W, i + 8 ≤ F) {q : BitVec 64}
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
  have hq : InRange (committedA m0) 1024 (off (committedA m0) i) := inRange_off_self hi (by decide)
  have hq' : InRange (inputsA m0) rowsBytes (off (committedA m0) i) := by
    apply off_in (row_ok h).2 (show 1024 + 1024 ≤ rowsBytes by decide)
    simpa only [off_off] using hq
  exact hs _ fun hh ↦ not_inRange_of_apart ha (row_ok h).2 (noWrap_stackBelow h.stack) hq'
    (outside_stack h hW hh)

include h in
theorem keep_external {r : Region} (hn : r.Ok m0.dmem)
    (hst : Apart (stackBelow m0 N) (N + 8) r.addr r.size)
    (hrow : Apart (committedA m0) 1024 r.addr r.size)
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
    Apart (committedA m0) 1024 p n := by
  have hn : (inputsA m0).toNat + 2048 ≤ 2 ^ 64 := (row_ok h).2
  have e : (committedA m0).toNat = (inputsA m0).toNat + 1024 := by
    rw [show committedA m0 = off (inputsA m0) 1024 from (off_off ..).symm, toNat_off (by omega)]
  have hl : (inputsA m0).toNat ≤ (committedA m0).toNat := by rw [e]; omega
  have hu : (committedA m0).toNat + 1024 ≤ (inputsA m0).toNat + rowsBytes := by
    rw [e, show rowsBytes = 2048 from rfl, Nat.add_assoc]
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
    (row_sub h ha.symm) hs (inRange_off_self hi (by decide : 1024 ≤ 2 ^ 64))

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
      (hr : Apart (committedA m0) 1024 r.addr r.size) : ¬ r.Holds q := by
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
    · exact keepOut hp2 (by rw [length_ewsBytes]; change _ ≤ 1608; change _ ≤ 36 at hp0; omega)
    · exact keepOut hslAt (by rw [length_ewsBytes, Array.length_toList, hsl]; decide)
  have hinputs : EWsAt d'.dmem (inputsA m0) (x.inputsRow inst claim).toList := by
    apply bytesAt_congr h0.inputs
    intro i hi
    rw [length_ewsBytes, Array.length_toList, NativeVm.Math.Keccak.slotRow_size] at hi
    have hq : InRange (inputsA m0) rowsBytes (off (inputsA m0) i) :=
      inRange_off_self (by change i < 2048; omega) (by decide)
    apply hs
    intro hh
    rcases hh with hh | hh
    · have hlt : i < 1024 := hi
      have hj := (inRange_off_iff (b := inputsA m0) (o := 1024) (n := 1024) (j := i)
        (by omega) (by decide)).mp (show InRange (off (inputsA m0) 1024) 1024 _ from
          by simpa only [off_off] using hh)
      omega
    · exact not_inRange_of_apart (Areas.apart_stack h.areas row_mem) (row_ok h).2
        (noWrap_stackBelow h.stack) hq (outside_stack h (by decide : ∀ i ∈ temporaries, i + 8 ≤ F) hh)
  refine ⟨hb, ht, ho, h0.ptSize, hinputs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact keep_fixed h hs (by decide) (by decide) h0.ptPtr
  · exact keep_fixed h hs (by decide) (by decide) h0.committedPtr
  · exact keep_fixed h hs (by decide) (by decide) h0.packSize
  · exact keep_fixed h hs (by decide) (by decide) h0.packPtr
  · exact keep_fixed h hs (by decide) (by decide) h0.claimPoint
  · exact keep_fixed h hs (by decide) (by decide) h0.gamma1
  · exact keep_fixed h hs (by decide) (by decide) h0.gamma0
  · exact keep_fixed h hs (by decide) (by decide) h0.claimPtr
  · exact keep_fixed h hs (by decide) (by decide) h0.inputsPtr
  · exact keep_fixed h hs (by decide) (by decide) h0.slicesPtr

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
