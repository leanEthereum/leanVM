module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.First

/-! Branch around the absent second window; otherwise run its scale and bit updates. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript hiding rowsBytes
open NativeRustcVm (Region EWAt EWsAt SameOutside)
open NativeRustcVm.Data (windowWords)
open NativeVm.Model NativeVm.Math.Keccak

set_option linter.concreteInstances false

public section

theorem row_ewsAt {d : DataMem} {b : BitVec 64} {xs : Array EW} (hn : xs.size = 64)
    (h : ElemsAt d b (xs.getD · 0) 64) : EWsAt d b xs.toList := by
  apply ElemsAt.ewsAt
  intro i hi
  rw [Array.length_toList, hn] at hi
  simpa only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList] using h i hi

variable [Labels] {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m d d' : MachineData}

/-- The window-bit loops and the spill block do not change the outer loop's operands. -/
theorem keep_turn (h : PreOk a s inst first claim rho m) {W : List Nat}
    (hW : ∀ i ∈ W, i + 8 ≤ 128 ∨ 136 ≤ i ∧ i + 8 ≤ 152 ∨ 176 ≤ i ∧ i + 8 ≤ 208)
    (hs : SameOutside d.dmem d'.dmem (Changed m W)) {v : Nat} {value : EW}
    (ht : TurnWords m d v value) : TurnWords m d' v value := by
  have hlen : ∀ i ∈ W, i + 8 ≤ F + 8 := by
    intro i hi; have := hW i hi; change i + 8 ≤ 456; omega
  exact ⟨keep_word h hs hlen (by native_decide) (fun i hi ↦ by have := hW i hi; change i+8 ≤ 128 ∨ 136 ≤ i; omega) ht.index,
    keep_word h hs hlen (by native_decide) (fun i hi ↦ by have := hW i hi; change i+8 ≤ 216 ∨ 224 ≤ i; omega) ht.next,
    keep_word h hs hlen (by native_decide) (fun i hi ↦ by have := hW i hi; change i+8 ≤ 208 ∨ 216 ≤ i; omega) ht.table,
    keep_local_ew h hs hlen (o := 144) (by native_decide)
      (fun i hi ↦ by have := hW i hi; change i+8 ≤ 152 ∨ 176 ≤ i; omega) ht.wordScale⟩

end

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m : MachineData}

/-- `b28`: read the second slot, length and shift; multiply by the word's saved scale. -/
private theorem second_scale (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} {gamma : EW} {xs : Array EW} (hv : v < 27) (hw : twoWindows v = true)
    (hpc : st.pc = Host.addrOf (k + b28Offset)) (hb : Body m st.data) (hr : reg st.data .rcx = tableA v)
    (hx : EWsAt st.data.dmem (slotsA m) xs.toList) (hxs : xs.size = 64)
    (hsPtr : frameWord m st.data 104 (slotsA m)) (hc : frameWord m st.data 48 (committedA m))
    (hturn : TurnWords m st.data v (gamma * rho.getD v 0)) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b29Offset) ∧
      Scaled true m u.data (secondWindow v) (scale gamma rho xs v (secondWindow v)) ∧
      TurnWords m u.data v (gamma * rho.getD v 0) ∧
      SameOutside st.data.dmem u.data.dmem (StackChanged m [0, 24, 32, 40]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m st.data F [(tableA v, 64)] (fun _ ↦ 0) (Host.addrOf (k + b28Offset + b28.length)).toBitVec
  have hwf : E.WF := wf_table h hb hv
  have hm : Match E table27 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, known_ptr rfl hr, trivial⟩ trivial trivial trivial
  have hslot : E.load 1 32 8 = wnat (secondWindow v).slot :=
    (load_of_wordAt (table_word (j := 4) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  have hlen : E.load 1 48 8 = wnat (secondWindow v).len :=
    (load_of_wordAt (table_word (j := 6) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  have hbit : E.load 1 56 8 = wnat (secondWindow v).toBit :=
    (load_of_wordAt (table_word (j := 7) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  refine exec_at (infix_of b28_in_code (by simp [b28]) hp) e28 hwf (fun _ _ ↦ rfl) hpc hm fun t ht hpt ↦ ?_
  have hbt := hb.frameBlock (o' := 0) h.stack hwf ht (by native_decide) (by native_decide)
  have hst := frame_stack_writes (W := [0]) hwf ht (by native_decide) (by native_decide)
  have hd : reg t.data .rdi = off (fbA m) 24 := ht.regs _ (.ptr 0 24) rfl
  have hL : reg t.data .rsi = off (fbA m) 152 := ht.regs _ (.ptr 0 152) rfl
  have hR : reg t.data .rdx = off (slotsA m) (24 * (secondWindow v).slot) :=
    (ht.regs _ (indexed24 (.load 0 112 8) (.load 1 32 8)) rfl).trans (indexed24_eval (E := E) (load_frame hsPtr) hslot)
  have hxs' := keep_slots h (widen (stack_changed hst) (by native_decide)) hxs hx
  have hfit := (wnd_fit v hv).2 hw
  have harg : EWAt t.data.dmem (off (slotsA m) (24 * (secondWindow v).slot)) (xs.getD (secondWindow v).slot 0) :=
    ewsAt_getD hxs' (by rw [hxs]; exact hfit.1)
  have ht' := keep_turn h (by native_decide) (stack_changed hst) hturn
  have hap := Areas.apart_stack h.areas (show eqR m ∈ openWrites m from
    by simp [openWrites, ewsRegion, NativeVm.Math.Keccak.qkeccakSlotBits_eq])
  have hlenSlot : 24 * (secondWindow v).slot + 24 ≤ 1536 := by have := hfit.1; omega
  refine (mul_into h hmul hpt hbt (left := gamma * rho.getD v 0) (right := xs.getD (secondWindow v).slot 0)
    (by native_decide) (by native_decide) (W := [24, 32, 40]) (by native_decide) hd
    (by rw [hL]; exact mul_local h hbt (by native_decide) (by native_decide))
    (by rw [hR]; exact mul_external h hbt (slots_ok h) hap hlenSlot)
    (by rw [hL]; exact ht'.wordScale) (by rw [hR]; exact harg)).mono fun u ⟨hu, hbu, hval, hs, hsv⟩ ↦ ?_
  have hsAll : SameOutside st.data.dmem u.data.dmem (StackChanged m [0, 24, 32, 40]) :=
    (stack_widen hst (by native_decide)).trans' (stack_widen hs (by native_decide))
  exact ⟨by simpa only [Nat.add_assoc, b28_next] using hu,
    ⟨hbu, hval, (hsv.1 .r14 rfl).trans ((ht.regs .r14 (.load 1 48 8) rfl).trans hlen),
      (hsv.1 .rbx rfl).trans ((ht.regs .rbx (.load 1 56 8) rfl).trans hbit), nofun,
      keep_word h (stack_changed hsAll) (by native_decide) (by native_decide) (by native_decide) hc⟩,
    keep_turn h (by native_decide) (stack_changed hsAll) hturn, hsAll, kept_trans (ht.kept hwf) hsv.2⟩

/-- At the end of either the first or the second window the next outer turn is ready. -/
public theorem second_run (hp : Placed code k) (hmul : MulSpec) (hkmul : KmulSpec) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} {gamma : EW} {xs row : Array EW} (hv : v < 27)
    (hpc : st.pc = Host.addrOf (k + b27Offset)) (hb : Body m st.data)
    (hx : EWsAt st.data.dmem (slotsA m) xs.toList) (hxs : xs.size = 64)
    (hsPtr : frameWord m st.data 104 (slotsA m)) (hc : frameWord m st.data 48 (committedA m))
    (hpack : frameWord m st.data 112 (off (oA m) 104))
    (hturn : TurnWords m st.data v (gamma * rho.getD v 0)) (hr : row.size = 64)
    (hrow : EWsAt st.data.dmem (committedA m) row.toList) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b17Offset) ∧ Body m u.data ∧ frameWord m u.data 208 (wnat (v + 1)) ∧
      reg u.data .r15 = off (oA m) 104 ∧
      EWsAt u.data.dmem (committedA m) (if twoWindows v then advance gamma rho xs row v (secondWindow v) else row).toList ∧
      SameOutside st.data.dmem u.data.dmem (Changed m temporaries) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m st.data F [] (fun _ ↦ 0) 0
  have hwf : E.WF := frame_only_wf h.stack hb.fr.kept
  have hm : Match E frameS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b27_in_code (by simp [b27]) hp) e27 hwf nofun hpc hm fun t ht hpt ↦ ?_
  have hbt := hb.frameBlock (o' := 8) h.stack hwf ht (by native_decide) (by native_decide)
  have hd : t.data.dmem = st.data.dmem := ht.dmem_eq hwf rfl
  have hunchanged : SameOutside st.data.dmem t.data.dmem (Changed m []) := by
    rw [hd]; exact fun _ _ ↦ rfl
  have hi : E.load 0 128 8 = wnat v := load_frame hturn.index
  have htest := second_test v hv
  have hpt' : t.pc = (if !twoWindows v then Host.addrOf (k + b17Offset) else Host.addrOf (k + b28Offset)) := by
    have hl := label_of_infix hp b17_in_code (by rfl : b17.head? = some (.label label_12))
    simp only [PcOk, SBool.eval, Sym.eval, hi, htest, hl, Nat.add_assoc, b27_next] at hpt
    exact hpt
  have ht15 : reg t.data .r15 = off (oA m) 104 := (ht.regs _ (.load 0 120 8) rfl).trans (load_frame hpack)
  by_cases hw : twoWindows v = true
  · have hpt28 : t.pc = Host.addrOf (k + b28Offset) := by simpa only [hw, Bool.not_true, Bool.false_eq_true, ite_false] using hpt'
    have htRC : reg t.data .rcx = tableA v := (ht.regs _ (.load 0 208 8) rfl).trans (load_frame hturn.table)
    have hx' : EWsAt t.data.dmem (slotsA m) xs.toList := hd.symm ▸ hx
    have htturn := keep_turn h (by native_decide) hunchanged hturn
    have hsp' := keep_word h hunchanged (by native_decide) (by native_decide) (by native_decide) hsPtr
    have hco' := keep_word h hunchanged (by native_decide) (by native_decide) (by native_decide) hc
    refine (second_scale hp hmul h hv hw hpt28 hbt htRC hx' hxs hsp' hco' htturn).bind
      fun u ⟨hpu, hu, hut, hus, huk⟩ ↦ ?_
    refine (prepare hp h true (fun _ ↦ second_from v hv hw) hpu hu).bind
      fun w ⟨hpw, hwi, hbit, hws, hwk⟩ ↦ ?_
    have hwstk : SameOutside st.data.dmem w.data.dmem (StackChanged m [0, 24, 32, 40, 64, 72, 80, 88]) := by
      rw [← hd]; exact (stack_widen hus (by native_decide)).trans' (stack_widen hws (by native_decide))
    have hg := (wnd_fit v hv).2 hw
    have hwrow := keep_row h (by native_decide) hwstk hr hrow
    refine (inner_run hp hkmul h true row (secondWindow v).fromBit (secondWindow v).toBit (secondWindow v).len
      (scale gamma rho xs v (secondWindow v)) hr hg.2.1 hg.2.2.1 hg.2.2.2 hpw hwi hbit
      (fun i hi ↦ ewsAt_getD hwrow (by rwa [hr]))).bind fun y ⟨hpy, hy, hyr, hys, hyk⟩ ↦ ?_
    have hyNext := keep_word h hys (by native_decide) (by native_decide) (by native_decide)
      (keep_word h (stack_changed hws) (by native_decide) (by native_decide) (by native_decide) hut.next)
    let Y := frameEnv m y.data F [] (fun _ ↦ 0) 0
    have hyW : Y.WF := frame_only_wf h.stack hy.fr.kept
    have hyM : Match Y frameS y.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hy.fr.rsp_eval, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b34_in_code (by simp [b34]) hp) e34 hyW nofun hpy hyM fun z hz hpz ↦ .done _ ?_
    have hzB := hy.frameBlock (o' := 8) h.stack hyW hz (by native_decide) (by native_decide)
    have he : z.data.dmem = y.data.dmem := hz.dmem_eq hyW rfl
    have hpz' : z.pc = Host.addrOf (k + b17Offset) := hpz.trans (label_of_infix hp b17_in_code rfl)
    have hzR : EWsAt z.data.dmem (committedA m)
        (if twoWindows v then advance gamma rho xs row v (secondWindow v) else row).toList := by
      rw [he, hw]
      exact row_ewsAt ((advance_size ..).trans hr) hyr
    have hs' := (stack_changed (stack_widen hwstk (by decide : ∀ i ∈ [0, 24, 32, 40, 64, 72, 80, 88], i ∈ temporaries))).trans'
      (widen hys (by native_decide))
    have hz15 : reg z.data .r15 = off (oA m) 104 :=
      (hz.regs _ (.load 0 120 8) rfl).trans (load_frame (keep_fixed h hs' (by native_decide) (by native_decide) hpack))
    exact ⟨hpz', hzB, by simpa only [frameWord, he] using hyNext, hz15, hzR, by rw [he]; exact hs',
      by rw [he, ← hd]; exact kept_trans huk (kept_trans hwk hyk)⟩
  · have hw' : twoWindows v = false := Bool.eq_false_iff.mpr hw
    exact .done _ ⟨by simpa only [hw', Bool.not_false, ite_true] using hpt', hbt, (keep_turn h (by native_decide) hunchanged hturn).next,
      ht15, by rw [hd, hw']; exact hrow, by rw [hd]; exact fun _ _ ↦ rfl,
      by rw [hd]; exact fun _ hh ↦ hh⟩

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
