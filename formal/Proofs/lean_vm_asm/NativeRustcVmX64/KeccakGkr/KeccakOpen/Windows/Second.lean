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
    (hW : ∀ i ∈ W, i + 8 ≤ 152 ∨ 176 ≤ i ∧ i + 8 ≤ 216)
    (hs : SameOutside d.dmem d'.dmem (Changed m W)) {v : Nat} {value : EW}
    (ht : TurnWords m d v value) : TurnWords m d' v value := by
  have hlen : ∀ i ∈ W, i + 8 ≤ F + 8 := by
    intro i hi; have := hW i hi; change i + 8 ≤ 456; omega
  exact ⟨keep_word h hs hlen (by decide) (fun i hi ↦ by have := hW i hi; change i+8 ≤ 216 ∨ 224 ≤ i; omega) ht.next,
    keep_word h hs hlen (by decide) (fun i hi ↦ by have := hW i hi; change i+8 ≤ 224 ∨ 232 ≤ i; omega) ht.table,
    keep_local_ew h hs hlen (o := 144) (by decide)
      (fun i hi ↦ by have := hW i hi; change i+8 ≤ 152 ∨ 176 ≤ i; omega) ht.wordScale⟩

end

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m : MachineData}

/-- `b28`, `b29`: the second window's end stays within its word. -/
private theorem second_bounds (hp : Placed code k) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} (hv : v < 100) (hw : twoWindows v = true)
    (hpc : st.pc = Host.addrOf (k + b28Offset)) (hb : Body m st.data) (hr : reg st.data .rdx = tableA v)
    (h15 : reg st.data .r15 = wnat (secondWindow v).len) (hsPtr : frameWord m st.data 64 (slotsA m)) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b30Offset) ∧ Body m u.data ∧ u.data.dmem = st.data.dmem ∧
      reg u.data .rdx = tableA v ∧ reg u.data .rax = wnat (secondWindow v).fromBit ∧
      reg u.data .r15 = wnat (secondWindow v).len ∧ reg u.data .rsi = slotsA m) st := by
  let E := frameEnv m st.data F [(tableA v, 64)] (fun _ ↦ 0) 0
  have hwf : E.WF := wf_table h hb hv
  have hm : Match E table28 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, known_ptr rfl hr, trivial⟩ trivial trivial trivial
  have hfrom : E.load 1 40 8 = wnat (secondWindow v).fromBit :=
    (load_of_wordAt (table_word (j := 5) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  have hlen : E.regs .r15 = wnat (secondWindow v).len := h15
  obtain ⟨hsum, hfalse, hskip⟩ := window_checks ((wnd_fit v hv).2 hw).2.2.1
  refine exec_at (infix_of b28_in_code (by simp [b28]) hp) e28 hwf nofun hpc hm fun t ht hpt ↦ ?_
  have htB := hb.frameBlock (o' := 8) h.stack hwf ht (by decide) (by decide +kernel)
  have hd : t.data.dmem = st.data.dmem := ht.dmem_eq hwf rfl
  have hpt' : t.pc = Host.addrOf (k + b29Offset) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hfrom, hlen, hsum,
      hfalse, Bool.false_eq_true, ite_false, Nat.add_assoc, b28_next] at hpt
    exact hpt
  have htc : reg t.data .rcx = wnat ((secondWindow v).fromBit + (secondWindow v).len) := by
    change t.data.regs.get64 .rcx = _
    rw [ht.regs .rcx (.bin .add .W64 (.reg .r15) (.load 1 40 8)) rfl]
    change E.regs .r15 + E.load 1 40 8 = _
    rw [hlen, hfrom, hsum]
  let T := frameEnv m t.data F [] (fun _ ↦ 0) 0
  have htW : T.WF := frame_only_wf h.stack htB.fr.kept
  have htM : Match T frameS t.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨htB.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b29_in_code (by simp [b29]) hp) e29 htW nofun hpt' htM fun u hu hpu ↦ .done _ ?_
  have hpu' : u.pc = Host.addrOf (k + b30Offset) := by
    have htcc : T.regs .rcx = _ := htc
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, htcc, hskip, Bool.false_eq_true, ite_false,
      Nat.add_assoc, b29_next] at hpu
    exact hpu
  exact ⟨hpu', htB.frameBlock (o' := 8) h.stack htW hu (by decide) (by decide +kernel), (hu.dmem_eq htW rfl).trans hd,
    (hu.regs .rdx (.reg .rdx) rfl).trans ((ht.regs .rdx (.ptr 1 0) rfl).trans ((eval_ptr (i := 1) rfl).trans (by rfl))),
    (hu.regs .rax (.reg .rax) rfl).trans ((ht.regs .rax (.load 1 40 8) rfl).trans hfrom),
    (hu.regs .r15 (.reg .r15) rfl).trans ((ht.regs .r15 (.reg .r15) rfl).trans h15),
    (hu.regs .rsi (.reg .rsi) rfl).trans ((ht.regs .rsi (.load 0 72 8) rfl).trans (load_frame hsPtr))⟩

/-- `b30`: read the second slot and shift; multiply by the word's saved scale. -/
private theorem second_scale (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} {gamma : EW} {xs : Array EW} (hv : v < 100) (hw : twoWindows v = true)
    (hpc : st.pc = Host.addrOf (k + b30Offset)) (hb : Body m st.data) (hr : reg st.data .rdx = tableA v)
    (hax : reg st.data .rax = wnat (secondWindow v).fromBit) (h15 : reg st.data .r15 = wnat (secondWindow v).len)
    (hsi : reg st.data .rsi = slotsA m)
    (hx : EWsAt st.data.dmem (slotsA m) xs.toList) (hxs : xs.size = 64)
    (hc : frameWord m st.data 56 (committedA m))
    (hturn : TurnWords m st.data v (gamma * rho.getD v 0)) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b31Offset) ∧
      Scaled true m u.data (secondWindow v) (scale gamma rho xs v (secondWindow v)) ∧
      TurnWords m u.data v (gamma * rho.getD v 0) ∧
      SameOutside st.data.dmem u.data.dmem (StackChanged m [0, 32, 40, 48]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m st.data F [(tableA v, 64)] (fun _ ↦ 0) (Host.addrOf (k + b30Offset + b30.length)).toBitVec
  have hwf : E.WF := wf_table h hb hv
  have hm : Match E table28 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, known_ptr rfl hr, trivial⟩ trivial trivial trivial
  have hslot : E.load 1 32 8 = wnat (secondWindow v).slot :=
    (load_of_wordAt (table_word (j := 4) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  have hbit : E.load 1 56 8 = wnat (secondWindow v).toBit :=
    (load_of_wordAt (table_word (j := 7) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  refine exec_at (infix_of b30_in_code (by simp [b30]) hp) e30 hwf (fun _ _ ↦ rfl) hpc hm fun t ht hpt ↦ ?_
  have hbt := hb.frameBlock (o' := 0) h.stack hwf ht (by decide) (by decide +kernel)
  have hst := frame_stack_writes (W := [0]) hwf ht (by decide +kernel) (by decide)
  have hd : reg t.data .rdi = off (fbA m) 32 := ht.regs _ (.ptr 0 32) rfl
  have hL : reg t.data .rsi = off (fbA m) 152 := ht.regs _ (.ptr 0 152) rfl
  have hR : reg t.data .rdx = off (slotsA m) (24 * (secondWindow v).slot) :=
    (ht.regs _ (indexed24 (.reg .rsi) (.load 1 32 8)) rfl).trans (indexed24_eval (E := E) hsi hslot)
  have ht14 : reg t.data .r14 = cell m (secondWindow v).fromBit :=
    (ht.regs _ (indexed24 (.load 0 64 8) (.reg .rax)) rfl).trans (indexed24_eval (E := E) (load_frame hc) hax)
  have hxs' := keep_slots h (widen (stack_changed hst) (by decide)) hxs hx
  have hfit := (wnd_fit v hv).2 hw
  have harg : EWAt t.data.dmem (off (slotsA m) (24 * (secondWindow v).slot)) (xs.getD (secondWindow v).slot 0) :=
    ewsAt_getD hxs' (by rw [hxs]; exact hfit.1)
  have ht' := keep_turn h (by decide) (stack_changed hst) hturn
  have hap := Areas.apart_stack h.areas (show eqR m ∈ openWrites m from
    by simp [openWrites, ewsRegion, NativeVm.Math.Keccak.qkeccakSlotBits_eq])
  have hlenSlot : 24 * (secondWindow v).slot + 24 ≤ 1536 := by have := hfit.1; omega
  refine (mul_into h hmul hpt hbt (left := gamma * rho.getD v 0) (right := xs.getD (secondWindow v).slot 0)
    (by decide) (by decide) (W := [32, 40, 48]) (by decide) hd
    (by rw [hL]; exact mul_local h hbt (by decide) (by decide))
    (by rw [hR]; exact mul_external h hbt (slots_ok h) hap hlenSlot)
    (by rw [hL]; exact ht'.wordScale) (by rw [hR]; exact harg)).mono fun u ⟨hu, hbu, hval, hs, hsv⟩ ↦ ?_
  have hsAll : SameOutside st.data.dmem u.data.dmem (StackChanged m [0, 32, 40, 48]) :=
    (stack_widen hst (by decide)).trans' (stack_widen hs (by decide))
  exact ⟨by simpa only [Nat.add_assoc, b30_next] using hu,
    ⟨hbu, hval, (hsv.1 .r14 rfl).trans ht14, (hsv.1 .r15 rfl).trans ((ht.regs .r15 (.reg .r15) rfl).trans h15),
      (hsv.1 .rbx rfl).trans ((ht.regs .rbx (.load 1 56 8) rfl).trans hbit)⟩,
    keep_turn h (by decide) (stack_changed hsAll) hturn, hsAll, kept_trans (ht.kept hwf) hsv.2⟩

/-- At the end of either the first or the second window the next outer turn is ready. -/
public theorem second_run (hp : Placed code k) (hmul : MulSpec) (hkmul : KmulSpec) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} {gamma : EW} {xs row : Array EW} (hv : v < 100)
    (hpc : st.pc = Host.addrOf (k + b27Offset)) (hb : Body m st.data)
    (hx : EWsAt st.data.dmem (slotsA m) xs.toList) (hxs : xs.size = 64)
    (hsPtr : frameWord m st.data 64 (slotsA m)) (hc : frameWord m st.data 56 (committedA m))
    (hturn : TurnWords m st.data v (gamma * rho.getD v 0)) (hr : row.size = 64)
    (hrow : EWsAt st.data.dmem (committedA m) row.toList) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b17Offset) ∧ Body m u.data ∧ frameWord m u.data 208 (wnat (v + 1)) ∧
      EWsAt u.data.dmem (committedA m) (if twoWindows v then advance gamma rho xs row v (secondWindow v) else row).toList ∧
      SameOutside st.data.dmem u.data.dmem (Changed m temporaries) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m st.data F [(tableA v, 64)] (fun _ ↦ 0) 0
  have hwf : E.WF := wf_table h hb hv
  have htab : E.load 0 224 8 = tableA v := load_frame hturn.table
  have hm : Match E table27 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
      change E.load 0 224 8 = tableA v + 0#64
      rw [htab, BitVec.add_zero], trivial⟩
  have hlen : E.load 1 48 8 = wnat (secondWindow v).len :=
    (load_of_wordAt (table_word (j := 6) (windows_kept h hb) hv (by simp [windowWords]))).trans rfl
  refine exec_at (infix_of b27_in_code (by simp [b27]) hp) e27 hwf nofun hpc hm fun t ht hpt ↦ ?_
  have hbt := hb.frameBlock (o' := 8) h.stack hwf ht (by decide) (by decide +kernel)
  have hd : t.data.dmem = st.data.dmem := ht.dmem_eq hwf rfl
  have hunchanged : SameOutside st.data.dmem t.data.dmem (Changed m []) := by
    rw [hd]; exact fun _ _ ↦ rfl
  have htest : (BinOp.apply .and .W64 (wnat (secondWindow v).len) (wnat (secondWindow v).len) == 0#64) =
      !twoWindows v := by
    have hle : (secondWindow v).len ≤ 64 := by
      by_cases hw : twoWindows v = true
      · have := ((wnd_fit v hv).2 hw).2.2.1; omega
      · rw [(second_len v hv).mpr (Bool.eq_false_iff.mpr hw)]; omega
    change (wnat (secondWindow v).len &&& wnat (secondWindow v).len == 0#64) = _
    rw [BitVec.and_self, beq_ofNat (by omega) (by decide), Bool.eq_iff_iff, decide_eq_true_iff,
      Bool.not_eq_true']
    exact second_len v hv
  have hpt' : t.pc = (if !twoWindows v then Host.addrOf (k + b17Offset) else Host.addrOf (k + b28Offset)) := by
    have hl := label_of_infix hp b17_in_code (by rfl : b17.head? = some (.label label_12))
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hlen, htest, hl, Nat.add_assoc, b27_next] at hpt
    exact hpt
  by_cases hw : twoWindows v = true
  · have hpt28 : t.pc = Host.addrOf (k + b28Offset) := by simpa only [hw, Bool.not_true, Bool.false_eq_true, ite_false] using hpt'
    have htRC : reg t.data .rdx = tableA v := (ht.regs _ (.load 0 224 8) rfl).trans htab
    have ht15 : reg t.data .r15 = wnat (secondWindow v).len := (ht.regs _ (.load 1 48 8) rfl).trans hlen
    have hx' : EWsAt t.data.dmem (slotsA m) xs.toList := hd.symm ▸ hx
    have htturn := keep_turn h (by decide) hunchanged hturn
    have hsp' := keep_word h hunchanged (by decide) (by decide) (by decide) hsPtr
    have hco' := keep_word h hunchanged (by decide) (by decide) (by decide) hc
    refine (second_bounds hp h hv hw hpt28 hbt htRC ht15 hsp').bind
      fun y ⟨hpy, hby, hdy, hyT, hyA, hyL, hyS⟩ ↦ ?_
    have hdy' : y.data.dmem = st.data.dmem := hdy.trans hd
    have hx'' : EWsAt y.data.dmem (slotsA m) xs.toList := hdy.symm ▸ hx'
    have hyturn : TurnWords m y.data v (gamma * rho.getD v 0) :=
      keep_turn h (W := []) (by simp) (by rw [hdy]; exact fun _ _ ↦ rfl) htturn
    have hyco : frameWord m y.data 56 (committedA m) := by simpa only [frameWord, hdy] using hco'
    refine (second_scale hp hmul h hv hw hpy hby hyT hyA hyL hyS hx'' hxs hyco hyturn).bind
      fun u ⟨hpu, hu, hut, hus, huk⟩ ↦ ?_
    refine (prepare hp h true hpu hu).bind fun w ⟨hpw, hwi, hbit, hws, hwk⟩ ↦ ?_
    have hwstk : SameOutside st.data.dmem w.data.dmem (StackChanged m [0, 32, 40, 48, 80, 88, 96, 104]) := by
      rw [← hdy']; exact (stack_widen hus (by decide)).trans' (stack_widen hws (by decide))
    have hg := (wnd_fit v hv).2 hw
    have hwrow := keep_row h (by decide) hwstk hr hrow
    refine (inner_run hp hkmul h true row (secondWindow v).fromBit (secondWindow v).toBit (secondWindow v).len
      (scale gamma rho xs v (secondWindow v)) hr hg.2.1 hg.2.2.1 hg.2.2.2 hpw hwi hbit
      (fun i hi ↦ ewsAt_getD hwrow (by rwa [hr]))).bind fun y ⟨hpy, hy, hyr, hys, hyk⟩ ↦ ?_
    have hyNext := keep_word h hys (by decide) (by decide) (by decide)
      (keep_word h (stack_changed hws) (by decide) (by decide) (by decide) hut.next)
    let Y := frameEnv m y.data F [] (fun _ ↦ 0) 0
    have hyW : Y.WF := frame_only_wf h.stack hy.fr.kept
    have hyM : Match Y frameS y.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hy.fr.rsp_eval, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b36_in_code (by simp [b36]) hp) e36 hyW nofun hpy hyM fun z hz hpz ↦ .done _ ?_
    have hzB := hy.frameBlock (o' := 8) h.stack hyW hz (by decide) (by decide +kernel)
    have he : z.data.dmem = y.data.dmem := hz.dmem_eq hyW rfl
    have hpz' : z.pc = Host.addrOf (k + b17Offset) := hpz.trans (label_of_infix hp b17_in_code rfl)
    have hzR : EWsAt z.data.dmem (committedA m)
        (if twoWindows v then advance gamma rho xs row v (secondWindow v) else row).toList := by
      rw [he, hw]
      exact row_ewsAt ((advance_size ..).trans hr) hyr
    have hs' := (stack_changed (stack_widen hwstk (by decide : ∀ i ∈ [0, 32, 40, 48, 80, 88, 96, 104], i ∈ temporaries))).trans'
      (widen hys (by decide))
    exact ⟨hpz', hzB, by simpa only [frameWord, he] using hyNext, hzR, by rw [he]; exact hs',
      by rw [he, ← hdy']; exact kept_trans huk (kept_trans hwk hyk)⟩
  · have hw' : twoWindows v = false := Bool.eq_false_iff.mpr hw
    exact .done _ ⟨by simpa only [hw', Bool.not_false, ite_true] using hpt', hbt, (keep_turn h (by decide) hunchanged hturn).next,
      by rw [hd, hw']; exact hrow, by rw [hd]; exact fun _ _ ↦ rfl,
      by rw [hd]; exact fun _ hh ↦ hh⟩

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
