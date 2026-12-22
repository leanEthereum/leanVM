module

public import NativeRustcVmX64.Field.EqKernelScaled.Basic
public meta import NativeRustcVmX64.Spec.Scaled

/-! The cubic equality-kernel loop: fill the scalar table once, then replace each low
weight and append its product to the high half. -/

namespace NativeRustcVmX64.Field.EqKernelScaled

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.FieldEqKernelScaled
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays NativeRustcVm.Field
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

@[expose] public section

abbrev coordPtr (m : MachineData) (i : Nat) := pt m + BitVec.ofNat 64 (24 * i)
abbrev outPtr (m : MachineData) (j : Nat) := out m + BitVec.ofNat 64 (24 * j)
abbrev tempPtr (m : MachineData) := fb m + BitVec.ofNat 64 40
abbrev rr (m : MachineData) (i : Nat) := (pts m).getD i 0
abbrev loF (r : EW) (x : EW) := x + (Scaled.fill r).mul x

/-- Common state at a level's header and inside its pair loop. -/
structure Level (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  body : BK m0 m
  loc : LocK m0 m.dmem
  rsp : rspOf m = fb m0 + BitVec.ofInt 64 8
  rbx : reg m .rbx = sc m0
  rbp : reg m .rbp = tempPtr m0
  r12 : reg m .r12 = BitVec.ofNat 64 (2 ^ i)

/-- At the outer head, about to fill the table for coordinate `i`. -/
structure Outer (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  level : Level m0 i m
  r14 : reg m .r14 = coordPtr m0 i
  weights : EWsAt m.dmem (out m0) (KS m0 i).toList

/-- At the inner head, or past its last pair. -/
structure Inner (m0 : MachineData) (i j : Nat) (m : MachineData) : Prop where
  level : Level m0 i m
  cursor : WordAt m.dmem (fb m0 + BitVec.ofNat 64 32) (UInt64.ofBitVec (coordPtr m0 i))
  r13 : reg m .r13 = BitVec.ofNat 64 (2 ^ i - j)
  r14 : reg m .r14 = outPtr m0 j
  r15 : reg m .r15 = BitVec.ofNat 64 (24 * 2 ^ i)
  scaled : ScaledAt m.dmem (sc m0) (Scaled.fill (rr m0 i))
  low : EWsAt m.dmem (out m0) (halfF (loF (rr m0 i)) (KS m0 i).toList j)
  high : EWsAt m.dmem (outPtr m0 (2 ^ i)) (((KS m0 i).toList.take j).map (Scaled.fill (rr m0 i)).mul)

end

public section

set_option linter.concreteInstances false

theorem rr_eq (m : MachineData) {i : Nat} (hi : i < np m) : rr m i = (pts m)[i]'(by simp; exact hi) := by
  unfold rr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi), Option.getD_some]

theorem length_KS (m : MachineData) {i : Nat} (hi : 8 ≤ i) (hj : i ≤ np m) :
    (KS m i).toList.length = 2 ^ i := by
  rw [Array.length_toList, size_KS m ((Nat.min_le_right _ _).trans hi) hj]

theorem pow_cap {m0 : MachineData} (hn : Nums m0) {i : Nat} (hi : i ≤ np m0) : 2 ^ i ≤ len m0 :=
  Nat.pow_le_pow_right (by native_decide) (hi.trans hn.ncap)

theorem mid_wf {m0 st : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hpre : EqKernelScaledPre m0) (hb : BK m0 st) :
    (frameEnv m0 st 112 vars ret).WF := frame_wf (stackOk_mono hpre.1 (by native_decide)) hb.kept

theorem mid_match [Labels] {m0 st : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (h : rspOf st = fb m0 + BitVec.ofInt 64 8) :
    Match (frameEnv m0 st 112 vars ret) (midS 112) st :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨h, trivial⟩ trivial trivial trivial

theorem frame_addr {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j < 120) :
    (fb m0 + BitVec.ofNat 64 j).toNat = (fb m0).toNat + j := by
  rw [toNat_add_ofNat _ _ (by have := hn.rsp; have := hn.top; rw [hn.fbv]; omega)]

theorem addr_out {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j < 24 * len m0) :
    (out m0 + BitVec.ofNat 64 j).toNat = (out m0).toNat + j :=
  toNat_add_ofNat _ _ (by have := hn.ow; omega)

theorem addr_pt {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j < 24 * np m0) :
    (pt m0 + BitVec.ofNat 64 j).toNat = (pt m0).toNat + j :=
  toNat_add_ofNat _ _ (by have := hn.pw; omega)

theorem keep_word {d d' : DataMem} {b : BitVec 64} {o : Nat} {x : UInt64}
    (hw : WordAt d (b + BitVec.ofNat 64 o) x)
    (h : ∀ j, o ≤ j → j < o + 8 → d'.get? (b + BitVec.ofNat 64 j) = d.get? (b + BitVec.ofNat 64 j)) :
    WordAt d' (b + BitVec.ofNat 64 o) x :=
  wordAt_congr hw fun i hi ↦ by rw [addr_add, h _ (by omega) (by omega), ← addr_add]

theorem keep_frame_word [Labels] {m0 st m : MachineData} {S : SState} {L : Nat}
    (hn : Nums m0) (hm : Match (frameEnv m0 st 112) S m) (he : (frameEnv m0 st 112).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) {o : Nat} (ho : L ≤ o ∧ o + 8 ≤ 120)
    {x : UInt64} (h : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) x) :
    WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) x :=
  keep_word h fun j h1 h2 ↦ frame_block hm he hw (by rw [frame_addr hn (by omega)]; omega)

theorem BK.of_mem {m0 st m : MachineData} (h : BK m0 st) (he : m.dmem = st.dmem) : BK m0 m :=
  ⟨by rw [he]; exact h.frame, by rw [he]; exact h.same, by rw [he]; exact h.kept⟩

theorem Level.of_mem {m0 st m : MachineData} {i : Nat} (h : Level m0 i st) (hd : m.dmem = st.dmem)
    (hsp : rspOf m = rspOf st) (hbx : reg m .rbx = reg st .rbx) (hbp : reg m .rbp = reg st .rbp)
    (h12 : reg m .r12 = reg st .r12) : Level m0 i m :=
  ⟨h.body.of_mem hd, by rw [hd]; exact h.loc, hsp.trans h.rsp, hbx.trans h.rbx,
    hbp.trans h.rbp, h12.trans h.r12⟩

theorem frame_no_change {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j < 120) :
    ¬InRange (tempPtr m0) 24 (fb m0 + BitVec.ofNat 64 j) ↔ j < 40 ∨ 64 ≤ j := by
  have e : (tempPtr m0).toNat = (fb m0).toNat + 40 := frame_addr hn (by native_decide)
  have := hn.fbv; have := hn.top
  rw [Sym.inRange_iff (by omega), frame_addr hn hj, e]
  omega

theorem elem_readable {m0 st : MachineData} {b : BitVec 64} {N j : Nat}
    (hb : BK m0 st) (hr : Readable m0 b N) (hj : 24 * j + 24 ≤ N) :
    Readable st (b + BitVec.ofNat 64 (24 * j)) 24 :=
  ⟨NativeRustcVm.Mapped.sub (fun _ hx ↦ hb.kept _ (hr.1 _ hx)) hj,
    NativeRustcVm.NoWrap.sub hr.2 hj⟩

theorem callee_base {m0 st : MachineData} (hn : Nums m0) (hrsp : rspOf st = fb m0)
    {S : Nat} (hs : S ≤ 296) : (stackBelow st S).toNat = (rspOf m0).toNat - 112 - S := by
  have := hn.rsp
  rw [stackBelow_toNat (by rw [hrsp, hn.fbv]; omega), hrsp, hn.fbv]

theorem callee_off {m0 st : MachineData} (hn : Nums m0) (hrsp : rspOf st = fb m0)
    {S : Nat} (hs : S ≤ 296) {a : BitVec 64} {n : Nat}
    (ha : OffStack m0 a n eqKernelScaledStack) : OffStack st a n S := by
  unfold OffStack Apart at *
  rw [eqKernelScaledStack_eq, stackBelow_toNat hn.rsp] at ha
  rw [callee_base hn hrsp hs]
  have := hn.rsp
  omega

theorem local_change {m0 : MachineData} (hn : Nums m0) {p : BitVec 64}
    (h : InRange (tempPtr m0) 24 p) : Out m0 p := by
  have e : (tempPtr m0).toNat = (fb m0).toNat + 40 := frame_addr hn (by native_decide)
  have := hn.top; have := hn.fbv; have := hn.rsp
  rw [Sym.inRange_iff (by omega), e] at h
  exact out_stack hn (by omega) (by omega)

theorem pop_case (r : Reg64) (h : r ∈ keptLoop) : calleeSaved r = true := by
  cases r <;> simp_all [keptLoop, calleeSaved]

theorem callee_reg {m m' : MachineData} (h : Saved m m') {r : Reg64} (hr : r ∈ keptLoop) :
    reg m' r = reg m r := h.1 r (pop_case r hr)

theorem no_temp_out {m0 : MachineData} (hn : Nums m0) {p : BitVec 64}
    (h : InRange (out m0) (24 * len m0) p) : ¬InRange (tempPtr m0) 24 p := by
  have e : (tempPtr m0).toNat = (fb m0).toNat + 40 := frame_addr hn (by native_decide)
  have := hn.top; have := hn.fbv; have := hn.rsp; have := hn.os; have := hn.ow
  rw [Sym.inRange_iff (by omega)] at h
  rw [Sym.inRange_iff (by omega), e]
  omega

private theorem keep_output {m0 s t : MachineData} (hn : Nums m0) {R : BitVec 64 → Prop}
    (hs : SameOutside s.dmem t.dmem R) (hR : ∀ p, InRange (out m0) (24 * len m0) p → ¬R p)
    {j : Nat} {xs : List EW} (hx : j + xs.length ≤ len m0) (h : EWsAt s.dmem (outPtr m0 j) xs) :
    EWsAt t.dmem (outPtr m0 j) xs := by
  refine ewsAt_congr h fun i hi ↦ hs _ (hR _ ?_)
  rw [addr_add]
  exact inRange_add hn.ow (by omega)

private theorem keep_output_zero {m0 s t : MachineData} (hn : Nums m0) {R : BitVec 64 → Prop}
    (hs : SameOutside s.dmem t.dmem R) (hR : ∀ p, InRange (out m0) (24 * len m0) p → ¬R p)
    {xs : List EW} (hx : xs.length ≤ len m0) (h : EWsAt s.dmem (out m0) xs) :
    EWsAt t.dmem (out m0) xs := by
  simpa only [outPtr, Nat.mul_zero, add_ofNat_zero] using keep_output hn hs hR (j := 0) (xs := xs) (by omega)
    (by simpa only [outPtr, Nat.mul_zero, add_ofNat_zero] using h)

private theorem same_pair [Labels] {st m : MachineData} {f a b : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine st [(f, 120), (a, 24), (b, 24)]) S m)
    (he : (Env.ofMachine st [(f, 120), (a, 24), (b, 24)]).WF)
    (hw : ∀ w ∈ S.mem, (w.r = 1 ∨ w.r = 2) ∧ w.off + w.n ≤ 24) :
    SameOutside st.dmem m.dmem (fun p ↦ InRange a 24 p ∨ InRange b 24 p) := by
  intro p hp
  refine hm.get?_mem0 he fun h ↦ hp ?_
  obtain ⟨w, hw', c, sz, hc, hlo, hhi⟩ := h
  obtain ⟨hr, hlim⟩ := hw w hw'
  rcases hr with hr | hr
  · rw [hr] at hc
    change some (a, 24) = some (c, sz) at hc
    cases hc
    exact Or.inl (by rw [Sym.inRange_iff (he.noWrap 1 _ _ rfl)]; omega)
  · rw [hr] at hc
    change some (b, 24) = some (c, sz) at hc
    cases hc
    exact Or.inr (by rw [Sym.inRange_iff (he.noWrap 2 _ _ rfl)]; omega)

private theorem pair_lists {m0 : MachineData} (hn : Nums m0) {s t : MachineData}
    {r : EW} {K : List EW} {n j : Nat} (hK : K.length = n) (hj : j < K.length)
    (hn' : 2 * n ≤ len m0)
    (hl : EWsAt s.dmem (out m0) (halfF (loF r) K j))
    (hh : EWsAt s.dmem (outPtr m0 n) ((K.take j).map (Scaled.fill r).mul))
    (hnewL : EWAt t.dmem (outPtr m0 j) (loF r K[j]))
    (hnewH : EWAt t.dmem (outPtr m0 (n + j)) ((Scaled.fill r).mul K[j]))
    (hs : SameOutside s.dmem t.dmem (fun p ↦ InRange (outPtr m0 j) 24 p ∨ InRange (outPtr m0 (n + j)) 24 p)) :
    EWsAt t.dmem (out m0) (halfF (loF r) K (j + 1)) ∧
      EWsAt t.dmem (outPtr m0 n) ((K.take (j + 1)).map (Scaled.fill r).mul) := by
  have hL : ((K.take j).map (loF r)).length = j := by rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]
  have hH : ((K.take j).map (Scaled.fill r).mul).length = j := by
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)]
  have hw (x k : Nat) (hx : x < 24 * len m0) (hk : k < len m0)
      (hd : x < 24 * k ∨ 24 * k + 24 ≤ x) : ¬InRange (outPtr m0 k) 24 (out m0 + BitVec.ofNat 64 x) := by
    have e : (outPtr m0 k).toNat = (out m0).toNat + 24 * k := addr_out hn (by omega)
    have := hn.ow
    rw [Sym.inRange_iff (by omega), e, addr_out hn hx]
    omega
  have hva (x : Nat) (hx : x < 24 * len m0) (h1 : x < 24 * j ∨ 24 * j + 24 ≤ x)
      (h2 : x < 24 * (n + j) ∨ 24 * (n + j) + 24 ≤ x) :=
    hs (out m0 + BitVec.ofNat 64 x) (fun h ↦ h.elim (hw _ _ hx (by omega) h1) (hw _ _ hx (by omega) h2))
  rw [halfF_split _ _ hj, NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_append_iff,
    NativeRustcVm.ewsAt_singleton_iff, hL, List.length_singleton, addr_add] at hl
  obtain ⟨hlo, -, htail⟩ := hl
  constructor
  · rw [halfF_succ_split _ _ hj, NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_append_iff,
      NativeRustcVm.ewsAt_singleton_iff, hL, List.length_singleton, addr_add]
    refine ⟨ewsAt_congr hlo fun x hx ↦ ?_, hnewL, ewsAt_congr htail fun x hx ↦ ?_⟩
    · rw [hL] at hx
      exact hva x (by omega) (Or.inl hx) (Or.inl (by omega))
    · rw [List.length_drop] at hx
      rw [addr_add]
      exact hva _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  · rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
      List.map_singleton, NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_singleton_iff, hH, addr_add]
    refine ⟨ewsAt_congr hh fun x hx ↦ ?_, ?_⟩
    · rw [hH] at hx
      rw [addr_add]
      exact hva _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))
    · rw [show 24 * n + 24 * j = 24 * (n + j) by omega]
      exact hnewH

private theorem mem_out {m0 : MachineData} (hn : Nums m0) {j : Nat} (hj : j < len m0)
    {p : BitVec 64} (h : InRange (outPtr m0 j) 24 p) : InRange (out m0) (24 * len m0) p :=
  inRange_sub hn.ow (by omega) h

private theorem out_no_frame {m0 : MachineData} (hn : Nums m0) {p : BitVec 64}
    (h : InRange (out m0) (24 * len m0) p) : ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 112) := by
  have := hn.os; have := hn.fbv; have := hn.top; have := hn.rsp
  rw [Sym.inRange_iff hn.ow] at h
  omega

private theorem out_no_callee {m0 s : MachineData} (hn : Nums m0) (hr : rspOf s = fb m0)
    {C : Nat} (hC : C ≤ 296) {p : BitVec 64} (h : InRange (out m0) (24 * len m0) p) :
    ¬InRange (stackBelow s C) C p := by
  intro hs
  have := callee_range hn hr hC hs
  have := hn.os; have := hn.fbv
  rw [Sym.inRange_iff hn.ow] at h
  omega

private theorem read_loc [Labels] {m0 s : MachineData} {o : Nat} {w : UInt64}
    (hw : WordAt s.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    (Sym.load 0 o 8).eval (frameEnv m0 s 112) = w.toBitVec := load_word (r := 0) hw

private theorem local_readable {m0 s : MachineData} (hpre : EqKernelScaledPre m0)
    (hn : Nums m0) (hk : Kept m0.dmem s.dmem) : Readable s (tempPtr m0) 24 := by
  have hS : StackOk m0 112 := stackOk_mono hpre.1 (by native_decide)
  have he : (tempPtr m0).toNat = (fb m0).toNat + 40 := frame_addr hn (by native_decide)
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [addr_add]
    exact hk _ (hS.2.2 _ (by omega))
  · unfold NoWrap
    rw [he, hn.fbv]
    have := hn.top
    omega

variable [Host] {k : Nat}

/-- Multiply one weight into the local return slot, then store both new weights. -/
theorem pair_step (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) {i j : Nat} (hi : 8 ≤ i) (hi' : i < np m0)
    (hj : j < 2 ^ i) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hI : Inner m0 i j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + if j + 1 = 2 ^ i then b12Offset else b10Offset)
      ∧ Inner m0 i (j + 1) s.data) st := by
  let l := hI.level
  have hn := nums hpre
  have hcap : 2 * 2 ^ i ≤ len m0 := by
    have h := pow_cap hn (show i + 1 ≤ np m0 by omega)
    rw [Nat.pow_succ, Nat.mul_comm] at h
    exact h
  have hlen := length_KS m0 hi (Nat.le_of_lt hi')
  let K := (KS m0 i).toList
  let r := rr m0 i
  let a := outPtr m0 j
  let b := outPtr m0 (2 ^ i + j)
  have haN : a.toNat = (out m0).toNat + 24 * j := addr_out hn (by omega)
  have hbN : b.toNat = (out m0).toNat + 24 * (2 ^ i + j) := addr_out hn (by omega)
  let E := frameEnv m0 st.data 112 (fun _ ↦ 0) (Host.addrOf (k + b11Offset)).toBitVec
  have he : E.WF := mid_wf hpre l.body
  have hm : Match E (midS 112) st.data := mid_match l.rsp
  obtain ⟨hx, hwr, hsp, hdi, hsi, hdx, hk⟩ := cert10
  have hb10 := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hb10 k10.run he (fun _ _ ↦ rfl) hpc hm fun s hm1 hp1 ↦ ?_
  rw [hx] at hp1
  have hs : rspOf s.data = fb m0 := by
    have h := hm1.regs .rsp _ hsp
    change rspOf s.data = fb m0 + BitVec.ofInt 64 0 at h
    simpa using h
  have er := regs_eq_of hm hm1 hk
  have hb1 := l.body.of_frame hn hm1 he hwr (by native_decide)
  have keep1 : SameOutside st.data.dmem s.data.dmem (fun p ↦
      (fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 8) :=
    fun _ hp ↦ frame_block hm1 he hwr hp
  have hrd0 : Readable m0 (out m0) (24 * len m0) := hpre.2.2.2.1.1
  have hrd1 := elem_readable hb1 hrd0 (show 24 * j + 24 ≤ 24 * len m0 by omega)
  have hsc1 : Readable s.data (sc m0) scaledBytes := ⟨fun _ h ↦ hb1.kept _ (hpre.2.2.2.2.2.1.1 _ h), hn.cw⟩
  have hDi : reg s.data .rdi = tempPtr m0 := (hm1.regs .rdi _ hdi).trans l.rbp
  have hSi : reg s.data .rsi = sc m0 := (hm1.regs .rsi _ hsi).trans l.rbx
  have hDx : reg s.data .rdx = a := (hm1.regs .rdx _ hdx).trans hI.r14
  have hbase := callee_base hn hs (show scaledMulStack ≤ 296 by native_decide)
  have eTemp : (tempPtr m0).toNat = (fb m0).toNat + 40 := frame_addr hn (by native_decide)
  have hscOff : OffStack m0 (sc m0) scaledBytes eqKernelScaledStack := hpre.2.2.2.2.2.2.1
  have hpre1 : ScaledMulPre s.data := by
    unfold ScaledMulPre
    rw [hDi, hSi, hDx]
    refine ⟨stackOk_call hpre.1 hb1.kept hs (by native_decide), local_readable hpre hn hb1.kept, ?_,
      hsc1, callee_off hn hs (by native_decide) hscOff, hrd1, ?_⟩
    · unfold OffStack Apart
      rw [hbase, eTemp, hn.fbv]
      have := hn.rsp
      simp only [scaledMulStack]
      omega
    · unfold OffStack Apart
      rw [hbase, haN]
      have := hn.rsp; have := hn.os
      simp only [scaledMulStack]
      omega
  have hscA : ScaledAt s.data.dmem (sc m0) (Scaled.fill r) :=
    hI.scaled.keep hn.cw keep1 (fun p hp hf ↦ by
      have := hn.cw; have := hn.cs; have := hn.fbv; have := hn.rsp
      rw [scaledBytes_val, NativeRustcVm.inRange_iff hn.cw] at hp
      omega)
  have hLo1 := keep_output_zero hn keep1 (fun _ h hf ↦ out_no_frame hn h ⟨hf.1, by omega⟩)
    (by rw [length_halfF, hlen]; omega) hI.low
  have hKj : j < K.length := by simpa [K, hlen] using hj
  have harg : EWAt s.data.dmem a K[j] := by
    rw [halfF_split _ _ hKj, List.singleton_append, NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_cons_iff,
      List.length_map, List.length_take, Nat.min_eq_left (by omega)] at hLo1
    exact hLo1.2.1
  refine call_then hp1 hmul hpre1 fun s' hp2 hsp2 hpost ↦ ?_
  obtain ⟨hprod, hso, hsv⟩ := hpost
  rw [hDi, hSi, hDx] at hprod
  rw [hDi] at hso
  have newTemp : EWAt s'.data.dmem (tempPtr m0) ((Scaled.fill r).mul K[j]) :=
    hprod _ _ hscA harg
  have hrsp2 : rspOf s'.data = fb m0 + BitVec.ofInt 64 8 := by rw [hsp2, hs]; rfl
  have er2 (v : Reg64) (hv : v ∈ keptLoop) : reg s'.data v = reg st.data v :=
    (callee_reg hsv hv).trans (er v hv)
  obtain ⟨hb2, hf2⟩ := hb1.call hn hs (by decide : scaledMulStack ≤ 296)
    (fun p h ↦ local_change hn h)
    (fun j hj hj' ↦ (frame_no_change hn (by omega)).2 (Or.inr hj)) hso hsv.2
  have hf (x : Nat) (hx : 8 ≤ x) (hx' : x < 40) :
      s'.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) = st.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) :=
    (hf2 x (by omega) ((frame_no_change hn (by omega)).2 (Or.inl hx'))).trans
      (keep1 _ (by simp only [frame_addr hn (j := x) (by omega)]; omega))
  have hloc := l.loc.congr fun x hx hx' ↦ hf x hx (by omega)
  have hcurs := keep_word hI.cursor fun x hx hx' ↦ hf x (by omega) (by omega)
  have soOut : ∀ p, InRange (out m0) (24 * len m0) p → s'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p h ↦ (hso p (fun h' ↦ h'.elim (no_temp_out hn h) (out_no_callee hn hs (by native_decide) h))).trans
      (keep1 p fun hf ↦ out_no_frame hn h ⟨hf.1, by omega⟩)
  have hLo2 : EWsAt s'.data.dmem (out m0) (halfF (loF r) K j) :=
    ewsAt_congr hI.low fun x hx ↦ soOut _ (inRange_add hn.ow (by rw [length_halfF, hlen] at hx; omega))
  have hHi2 : EWsAt s'.data.dmem (outPtr m0 (2 ^ i)) ((K.take j).map (Scaled.fill r).mul) :=
    ewsAt_congr hI.high fun x hx ↦ by
      rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at hx
      rw [addr_add]
      exact soOut _ (inRange_add hn.ow (by omega))
  have harg2 : EWAt s'.data.dmem a K[j] := by
    have h' := hLo2
    rw [halfF_split _ _ hKj, List.singleton_append, NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_cons_iff,
      List.length_map, List.length_take, Nat.min_eq_left (by omega)] at h'
    exact h'.2.1
  have hsc2 : ScaledAt s'.data.dmem (sc m0) (Scaled.fill r) :=
    hscA.keep hn.cw hso (fun p hp hr ↦ by
      have := hn.cs; have := hn.fbv; have := hn.rsp
      rw [scaledBytes_val, NativeRustcVm.inRange_iff hn.cw] at hp
      rcases hr with hr | hr
      · rw [Sym.inRange_iff (local_readable hpre hn hb1.kept).2, eTemp] at hr; omega
      · have := callee_range hn hs (by native_decide) hr; omega)
  let E2 := Env.ofMachine s'.data [(fb m0, 120), (a, 24), (b, 24)]
  have haRd := elem_readable hb2 hrd0 (show 24 * j + 24 ≤ 24 * len m0 by omega)
  have hbRd := elem_readable hb2 hrd0 (show 24 * (2 ^ i + j) + 24 ≤ 24 * len m0 by omega)
  have hE2 : E2.WF := by
    have := hn.fbv; have := hn.os; have := hn.ow; have := hn.top; have := hn.rsp
    have hS : StackOk m0 112 := stackOk_mono hpre.1 (by native_decide)
    refine Env.wf_of ⟨⟨fun _ hx ↦ hb2.kept _ (hS.2.2 _ hx), frame_noWrap hS⟩,
      haRd, hbRd, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr ?_)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show Apart (fb m0) 120 a 24; unfold Apart; omega
      · show Apart (fb m0) 120 b 24; unfold Apart; omega
    · show Apart a 24 b 24
      unfold Apart
      have hpos := Nat.two_pow_pos i
      omega
  have hm2 : Match E2 pairS s'.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp2, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg s'.data .r14 = a + BitVec.ofInt 64 0
      rw [er2 .r14 (by simp [keptLoop]), hI.r14]
      simp [a]
    · show reg s'.data .r14 + reg s'.data .r15 = b + BitVec.ofInt 64 0
      rw [er2 .r14 (by simp [keptLoop]), er2 .r15 (by simp [keptLoop]), hI.r14, hI.r15]
      rw [addr_add, show 24 * j + 24 * 2 ^ i = 24 * (2 ^ i + j) by omega]
      simp [b]
  obtain ⟨x11, hw11, l0, l1, l2, u0, u1, u2, r13, r14, hk11⟩ := cert11
  have hb11 := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hb11 k11.run hE2 (by rw [x11]; nofun) (by rw [hp2, Nat.add_assoc, b10_next])
    hm2 fun s'' hm3 hp3 ↦ ?_
  have er3 := regs_eq_of hm2 hm3 hk11
  have hmem := same_pair hm3 hE2 hw11
  have hR : ∀ p, (InRange a 24 p ∨ InRange b 24 p) → InRange (out m0) (24 * len m0) p :=
    fun p h ↦ h.elim (mem_out hn (by omega)) (mem_out hn (by omega))
  have hfr3 : ∀ x < 120, s''.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) =
      s'.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) := fun x hx ↦
    hmem _ (fun h ↦ (frame_not hn hx).1 (hR _ h))
  have hb3 : BK m0 s''.data := hb2.step (fun j _ hj ↦ hfr3 j (by omega))
    (fun p hp ↦ hmem p (fun h ↦ hp (Or.inl (hR _ h)))) (hm3.kept hE2)
  have hLo := ewAt_of_writes hm3 (r := 1) (o := 0) (b := a) rfl (by native_decide)
    (by simpa only [Nat.zero_add] using l0) l1 l2
  have hHi := ewAt_of_writes hm3 (r := 2) (o := 0) (b := b) rfl (by native_decide)
    (by simpa only [Nat.zero_add] using u0) u1 u2
  have lo : ewArg (E2.load 1 0 8) (E2.load 1 8 8) (E2.load 1 16 8) = K[j] := by
    rw [← ewOf_loads]
    change ewOf s'.data.dmem (a + BitVec.ofNat 64 0) = _
    rw [add_ofNat_zero]
    exact NativeRustcVm.ewOf_of_ewAt harg2
  have prod : ewArg (E2.load 0 40 8) (E2.load 0 48 8) (E2.load 0 56 8) = (Scaled.fill r).mul K[j] := by
    rw [← ewOf_loads]
    exact NativeRustcVm.ewOf_of_ewAt newTemp
  have hv (o : Nat) : (leftS o).eval E2 = E2.load 1 o 8 ^^^ E2.load 0 (40 + o) 8 := by
    rw [leftS, eval_xor, eval_load, eval_load]
  rw [add_ofNat_zero, hv, hv, hv, ewArg_xor, lo, prod] at hLo
  rw [add_ofNat_zero, eval_load, eval_load, eval_load, prod] at hHi
  obtain ⟨hlo, hhi⟩ := pair_lists hn hlen hKj hcap hLo2 hHi2 hLo hHi hmem
  have hpow := pow_cap hn (Nat.le_of_lt hi')
  have hsub : BitVec.ofNat 64 (2 ^ i - j) - 1#64 = BitVec.ofNat 64 (2 ^ i - (j + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hb : 2 ^ i < 2 ^ 64 := by simp only [len, eqKernelScaledCapacity] at hpow; omega
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 by native_decide,
      toNat_ofNat_lt (n := 2 ^ i - j) (by omega), toNat_ofNat_lt (n := 2 ^ i - (j + 1)) (by omega)]
    omega
  have hcnt : (Sym.bin .sub .W64 (.reg .r13) (.lit 1)).eval E2 = BitVec.ofNat 64 (2 ^ i - (j + 1)) := by
    change reg s'.data .r13 - 1#64 = _
    rw [er2 .r13 (by simp [keptLoop]), hI.r13, hsub]
  refine .done _ ⟨?_, ⟨hb3, hloc.congr (fun x _ hx ↦ hfr3 x (by omega)),
    (er3 .rsp (by simp)).trans hrsp2,
    (er3 .rbx (by simp)).trans ((er2 .rbx (by simp [keptLoop])).trans l.rbx),
    (er3 .rbp (by simp)).trans ((er2 .rbp (by simp [keptLoop])).trans l.rbp),
    (er3 .r12 (by simp)).trans ((er2 .r12 (by simp [keptLoop])).trans l.r12)⟩,
    keep_word hcurs (fun x hx hx' ↦ hfr3 x (by omega)), (hm3.regs .r13 _ r13).trans hcnt,
    ?_, (er3 .r15 (by simp)).trans ((er2 .r15 (by simp [keptLoop])).trans hI.r15),
    hsc2.keep hn.cw hmem (fun p hi' hr ↦ ?_), hlo, hhi⟩
  · rw [x11] at hp3
    simp only [PcOk, eval_not, eval_cmp_eq, hcnt, eval_lit] at hp3
    have hbe : (BitVec.ofNat 64 (2 ^ i - (j + 1)) == 0#64) = decide (j + 1 = 2 ^ i) := by
      rw [beq_ofNat _ (by native_decide), toNat_ofNat_lt (by simp only [len, eqKernelScaledCapacity] at hpow; omega)]
      simp only [decide_eq_decide]
      omega
    rw [hbe] at hp3
    by_cases h : j + 1 = 2 ^ i
    · simpa only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b11_next] using hp3
    · have hlabel : label_8Offset = b10Offset := by native_decide
      simp only [h, decide_false, Bool.not_false, ↓reduceIte] at hp3
      simpa only [h, ↓reduceIte, hlabel] using hp3.trans (hp.label label_8_at)
  · show s''.data.regs.get64 .r14 = _
    rw [hm3.regs .r14 _ r14, eval_add, eval_lit]
    change 24#64 + reg s'.data .r14 = _
    rw [er2 .r14 (by simp [keptLoop]), hI.r14, BitVec.add_comm, addr_add]
    exact addr_eq (by omega)
  · have h := hR _ hr
    have := hn.co
    rw [Sym.inRange_iff hn.ow] at h
    rw [scaledBytes_val, NativeRustcVm.inRange_iff hn.cw] at hi'
    omega

/-- Fill the coordinate's tables and initialize the paired loop. -/
theorem start_level (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) {i : Nat} (hi : 8 ≤ i) (hi' : i < np m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset)) (hI : Outer m0 i st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b10Offset) ∧ Inner m0 i 0 s.data) st := by
  have hn := nums hpre
  let l := hI.level
  let E := frameEnv m0 st.data 112 (fun _ ↦ 0) (Host.addrOf (k + b7Offset)).toBitVec
  have he : E.WF := mid_wf hpre l.body
  have hm : Match E (midS 112) st.data := mid_match l.rsp
  obtain ⟨hx, hwr, hsp, hdi, hsi, hk⟩ := cert6
  have hb6 := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hb6 k6.run he (fun _ _ ↦ rfl) hpc hm fun s hm1 hp1 ↦ ?_
  rw [hx] at hp1
  have hs : rspOf s.data = fb m0 := by
    have h := hm1.regs .rsp _ hsp
    change rspOf s.data = fb m0 + BitVec.ofInt 64 0 at h
    simpa using h
  have er := regs_eq_of hm hm1 hk
  have hb1 := l.body.of_frame hn hm1 he hwr (by native_decide)
  have keep1 : SameOutside st.data.dmem s.data.dmem (fun p ↦
      (fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 8) :=
    fun _ hp ↦ frame_block hm1 he hwr hp
  have hsc : reg s.data .rdi = sc m0 := (hm1.regs .rdi _ hdi).trans l.rbx
  have hpt : reg s.data .rsi = coordPtr m0 i := (hm1.regs .rsi _ hsi).trans hI.r14
  have hrcoord := elem_readable hb1 hpre.2.2.1.1 (show 24 * i + 24 ≤ 24 * np m0 by omega)
  have hbase := callee_base hn hs (show scaledFillStack ≤ 296 by native_decide)
  have ept : (coordPtr m0 i).toNat = (pt m0).toNat + 24 * i := addr_pt hn (by omega)
  have hpre1 : ScaledFillPre s.data := by
    unfold ScaledFillPre
    rw [hsc, hpt]
    refine ⟨stackOk_call hpre.1 hb1.kept hs (by native_decide),
      ⟨fun _ h ↦ hb1.kept _ (hpre.2.2.2.2.2.1.1 _ h), hn.cw⟩,
      callee_off hn hs (by native_decide) hpre.2.2.2.2.2.2.1, hrcoord, ?_⟩
    unfold OffStack Apart
    rw [hbase, ept]
    have := hn.rsp; have := hn.ps
    simp only [scaledFillStack]
    omega
  have harg : EWAt s.data.dmem (coordPtr m0 i) (rr m0 i) := by
    rw [rr_eq m0 hi', ← hb1.coord hn hi']
    exact NativeRustcVm.ewAt_of_mapped hrcoord.1
  refine call_then hp1 hfill hpre1 fun s' hp2 hsp2 hpost ↦ ?_
  obtain ⟨hAt, hso, hsv⟩ := hpost
  rw [hsc, hpt] at hAt
  rw [hsc] at hso
  obtain ⟨hb2, hf2⟩ := hb1.call hn hs (by decide : scaledFillStack ≤ 296)
    (fun p h ↦ Or.inr (Or.inl h))
    (fun j hj hj' ↦ (frame_not hn (by omega)).2) hso hsv.2
  have hf (x : Nat) (hx : 8 ≤ x) (hx' : x < 120) :
      s'.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) = st.data.dmem.get? (fb m0 + BitVec.ofNat 64 x) :=
    (hf2 x hx' (frame_not hn hx').2).trans (keep1 _ (by simp only [frame_addr hn hx']; omega))
  have loc2 := l.loc.congr fun x hx hx' ↦ hf x hx (by omega)
  have rs2 : rspOf s'.data = fb m0 + BitVec.ofInt 64 8 := by rw [hsp2, hs]; rfl
  have er2 (v : Reg64) (hv : v ∈ keptLoop) : reg s'.data v = reg st.data v :=
    (callee_reg hsv hv).trans (er v hv)
  have hout2 (p : BitVec 64) (h : InRange (out m0) (24 * len m0) p) :
      s'.data.dmem.get? p = st.data.dmem.get? p := by
    refine (hso p (fun h' ↦ h'.elim (fun ha ↦ ?_) (out_no_callee hn hs (by native_decide) h))).trans
      (keep1 p fun hf ↦ out_no_frame hn h ⟨hf.1, by omega⟩)
    have := hn.co
    rw [Sym.inRange_iff hn.ow] at h
    rw [scaledBytes_val, Sym.inRange_iff hn.cw] at ha
    omega
  let E2 := frameEnv m0 s'.data 112
  have he2 : E2.WF := mid_wf hpre hb2
  have hm2 : Match E2 (splitS i) s'.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨rs2, (er2 .r12 (by simp [keptLoop])).trans l.r12, trivial⟩ trivial trivial trivial
  obtain ⟨h7, x7, h8, x8, r13, r15, hw', wc, hkeep⟩ := split_cert i hi (by have := hn.ncap; omega)
  have hb7 := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hb8 := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at (S' := (guarded i).1) (x := (guarded i).2) hb7 h7 he2 (by rw [x7]; nofun) hp2 hm2
    fun z hz hpz ↦ ?_
  rw [x7] at hpz
  simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpz
  refine exec_at (S' := (counted i).1) (x := (counted i).2) hb8 h8 he2 (by rw [x8]; nofun)
    (by rw [hpz, Nat.add_assoc, b7_next]) hz fun t hm3 hp3 ↦ ?_
  rw [x8] at hp3
  simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hp3
  have hw : ∀ w ∈ (counted i).1.mem, w.r = 0 ∧ w.off + w.n ≤ 40 :=
    fun w hw ↦ ⟨(hw' w hw).1, (hw' w hw).2.2⟩
  have hk3 := regs_eq_of hm2 hm3 hkeep
  have hb3 := hb2.of_frame hn hm3 he2 hw (by native_decide)
  have loc3 : LocK m0 t.data.dmem := loc2.congr fun x hx hx' ↦
    hm3.get?_mem0 he2 fun ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ by
      have h := hw' w hw
      rw [h.1] at hb
      change some (fb m0, 120) = some (b, sz) at hb
      cases hb
      rw [frame_addr hn (by omega)] at hlo
      omega
  have ecur : (Sym.reg .r14).eval E2 = coordPtr m0 i := (er2 .r14 (by simp [keptLoop])).trans hI.r14
  have curs := wordAt_of_write hm3 (r := 0) (o := 32) (b := fb m0) rfl (by native_decide) wc
  rw [ecur] at curs
  have scaled3 : ScaledAt t.data.dmem (sc m0) (Scaled.fill (rr m0 i)) :=
    (hAt _ harg).keep hn.cw (fun _ h ↦ frame_block hm3 he2 hw h) (fun p h h' ↦ by
      have := hn.cs; have := hn.fbv; have := hn.rsp
      rw [scaledBytes_val, NativeRustcVm.inRange_iff hn.cw] at h
      omega)
  have weights3 : EWsAt t.data.dmem (out m0) (KS m0 i).toList := ewsAt_congr hI.weights fun x hx ↦ by
    rw [length_KS m0 hi (Nat.le_of_lt hi')] at hx
    have hpO := inRange_add hn.ow (show x < 24 * len m0 by
      have := pow_cap hn (Nat.le_of_lt hi')
      omega)
    exact (frame_block hm3 he2 hw (fun h ↦ out_no_frame hn hpO ⟨h.1, by omega⟩)).trans
      (hout2 _ hpO)
  have hrsp3 : rspOf t.data = fb m0 + BitVec.ofInt 64 8 := (hk3 .rsp (by simp)).trans rs2
  have hE3 : (frameEnv m0 t.data 112).WF := mid_wf hpre hb3
  have hM3 := mid_match (vars := fun _ ↦ 0) (ret := 0) hrsp3
  obtain ⟨x9, m9, r9, hk9⟩ := cert9
  have hb9 := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hb9 k9.run hE3 (by rw [x9]; nofun) (by rw [hp3, Nat.add_assoc, b8_next]) hM3
    fun u hm4 hp4 ↦ ?_
  rw [x9] at hp4
  simp only [PcOk] at hp4
  have hd : u.data.dmem = t.data.dmem := hm4.dmem_eq hE3 m9
  have e9 := regs_eq_of hM3 hm4 hk9
  refine .done _ ⟨by rw [hp4, Nat.add_assoc, b9_next], ⟨hb3.of_mem hd, by rw [hd]; exact loc3,
    (e9 .rsp (by simp)).trans hrsp3, (e9 .rbx (by simp)).trans
      ((hk3 .rbx (by simp)).trans ((er2 .rbx (by simp [keptLoop])).trans l.rbx)),
    (e9 .rbp (by simp)).trans ((hk3 .rbp (by simp)).trans ((er2 .rbp (by simp [keptLoop])).trans l.rbp)),
    (e9 .r12 (by simp)).trans ((hk3 .r12 (by simp)).trans ((er2 .r12 (by simp [keptLoop])).trans l.r12))⟩,
    by rw [hd]; exact curs, ?_, ?_, (e9 .r15 (by simp)).trans (hm3.regs .r15 _ r15),
    by rw [hd]; exact scaled3, by rw [hd, halfF_zero]; exact weights3, NativeRustcVm.ewsAt_nil _ _⟩
  · rw [Nat.sub_zero]
    exact (e9 .r13 (by simp)).trans (hm3.regs .r13 _ r13)
  · show u.data.regs.get64 .r14 = _
    rw [hm4.regs .r14 _ r9, read_loc loc3.outw, UInt64.toBitVec_ofBitVec]
    simp [outPtr]

private theorem run_pairs (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) {i : Nat} (hi : 8 ≤ i) (hi' : i < np m0)
    (n j : Nat) (hjn : j + n = 2 ^ i) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + if j = 2 ^ i then b12Offset else b10Offset))
    (hI : Inner m0 i j st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b12Offset) ∧ Inner m0 i (2 ^ i) s.data) st := by
  induction n generalizing j st with
  | zero =>
    have hj : j = 2 ^ i := by omega
    subst hj
    exact .done _ ⟨by simpa using hpc, hI⟩
  | succ n ih =>
    have hj : j < 2 ^ i := by omega
    exact Eventually.bind (pair_step hp hmul hpre hi hi' hj (by simpa [show j ≠ 2 ^ i by omega] using hpc) hI)
      fun s ⟨hs, hsI⟩ ↦ ih (j + 1) (by omega) hs hsI

omit [Host] in
private theorem weights_succ {m0 st : MachineData} {i : Nat}
    (hi : 8 ≤ i) (hi' : i < np m0) (hI : Inner m0 i (2 ^ i) st) :
    EWsAt st.dmem (out m0) (KS m0 (i + 1)).toList := by
  have hlen := length_KS m0 hi (Nat.le_of_lt hi')
  have lo := hI.low
  have hh := hI.high
  rw [← hlen, halfF_len] at lo
  rw [← hlen, List.take_of_length_le (le_refl _), hlen] at hh
  rw [KS_succ m0 ((Nat.min_le_right _ _).trans hi) hi', ← rr_eq m0 hi', stepK,
    Array.toList_append, Array.toList_map, Array.toList_map, NativeRustcVm.ewsAt_append_iff, List.length_map, hlen]
  exact ⟨lo, hh⟩

private theorem end_level (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelScaledPre m0)
    {i : Nat} (hi : 8 ≤ i) (hi' : i < np m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hI : Inner m0 i (2 ^ i) st.data) :
    Eventually (step1 Host.exe) (fun s ↦
      s.pc = Host.addrOf (k + if i + 1 = np m0 then b15Offset else b6Offset) ∧ Outer m0 (i + 1) s.data) st := by
  have hn := nums hpre
  let l := hI.level
  let E := frameEnv m0 st.data 112
  have he : E.WF := mid_wf hpre l.body
  have hm : Match E (midS 112) st.data := mid_match l.rsp
  obtain ⟨x12, d12, r12⟩ := cert12
  have hb12 := b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hb5 := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hb12 k12.run he (by rw [x12]; nofun) hpc hm fun s hm1 hp1 ↦ ?_
  rw [x12] at hp1
  simp only [PcOk] at hp1
  have hd1 : s.data.dmem = st.data.dmem := hm1.dmem_eq he d12
  have hr1 := regs_eq_of hm hm1 r12
  have hl := l.of_mem hd1 (hr1 .rsp (by simp)) (hr1 .rbx (by simp [keptLoop]))
    (hr1 .rbp (by simp [keptLoop])) (hr1 .r12 (by simp [keptLoop]))
  have hE1 : (frameEnv m0 s.data 112).WF := mid_wf hpre hl.body
  have hM1 := mid_match (vars := fun _ ↦ 0) (ret := 0) hl.rsp
  obtain ⟨x5, d5, r14, rn, r5⟩ := cert5
  have hlabel : label_9Offset = b5Offset := by native_decide
  refine exec_at hb5 k5.run hE1 (by rw [x5]; nofun)
    (by simpa only [hlabel] using hp1.trans (hp.label label_9_at)) hM1 fun t hm2 hp2 ↦ ?_
  have hc : WordAt s.data.dmem (fb m0 + BitVec.ofNat 64 32) (UInt64.ofBitVec (coordPtr m0 i)) := by
    rw [hd1]
    exact hI.cursor
  have hcur : cursorS.eval (frameEnv m0 s.data 112) = coordPtr m0 (i + 1) := by
    rw [cursorS, eval_add, eval_lit, read_loc hc, UInt64.toBitVec_ofBitVec, BitVec.add_comm, addr_add]
    exact addr_eq (by omega)
  have hd2 : t.data.dmem = s.data.dmem := hm2.dmem_eq hE1 d5
  have hr2 := regs_eq_of hM1 hm2 r5
  have heq : (coordPtr m0 (i + 1) == coordPtr m0 (np m0)) = decide (i + 1 = np m0) := by
    simp only [coordPtr, beq_add_left]
    rw [ofNat_beq (by have := hn.ncap; omega) (by have := hn.ncap; omega)]
    simp only [decide_eq_decide]
    omega
  refine .done _ ⟨?_, ⟨hl.body.of_mem hd2, by rw [hd2]; exact hl.loc,
    (hr2 .rsp (by simp)).trans hl.rsp, (hr2 .rbx (by simp)).trans hl.rbx,
    (hr2 .rbp (by simp)).trans hl.rbp, ?_⟩, (hm2.regs .r14 _ r14).trans hcur,
    by rw [hd2, hd1]; exact weights_succ hi hi' hI⟩
  · rw [x5] at hp2
    simp only [PcOk, eval_cmp_eq, hcur, read_loc hl.loc.pend, heq] at hp2
    by_cases h : i + 1 = np m0
    · have hlabel : label_10Offset = b15Offset := by native_decide
      simp only [h, decide_true, ↓reduceIte] at hp2
      simpa only [h, ↓reduceIte, hlabel] using hp2.trans (hp.label label_10_at)
    · simpa only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b5_next] using hp2
  · show t.data.regs.get64 .r12 = _
    rw [hm2.regs .r12 _ rn, eval_add]
    change reg s.data .r12 + reg s.data .r12 = _
    rw [hl.r12, ← BitVec.ofNat_add, Nat.pow_succ]
    congr 1
    omega

theorem levels (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (n i : Nat) (hi : 8 ≤ i) (hN : i + n = np m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + if i = np m0 then b15Offset else b6Offset))
    (hI : Outer m0 i st.data) : Eventually (step1 Host.exe)
      (fun s ↦ s.pc = Host.addrOf (k + b15Offset) ∧ Outer m0 (np m0) s.data) st := by
  induction n generalizing i st with
  | zero =>
    have h : i = np m0 := by omega
    subst h
    exact .done _ ⟨by simpa using hpc, hI⟩
  | succ n ih =>
    have hi' : i < np m0 := by omega
    have hz : 0 ≠ 2 ^ i := Nat.ne_of_lt (Nat.two_pow_pos i)
    refine Eventually.bind (start_level hp hfill hpre hi hi' (by simpa [show i ≠ np m0 by omega] using hpc) hI)
      fun s ⟨hs, hsI⟩ ↦ ?_
    refine Eventually.bind (run_pairs hp hmul hpre hi hi' (2 ^ i) 0 (Nat.zero_add _) (by simpa only [hz, ↓reduceIte] using hs) hsI)
      fun t ⟨ht, htI⟩ ↦ ?_
    exact Eventually.bind (end_level hp hpre hi hi' ht htI) fun u ⟨hu, huI⟩ ↦ ih (i + 1) (by omega) (by omega) hu huI

end

end NativeRustcVmX64.Field.EqKernelScaled
