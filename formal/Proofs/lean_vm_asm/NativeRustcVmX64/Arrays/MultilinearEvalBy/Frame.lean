module

public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVm.Arrays.Mle
public meta import NativeRustcVmX64.Arrays.Common

/-! The cubic stream frame. Offsets are measured from the call return slot, eight bytes below
RSP: the second product/temporary at 16, argument words at 40–72, next index at 80, first
product at 88, flags at 112, pending elements at 176, and saved registers at 1712. -/

namespace NativeRustcVmX64.Arrays.MleFrame
open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Field
open NativeRustcVm (ewOf ewsOf EWAt)
open NativeRustcVm.Mle (setP stream cont)

set_option linter.concreteInstances false

@[expose] public section

abbrev fb (m : MachineData) := stackBelow m 1760
abbrev out (m : MachineData) := reg m .rdi
abbrev nn (m : MachineData) := (reg m .rsi).toNat
abbrev mm (m : MachineData) := (reg m .r9).toNat
abbrev pts (m : MachineData) := ewsOf m.dmem (reg m .r8) (mm m)
abbrev ents (m : MachineData) := ewsOf m.dmem (reg m .rdx) (reg m .rcx).toNat

abbrev atOff (a : BitVec 64) (o : Nat) := a + BitVec.ofNat 64 o
abbrev flag (m : MachineData) (k : Nat) := atOff (fb m) (112 + k)
abbrev pending (m : MachineData) (k : Nat) := atOff (fb m) (176 + 24 * k)
abbrev coord (m : MachineData) (k : Nat) := atOff (reg m .r8) (24 * k)

abbrev mleSlots : List (Nat × Reg64) :=
  [(1712, .rbx), (1720, .r12), (1728, .r13), (1736, .r14), (1744, .r15), (1752, .rbp)]

abbrev MleBody (m s : MachineData) := Body m 1760 mleStack mleSlots (out m) 24 s

def pendOf (d : DataMem) (m : MachineData) (k : Nat) : Option EW :=
  if k < 64 ∧ d.get? (flag m k) = some 1 then some (ewOf d (pending m k)) else none

def FlagsOk (d : DataMem) (m : MachineData) : Prop :=
  ∀ k < 64, d.get? (flag m k) = some 0 ∨ d.get? (flag m k) = some 1

def ValsAt (d : DataMem) (a : BitVec 64) (l : List (Nat × BitVec 64)) : Prop :=
  ∀ p ∈ l, BytesAt d (atOff a p.1) ((List.range 8).map (byteOf p.2))

abbrev argVals (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, reg m .rsi), (48, reg m .r8), (56, reg m .rcx), (64, reg m .r9), (72, reg m .rdx)]

structure Fr (m s : MachineData) : Prop where
  body : MleBody m s
  args : ValsAt s.dmem (fb m) (argVals m)
  rbx : reg s .rbx = out m
  r12 : reg s .r12 = atOff (fb m) 16
  flags : FlagsOk s.dmem m

structure Outer (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  fr : Fr m s
  hi : i < nn m
  pos : 0 < mm m
  lt : mm m < 64
  rdi : reg s .rdi = BitVec.ofNat 64 i
  rdx : reg s .rdx = reg m .rdx
  rcx : reg s .rcx = reg m .rcx
  r8 : reg s .r8 = reg m .r8
  r9 : reg s .r9 = reg m .r9
  r14 : reg s .r14 = flag m 0
  r15 : reg s .r15 = pending m 0
  val : stream (pts m) ((ents m).drop i) (pendOf s.dmem m) =
    stream (pts m) (ents m) (fun _ ↦ none)

structure Inner (m : MachineData) (i k : Nat) (s : MachineData) : Prop where
  fr : Fr m s
  hi : i < nn m
  hk : k < mm m
  lt : mm m < 64
  wi : ValsAt s.dmem (fb m) [(80, BitVec.ofNat 64 (i + 1))]
  r14 : reg s .r14 = flag m k
  r15 : reg s .r15 = pending m k
  rbp : reg s .rbp = coord m k
  r13 : reg s .r13 = BitVec.ofNat 64 (mm m - k)
  val : cont (pts m) ((ents m).drop (i + 1)) (pendOf s.dmem m) k (ewOf s.dmem (out m)) =
    stream (pts m) (ents m) (fun _ ↦ none)

structure AtEnd (m s : MachineData) : Prop where
  body : MleBody m s
  val : EWAt s.dmem (out m) (stream (pts m) (ents m) (fun _ ↦ none))

end

public section

theorem frame_le : 1760 ≤ mleStack := by unfold mleStack; omega
theorem call_le : 1760 + ewMulStack ≤ mleStack := Nat.le_refl _
theorem slots_ok : ∀ p ∈ mleSlots, 1712 ≤ p.1 ∧ p.1 + 8 ≤ 1760 := by native_decide
theorem free_slots : freeRegs mleSlots = [] := by native_decide

theorem frame_nat {m : MachineData} (h : StackOk m mleStack) :
    (fb m).toNat = (rspOf m).toNat - 1760 := stackBelow_toNat (by have := h.1; have := frame_le; omega)

theorem frame_add_nat {m : MachineData} (h : StackOk m mleStack) {o : Nat} (ho : o < 1768) :
    (atOff (fb m) o).toNat = (fb m).toNat + o := by
  have := frame_nat h
  have := h.2.1
  have hsp := (stackOk_mono h frame_le).1
  exact toNat_add_ofNat _ _ (by omega)

theorem frame_piece {m s : MachineData} (h : StackOk m mleStack) (hk : Kept m.dmem s.dmem)
    {o n : Nat} (ho : o + n ≤ 1768) (hn : 0 < n) : Readable s (atOff (fb m) o) n := by
  have hs := stackOk_mono h frame_le
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [addr_add]; exact hk _ (hs.2.2 _ (by omega))
  · unfold NoWrap
    rw [frame_add_nat h (by omega), frame_nat h]
    have := h.2.1
    omega

theorem frame_apart {m : MachineData} (h : StackOk m mleStack) {o n o' n' : Nat}
    (h₁ : o + n ≤ o') (h₂ : o' + n' ≤ 1768) (hn : 0 < n) (hn' : 0 < n') :
    Apart (atOff (fb m) o) n (atOff (fb m) o') n' := by
  unfold Apart
  rw [frame_add_nat h (by omega), frame_add_nat h (by omega)]
  omega

theorem apart_piece {a b : BitVec 64} {n N o w : Nat} (h : Apart a n b N)
    (hn : NoWrap b N) (ho : o + w ≤ N) (hw : 0 < w) : Apart a n (atOff b o) w := by
  unfold Apart at *
  unfold NoWrap at hn
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem frame_off {m : MachineData} (h : StackOk m mleStack) {a : BitVec 64} {len o n : Nat}
    (ho : o + n ≤ 1768) (hn : 0 < n) (ha : OffStack m a len mleStack) :
    Apart (atOff (fb m) o) n a len := by
  have hf := frame_noWrap (stackOk_mono h frame_le)
  exact apart_symm (apart_piece (apart_symm (offStack_apart_frame h frame_le ha)) hf ho hn)

theorem out_read {m s : MachineData} (h : EWResultOk m mleStack) (hk : Kept m.dmem s.dmem) :
    Readable s (out m) 24 := ⟨fun i hi ↦ hk _ (h.1.1 i hi), h.1.2⟩

theorem wf1 {s : MachineData} {a : BitVec 64} {n : Nat} (ha : Readable s a n) :
    (Env.ofMachine s [(a, n)]).WF :=
  Env.wf_of ⟨ha, trivial⟩ (List.pairwise_singleton _ _)

theorem wf3 {s : MachineData} {a b c : BitVec 64} {n p q : Nat}
    (ha : Readable s a n) (hb : Readable s b p) (hc : Readable s c q)
    (hab : Apart a n b p) (hac : Apart a n c q) (hbc : Apart b p c q) :
    (Env.ofMachine s [(a, n), (b, p), (c, q)]).WF :=
  Env.wf_of ⟨ha, hb, hc, trivial⟩
    (List.pairwise_cons.mpr ⟨by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hab
      · exact hac, List.pairwise_pair.mpr hbc⟩)

theorem wf4 {s : MachineData} {a b c e : BitVec 64} {n p q t : Nat}
    (ha : Readable s a n) (hb : Readable s b p) (hc : Readable s c q) (he : Readable s e t)
    (hab : Apart a n b p) (hac : Apart a n c q) (hae : Apart a n e t)
    (hbc : Apart b p c q) (hbe : Apart b p e t) (hce : Apart c q e t) :
    (Env.ofMachine s [(a, n), (b, p), (c, q), (e, t)]).WF :=
  Env.wf_of ⟨ha, hb, hc, he, trivial⟩
    (List.pairwise_cons.mpr ⟨by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hab
      · exact hac
      · exact hae,
     List.pairwise_cons.mpr ⟨by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hbc
      · exact hbe, List.pairwise_pair.mpr hce⟩⟩)

theorem load_val {env : Env} {r : Nat} {l : List (Nat × BitVec 64)}
    (h : ValsAt env.mem0 (env.base r) l) {o : Nat} {v : BitVec 64} (hp : (o, v) ∈ l) :
    env.load r o 8 = v := by
  rw [Env.load_of_bytesAt (by simp) (h _ hp), ofInt_ofBytes_byteOf]

theorem vals_congr {d d' : DataMem} {a : BitVec 64} {l : List (Nat × BitVec 64)}
    (h : ValsAt d a l) (he : ∀ p ∈ l, ∀ j < 8, d'.get? (atOff a (p.1 + j)) =
      d.get? (atOff a (p.1 + j))) : ValsAt d' a l := fun p hp i hi ↦ by
  simp only [List.length_map, List.length_range] at hi
  rw [addr_add, he p hp i hi]
  change d.get? (a + BitVec.ofNat 64 (p.1 + i)) = _
  rw [← addr_add]
  exact h p hp i (by simpa using hi)

theorem args_keep {m s s' : MachineData} (h : ValsAt s.dmem (fb m) (argVals m))
    (he : ∀ j, 40 ≤ j → j < 80 → s'.dmem.get? (atOff (fb m) j) = s.dmem.get? (atOff (fb m) j)) :
    ValsAt s'.dmem (fb m) (argVals m) := vals_congr h fun p hp j hj ↦ by
  simp only [argVals, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact he _ (by omega) (by omega)

theorem index_keep {m s s' : MachineData} {v : BitVec 64} (h : ValsAt s.dmem (fb m) [(80, v)])
    (he : ∀ j, 80 ≤ j → j < 88 → s'.dmem.get? (atOff (fb m) j) = s.dmem.get? (atOff (fb m) j)) :
    ValsAt s'.dmem (fb m) [(80,v)] := vals_congr h fun p hp j hj ↦ by
  have hp' := List.mem_singleton.mp hp
  subst p
  exact he _ (by omega) (by omega)

theorem val_of_write [Labels] {env : Env} {S : SState} {s : MachineData} (hm : Match env S s)
    {r o n : Nat} {a : BitVec 64} (hr : env.regions[r]? = some (a, n)) (ho : o + 8 ≤ n)
    {v : Sym} (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    BytesAt s.dmem (atOff a o) ((List.range 8).map (byteOf (v.eval env))) := hm.bytesAt_write hr ho hw

theorem byte_of_write [Labels] {env : Env} {S : SState} {s : MachineData} (hm : Match env S s)
    {r o n : Nat} {a : BitVec 64} (hr : env.regions[r]? = some (a, n)) (ho : o < n)
    {v : Nat} (hw : findWrite r o S.mem = some (.lit v, 0)) :
    s.dmem.get? (atOff a o) = some (byteOf (BitVec.ofNat 64 v) 0) := by
  rw [hm.mem r a n hr o ho]
  unfold memByte
  rw [hw]
  rfl

theorem load_byte {env : Env} {r : Nat} {b : UInt8}
    (h : env.mem0.get? (env.base r) = some b) :
    env.load r 0 1 = BitVec.ofInt 64 (Int.ofBytes [b]) :=
  Env.load_of_bytesAt rfl fun i hi ↦ by
    obtain rfl : i = 0 := by simp at hi; omega
    simpa using h

theorem eval_ptr [Labels] {env : Env} {r : Nat} {a : BitVec 64} {n o : Nat}
    (hr : env.regions[r]? = some (a, n)) : (Sym.ptr r (o : Int)).eval env = atOff a o := by
  show env.base r + BitVec.ofInt 64 (o : Int) = _
  rw [Env.base_eq hr, BitVec.ofInt_natCast]

/-- The footprint of a symbolic block, expressed by its concrete address intervals. -/
@[expose] def Covers (ranges : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ x ∈ ranges, x.1 ≤ p.toNat ∧ p.toNat < x.1 + x.2

theorem written_window {env : Env} {S : SState} {p a : BitVec 64} {r o n len : Nat}
    (ha : env.regions[r]? = some (a, len)) (h : Written env S p)
    (hw : ∀ w ∈ S.mem, w.r = r ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n) :
    a.toNat + o ≤ p.toNat ∧ p.toNat < a.toNat + o + n := by
  obtain ⟨w, hw', b, sz, hb, hl, hh⟩ := h
  obtain ⟨he, h₁, h₂⟩ := hw w hw'
  rw [he, ha] at hb
  obtain ⟨rfl, rfl⟩ := Option.some.inj hb
  exact ⟨by omega, by omega⟩

theorem body_of_effect [Labels] {m s s' : MachineData} {env : Env} {S : SState}
    (hS : StackOk m mleStack) (ho : EWResultOk m mleStack) (hb : MleBody m s)
    (hm : Match env S s') (hwf : env.WF) (hm0 : env.mem0 = s.dmem)
    (hrsp : rspOf s' = rspOf s)
    (hw : ∀ p, Written env S p → Covers [((fb m).toNat + 8, 1704), ((out m).toNat, 24)] p) :
    MleBody m s' := by
  have hn : (fb m).toNat + 1768 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS frame_le)
  have hain : Apart (atOff (fb m) 0) 1768 (out m) 24 :=
    frame_off hS (by native_decide) (by native_decide) ho.2
  simp only [atOff, add_ofNat_zero] at hain
  have hsame : ∀ p, ¬Written env S p → s'.dmem.get? p = s.dmem.get? p := fun p hp ↦ by
    rw [hm.get?_mem0 hwf hp, hm0]
  refine ⟨hrsp.trans hb.rsp, ?_, ?_, ?_, ?_⟩
  · intro p hp j hj
    have hs := slots_ok p hp
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame _ ?_, ← addr_add]
    · exact hb.frame p hp j (by simpa using hj)
    · intro hW
      obtain ⟨x, hx, h₁, h₂⟩ := hw _ hW
      rw [frame_add_nat hS (by omega)] at h₁ h₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold Apart at hain
      rcases hx with rfl | rfl <;> dsimp only at h₁ h₂ <;> omega
  · intro r hr hn
    have := free_mem hr hn
    rw [free_slots] at this
    cases this
  · intro p hp
    rw [hsame _ ?_]; exact hb.same p hp
    intro hW
    obtain ⟨x, hx, h₁, h₂⟩ := hw _ hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · apply hp; right
      have h : InRange (fb m) 1760 p := (Sym.inRange_iff (by omega)).2 (by
        dsimp only at h₁ h₂; omega)
      exact inRange_stack (F := 1760) (n := 0) (k := 1760) hS.1 frame_le le_rfl (by simpa using h)
    · apply hp; left
      exact (Sym.inRange_iff ho.1.2).2 ⟨h₁, h₂⟩
  · intro p hp
    have := hm.kept hwf p
    rw [hm0] at this
    exact this (hb.kept p hp)

theorem pend_update {m : MachineData} {d d' : DataMem} {k : Nat} {v : Option EW}
    (hv : pendOf d' m k = v)
    (hf : ∀ j < 64, j ≠ k → d'.get? (flag m j) = d.get? (flag m j))
    (he : ∀ j < 64, j ≠ k → ewOf d' (pending m j) = ewOf d (pending m j)) :
    pendOf d' m = setP (pendOf d m) k v := by
  funext j
  by_cases hj : j = k
  · subst j; simpa [setP] using hv
  · rw [setP, ite_eq_right hj, pendOf, pendOf]
    by_cases hj' : j < 64
    · rw [hf j hj' hj, he j hj' hj]
    · simp [hj']

theorem pend_keep {m : MachineData} {d d' : DataMem}
    (h : ∀ j, 112 ≤ j → j < 1712 → d'.get? (atOff (fb m) j) = d.get? (atOff (fb m) j)) :
    pendOf d' m = pendOf d m := by
  funext k
  rw [pendOf, pendOf]
  by_cases hk : k < 64
  · rw [h (112 + k) (by omega) (by omega), NativeRustcVm.ewOf_congr (d := d) fun j hj ↦ by
      rw [NativeRustcVm.addr_add]; exact h _ (by omega) (by omega)]
  · simp [hk]

theorem flags_update {m : MachineData} {d d' : DataMem} {k : Nat} (h : FlagsOk d m)
    (hz : d'.get? (flag m k) = some 0 ∨ d'.get? (flag m k) = some 1)
    (he : ∀ j < 64, j ≠ k → d'.get? (flag m j) = d.get? (flag m j)) : FlagsOk d' m := by
  intro j hj
  by_cases h' : j = k
  · subst j; exact hz
  · rw [he j hj h']; exact h j hj

theorem flag_cases {m : MachineData} {d : DataMem} {k : Nat} (hk : k < 64) (hf : FlagsOk d m) :
    (d.get? (flag m k) = some 0 ∧ pendOf d m k = none) ∨
    (d.get? (flag m k) = some 1 ∧ pendOf d m k = some (ewOf d (pending m k))) := by
  rcases hf k hk with h | h
  · exact .inl ⟨h, by rw [pendOf, h]; simp⟩
  · exact .inr ⟨h, by rw [pendOf, h, ite_eq_left ⟨hk, rfl⟩]⟩

end
end NativeRustcVmX64.Arrays.MleFrame
