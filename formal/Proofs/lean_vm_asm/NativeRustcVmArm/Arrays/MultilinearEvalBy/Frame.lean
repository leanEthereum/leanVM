module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Whir.MathFrame
public import NativeRustcVm.Arrays.Mle
public meta import NativeRustcVmArm.Spec.Field
public meta import NativeRustcVmArm.Whir.MathFrame

/-! The cubic evaluator's frame and its five unrolled pending slots. -/

namespace NativeRustcVmArm.Arrays.MleFrame

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVm (EWAt ewOf ewsOf)
open NativeRustcVmArm.Whir (Frame freeRegs keepsRegs)

set_option linter.concreteInstances false

@[expose] public section

abbrev F : Nat := 1728
abbrev N : Nat := mleStack
abbrev loc (a : BitVec 64) (o : Nat) : BitVec 64 := a + BitVec.ofNat 64 o
abbrev fb (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec - BitVec.ofNat 64 F
abbrev out (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
abbrev point (m : MachineData) : List EW := ewsOf m.dmem m.regs.X4.toBitVec m.regs.X5.toNat
abbrev entries (m : MachineData) : List EW := ewsOf m.dmem m.regs.X2.toBitVec m.regs.X3.toNat
abbrev pendingAt (j : Nat) : Nat := 24 + 24 * j
abbrev flagAt (j : Nat) : Nat := 1580 - 4 * j
abbrev tmpA : Nat := 1584
abbrev tmpB : Nat := 1608

def slots : List (Nat × XReg) :=
  [(1632, .X29), (1640, .X30), (1648, .X28), (1656, .X27), (1664, .X26), (1672, .X25),
    (1680, .X24), (1688, .X23), (1696, .X22), (1704, .X21), (1712, .X20), (1720, .X19)]

abbrev Body (m st : MachineData) : Prop := Frame m F N slots [⟨out m, 24⟩] st

def pending (m st : MachineData) (j : Nat) : Option EW :=
  if j < 5 ∧ st.dmem.get? (loc (fb m) (flagAt j)) = some 1 then
    some (ewOf st.dmem (loc (fb m) (pendingAt j)))
  else none

def Flags (m st : MachineData) : Prop :=
  ∀ j < 5, st.dmem.get? (loc (fb m) (flagAt j)) = some 0 ∨
    st.dmem.get? (loc (fb m) (flagAt j)) = some 1

end

public section

variable {m st t : MachineData}

theorem noFree : freeRegs slots = [] := by native_decide

theorem slots_bounds : ∀ q ∈ slots, 1632 ≤ q.1 ∧ q.1 + 8 ≤ F := by native_decide

theorem frameRead (h : StackOk m N) : Readable m (fb m) F :=
  ⟨(Arrays.frame_ok h (by decide : F ≤ N)).1, (Arrays.frame_ok h (by decide : F ≤ N)).2.1⟩

theorem frameArg (hS : StackOk m N) (hb : Body m st) {o : Nat} (ho : o + 24 ≤ F) :
    Readable st (loc (fb m) o) 24 ∧ OffStack st (loc (fb m) o) 24 ewMulStack := by
  have hw := frameRead hS
  have hN := hS.2.1
  have hF : F ≤ N := by native_decide
  have hsize : F + ewMulStack ≤ N := by native_decide
  have he := (Arrays.frame_ok hS hF).2.2
  refine ⟨hb.readable (Whir.Readable.sub hw ho), ?_⟩
  have hsp := Whir.toNat_sp_sub hb.sp (show F ≤ m.regs.SP.toNat by omega)
  unfold OffStack Apart
  apply Or.inr
  rw [Whir.toNat_stackBelow (show ewMulStack ≤ st.regs.SP.toNat by omega), hsp]
  rw [Arrays.toNat_add_ofNat' (by rw [he]; have := m.regs.SP.toNat_lt; omega), he]
  change m.regs.SP.toNat - F - ewMulStack + ewMulStack ≤ m.regs.SP.toNat - F + o
  omega

theorem sameOut (hb : Body m st) : Changes m st N (out m) 24 :=
  fun p hp ↦ hb.same p fun h ↦ hp (h.elim (fun ⟨r, hr, h⟩ ↦ by
    simp only [List.mem_singleton] at hr; subst r; exact .inl h) .inr)


theorem blockFrame [Labels] (hS : StackOk m N) (hb : Body m st)
    {rs : List (BitVec 64 × Nat)} {S₀ S₁ : SState}
    (hm₀ : Match (Env.ofMachine st ((fb m, F) :: rs)) S₀ st)
    (hm : Match (Env.ofMachine st ((fb m, F) :: rs)) S₁ t)
    (hwf : (Env.ofMachine st ((fb m, F) :: rs)).WF)
    (hsp : S₁.sp = S₀.sp) (hw : ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ 1632) :
    Body m t := by
  refine hb.of_block hm₀ hm hwf rfl (by simp [keepsRegs, noFree, hsp]) (r := 0) rfl
    (by decide : 1632 ≤ F) hw (fun p hp ↦ .inr ?_) (fun q hq i hi ↦ ?_)
  · apply Whir.inRange_frame_sub hS (by decide : F ≤ N) (o := 0) (by decide : 0 + 1632 ≤ F)
    simpa using hp
  · have hb := slots_bounds q hq
    have he := Whir.not_inRange_slot hS (by decide : F ≤ N) (o := 0) (n := 1632)
      (by decide : 0 + 1632 ≤ F) hb.2 hi (.inl (by omega))
    simpa using he

theorem blockOut [Labels] (hS : StackOk m N) (hb : Body m st)
    (ho : OffStack m (out m) 24 N) (hor : Readable m (out m) 24)
    {S₀ S₁ : SState} {rs : List (BitVec 64 × Nat)}
    (hm₀ : Match (Env.ofMachine st ((fb m, F) :: (out m, 24) :: rs)) S₀ st)
    (hm : Match (Env.ofMachine st ((fb m, F) :: (out m, 24) :: rs)) S₁ t)
    (hwf : (Env.ofMachine st ((fb m, F) :: (out m, 24) :: rs)).WF)
    (hsp : S₁.sp = S₀.sp) (hw : ∀ w ∈ S₁.mem, w.r = 1 ∧ w.off + w.n ≤ 24) :
    Body m t := by
  refine hb.of_block hm₀ hm hwf rfl (by simp [keepsRegs, noFree, hsp]) (r := 1) rfl (by native_decide) hw
    (fun p hp ↦ .inl ⟨⟨out m, 24⟩, by simp, hp⟩) (fun q hq i hi ↦ ?_)
  have hq' := slots_bounds q hq
  rw [NativeRustcVm.addr_add]
  exact Arrays.not_inRange_of_apart
    (Whir.apart_frame ho (by decide : F ≤ N) hS.2.1).symm (frameRead hS).2 hor.2 (by omega)

theorem keepFrame [Labels] (hb : Body m st) {env : Env} {S₀ S₁ : SState}
    (hm₀ : Match env S₀ st) (hm : Match env S₁ t) (hwf : env.WF) (hd : st.dmem = env.mem0)
    (hsp : S₁.sp = S₀.sp) (hmem : S₁.mem = []) : Body m t :=
  hb.of_regs hm₀ hm hwf hd (by simp [keepsRegs, noFree, hsp]) hmem

theorem wf2 {a b : BitVec 64} {n n' : Nat} (ha : Readable st a n) (hb : Readable st b n')
    (hab : Apart a n b n') : (Env.ofMachine st [(a, n), (b, n')]).WF :=
  Env.wf_of ⟨ha, hb, trivial⟩ (List.pairwise_pair.mpr hab)

theorem wf3 {a b c : BitVec 64} {n n' n'' : Nat} (ha : Readable st a n) (hb : Readable st b n')
    (hc : Readable st c n'') (hab : Apart a n b n') (hac : Apart a n c n'')
    (hbc : Apart b n' c n'') : (Env.ofMachine st [(a, n), (b, n'), (c, n'')]).WF :=
  Env.wf_of ⟨ha, hb, hc, trivial⟩ (List.pairwise_cons.mpr ⟨by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hab
    · rcases List.mem_singleton.mp hp with rfl
      exact hac, List.pairwise_pair.mpr hbc⟩)

theorem frameApart (hS : StackOk m N) {a : BitVec 64} {n : Nat} (ha : OffStack m a n N) :
    Apart (fb m) F a n := (Whir.apart_frame ha (by decide : F ≤ N) hS.2.1).symm

theorem frameAlign (hS : StackOk m N) : (fb m).toNat % 16 = 0 :=
  Arrays.frame_aligned hS (by decide : F ≤ N) rfl

theorem frameByte [Labels] {rs : List (BitVec 64 × Nat)} {S : SState} {j : Nat}
    (hm : Match (Env.ofMachine st ((fb m, F) :: rs)) S t)
    (hwf : (Env.ofMachine st ((fb m, F) :: rs)).WF) (hj : j < F)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ (j < w.off ∨ w.off + w.n ≤ j)) :
    t.dmem.get? (loc (fb m) j) = st.dmem.get? (loc (fb m) j) := by
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw', b, sz, hb, h1, h2⟩
  obtain ⟨hr, hne⟩ := hw w hw'
  rw [hr] at hb
  change some (fb m, F) = some (b, sz) at hb
  cases hb
  have hn := hwf.noWrap 0 (fb m) F rfl
  have e : (loc (fb m) j).toNat = (fb m).toNat + j := Arrays.toNat_add_ofNat' (by omega)
  rw [e] at h1 h2
  omega

theorem outKeepsFrame [Labels] {rs : List (BitVec 64 × Nat)} {S : SState} {j : Nat}
    (hS : StackOk m N) (ha : OffStack m (out m) 24 N)
    (hm : Match (Env.ofMachine st ((fb m, F) :: (out m, 24) :: rs)) S t)
    (hwf : (Env.ofMachine st ((fb m, F) :: (out m, 24) :: rs)).WF) (hj : j < F)
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) :
    t.dmem.get? (loc (fb m) j) = st.dmem.get? (loc (fb m) j) :=
  Whir.same_region hm hwf (r := 1) rfl hw _ (Arrays.not_inRange_of_apart
    (frameApart hS ha) (hwf.noWrap 0 _ _ rfl) (hwf.noWrap 1 _ _ rfl) hj)

theorem writeEW [Labels] {env : Env} {S : SState} {r o n : Nat} {a : BitVec 64}
    {x : EW} {s₀ s₁ s₂ : Sym}
    (hm : Match env S t) (ha : env.regions[r]? = some (a, n)) (ho : o + 24 ≤ n)
    (f₀ : ∀ i < 8, findWrite r (o + i) S.mem = some (s₀, i))
    (f₁ : ∀ i < 8, findWrite r (o + 8 + i) S.mem = some (s₁, i))
    (f₂ : ∀ i < 8, findWrite r (o + 16 + i) S.mem = some (s₂, i))
    (h₀ : s₀.eval env = x.c0.toBitVec) (h₁ : s₁.eval env = x.c1.toBitVec)
    (h₂ : s₂.eval env = x.c2.toBitVec) : EWAt t.dmem (loc a o) x := by
  have hw0 := Whir.Match.wordAt_write hm ha (by omega) f₀
  have hw1 := Whir.Match.wordAt_write hm ha (by omega) f₁
  have hw2 := Whir.Match.wordAt_write hm ha (by omega) f₂
  rw [h₀, UInt64.ofBitVec_toBitVec] at hw0
  rw [h₁, UInt64.ofBitVec_toBitVec] at hw1
  rw [h₂, UInt64.ofBitVec_toBitVec] at hw2
  refine NativeRustcVm.ewAt_iff.mpr ⟨hw0, ?_, ?_⟩ <;> rw [NativeRustcVm.addr_add]
  · exact hw1
  · exact hw2

theorem loadEW [Labels] {env : Env} {r o : Nat} {v : EW}
    (h : EWAt env.mem0 (loc (env.base r) o) v) :
    env.load r o 8 = v.c0.toBitVec ∧ env.load r (o + 8) 8 = v.c1.toBitVec ∧
      env.load r (o + 16) 8 = v.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add] at h1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add] at h2
  exact ⟨Whir.load_word h0, Whir.load_word h1, Whir.load_word h2⟩

theorem byteWrite [Labels] {env : Env} {S : SState} {r o n : Nat} {a : BitVec 64} {v : Nat}
    (hm : Match env S t) (ha : env.regions[r]? = some (a, n)) (ho : o < n)
    (hv : v < 256) (hw : findWrite r o S.mem = some (.lit v, 0)) :
    t.dmem.get? (loc a o) = some (UInt8.ofNat v) := by
  rw [hm.mem r a n ha o ho]
  simp [memByte, hw, Sym.eval, byteOf]
  rw [Nat.mod_eq_of_lt (show v < 18446744073709551616 by omega)]

theorem callFrame (hS : StackOk m N) (hb : Body m st) {o : Nat} (ho : o + 24 ≤ 1632)
    (h0 : st.regs.X0.toBitVec = loc (fb m) o) (hp : EWMulPost st t) : Body m t := by
  apply hb.call_out hS (by decide : F + ewMulStack ≤ N) (o := o) (n := 24)
    (Nat.le_trans ho (by decide : 1632 ≤ F))
    (fun q hq ↦ have h := slots_bounds q hq; ⟨by omega, h.2⟩) _ hp.2.2
  intro p h
  apply hp.2.1 p
  rw [h0]
  exact fun hp ↦ h (hp.elim (fun hp ↦ .inl ⟨⟨_, _⟩, by simp, hp⟩) .inr)

theorem callByte (hb : Body m st) {o j : Nat} (ho : o + 24 ≤ F) (hj : j < F)
    (h0 : st.regs.X0.toBitVec = loc (fb m) o) (hp : EWMulPost st t)
    (hap : j < o ∨ o + 24 ≤ j) (hS : StackOk m N) :
    t.dmem.get? (loc (fb m) j) = st.dmem.get? (loc (fb m) j) := by
  apply hp.2.1
  rintro (h | h)
  · rw [h0] at h
    have hn := (frameRead hS).2
    have hn' := NativeRustcVm.NoWrap.sub hn ho
    unfold NativeRustcArm.NoWrap at hn
    rw [Sym.inRange_iff hn', Arrays.toNat_add_ofNat' (by omega), Arrays.toNat_add_ofNat' (by omega)] at h
    omega
  · unfold stackBelow at h
    rw [hb.sp] at h
    exact Arrays.not_inRange_below (by change j < 1728 at hj; change 592 + j < 2 ^ 64; omega) h

theorem pendCongr (h : ∀ j < 5,
    t.dmem.get? (loc (fb m) (flagAt j)) = st.dmem.get? (loc (fb m) (flagAt j)) ∧
    ∀ q < 24, t.dmem.get? (loc (fb m) (pendingAt j + q)) =
      st.dmem.get? (loc (fb m) (pendingAt j + q))) : pending m t = pending m st := by
  funext j
  by_cases hj : j < 5
  · unfold pending
    rw [(h j hj).1, NativeRustcVm.ewOf_congr (d := st.dmem) fun q hq ↦ by
      rw [NativeRustcVm.addr_add]; exact (h j hj).2 q hq]
  · simp [pending, hj]

theorem flagCongr (h : Flags m st) (he : ∀ j < 5,
    t.dmem.get? (loc (fb m) (flagAt j)) = st.dmem.get? (loc (fb m) (flagAt j))) : Flags m t :=
  fun j hj ↦ he j hj ▸ h j hj

theorem pendEmpty (h : ∀ j < 5, st.dmem.get? (loc (fb m) (flagAt j)) = some 0) :
    pending m st = fun _ ↦ none := by
  funext j
  by_cases hj : j < 5
  · unfold pending
    rw [h j hj]
    simp
  · simp [pending, hj]

end

end NativeRustcVmArm.Arrays.MleFrame
