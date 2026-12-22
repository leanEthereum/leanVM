module

public import NativeRustcVmX64.Whir.WhirLevels.Basic
public import NativeRustcVmX64.Got
public import NativeRustcVmX64.Bus.GkrCommon

/-!
# `whir_levels`: blocks, calls, conditions (x86-64)

Body blocks and callees preserve the saved registers, argument spill words and proof.
The fold call uses frame offset 32; the two level calls additionally push three argument words.
-/

namespace NativeRustcVmX64.Whir.Levels.WL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck

public section

theorem apart_sub {a b : BitVec 64} {n m o k : Nat} (h : NativeRustcVm.Apart a n b m)
    (hnw : NativeRustcVm.NoWrap a n) (hk : o + k ≤ n) :
    NativeRustcVm.Apart (a + BitVec.ofNat 64 o) k b m := by
  unfold NativeRustcVm.NoWrap at hnw
  have := NativeRustcVm.toNat_add_ofNat_le (a := a) (i := o) (by omega)
  unfold NativeRustcVm.Apart at h ⊢
  omega

theorem noWrap_sub {a : BitVec 64} {n o k : Nat} (hnw : NativeRustcVm.NoWrap a n)
    (hk : o + k ≤ n) : NativeRustcVm.NoWrap (a + BitVec.ofNat 64 o) k :=
  NativeRustcVm.NoWrap.sub hnw hk

theorem whirIn_sub {m : MachineData} {x : BitVec 64} {n N o k : Nat} (h : WhirIn m x n N)
    (hk : o + k ≤ n) : WhirIn m (x + BitVec.ofNat 64 o) k N :=
  ⟨⟨fun i hi ↦ by rw [NativeRustcVm.addr_add_add]; exact h.1.1 _ (by omega),
    noWrap_sub h.1.2 hk⟩, apart_sub h.2 h.1.2 hk⟩

theorem outOk_sub [Labels] {m : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {x : BitVec 64}
    {n N o k : Nat} (h : OutOk m t a x n N) (hk : o + k ≤ n) :
    OutOk m t a (x + BitVec.ofNat 64 o) k N :=
  ⟨fun i hi ↦ by rw [NativeRustcVm.addr_add_add]; exact h.1 _ (by omega), noWrap_sub h.2.1 hk,
    apart_sub h.2.2.1 h.2.1 hk, apart_sub h.2.2.2.1 h.2.1 hk, apart_sub h.2.2.2.2.1 h.2.1 hk,
    apart_sub h.2.2.2.2.2 h.2.1 hk⟩

theorem whirOut_sub [Labels] {m : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {x : BitVec 64}
    {n N o k : Nat} (h : WhirOut m t a x n N) (hk : o + k ≤ n) :
    WhirOut m t a (x + BitVec.ofNat 64 o) k N :=
  ⟨outOk_sub h.1 hk, fun t' ↦ apart_sub (h.2 t') h.1.2.1 hk⟩

theorem level_le {len k : Nat} (hk : k < len) : levelBytes * k + levelBytes ≤ levelBytes * len := by
  have := Nat.mul_le_mul_left levelBytes (show k + 1 ≤ len by omega)
  rw [Nat.mul_succ] at this
  exact this

/-! ## Conditions -/

section
variable [Labels] (env : Env)

theorem c1_eval (h : env.regs .rbp ≠ 0) : c1.eval env = false := by
  simp only [c1, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self]
  simpa using h

theorem c3_eval : c3.eval env = decide ((env.regs .rax).toNat % 256 = 0) := by
  simp only [c3, SBool.eval, Sym.eval]
  exact testAl_eq _

theorem c6_eval : c6.eval env = !decide ((env.regs .rax).toNat % 256 = 0) := by
  change (! (c3.eval env)) = _
  rw [c3_eval]

theorem c4_eval {k n : Nat} (hk : k < n) (hn : n < 2 ^ 32)
    (h13 : env.regs .rbx = BitVec.ofNat 64 k - 1#64)
    (h48 : env.load 0 80 8 = 1#64 - BitVec.ofNat 64 n) :
    c4.eval env = decide (k + 1 = n) := by
  simp only [c4, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h13, h48]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
    show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  constructor <;> intro h <;> omega

theorem vMu_eval {x y : BitVec 64} (hx : env.load 0 88 8 = x) (hy : env.load 1 24 8 = y)
    (h : y.toNat ≤ x.toNat) :
    (vMu.eval env).toNat = x.toNat - y.toNat := by
  simp only [vMu, Sym.eval, BinOp.apply, low_W64, ext_W64, hx, hy]
  exact BitVec.toNat_sub_of_le (by exact h)

end

theorem Words.keep {m : MachineData} {n : Nat} {d d' : MachineData} (w : Words m n d)
    (h : ∀ j, 40 ≤ j → j < 152 → d'.dmem.get? (off (fa m) j) = d.dmem.get? (off (fa m) j)) :
    Words m n d' := by
  have hw {o : Nat} {u : UInt64} (ho : 40 ≤ o) (he : o + 8 ≤ 152)
      (hw : NativeRustcVm.WordAt d.dmem (off (fa m) o) u) :
      NativeRustcVm.WordAt d'.dmem (off (fa m) o) u :=
    bytesAt_congr hw fun i hi ↦ by
      rw [NativeRustcVm.length_wordBytes] at hi
      rw [off_add]
      exact h _ (by omega) (by omega)
  exact ⟨hw (by native_decide) (by native_decide) w.wt, hw (by native_decide) (by native_decide) w.wi,
    hw (by native_decide) (by native_decide) w.wb, hw (by native_decide) (by native_decide) w.wl,
    hw (by native_decide) (by native_decide) w.wn, hw (by native_decide) (by native_decide) w.wm⟩


section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {o : Nat}

namespace Ctx

variable (c : Ctx a s0 levels ba b claim m0 rate)
include c

/-- Stack and output writes leave both loader slots unchanged. -/
theorem got_bytes {d : MachineData} (hs : Sm m0 d) :
    ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  have hg := c.got.areas (areas' := [(tA m0, tstateBytes), (pA m0, whirBytes)])
    (by intro ar har; simp only [List.mem_cons, List.not_mem_nil, or_false] at har
        rcases har with rfl | rfl <;> simp)
  apply NativeRustcVmX64.GotAt.unchanged_vm hg c.stack
  · intro ar har
    simp only [List.mem_cons, List.not_mem_nil, or_false] at har
    rcases har with rfl | rfl
    · exact c.ts0.footprint.1.2
    · exact c.pout.1.2.1
  · intro q hq
    apply hs q
    rintro (hst | hp | ht)
    · exact hq (.inl hst)
    · exact hq (.inr ⟨(pA m0, whirBytes), by simp, hp⟩)
    · exact hq (.inr ⟨(tA m0, tstateBytes), by simp, ht⟩)

/-- Callees use contained stack and input/output areas. -/
theorem got_call {d : MachineData} {F N : Nat} (hat : At m0 F d) (hs : Sm m0 d)
    (hle : F + N ≤ whirLevelsStack) {areas : List (BitVec 64 × Nat)}
    {symbols : List Label} (hlabels : symbols.Sublist ["memcpy", "memset"])
    (hcover : ∀ ar ∈ areas, ∃ b ∈ (stackBelow m0 whirLevelsStack, whirLevelsStack + 8) ::
      ([(tA m0, tstateBytes), (a.addr, a.size), (pA m0, whirBytes),
        (lvA m0, levelBytes * levels.length), (rspOf m0 + 8#64, 8)] ++ rodataAreas),
      b.1.toNat ≤ ar.1.toNat ∧ ar.1.toNat + ar.2 ≤ b.1.toNat + b.2) :
    GotAt d N areas symbols := by
  have hsb : stackBelow d N = stackBelow m0 (F + N) :=
    stackBelow_callee hat.sp (by have := c.hN; omega)
  have hd := stackBelow_toNat (m := m0) (n := F + N) (by have := c.hN; omega)
  apply NativeRustcVmX64.GotAt.callee (c.got.symbols hlabels)
    (fun l hl i hi ↦ c.got_bytes hs l (hlabels.subset hl) i hi) _ _ hcover <;>
    rw [hsb, hd, c.stk_toNat] <;> have := c.hN <;> omega

/-- A local argument word is protected by the caller's stack separation. -/
theorem got_loc {areas : List (BitVec 64 × Nat)} {j n : Nat} (hjn : j + n ≤ 152) :
    ∃ b ∈ (stackBelow m0 whirLevelsStack, whirLevelsStack + 8) :: areas,
      b.1.toNat ≤ (off (fa m0) j).toNat ∧
        (off (fa m0) j).toNat + n ≤ b.1.toNat + b.2 := by
  have hj : (fa m0).toNat + j < 2 ^ 64 := by
    rw [c.fa_toNat]
    have := c.hN
    have := frame_le
    have := c.sp16
    omega
  refine ⟨(stackBelow m0 whirLevelsStack, whirLevelsStack + 8), by simp, ?_, ?_⟩ <;>
    rw [toNat_off hj, c.fa_toNat, c.stk_toNat] <;>
    have := c.hN <;> have := frame_le <;> omega


/-- The frame's region below offset `hi ≤ 144` is in the stack. -/
theorem frame_stack {hi : Nat} (hhi : hi ≤ 144) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fa m0) hi q) :
    NativeRustcVm.InRange (stackBelow m0 whirLevelsStack) whirLevelsStack q :=
  c.sctx.inRange_frame (inRange_mono hq hhi)

/-- The frame's region misses the `TState`, its area and the state. -/
theorem frame_not {hi : Nat} (hhi : hi ≤ 144) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fa m0) hi q) :
    ¬NativeRustcVm.InRange (tA m0) tstateBytes q ∧ ¬NativeRustcVm.InRange a.addr a.size q ∧
      ¬NativeRustcVm.InRange (pA m0) whirBytes q :=
  ⟨(c.sctx.stack_not_t (c.frame_stack hhi hq)).1, (c.sctx.stack_not_t (c.frame_stack hhi hq)).2,
    fun hp ↦ c.outs_not_frame (Or.inl hp) (inRange_mono hq (by omega))⟩

/-- The frame's environment is well formed with regions `rest` apart from the frame. -/
theorem wf {d : MachineData} (hk : Kept m0.dmem d.dmem) {rest : List (BitVec 64 × Nat)}
    {ret : BitVec 64}
    (hrest : ∀ x ∈ rest, NativeRustcVm.Mapped d.dmem x.1 x.2 ∧ NativeRustcVm.NoWrap x.1 x.2)
    (hap : ((fa m0, 152) :: rest).Pairwise fun x y ↦ NativeRustcVm.Apart x.1 x.2 y.1 y.2) :
    (frameEnv m0 d 144 rest (fun _ ↦ 0) ret).WF :=
  frame_wf (c.frame_ok hk) hrest hap

/-- **A body block** keeps the frame; it writes the frame below offset `hi`. -/
theorem blk {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {o' : Nat} (hf : Fr m0 o d) (hwf : (frameEnv m0 d 144 rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 144 rest (fun _ ↦ 0) ret) S d')
    (hmid : MidOk 144 o' slots S = true) {hi : Nat} (hhi : hi ≤ 144)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ hi) :
    Fr m0 o' d' ∧ NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fa m0) hi) := by
  have hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fa m0) hi) :=
    sameOutside_low hwf hm (r := 0) rfl (by omega) hw
  refine ⟨⟨Frame.of_block hf.frame hwf hm hmid slots_le, NativeRustcVm.SameOutside.mono
    (hf.same.trans hs) fun q hq ↦ ?_⟩, hs⟩
  rcases hq with hq | hq
  · exact hq
  · exact Or.inl (c.frame_stack hhi hq)

/-- The `TState` across a change of the frame. -/
theorem ts_frame {d d' : MachineData} {hi : Nat} (hhi : hi ≤ 144) (hk : Kept d.dmem d'.dmem)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fa m0) hi)) {s : TState}
    (ht : TStateAt d.dmem (tA m0) a s) : TStateAt d'.dmem (tA m0) a s :=
  ht.frame hk (fun _ hq ↦ ⟨(c.frame_not hhi hq).1, (c.frame_not hhi hq).2.1⟩) hs

/-- The state's bytes across a change of the frame. -/
theorem same_frame {d d' : MachineData} {hi : Nat} (hhi : hi ≤ 144)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (fa m0) hi)) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem (pA m0) whirBytes :=
  NativeRustcVm.Layout.Same.of_sameOutside hs fun j hj hq ↦ (c.frame_not hhi hq).2.2
    (NativeRustcVm.inRange_add hj (by unfold whirBytes; omega))

/-- A call at `o` uses stack below `o`, so every frame byte at or above `o` is kept. -/
theorem call {d d' : MachineData} (hf : Fr m0 o d) (ho : o ≤ 40) {N' : Nat}
    (hle : 144 - o + N' ≤ whirLevelsStack) (hsv : Saved d d')
    (hrsp : rspOf d' = rspOf d + 8#64) {rs : List NativeRustcVm.Region}
    (hrs : ∀ q, NativeRustcVm.InAny rs q → outs m0 q) (hch : ChangesIn d d' N' rs) :
    Fr m0 (o + 8) d' ∧ ∀ j, o ≤ j → j < 152 →
      d'.dmem.get? (off (fa m0) j) = d.dmem.get? (off (fa m0) j) := by
  have hsp : rspOf d = stackBelow m0 (144 - o) := by
    rw [hf.frame.sp, NativeRustcVmX64.Bus.Gkr.off_fb c.stack frame_le (by omega)]
  have hat : At m0 (144 - o) d := ⟨hsp, hf.frame.kept, c.rc_keep hf.same⟩
  have sc := c.sctxF (F := 144 - o) (by omega)
  have hmiss : ∀ j, o ≤ j → j < 152 → ¬
      (NativeRustcVm.InAny rs (off (fa m0) j) ∨
        NativeRustcVm.InRange (stackBelow d N') N' (off (fa m0) j)) := by
    intro j hj he h
    have hfr := inRange_off_self (b := fa m0) he (by native_decide)
    rcases h with h | h
    · exact c.outs_not_frame (hrs _ h) (inRange_mono hfr (by omega))
    · have hcal := (sc.inRange_callee hat hle h).2
      apply hcal
      rw [inRange_iff' sc.noWrap_frame]
      change (stackBelow m0 (144 - o)).toNat ≤ (off (stackBelow m0 144) j).toNat ∧ _
      rw [NativeRustcVmX64.Bus.Gkr.fb_off_toNat (F := 144) c.stack frame_le he,
        stackBelow_toNat (n := 144 - o) (by have := c.hN; omega)]
      have := c.hN
      have := frame_le
      omega
  exact ⟨⟨NativeRustcVmX64.Bus.Gkr.Frame.call_at hf.frame hsv hrsp hch
      (fun p hp i hi ↦ hmiss _ (by have := slots_ge p hp; omega) (by have := slots_le p hp; omega))
      (fun j hj ↦ hmiss _ (by omega) (by omega)), (hf.same.trans hch).mono (by
        rintro q (hq | hq | hq)
        · exact hq
        · exact .inr (hrs q hq)
        · exact .inl (sc.inRange_callee hat hle hq).1)⟩,
    fun j hj he ↦ hch _ (hmiss j hj he)⟩

/-- The outgoing stack arguments occupy offsets 8 through 31. -/
theorem arg_area {d : MachineData} (hf : Fr m0 0 d) :
    ArgsOk d 3 ∧ NativeRustcVm.Apart (off (fa m0) 8) 24 (tA m0) tstateBytes ∧
      NativeRustcVm.Apart (off (fa m0) 8) 24 (pA m0) whirBytes := by
  have hs : rspOf d = fa m0 := by rw [hf.frame.sp, off_zero]
  have hm := (c.frame_ok hf.frame.kept).1
  have hn := c.sctx.noWrap_frame
  have ha := apart_sub (NativeRustcVm.Apart.symm
    (NativeRustcVm.Apart.mono_right c.wt.2.2.2.1.1
      (by rw [c.fa_toNat, c.stk_toNat]; have := c.hN; have := frame_le; omega)
      (by rw [c.fa_toNat, c.stk_toNat]; have := c.hN; have := frame_le; omega))) hn
    (show 8 + 24 ≤ 152 by native_decide)
  have hp := apart_sub (NativeRustcVm.Apart.symm
    (NativeRustcVm.Apart.mono_right c.pout.1.2.2.2.2.1
      (by rw [c.fa_toNat, c.stk_toNat]; have := c.hN; have := frame_le; omega)
      (by rw [c.fa_toNat, c.stk_toNat]; have := c.hN; have := frame_le; omega))) hn
    (show 8 + 24 ≤ 152 by native_decide)
  exact ⟨⟨by
    rw [hs]
    intro i hi
    change (d.dmem.get? (off (fa m0) 8 + BitVec.ofNat 64 i)).isSome = true
    rw [off_add]
    exact hm _ (by omega),
    by rw [hs, c.fa_toNat]; have := c.sp8; omega⟩, ha, hp⟩

theorem got_level_call {d : MachineData} (hf : Fr m0 0 d) {N : Nat}
    (hle : 144 + N ≤ whirLevelsStack) :
    GotAt d N ([(tA m0, tstateBytes), (a.addr, a.size), (pA m0, whirBytes),
      (off (fa m0) 8, 24)] ++ rodataAreas) ["memcpy", "memset"] := by
  apply c.got_call (c.at_call hf) hf.same hle (List.Sublist.refl _)
  intro ar har
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at har
  rcases har with (rfl | rfl | rfl | rfl) | har
  · exact ⟨_, by simp, le_rfl, le_rfl⟩
  · exact ⟨_, by simp, le_rfl, le_rfl⟩
  · exact ⟨_, by simp, le_rfl, le_rfl⟩
  · exact c.got_loc (by decide : 8 + 24 ≤ 152)
  · exact ⟨_, by simp [har], le_rfl, le_rfl⟩

end Ctx

end

end

end NativeRustcVmX64.Whir.Levels.WL
