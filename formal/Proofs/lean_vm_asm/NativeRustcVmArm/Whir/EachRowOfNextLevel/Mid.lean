module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Basic

/-! Lift local scratch or one closure-output write to the whole iterator's frame. The low
argument words and the saved registers are on opposite sides of its local scratch. -/

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeVm.Model
open NativeRustcVm (Region EWAt WordAt InAny)

@[expose] public section

abbrev Temp (m : MachineData) := InRange (loc m 40) 2104
abbrev StackOnly (m : MachineData) := InRange (stackBelow m N) N

def TmpWrites (s : SState) : Prop := ∀ w ∈ s.mem, w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 2144
instance (s : SState) : Decidable (TmpWrites s) := by unfold TmpWrites; infer_instance

end

public section

variable {m0 d d' : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW}

theorem slotBound : ∀ p ∈ keptSlots, p.1 + 8 ≤ F := by native_decide

theorem noFree {r : XReg} (hr : calleeSaved r = true) : r ∈ keptSlots.map (·.2) := by
  classical
  by_contra hn
  have hf : freeRegs keptSlots = [] := by native_decide
  simpa only [hf, List.not_mem_nil] using mem_freeRegs hr hn

theorem notSlotTemp {p : Nat × XReg} (hp : p ∈ keptSlots) {i : Nat} (hi : i < 8) :
    ¬ Temp m0 (loc m0 (p.1 + i)) := by
  have h : ∀ p ∈ keptSlots, p.1 + 8 ≤ 40 ∨ 2144 ≤ p.1 := by native_decide
  have hb := slotBound p hp
  have h' := h p hp
  change ¬ NativeRustcVm.InRange (loc m0 40) 2104 (loc m0 (p.1 + i))
  rw [inRange_off_iff (by have : F = 2240 := rfl; omega) (by native_decide)]
  omega

theorem tempAddr (hs : StackOk m0 N) {p : BitVec 64} {o n : Nat} (ho : 40 ≤ o) (hf : o + n ≤ 2144)
    (hp : InRange (loc m0 o) n p) : Temp m0 p := by
  have hn := frame_nw hs
  have hn' : (fb m0).toNat + 2240 ≤ 2 ^ 64 := hn
  have h1 : (loc m0 40).toNat = (fb m0).toNat + 40 := toNat_off (by omega)
  have h2 : (loc m0 o).toNat = (fb m0).toNat + o := toNat_off (by omega)
  exact NativeRustcVmArm.Transcript.inRange_sub (by rw [h1]; omega)
    (by rw [h1, h2]; omega) (by rw [h1, h2]; omega) hp

theorem tempStack (hs : StackOk m0 N) {p : BitVec 64} (h : Temp m0 p) : StackOnly m0 p :=
  inRange_frame_sub hs frame_le (o := 40) (n := 2104) (by native_decide) h

/-- The subcall may write the temporary frame regions and its own stack. In particular this
handles `fold_row`, which writes both the lanes and its result. -/
theorem callTemps (hs : StackOk m0 N) (f : FR m0 d) {rs : List Region} {s : Nat} (hle : F + s ≤ N)
    (ht : ∀ r ∈ rs, ∀ p, InRange r.addr r.size p → Temp m0 p)
    (hso : ChangesIn d d' s rs) (hsv : Saved d d') :
    FR m0 d' ∧ SameOutside d.dmem d'.dmem (StackOnly m0) := by
  have hs' := hs.2.1
  have hm : ∀ p, (InAny rs p ∨ InRange (stackBelow d s) s p) → StackOnly m0 p := by
    rintro p (⟨r, hr, hp⟩ | hp)
    · exact tempStack hs (ht r hr _ hp)
    · exact inRange_stack_sub hp f.sp hle hs'
  refine ⟨f.change hso (fun p h ↦ .inr (hm p h)) (fun p hp i hi h ↦ ?_)
    (fun r hr _ ↦ hsv.1 r hr) hsv.2.1 hsv.2.2, NativeRustcVm.SameOutside.mono hso hm⟩
  rcases h with ⟨r, hr, hq⟩ | hq
  · apply notSlotTemp (m0 := m0) hp hi
    apply ht r hr
    change InRange r.addr r.size (off (fb m0) (p.1 + i))
    rw [← off_add]
    exact hq
  · unfold stackBelow at hq
    rw [f.sp, addr_add] at hq
    have := m0.regs.SP.toNat_lt
    exact not_inRange_below (by have := slotBound p hp; have : F = 2240 := rfl; omega) hq

theorem callTemp (hs : StackOk m0 N) (f : FR m0 d) {o n s : Nat} (hle : F + s ≤ N)
    (ho : 40 ≤ o) (hn : o + n ≤ 2144) (hso : ChangesIn d d' s [⟨loc m0 o, n⟩])
    (hsv : Saved d d') : FR m0 d' ∧ SameOutside d.dmem d'.dmem (StackOnly m0) :=
  callTemps hs f hle (fun r hr _ hp ↦ by
    simp only [List.mem_singleton] at hr; subst r; exact tempAddr hs ho hn hp) hso hsv

/-- Preserve both accumulator words across changes confined to the iterator's stack. -/
theorem Acc.keepStack (h : Ctx a q rows m0) {b w : EW} (acc : Acc m0 d b w)
    (hs : SameOutside d.dmem d'.dmem (StackOnly m0)) : Acc m0 d' b w := by
  have hn := stack_noWrap h.stk
  exact ⟨NativeRustcVmArm.Transcript.ewAt_frame acc.batAt h.bin.1.2 hs (fun _ hx hy ↦
    NativeRustcVm.Transcript.not_inRange_of_apart h.bin.2 h.bin.1.2 hn hy hx),
    NativeRustcVmArm.Transcript.ewAt_frame acc.powAt h.win.1.2 hs (fun _ hx hy ↦
      NativeRustcVm.Transcript.not_inRange_of_apart h.win.2 h.win.1.2 hn hy hx)⟩

variable [Labels]

theorem blockTemps (hs : StackOk m0 N) (f : FR m0 d) {rs : List (BitVec 64 × Nat)} {S₀ S₁ : SState}
    (hf : (envAt m0 d rs).WF) (h0 : Match (envAt m0 d rs) S₀ d) (h1 : Match (envAt m0 d rs) S₁ d')
    (hsp : S₁.sp = S₀.sp) (hw : TmpWrites S₁) : FR m0 d' ∧ SameOutside d.dmem d'.dmem (StackOnly m0) := by
  have hs' : SameOutside d.dmem d'.dmem (Temp m0) := by
    intro p hp
    refine h1.get?_mem0 hf fun ⟨w, hw', b, n, hb, hlo, hhi⟩ ↦ hp ?_
    obtain ⟨hr, h40, h2144⟩ := hw w hw'
    rw [hr] at hb
    have hb' : (envAt m0 d rs).regions[0]? = some (fb m0, F) := rfl
    rw [hb'] at hb
    cases hb
    have hn := frame_nw hs
    have h40b : (loc m0 40).toNat = (fb m0).toNat + 40 := toNat_off (by
      change (fb m0).toNat + 2240 ≤ 2 ^ 64 at hn; omega)
    change InRange (loc m0 40) 2104 p
    rw [Sym.inRange_iff (by change (fb m0).toNat + 2240 ≤ 2 ^ 64 at hn; rw [h40b]; omega), h40b]
    omega
  exact ⟨f.change hs' (fun _ h ↦ .inr (tempStack hs h))
    (fun p hp i hi ↦ by rw [off_add]; exact notSlotTemp hp hi)
    (fun r hr hn ↦ absurd (noFree hr) hn) (Match.sp_eq h0 h1 hsp) (h1.kept hf),
    NativeRustcVm.SameOutside.mono hs' (fun _ ↦ tempStack hs)⟩

theorem blockOutput (hs : StackOk m0 N) (f : FR m0 d) {z : BitVec 64} {S₀ S₁ : SState}
    (hin : WhirIn m0 z 24 N) (hout : (⟨z, 24⟩ : Region) ∈ outs m0)
    (hwf : (envAt m0 d [(z, 24)]).WF)
    (h0 : Match (envAt m0 d [(z, 24)]) S₀ d) (h1 : Match (envAt m0 d [(z, 24)]) S₁ d')
    (hsp : S₁.sp = S₀.sp) (hw : ∀ w ∈ S₁.mem, w.r = 1 ∧ w.off + w.n ≤ 24) :
    FR m0 d' ∧ SameOutside d.dmem d'.dmem (InRange z 24) := by
  have hso := same_region h1 hwf (r := 1) (b := z) (sz := 24) rfl hw
  refine ⟨f.change hso (fun p hp ↦ .inl ⟨_, hout, hp⟩) (fun p hp i hi hz ↦ ?_)
    (fun r hr hn ↦ absurd (noFree hr) hn) (Match.sp_eq h0 h1 hsp) (h1.kept hwf), hso⟩
  have hn := slotBound p hp
  apply NativeRustcVm.Transcript.not_inRange_of_apart (frameApart hs hin.2) hin.1.2 (frame_nw hs) hz
  rw [off_add]
  exact inRange_off_self (by omega) (by native_decide)

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
