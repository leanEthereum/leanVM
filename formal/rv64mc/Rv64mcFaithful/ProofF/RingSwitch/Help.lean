/-
  Rv64mcFaithful.ProofF.RingSwitch.Help

  What `ring_switch`'s parts share and the executor lacks on `HoldsTH`: a store's `noCodeAt` from the entry's
  `WindowsH` (`rv_symT`'s closer reads today's `Windows` by name) and the closing macro over it, the allocator
  in memory across writes and across the inlined `dealloc`, and the frame invariant the parts carry (`Kept`).

  ## Main results

  * `noCodeAt_of_windowsH`, `holesAt_congr`, `memNat_keep`, `memNat_word`, `allocAt_keep`
  * `dealloc_step`: the inlined `dealloc` on the ghost allocator
  * `Kept`, `saved_frame`, `slot_toNat`, `tr_keep`, `above_input`, `stackW_heapW`, `Offs`
  * `rs_nocode h`: a goal `noCodeAt M x n = true` from the entry's `h : WindowsH env top m`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Defs
import Rv64mc.Tactic.SymT
import Rv64mc.CoreH.Tactic

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff

/-- A store in a window hits no code, in a memory whose code map is the entry's. -/
theorem noCodeAt_of_windowsH {env : EnvH} {top : Word} {m M : MachineState} (hw : WindowsH env top m)
    (hc : M.code = m.code) {x : Word} {n : Nat} (hx : inWindow x n = true) (hn : 0 < n) :
    RiscvZkvm.Rv64.noCodeAt M x n = true := by
  simpa only [RiscvZkvm.Rv64.noCodeAt, hc] using hw.noCodeAt hx hn

/-! ## The allocator in memory, across writes elsewhere -/

/-- `HolesAt` reads `firstNext` and each hole's two header words only. -/
theorem holesAt_congr {mem mem' : Nat → Nat} {so no : Nat} :
    ∀ {f : Nat} {hs : List Hole}, HolesAt mem so no f hs → mem' f = mem f →
      (∀ h ∈ hs, mem' (h.addr + so) = mem (h.addr + so) ∧ mem' (h.addr + no) = mem (h.addr + no)) →
      HolesAt mem' so no f hs
  | _, [], h, hf, _ => by simp only [HolesAt] at h ⊢; rw [hf, h]
  | _, g :: t, h, hf, hk => by
    obtain ⟨ha, hs, ht⟩ := h
    have hg := hk g (by simp)
    refine ⟨by rw [hf, ha], by rw [hg.1, hs], holesAt_congr ht (by rw [hg.2]) fun x hx => hk x (by simp [hx])⟩

/-- `memNat` of a word kept by a frame, at an address outside the write set. -/
theorem memNat_keep {W : Word → Prop} {m m' : MachineState} (h : FrameW W m m') {x : Nat}
    (hw : ¬ W (BitVec.ofNat 64 x)) : memNat m' x = memNat m x := by
  unfold memNat; rw [h _ hw]

/-- `memNat` at a word's value. -/
theorem memNat_word {m : MachineState} {a : Word} {x : Nat} (h : a.toNat = x) : memNat m x = (m.getMem a).toNat := by
  subst h; unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The allocator in memory is kept by a write set missing its static and the heap.** -/
theorem allocAt_keep {env : EnvH} {W : Word → Prop} {m m' : MachineState} {h : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m h live) (hf : FrameW W m m') (hwin : env.alloc.top ≤ 0x78000000)
    (hW : ∀ a : Word, W a → ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top)) :
    AllocAt env.alloc m' h live := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6⟩ := hA
  have hF := env.alloc_fields
  have hok := env.alloc_ok
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hin : ∀ x, x < 2 ^ 64 → (env.alloc.heap ≤ x ∧ x < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ x ∧ x < env.alloc.top) → memNat m' x = memNat m x := fun x hx hr =>
    memNat_keep hf fun hw => by
      have := hW _ hw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
      omega
  obtain ⟨-, -, hfo, -, -, -, hsz, hnz, -⟩ := hF
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
      env.alloc.pendingOff, env.alloc.usedOff], memNat m' (env.alloc.heap + o) = memNat m (env.alloc.heap + o) :=
    fun o ho => hin _ (by have := hfo o ho; omega) (.inl (by have := hfo o ho; omega))
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [fo _ (by simp)]; exact h5
  · refine holesAt_congr h6 (fo _ (by simp)) fun g hgm => ?_
    have hk := hg.2.2.1.hole g hgm
    have hb := hg.1
    have ht := hg.2.1
    simp only [Hole.stop, minSize] at hk
    exact ⟨hin _ (by omega) (.inr (by omega)), hin _ (by omega) (.inr (by omega))⟩

/-- **One free, inlined**: `deallocate`'s headers for the model's step, the statics kept, then `used` lowered by the
block's size: the allocator in memory without the block, a `PostRel` at drift `0`. -/
theorem dealloc_step {env : EnvH} {M M1 : MachineState} {h : LHeap} {live own : List Hole} {b : Hole} {τ : Nat}
    {l' : HoleList} {a v : Word} (hA : AllocAt env.alloc M h live) (hb : b ∈ own) (hown : ∀ c ∈ own, c ∈ live)
    (hd : h.list.deallocate b.addr (alignSize b.size) = some l')
    (hH : HolesAt (memNat M1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff) l'.holes)
    (hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat M1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o))
    (huo : env.alloc.usedOff = 0) (ha : a.toNat = env.alloc.heap) (hv : v.toNat = h.used - b.size) :
    AllocAt env.alloc (M1.setMem a v) ⟨l', h.used - b.size⟩ (live.erase b) ∧ PostRel live own τ 0 (live.erase b) := by
  obtain ⟨hg, h1, h2, h3, h4, -, -⟩ := hA
  obtain ⟨h', hd', hg', hr⟩ := ghost_dealloc (τ := τ) hg hb hown
  have hk := hg.2.2.1.block b (hown b hb)
  have hal : alignSize b.size = b.size := alignSize_eq hk.2.2.1 hk.1
  unfold LHeap.dealloc at hd'
  rw [hal] at hd hd'
  rw [hd] at hd'
  simp only [Option.map_some, Option.some.injEq] at hd'
  subst hd'
  have hF := env.alloc_fields
  obtain ⟨-, -, hfo, hnd, -, -, -, -, -⟩ := hF
  obtain ⟨-, -, hok, -, -⟩ := env.alloc_ok
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hne : ∀ x, x < 2 ^ 64 → x ≠ env.alloc.heap → memNat (M1.setMem a v) x = memNat M1 x := fun x hx hxa =>
    memNat_setMem_ne hx (by rw [ha]; exact hxa)
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat (M1.setMem a v) (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := fun o ho => by
    have ho' : o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
        env.alloc.pendingOff, env.alloc.usedOff] := by simp at ho ⊢; omega
    have h8 := hfo o ho'
    have hnu : o ≠ env.alloc.usedOff := by
      intro he; subst he; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hnd
      simp at ho; omega
    rw [hne _ (by omega) (by omega), hkeep o ho]
  refine ⟨⟨hg', ?_, ?_, ?_, ?_, ?_, ?_⟩, hr⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [huo, Nat.add_zero, memNat_setMem_eq ha.symm, hv]
  · have hfn := hfo env.alloc.firstNextOff (by simp)
    have hnu : env.alloc.firstNextOff ≠ env.alloc.usedOff := by
      intro he; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hnd
      omega
    refine holesAt_congr hH (hne _ (by omega) (by omega)) fun g hgm => ?_
    have hk := hg'.2.2.1.hole g hgm
    have hb := hg'.1
    have ht := hg'.2.1
    have hly := env.layout
    have hlo := env.staticLo.isLt
    obtain ⟨-, -, -, -, -, -, hsz, hnz, -⟩ := env.alloc_fields
    simp only [Hole.stop, minSize] at hk hb ht
    exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩

/-- The image's offsets of the allocator's fields and of `Hole`'s (`AllocEnv.image`'s). -/
def Offs (ae : AllocEnv) : Prop :=
  ae.sizeOff = 0 ∧ ae.nextOff = 8 ∧ ae.firstSizeOff = 8 ∧ ae.firstNextOff = 16 ∧ ae.bottomOff = 24 ∧
    ae.topOff = 32 ∧ ae.pendingOff = 40 ∧ ae.usedOff = 0

theorem offs_image : Offs AllocEnv.image := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## What the parts keep -/

/-- A store at another offset from the same base. -/
theorem getMem_setMem_off {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + d) v).getMem (t + c) = M.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => h ((BitVec.add_right_inj t).1 he)

/-- The saved registers' slots, `top - 8` (`ra`) down to `top - 104` (`s11`). -/
abbrev slotOffs : List Word :=
  [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
    18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
    18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
    18446744073709551512#64]

/-- The values the slots hold: the return address and the entry's `s0` to `s11`. -/
abbrev slotVals (ret : Word) (regs : Reg → Word) : List Word :=
  [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25,
    regs .x26, regs .x27]

/-- **What every part keeps since the entry**: the slots, the frame over the contract's write set, the static data,
the code map, the transcript. -/
def Kept (env : EnvH) (Tr : Word → MachineState → Prop) (live own : List Hole) (ret top : Word) (regs : Reg → Word)
    (m M : MachineState) : Prop :=
  Rv64mc.Proof.Runtime.SavedT.Saved top slotOffs (slotVals ret regs) M ∧
    FrameW (HeapW env live own RsOut regs m) m M ∧ env.Static M ∧ M.code = m.code ∧ Tr (regs .x14) M

/-- The stack below `top` and the transcript are in the contract's write set. -/
theorem stackW_heapW {env : EnvH} {live own : List Hole} {regs : Reg → Word} {m : MachineState} {top : Word}
    (ht : regs .x2 = top) {a : Word} (h : StackW env top (TrOut (regs .x14)) a) :
    HeapW env live own RsOut regs m a := by
  rcases h with h | h
  · exact HeapW.stack h.1 (ht ▸ h.2)
  · exact HeapW.out (Or.inr h)

/-- A write set on the stack and the transcript misses the allocator's static and the heap. -/
theorem stackW_apart {env : EnvH} {top T a : Word} (hT : env.stackLimit.toNat ≤ T.toNat)
    (h : StackW env top (TrOut T) a) :
    ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := by
  have := env.stat_le_stack
  have := env.layout
  rcases h with h | h <;> unfold TrOut at * <;> omega

/-- A write set on the stack and the transcript misses the static data. -/
theorem stackW_static {env : EnvH} {top T a : Word} (hT : env.stackLimit.toNat ≤ T.toNat)
    (h : StackW env top (TrOut T) a) : a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  have := env.layout
  rcases h with h | h <;> unfold TrOut at * <;> omega

/-- **The transcript kept by a frame** missing its words past the pending challenge, the input below the heap. -/
theorem tr_keep {env : EnvH} {Tr : Word → MachineState → Prop} (hTL : TrLocal env Tr) {T : Word} {W : Word → Prop}
    {m M : MachineState} (hT : Tr T m) (hf : FrameW W m M)
    (hW : ∀ a, W a → (a.toNat < T.toNat + 24 ∨ T.toNat + trSize ≤ a.toNat) ∧ (env.alloc.bottom ≤ a.toNat ∨
      (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize))) :
    Tr T M :=
  hTL T m M hT fun a h => hf a fun hw => by have := hW a hw; omega

/-- A word on the stack, or of the heap or the allocator's static, is past the input. -/
theorem above_input {env : EnvH} {a : Word} (h : env.stackLimit.toNat ≤ a.toNat ∨
    (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) ∨
    (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize)) :
    env.alloc.bottom ≤ a.toNat ∨ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) := by
  have := env.stat_le_stack
  have := env.alloc_ok.2.1
  have := env.layout
  omega

/-- **The slots kept by a frame missing them.** -/
theorem saved_frame {top : Word} {W : Word → Prop} {X M : MachineState} :
    ∀ {cs vs : List Word}, Rv64mc.Proof.Runtime.SavedT.Saved top cs vs X → FrameW W X M →
      (∀ c ∈ cs, ¬ W (top + c)) → Rv64mc.Proof.Runtime.SavedT.Saved top cs vs M
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | c :: cs, v :: vs, ⟨h, ht⟩, hf, hw => ⟨by rw [hf _ (hw c (by simp)), h],
      saved_frame ht hf fun c' hc' => hw c' (by simp [hc'])⟩

/-- The slots lie in the 104 bytes below `top`. -/
theorem slot_toNat {top c : Word} (ht : 104 ≤ top.toNat) (hc : c ∈ slotOffs) :
    top.toNat - 104 ≤ (top + c).toNat ∧ (top + c).toNat + 8 ≤ top.toNat := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rw [BitVec.toNat_add]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.toNat_ofNat] <;> omega

end Rv64mc.ProofF.RingSwitch

/-- **`rs_nocode h`**: `noCodeAt M x n = true` from the entry's `h : WindowsH env top m`, the code map through the
stores by `simp` (after a call, from its code fact in the context), the window by `rv_closeT`. -/
macro "rs_nocode " h:term : tactic => `(tactic|
  (refine Rv64mc.ProofF.RingSwitch.noCodeAt_of_windowsH $h ?_ ?_ (by decide)
   · try simp only [RiscvZkvm.Rv64.MachineState.code_setMem, RiscvZkvm.Rv64.MachineState.code_setByte]
     try first | rfl | assumption | exact Eq.trans ‹_› ‹_›
   · rv_closeT))

/-- info: 'Rv64mc.ProofF.RingSwitch.dealloc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.dealloc_step
