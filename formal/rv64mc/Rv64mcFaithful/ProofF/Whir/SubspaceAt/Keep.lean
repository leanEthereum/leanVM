/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Keep

  **What `Subspace::at`'s frame keeps**: a word of a block in use at the entry (`keep_live`), which the function
  neither owns nor frees, is kept by any frame inside its `HeapW`, since the heap lies below the allocator's static
  and the stack.

  ## Main results

  * `keep_live`, `free_heapW`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Defs

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters Rv64mc.ProofF.Heap

/-- **A word of a block in use at the entry is kept**, the block in the heap and the word outside `Out`. -/
theorem keep_live {env : EnvH} {live : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {m M : MachineState} {top : Word} (hw : WindowsH env top m)
    (hF : FrameW (HeapW env live [] Out regs m) m M) {a : Word} {b : Hole} (hb : b ∈ live) (hm : b.Mem a.toNat)
    (hhi : a.toNat < env.alloc.top) (ho : ¬ Out regs m a) :
    M.getMem a = m.getMem a := by
  refine hF a fun hW => ?_
  have h1 := hw.winFacts
  unfold WinFacts at h1
  rcases hW with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact ho h
  · omega
  · exact hp ⟨b, hb, by simp, hm⟩

/-- **A word of the heap in no block in use at the entry** is in `HeapW`. -/
theorem free_heapW {env : EnvH} {live : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {m : MachineState} {a : Word} {b : Hole} (hd : ∀ c ∈ live, Disj b c)
    (hm : b.Mem a.toNat) (hlo : env.alloc.bottom ≤ a.toNat) (hhi : a.toNat < env.alloc.top) :
    HeapW env live [] Out regs m a :=
  HeapW.free hlo hhi fun c hc hcm => (hd c hc).not_mem hm hcm

/-- **A `Vec<K>` owning blocks of `live`, as its fields**: the length, the pointer, and the elements (`Arr`). -/
theorem kvec_fields {m : MachineState} {a : Word} {xs : List K} {bs live : List Hole}
    (h : KVecAtH m a (xs.map BF64.toBitVec) bs) (hl : ∀ b ∈ bs, b ∈ live) :
    ∃ q : Word, m.getMem (a + 8#64) = q ∧ m.getMem (a + 16#64) = BitVec.ofNat 64 xs.length ∧
      xs.length < 2 ^ 64 ∧ Arr m live q xs := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, hlen, hle, hlt, hpc, hbuf, heb, hel, rfl⟩ := h
  simp only [List.length_map] at hlen hle hel heb
  have e8 : GenF.Layouts.K.byteSize = 8 := rfl
  rw [e8] at hpc
  refine ⟨ptr, by simpa using hp, by simpa using hlen, by omega, by omega, fun j hj => ?_, fun hpos => ?_⟩
  · have := (hel j (by simpa using hj) (by omega)).1
    simpa [GenF.Layouts.K.byteSize] using this
  · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · rw [e8] at h0; omega
    · refine ⟨b, hl b (by simp), hba, ?_⟩
      unfold alignSize alignUp at hbs
      simp only [Hole.stop, minSize] at hbs ⊢
      rw [e8] at hbs
      have : 8 * cap ≤ max (8 * cap) 16 := le_max_left _ _
      have : max (8 * cap) 16 ≤ (max (8 * cap) 16 + 8 - 1) / 8 * 8 := by omega
      omega

/-- `top - k` as a number, `c` the word `-k`. -/
theorem subK {top c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ top.toNat) :
    (top + c).toNat = top.toNat - k := toNat_neg hc hk

/-- **The prologue's saves write the stack's last `0x68` bytes below `top`.** -/
theorem pro_frame {env : EnvH} {m : MachineState} {top : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 0x68 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m (pro m top regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 0x68 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [subK hc (by omega)]; omega
  unfold pro
  refine FrameW.setMem ?_ (e 104 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 96 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 88 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 80 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 72 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 64 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 56 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 48 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 40 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 32 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 24 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 16 (by omega) (by omega) _ rfl)
  refine FrameW.setMem ?_ (e 8 (by omega) (by omega) _ rfl)
  exact FrameW.refl _ m

/-- **A frame writing only the stack keeps the allocator.** -/
theorem allocAt_stack {env : EnvH} {m M : MachineState} {top : Word} {h : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m h live)
    (hf : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m M) :
    AllocAt env.alloc M h live :=
  allocAt_keep hA hf fun a ha => by
    have := env.stat_le_stack
    have := env.layout
    have := env.alloc_ok.2.2.2.1
    constructor <;> omega

/-- **A block in use lies in the heap.** -/
theorem live_in_heap {env : EnvH} {m : MachineState} {g : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m g live) {b : Hole} (hb : b ∈ live) :
    env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top := by
  have hk := hA.1.2.2.1.block b hb
  rw [hA.1.1, hA.1.2.1] at hk
  exact ⟨hk.2.2.2.1, hk.2.2.2.2⟩

/-- **A nonempty array of blocks in use lies in the heap**, 8-aligned. -/
theorem arr_heap {env : EnvH} {m M : MachineState} {g : LHeap} {live lv : List Hole} {q : Word} {xs : List K}
    (hA : AllocAt env.alloc M g lv) (hl : ∀ b ∈ live, b ∈ lv) (h : Arr m live q xs) (hp : 0 < xs.length) :
    env.alloc.bottom ≤ q.toNat ∧ q.toNat + 8 * xs.length ≤ env.alloc.top ∧ q.toNat % 8 = 0 := by
  obtain ⟨b, hb, h1, h2⟩ := h.2.2 hp
  have hk := hA.1.2.2.1.block b (hl b hb)
  rw [hA.1.1, hA.1.2.1] at hk
  obtain ⟨-, ⟨d, hd⟩, -, hk1, hk2⟩ := hk
  refine ⟨by omega, by omega, by omega⟩

/-- A store at `t + c` misses `t + d`. -/
theorem off_ne {M : MachineState} {t c d v : Word} (h : c ≠ d) :
    (M.setMem (t + c) v).getMem (t + d) = M.getMem (t + d) :=
  MachineState.getMem_setMem_ne fun e => h ((BitVec.add_right_inj t).mp e).symm

/-- A store of the word already there changes no read. -/
theorem setMem_same {X : MachineState} {x v : Word} (h : X.getMem x = v) (a : Word) :
    (X.setMem x v).getMem a = X.getMem a := by
  by_cases hx : a = x
  · subst hx; simp [h]
  · exact MachineState.getMem_setMem_ne hx

/-- **A word of a protected range is kept by an allocator step** whose stack is below the range's callee's. -/
theorem prot_step {env : EnvH} {live : List Hole} {sp a : Word} {n : Nat} (hp : ProtH env live sp a n)
    {M0 B : MachineState} {sp' : Word} (hsp : sp'.toNat ≤ sp.toNat) (hf : FrameW (StepW env live sp') M0 B)
    {x : Word} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + n) : B.getMem x = M0.getMem x := by
  obtain ⟨-, hx⟩ := hp
  obtain ⟨hs, hst, hh⟩ := hx x h1 h2
  refine hf x fun hw => ?_
  rcases hw with ⟨w1, w2⟩ | hw | hw | ⟨w1, w2, w3⟩
  · exact hs ⟨w1, by omega⟩
  · exact hw
  · exact hst hw
  · obtain ⟨b, hb, hm⟩ := hh w1 w2
    exact w3 ⟨b, hb, by simp, hm⟩

/-- **A word of a protected range is kept by writes to the callee's stack.** -/
theorem prot_stack {env : EnvH} {live : List Hole} {sp a : Word} {n : Nat} (hp : ProtH env live sp a n)
    {M0 B : MachineState} (hf : FrameW (fun x => env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < sp.toNat) M0 B)
    {x : Word} (h1 : a.toNat ≤ x.toNat) (h2 : x.toNat < a.toNat + n) : B.getMem x = M0.getMem x :=
  hf x (hp.2 x h1 h2).1

/-- **Words at and above a step's stack top are kept by it.** -/
theorem step_above {env : EnvH} {live : List Hole} {sp : Word} {M0 B : MachineState}
    (hf : FrameW (StepW env live sp) M0 B) (hsp : env.stackLimit.toNat ≤ sp.toNat) {x : Word}
    (hx : sp ≤ x) : B.getMem x = M0.getMem x := by
  have := env.stat_le_stack
  have := env.layout
  have := env.alloc_ok.2.2.2.1
  rw [BitVec.le_def] at hx
  refine hf x fun hw => ?_
  rcases hw with ⟨-, w⟩ | hw | ⟨-, w⟩ | ⟨-, w, -⟩
  · omega
  · exact hw
  · omega
  · omega

/-- **A callee writing only its stack keeps every word at and above its entry `sp`**, as a conjunct of its post. -/
theorem keep_above {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsTH env p f need Pre Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)) :
    HoldsTH env p f need Pre
      (fun regs m r' m' => Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, fun a hle => hf a fun hw => by
      rcases hw with ⟨-, hlt⟩ | hw
      · exact absurd hle (by rw [BitVec.le_def]; omega)
      · exact hw⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst

/-- **An array of blocks in use at the entry, read through the frame.** -/
theorem arr_read {env : EnvH} {live lv : List Hole} {regs : Reg → Word} {m M M' : MachineState} {g : LHeap}
    {top q : Word} {xs : List K} (hw : WindowsH env top m)
    (hF : FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M)
    (hA : AllocAt env.alloc M' g lv) (hl : ∀ b ∈ live, b ∈ lv) (h : Arr m live q xs)
    (hx : env.alloc.top ≤ (regs .x10).toNat) {j : Nat} (hj : j < xs.length) :
    M.getMem (q + BitVec.ofNat 64 (8 * j)) = xs[j].toBitVec := by
  obtain ⟨hlt, hv, hb⟩ := h
  obtain ⟨b, hbl, h1, h2⟩ := hb (by omega)
  have hh := live_in_heap hA (hl b hbl)
  have e : (q + BitVec.ofNat 64 (8 * j)).toNat = q.toNat + 8 * j := toNat_add_ofNat (by omega)
  rw [keep_live hw hF hbl (by simp only [Hole.Mem, Hole.stop] at h2 hh ⊢; omega)
    (by simp only [Hole.stop] at h2 hh; omega) (fun ho => by unfold SretOut at ho; omega), hv j hj]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **A register named by an equal value**: a run from `R` is one from `R` with `r` written its value. -/
theorem total_upd {p : Lprog (Op Reg) Reg} {Q : State rvIsa → Prop} {fr : Frame} {rest : List Frame}
    {R : Reg → Word} {M : MachineState} (r : Reg) {v : Word} (h : R r = v)
    (hk : rvIsa.Total p stmtCtx (WinOk p) Q ⟨fr :: rest, updReg R r v, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨fr :: rest, R, M⟩ := by
  have e : updReg R r v = R := funext fun r' => by
    by_cases hr : r' = r
    · subst hr; simp [updReg_apply, h]
    · simp [updReg_apply, hr]
  rwa [e] at hk

end Rv64mc.ProofF.Whir.SubspaceAt
