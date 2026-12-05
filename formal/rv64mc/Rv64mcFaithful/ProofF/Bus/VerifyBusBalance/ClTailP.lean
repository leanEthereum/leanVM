/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailP

  **Part B25 of `verify_bus_balance`, its fifth run** (wave B2), labels 2246 to 2264: from `G6`, the first `push`'s
  stores (the memory claim's six words from the slot at `sp + 0x3c0` into the claims' buffer at index two, the
  length three); to `G65` at 2265.

  ## Main definitions

  * `G65`: the state at label 2265

  ## Main results

  * `b25e`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailG

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The claims' buffer**: `bf` the block at the header's pointer, of `48 cap` bytes. -/
theorem claims_bf {M : MachineState} {a : Word} {cs : List ColumnClaim} {bf : Hole} {rest : List Hole} {cap : Nat}
    (h : ColumnClaimsAtH M a cs (bf :: rest))
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap) (hcap : 0 < cap)
    (hcl : cap < 2 ^ 64) :
    bf = ⟨(M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat, alignSize (48 * cap)⟩ ∧ cs.length ≤ cap := by
  unfold ColumnClaimsAtH at h
  simp only [GenF.Layouts.ColumnClaim.byteSize] at h
  obtain ⟨cap', buf, ebs, hc', hl, hle', hlt, hov, hbuf, harr, hbs⟩ := Layout.VecAtH.arr h
  have ecap : cap' = cap := by
    have := congrArg BitVec.toNat (hc.symm.trans hc')
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt hlt, eq_comm] at this
  subst ecap
  rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · omega
  obtain ⟨rfl, -⟩ : bf = b ∧ rest = ebs.flatten := by simpa using hbs
  refine ⟨?_, hle'⟩
  obtain ⟨x, y⟩ := bf; simp only at hba hbs'; rw [hba, hbs']

/-- **Two distinct blocks in use are apart.** -/
theorem blk_apart {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    {a b : Hole} (ha : a ∈ lv) (hb : b ∈ lv) (hne : a ≠ b) {y : Nat} (h1 : a.addr ≤ y) (h2 : y < a.addr + a.size) :
    ¬ (b.addr ≤ y ∧ y < b.addr + b.size) := fun ⟨k1, k2⟩ =>
  hne (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ ha) (List.mem_append_right _ hb) (x := y)
    (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega))

/-- **A word in a block the cut owns** is a later step's write of the entry's blocks. -/
theorem own_step {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {own : List Hole} {b : Hole} {sp x : Word}
    (hA : AllocAt env.alloc M g live) (hp : live.Perm (own ++ live0)) (hb : b ∈ own) (h1 : b.addr ≤ x.toNat)
    (h2 : x.toNat < b.addr + b.size) : StepW env live0 sp x := by
  have hbl : b ∈ live := hp.symm.subset (List.mem_append_left _ hb)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  have hnd := hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  refine .inr (.inr (.inr ⟨by omega, by omega, ?_⟩))
  rintro ⟨c, hc, -, hm⟩
  have hcl : c ∈ live := hp.symm.subset (List.mem_append_right _ hc)
  have hne : b ≠ c := fun e => List.disjoint_of_nodup_append hnd hb (e ▸ hc)
  simp only [Hole.Mem, Hole.stop] at hm
  exact blk_apart hA hbl hcl hne h1 h2 hm

/-- **`HeapAt` across writes** outside a step's write set. -/
theorem HeapAt.frameW {own : List Hole} {spent : Nat} {M M' : MachineState} {sp : Word} {W : Word → Prop}
    (h : HeapAt env live0 τ0 live M own spent) (hf : FrameW W M M') (hW : ∀ x, W x → ¬ StepW env live sp x) :
    HeapAt env live0 τ0 live M' own spent := by
  obtain ⟨τ, ⟨g, hA, ho, hhi⟩, hτ⟩ := h.budget
  exact ⟨h.perm, ⟨τ, g, allocAt_frameW hA hf hW, ho, hhi⟩, ⟨τ, ⟨g, allocAt_frameW hA hf hW, ho, hhi⟩, hτ⟩⟩

/-- **`G65`, label 2265**: `G6` with the memory claim pushed: three claims in the `Vec` at `sp + 0x308` (its
buffer's pointer in `x18`), the length three in `x20`. -/
structure G65 (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)
    (bc : Model.BytecodeRust) (bL wb bp bm : List Hole) (M : Mid) (tf : Model.TState) (liveV : List Hole)
    (regsV : Reg → Word) (mV : MachineState) (b0 b1 : List Hole) (bf : Hole) (b2 : List Hole) : Prop where
  gf : Gf env l t bs live0 R0 m0 τ0 bc bL wb bp bm M tf liveV regsV mV (ms33 R0 regsV mV) m
  fr : Fr env live0 R0 m0 regs m
  x8 : regs .x8 = mV.getMem (spOf R0 + 0x2e0#64)
  x9 : regs .x9 = 2#64
  x18 : regs .x18 = m.getMem (spOf R0 + 0x310#64)
  x19 : regs .x19 = 4#64
  x20 : regs .x20 = 3#64
  rk : regs .x21 = regsV .x21 ∧ regs .x22 = regsV .x22 ∧ regs .x23 = regsV .x23 ∧ regs .x25 = regsV .x25 ∧
    regs .x26 = regsV .x26 ∧ regs .x27 = regsV .x27
  cap : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 4#64
  claims : ColumnClaimsAtH m (spOf R0 + 0x308#64)
    [⟨0, M.pt.take l.logMemory, M.mem.getD 0 0⟩, ⟨1, M.pt.take l.logMemory, M.mem.getD 1 0⟩,
      ⟨2, M.pt.take l.logMemory, M.mf⟩] (bf :: (b0 ++ b1 ++ b2))
  heap : HeapAt env live0 τ0 live m (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf] ++ b2) (spentTo l bc 9)
  transcript : TranscriptAtH env m (R0 .x12) tf bs
  mem_len : 1 < M.mem.length

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`G65` from `G6` across the first push's stores**: the slot's six words at index two of the buffer `D`, the
length three at `sp + 0x318`, nothing else written. -/
theorem g65_mk {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 : List Hole} {m' : MachineState} {R1 : Reg → Word}
    (h : G6 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2)
    (hf : FrameW (fun x => ((m.getMem (spOf R0 + 784#64)).toNat + 96 ≤ x.toNat ∧
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 144) ∨ x = spOf R0 + 792#64) m m')
    (v0 : m'.getMem (m.getMem (spOf R0 + 784#64) + 96#64) = m.getMem (spOf R0 + 960#64))
    (v1 : m'.getMem (m.getMem (spOf R0 + 784#64) + 104#64) = m.getMem (spOf R0 + 968#64))
    (v2 : m'.getMem (m.getMem (spOf R0 + 784#64) + 112#64) = m.getMem (spOf R0 + 976#64))
    (v3 : m'.getMem (m.getMem (spOf R0 + 784#64) + 120#64) = m.getMem (spOf R0 + 984#64))
    (v4 : m'.getMem (m.getMem (spOf R0 + 784#64) + 128#64) = m.getMem (spOf R0 + 992#64))
    (v5 : m'.getMem (m.getMem (spOf R0 + 784#64) + 136#64) = m.getMem (spOf R0 + 1000#64))
    (vl : m'.getMem (spOf R0 + 792#64) = 3#64) (r2 : R1 .x2 = spOf R0) (r8 : R1 .x8 = regs .x8)
    (r9 : R1 .x9 = regs .x9) (r18 : R1 .x18 = m.getMem (spOf R0 + 784#64)) (r19 : R1 .x19 = regs .x19)
    (r20 : R1 .x20 = 3#64)
    (rk : R1 .x21 = regs .x21 ∧ R1 .x22 = regs .x22 ∧ R1 .x23 = regs .x23 ∧ R1 .x25 = regs .x25 ∧
      R1 .x26 = regs .x26 ∧ R1 .x27 = regs .x27) :
    G65 env l t bs live0 R0 m0 τ0 live R1 m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have e0 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = spOf R0 + 776#64 := by
    rw [BitVec.add_assoc]; rfl
  have e8 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 784#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = spOf R0 + 792#64 := by
    rw [BitVec.add_assoc]; rfl
  have hc4 : m.getMem (spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 4 := h.cap
  obtain ⟨hbfe, -⟩ := claims_bf h.claims hc4 (by decide) (by decide)
  rw [e8] at hbfe
  set own := finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ [bf] ++ b2 with hown
  have hperm : live.Perm (own ++ live0) := h.heap.perm
  have eo : own = (finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0)) ++ bf :: b2 := by simp [hown]
  have hnd := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hne : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2, e ≠ bf := by
    rw [eo] at hnd
    have h2 := List.nodup_middle.1 (hnd.sublist (List.sublist_append_left _ _))
    intro e he hb
    subst hb
    exact (List.nodup_cons.1 h2).1 he
  have hml : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2, e ∈ live := fun e he =>
    hperm.symm.subset (List.mem_append_left _
      (eo ▸ (List.Sublist.append_left (List.sublist_cons_self bf b2) _).subset he))
  have hbf : bf ∈ own := by rw [eo]; simp
  have hbfl : bf ∈ live := hperm.symm.subset (List.mem_append_left _ hbf)
  have hDb : env.alloc.bottom ≤ (m.getMem (spOf R0 + 784#64)).toNat ∧
      (m.getMem (spOf R0 + 784#64)).toNat + 192 ≤ env.alloc.top ∧ (m.getMem (spOf R0 + 784#64)).toNat % 8 = 0 := by
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbfl
    rw [hbfe] at c1 c2 c3
    simp only at c1 c2 c3
    have := le_alignSize (48 * 4)
    omega
  have hspA : env.alloc.top ≤ (spOf R0).toNat := by omega
  have hal := le_alignSize (48 * 4)
  have t792 : (spOf R0 + 792#64).toNat = (spOf R0).toNat + 0x318 := V.frame_toNat (c := 0x318) (by decide)
  have hinD : ∀ x : Word, (m.getMem (spOf R0 + 784#64)).toNat + 96 ≤ x.toNat →
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 144 → bf.addr ≤ x.toNat ∧ x.toNat < bf.addr + bf.size :=
    fun x h1 h2 => by rw [hbfe]; simp only; omega
  have hW1 : ∀ x, (((m.getMem (spOf R0 + 784#64)).toNat + 96 ≤ x.toNat ∧
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 144) ∨ x = spOf R0 + 792#64) →
      ¬ StepW env live (spOf R0) x := by
    rintro x (⟨h1, h2⟩ | rfl)
    · exact notStep_block hA hbfl (hinD x h1 h2).1 (hinD x h1 h2).2
    · exact notStep_frame (by omega) (Nat.le_refl _) (by omega)
  have hW2 : ∀ x, (((m.getMem (spOf R0 + 784#64)).toNat + 96 ≤ x.toNat ∧
      x.toNat < (m.getMem (spOf R0 + 784#64)).toNat + 144) ∨ x = spOf R0 + 792#64) →
      StepW env live0 (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := by
    rintro x (⟨h1, h2⟩ | rfl)
    · exact .inl (own_step hA hperm hbf (hinD x h1 h2).1 (hinD x h1 h2).2)
    · exact .inr (by omega)
  have hkB : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2, ∀ y : Word, e.addr ≤ y.toNat →
      y.toNat < e.addr + e.size → m'.getMem y = m.getMem y := fun e he y h1 h2 => hf y (by
    rintro (⟨k1, k2⟩ | rfl)
    · exact blk_apart hA (hml e he) hbfl (hne e he) h1 h2 (hinD y k1 k2)
    · obtain ⟨-, d2, -⟩ := allocAt_block hA (hml e he); omega)
  have hkF : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y ≠ spOf R0 + 792#64 → m'.getMem y = m.getMem y :=
    fun y h1 h2 => hf y (by rintro (⟨k1, k2⟩ | k) <;> [omega; exact h2 k])
  have mF : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2 :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  have m2 : ∀ e ∈ b2, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2 := fun e he => List.mem_append_right _ he
  have m01 : ∀ e ∈ b0 ++ b1, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2 := fun e he =>
    List.mem_append_left _ (List.mem_append_right _ (List.perm_append_comm.subset he))
  have G1 := Vx.gf_keep h.gf hf fun x hx => by
    refine ⟨?_, fun e he ⟨k1, k2⟩ => ?_⟩
    · rcases hx with ⟨h1, h2⟩ | rfl
      · exact .inl (by omega)
      · exact .inr (by omega)
    · rcases hx with ⟨h1, h2⟩ | rfl
      · exact blk_apart hA (hml e (mF e he)) hbfl (hne e (mF e he)) k1 k2 (hinD x h1 h2)
      · obtain ⟨-, d2, -⟩ := allocAt_block hA (hml e (mF e he)); omega
  have F1 := V.fr_keep h.fr hf (fun x hx => (hW2 x hx).elim .inl fun h => .inr (.inl h)) (fun _ h => h)
    (Nat.le_refl _) r2
  have T1 := V.tr_keep' h.transcript h.fr.proof hA hf hW2
    (fun b hb => hperm.symm.subset (List.mem_append_right _ hb)) (Nat.le_refl _)
  have t776 : (spOf R0 + 776#64).toNat = (spOf R0).toNat + 0x308 := V.frame_toNat (c := 0x308) (by decide)
  have t784 : (spOf R0 + 784#64).toNat = (spOf R0).toNat + 0x310 := V.frame_toNat (c := 0x310) (by decide)
  have k776 : m'.getMem (spOf R0 + 776#64) = m.getMem (spOf R0 + 776#64) := hkF _ (by omega) (fun e => by
    have := congrArg BitVec.toNat e; omega)
  have k784 : m'.getMem (spOf R0 + 784#64) = m.getMem (spOf R0 + 784#64) := hkF _ (by omega) (fun e => by
    have := congrArg BitVec.toNat e; omega)
  have hcl := claims_push (c := ⟨2, M.pt.take l.logMemory, M.mf⟩) (eb := b2) h.claims hc4 (by decide) (by simp)
    (by rw [e0]; exact k776) (by rw [e8]; exact k784) (by rw [e16]; exact vl) (fun y k1 k2 => hf y (by
      rw [e8] at k1 k2
      simp only [List.length_cons, List.length_nil] at k2
      rintro (⟨k3, -⟩ | rfl) <;> omega))
    (fun y ⟨e, he, k1, k2⟩ => hkB e (m01 e he) y k1 k2) ?_
  · refine ⟨G1, F1, r8.trans h.x8, r9.trans h.x9, r18.trans k784.symm, r19.trans h.x19, r20,
      ⟨rk.1.trans h.rk.1, rk.2.1.trans h.rk.2.1, rk.2.2.1.trans h.rk.2.2.1, rk.2.2.2.1.trans h.rk.2.2.2.1,
        rk.2.2.2.2.1.trans h.rk.2.2.2.2.1, rk.2.2.2.2.2.trans h.rk.2.2.2.2.2⟩,
      by rw [e0, k776, ← e0]; exact h.cap, ?_,
      h.heap.frameW hf hW1, T1, h.mem_len⟩
    simpa only [List.cons_append, List.singleton_append, List.append_assoc, List.nil_append] using hcl
  · rw [e8]
    refine ColumnClaimAtH.move h.c2 (by rw [V.frame_toNat (c := 0x3c0) (by decide)]; omega)
      (by simp only [List.length_cons, List.length_nil]; rw [toNat_add_ofNat (by omega)]; omega) (fun j hj => ?_)
      fun e he y k1 k2 => hkB e (m2 e he) y k1 k2
    simp only [addK_addK, List.length_cons, List.length_nil]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact v5

end Vx

set_option maxRecDepth 4000 in
set_option maxHeartbeats 790000 in -- one executor run over the memory claim's stores into the claims' buffer
set_option rv_sym.heap true in
/-- **Labels 2246 to 2264**: the memory claim's words into the claims' buffer at index two, the length three; to
`G65` at 2265. -/
theorem b25e (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 : List Hole}
    (h : G6 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2)
    (hk : ∀ regs' m',
      G65 env l t bs live0 R0 m0 τ0 live regs' m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 →
      Run p i Q ret top rest m0 4530 regs' m') :
    Run p i Q ret top rest m0 4492 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have hs := V.sp_toNat
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hh1 := hw.heap_ge
  have hh2 := hw.heapEnd_le
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have e8 : spOf R0 + 0x308#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 784#64 := by
    rw [BitVec.add_assoc]; rfl
  obtain ⟨hbfe, -⟩ := claims_bf h.claims h.cap (by decide) (by decide)
  rw [e8] at hbfe
  have hbfl : bf ∈ live := h.heap.perm.symm.subset (by simp)
  have hDb : env.alloc.bottom ≤ (m.getMem (spOf R0 + 784#64)).toNat ∧
      (m.getMem (spOf R0 + 784#64)).toNat + 192 ≤ env.alloc.top ∧ (m.getMem (spOf R0 + 784#64)).toNat % 8 = 0 := by
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbfl
    rw [hbfe] at c1 c2 c3
    simp only at c1 c2 c3
    have := le_alignSize (48 * 4)
    omega
  have tD : ∀ c : Nat, c < 192 → (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c).toNat =
      (m.getMem (spOf R0 + 784#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have hnD : ∀ c c' : Nat, c < 192 → c' < 192 → c ≠ c' →
      m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c ≠ m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c' :=
    fun c c' hc hc' hn e => hn (by have := congrArg BitVec.toNat e; rw [tD c hc, tD c' hc'] at this; omega)
  have hnSD : ∀ c c' : Nat, c < 0x5d0 → c' < 192 →
      spOf R0 + BitVec.ofNat 64 c ≠ m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c' := fun c c' hc hc' e => by
    have := congrArg BitVec.toNat e; rw [V.frame_toNat hc, tD c' hc'] at this; omega
  have hnDS : ∀ c c' : Nat, c < 192 → c' < 0x5d0 →
      m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c ≠ spOf R0 + BitVec.ofNat 64 c' :=
    fun c c' hc hc' e => hnSD c' c hc' hc e.symm
  have hwD : ∀ c : Nat, c + 8 ≤ 192 → c % 8 = 0 →
      inWindow (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c) 8 = true ∧
        (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c hc h8 =>
    ⟨inWindow_iff.2 (.inl ⟨by rw [tD c (by omega)]; omega, by rw [tD c (by omega)]; omega⟩),
      by rw [tD c (by omega)]; omega⟩
  have hin : ∀ c : Nat, 96 ≤ c → c < 144 → (m.getMem (spOf R0 + 784#64)).toNat + 96 ≤
      (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c).toNat ∧
      (m.getMem (spOf R0 + 784#64) + BitVec.ofNat 64 c).toNat < (m.getMem (spOf R0 + 784#64)).toNat + 144 :=
    fun c h1 h2 => by rw [tD c (by omega)]; omega
  have hnd : 0x5d0 + 0 ≤ need := V.need
  have gS : ∀ c : Nat, c + 8 ≤ 0x5d0 → c % 8 = 0 → (spOf R0 + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c h1 h2 =>
    (hdr_win V hnd hw h1 h2).2
  have e310 : top + 18446744073709550912#64 = spOf R0 + 784#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e318 : top + 18446744073709550920#64 = spOf R0 + 792#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 960#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 968#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 976#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d8 : top + 18446744073709551112#64 = spOf R0 + 984#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3e0 : top + 18446744073709551120#64 = spOf R0 + 992#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3e8 : top + 18446744073709551128#64 = spOf R0 + 1000#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x9 = 2#64 := ⟨h.fr.sp.trans V.sp_eq, h.x9⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4530] with [hL]
  all_goals subst hP
  all_goals simp only [e310, e318, e3c0, e3c8, e3d0, e3d8, e3e0, e3e8] at *
  all_goals try first
    | exact gS _ (by decide) (by decide)
    | exact (hwD _ (by decide) (by decide)).1
    | exact (hwD _ (by decide) (by decide)).2
    | exact (hw.after (by simp only [MachineState.code_setMem])).noCodeAt (hwD _ (by decide) (by decide)).1
        (by decide)
  refine hk _ _ (V.g65_mk h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm)
    (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x9 ..).trans h.x9.symm) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
    (Tactic.rf_get_x20 ..) ⟨Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x25 ..,
      Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩) (by simp only [MachineState.code_setMem]; exact hcd)
  · repeat' refine FrameW.setMem ?_ ?_
    · exact FrameW.refl _ _
    all_goals first
      | exact .inr rfl
      | exact .inl (hin _ (by decide) (by decide))
  all_goals simp (disch := first
      | exact hnD _ _ (by decide) (by decide) (by decide)
      | exact hnSD _ _ (by decide) (by decide)
      | exact hnDS _ _ (by decide) (by decide)) only
    [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25e
