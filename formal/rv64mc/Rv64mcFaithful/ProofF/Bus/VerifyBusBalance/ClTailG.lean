/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailG

  **Part B25 of `verify_bus_balance`, its fourth run** (wave B2), labels 2242 to 2245 and 2472 to 2476: from `Tm3`,
  the first `push`'s test (length two against capacity two, so always taken) and `grow_one` (`GrowOneSpecT 8 48`)
  of the claims' `Vec` to capacity four; to `G6` at 2246. The grow stops only without room for its new buffer,
  `alignSize (4 * 48)`, the seventh part of `spentTo`.

  ## Main results

  * `growW_step`: a grow's write is a later step's of the entry's blocks, or its header
  * `Vx.tr_keep'`: the transcript across writes that are a step's of the entry's blocks
  * `b25d`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailBase

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Auto (AllocAtS GrowNew GrowHdr GrowHdrW)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **A grow's write** of the block `bf` the cut owns is a later step's of the entry's blocks, or its `out`. -/
theorem growW_step {own : List Hole} {g : Rv64mc.Heap.Llff.LHeap} {M : MachineState} {bf : Hole} {sp x : Word}
    {out : Word → Prop} (hA : AllocAt env.alloc M g live) (hp : live.Perm (own ++ live0)) (hbf : bf ∈ own)
    (hw : MayWriteH env.stackLimit env.alloc live [bf] sp out x) : StepW env live0 sp x ∨ out x := by
  have hnd := hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  rcases hw with h | h | h | ⟨h1, h2, hp'⟩
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · refine .inl (.inr (.inr (.inr ⟨h1, h2, ?_⟩)))
    rintro ⟨b, hb, -, hm⟩
    refine hp' ⟨b, hp.symm.subset (List.mem_append_right _ hb), fun hbe => ?_, hm⟩
    rw [List.mem_singleton] at hbe
    subst hbe
    exact List.disjoint_of_nodup_append hnd hbf hb

/-- **A word in a block in use other than `bf`** is outside a grow's write set, its `out` on the stack. -/
theorem growW_blk {g : Rv64mc.Heap.Llff.LHeap} {M : MachineState} {bf e : Hole} {sp x : Word} {out : Word → Prop}
    (hA : AllocAt env.alloc M g live) (he : e ∈ live) (hne : e ≠ bf) (h1 : e.addr ≤ x.toNat)
    (h2 : x.toNat < e.addr + e.size) (hout : ∀ x, out x → env.alloc.top ≤ x.toNat) :
    ¬ MayWriteH env.stackLimit env.alloc live [bf] sp out x := by
  obtain ⟨c1, c2, -⟩ := allocAt_block hA he
  have hst := env.stat_le_stack
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  rintro (⟨h3, h4⟩ | h | h | ⟨-, -, hp⟩)
  · omega
  · have := hout x h; omega
  · omega
  · exact hp ⟨e, he, by simpa using hne, by simp only [Hole.Mem, Hole.stop]; omega⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **The transcript across writes that are a step's of the entry's blocks** or the frame's words (`tr_keep` at
`live0`, the blocks' bounds from `hA`). -/
theorem tr_keep' {lv : List Hole} {sp' : Word} {W : Word → Prop} {M M' : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    {t' : Model.TState} (htr : TranscriptAtH env M (R0 .x12) t' bs)
    (hpa : proofAddr M (R0 .x12) = proofAddr m0 (R0 .x12)) (hA : AllocAt env.alloc M g lv) (hf : FrameW W M M')
    (hW : ∀ x, W x → StepW env live0 sp' x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568))
    (hl : ∀ b ∈ live0, b ∈ lv) (hsp : sp'.toNat ≤ (spOf R0).toNat) : TranscriptAtH env M' (R0 .x12) t' bs := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  refine htr.keep hf (fun x h1 h2 hw => ?_) (fun x h1 h2 hw => ?_) (fun b hb x h1 h2 hw => ?_)
  · rcases hW x hw with hs' | ⟨h3, h4⟩
    · exact V.notStep_ta (fun _ h => h) (by omega) h1 h2 hs'
    · have := V.ta_off h1 h2; omega
  · have hal := htr.proof.aligned
    rw [hpa] at h1 h2 hal
    have ho := V.pre.2.1.2.2.2.1
    have hr := V.pre.2.1.2.1.2.2.1
    simp only [GenF.Layouts.Proof.byteSize] at h2 ho hr
    have hs2 : x.toNat < env.stackLimit.toNat ∨ top.toNat ≤ x.toNat := by
      rw [V.x2] at hr; unfold ReadOk at hr; omega
    rcases hW x hw with hs' | ⟨h3, h4⟩
    · rcases ho with h0 | ho | ⟨b, hb, hb1, hb2⟩
      · omega
      · rcases hs' with h | h | h | h <;> omega
      · obtain ⟨c1, c2, -⟩ := allocAt_block hA (hl b hb)
        rcases hs' with h | h | h | ⟨-, -, hp⟩
        · omega
        · exact h
        · omega
        · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega
  · have hbl := hl b (V.pre.2.1.1 b hb)
    obtain ⟨c1, c2, c3⟩ := allocAt_block hA hbl
    rcases hW x hw with (⟨h5, h6⟩ | h | h | ⟨-, -, hp⟩) | ⟨h3, h4⟩
    · omega
    · exact h
    · omega
    · exact hp ⟨b, V.pre.2.1.1 b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
    · omega


/-- **`G6` from `Tm3` across the grow** (labels 2242 to 2245 and 2472 to 2476): the claims' `Vec` at its new buffer
of capacity four, the heap with the new buffer in place of the old one. -/
theorem g6_mk {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 : List Hole} {g g' : Rv64mc.Heap.Llff.LHeap} {τ q : Nat}
    {ptrW : Word} {m1 : MachineState} {R1 : Reg → Word}
    (h : Tm3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2)
    (hA : AllocAt env.alloc m g live) (hτ : τ ≤ τ0 + (spentTo l bc 7 + allocP (GenF.Layouts.E.byteSize * l.logMemory)))
    (hbfe : bf = ⟨ptrW.toNat, alignSize (48 * 2)⟩) (hcap' : m.getMem (spOf R0 + 776#64) = 2#64)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [bf] (top + 18446744073709550128#64)
      (fun x => x = spOf R0 + 776#64 ∨ x = spOf R0 + 776#64 + 8)) m m1)
    (hN : GrowNew env g live τ 2 ptrW.toNat 4 8 48 q g' m1) (hm4 : memNat m1 (spOf R0 + 776#64).toNat = 4)
    (hmq : memNat m1 ((spOf R0 + 776#64).toNat + 8) = q) (hcp : Copied m m1 ptrW.toNat q (48 * 2))
    (r2 : R1 .x2 = spOf R0) (r8 : R1 .x8 = regs .x18) (r9 : R1 .x9 = 2#64) (r19 : R1 .x19 = 4#64)
    (rk : R1 .x21 = regs .x21 ∧ R1 .x22 = regs .x22 ∧ R1 .x23 = regs .x23 ∧ R1 .x25 = regs .x25 ∧
      R1 .x26 = regs .x26 ∧ R1 .x27 = regs .x27) :
    G6 env l t bs live0 R0 m0 τ0 (growLive live 2 ptrW.toNat 48 q 4) R1 m1 bc bL wb bp bm M tf liveV regsV mV b0 b1
      ⟨q, alignSize (48 * 4)⟩ b2 := by
  rw [← V.sp_eq] at hf
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have tA : (spOf R0 + 776#64).toNat = (spOf R0).toNat + 0x308 := V.frame_toNat (c := 0x308) (by decide)
  have tB : (spOf R0 + 776#64 + 8).toNat = (spOf R0).toNat + 0x310 := by
    have e8 : (8 : Word).toNat = 8 := rfl
    rw [BitVec.toNat_add, tA, e8]; omega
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
  have mF : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2 :=
    fun e he => List.mem_append_left _ (List.mem_append_left _ he)
  have m2 : ∀ e ∈ b2, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2 := fun e he => List.mem_append_right _ he
  have m01 : ∀ e ∈ b0 ++ b1, e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2 := fun e he =>
    List.mem_append_left _ (List.mem_append_right _ (List.perm_append_comm.subset he))
  have hbf : bf ∈ own := by rw [eo]; simp
  have hout : ∀ x, (x = spOf R0 + 776#64 ∨ x = spOf R0 + 776#64 + 8) →
      (spOf R0).toNat + 0x308 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x318 := by
    rintro x (rfl | rfl) <;> omega
  have hkB : ∀ e ∈ finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0) ++ b2, ∀ y : Word, e.addr ≤ y.toNat →
      y.toNat < e.addr + e.size → m1.getMem y = m.getMem y := fun e he y h1 h2 =>
    hf y (growW_blk hA (hml e he) (hne e he) h1 h2 (fun x hx => by have := hout x hx; omega))
  have hkF : ∀ y : Word, (spOf R0).toNat ≤ y.toNat → y.toNat < top.toNat →
      (y.toNat < (spOf R0).toNat + 0x308 ∨ (spOf R0).toNat + 0x318 ≤ y.toNat) → m1.getMem y = m.getMem y :=
    fun y h1 h2 h3 => hf y (by
      rintro (⟨-, h⟩ | h | h | ⟨-, h, -⟩)
      · omega
      · have := hout y h; omega
      · omega
      · omega)
  have hW : ∀ x, MayWriteH env.stackLimit env.alloc live [bf] (spOf R0)
      (fun x => x = spOf R0 + 776#64 ∨ x = spOf R0 + 776#64 + 8) x →
      StepW env live0 (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx =>
    (growW_step hA hperm hbf hx).elim .inl fun ho => .inr (by have := hout x ho; omega)
  -- the ghost, the frame, the transcript
  have G1 := Vx.gf_keep h.gf hf fun x hx => by
    refine ⟨?_, fun e he ⟨k1, k2⟩ => growW_blk hA (hml e (mF e he)) (hne e (mF e he)) k1 k2
      (fun x hx => by have := hout x hx; omega) hx⟩
    rcases hx with ⟨-, h⟩ | h | h | ⟨-, h, -⟩
    · exact .inl h
    · exact .inr (hout x h).1
    · exact .inl (by omega)
    · exact .inl (by omega)
  have F1 := V.fr_keep h.fr hf (fun x hx => (hW x hx).elim .inl fun h => .inr (.inl h)) (fun _ h => h)
    (Nat.le_refl _) r2
  have T1 := V.tr_keep' h.transcript h.fr.proof hA hf hW
    (fun b hb => hperm.symm.subset (List.mem_append_right _ hb)) (Nat.le_refl _)
  -- the header's new words
  have hq64 : q < 2 ^ 64 := by have := hN.hi; omega
  have eq : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; omega
  have w0 : m1.getMem (spOf R0 + 776#64) = 4#64 := by
    apply BitVec.eq_of_toNat_eq; rw [← memNat_word rfl, hm4]; rfl
  have t784 : (spOf R0 + 784#64).toNat = (spOf R0 + 776#64).toNat + 8 := by
    rw [show (784#64 : Word) = BitVec.ofNat 64 0x310 from rfl, V.frame_toNat (by decide), tA]
  have w8 : m1.getMem (spOf R0 + 784#64) = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq; rw [← memNat_word t784, hmq, eq]
  have w16 : m1.getMem (spOf R0 + 792#64) = m.getMem (spOf R0 + 792#64) := hkF _
    (by rw [show (792#64 : Word) = BitVec.ofNat 64 0x318 from rfl, V.frame_toNat (by decide)]; omega)
    (by rw [show (792#64 : Word) = BitVec.ofNat 64 0x318 from rfl, V.frame_toNat (by decide)]; omega)
    (.inr (by rw [show (792#64 : Word) = BitVec.ofNat 64 0x318 from rfl, V.frame_toNat (by decide)]))
  have ea : ∀ o : Nat, o < 24 → spOf R0 + 0x308#64 + BitVec.ofNat 64 o = spOf R0 + BitVec.ofNat 64 (0x308 + o) :=
    fun o _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hbf8 : bf.addr % 8 = 0 := (allocAt_block hA (hperm.symm.subset (List.mem_append_left _ hbf))).2.2
  obtain ⟨hcl, -⟩ := claims_grow (q := BitVec.ofNat 64 q) (cap := 2) (nc := 4) h.claims
    (by rw [ea _ (by decide)]; exact hcap') (by decide) (by decide) hbf8 (by rw [eq]; exact hN.al8) (by decide)
    (by decide) (by have := hN.hi; rw [eq]; omega) (by rw [ea _ (by decide)]; exact w0)
    (by rw [ea _ (by decide)]; exact w8) (by rw [ea _ (by decide)]; exact w16)
    (by rw [eq, hbfe]; exact hcp) fun y ⟨e, he, k1, k2⟩ => hkB e (m01 e he) y k1 k2
  rw [eq] at hcl
  -- the heap
  have H0 : HeapAt env live0 τ0 live m ((finOwn bL wb bp bm R0 regsV mV ++ (b1 ++ b0)) ++
      ⟨ptrW.toNat, alignSize (48 * 2)⟩ :: b2) (spentTo l bc 7 + allocP (GenF.Layouts.E.byteSize * l.logMemory)) := by
    rw [← hbfe, ← eo]; exact h.heap
  have H1 := HeapAt.grow H0 hτ (by decide) hN
  have e9 : spentTo l bc 9 = spentTo l bc 7 + allocP (GenF.Layouts.E.byteSize * l.logMemory) + alignSize (48 * 4) := by
    rw [spentTo_nine]; rfl
  refine ⟨G1, F1, r8.trans h.x18, r9, r19, ⟨rk.1.trans h.rk.1, rk.2.1.trans h.rk.2.1, rk.2.2.1.trans h.rk.2.2.1,
    rk.2.2.2.1.trans h.rk.2.2.2.1, rk.2.2.2.2.1.trans h.rk.2.2.2.2.1, rk.2.2.2.2.2.trans h.rk.2.2.2.2.2⟩,
    by rw [ea _ (by decide)]; exact w0, hcl, ?_, ?_, T1, h.mem_len⟩
  · refine ColumnClaimAtH.move h.c2 (by rw [V.frame_toNat (c := 0x3c0) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x3c0) (by decide)]; omega) (fun j hj => ?_)
      fun e he y k1 k2 => hkB e (m2 e he) y k1 k2
    rw [show spOf R0 + 0x3c0#64 + BitVec.ofNat 64 (8 * j) = spOf R0 + BitVec.ofNat 64 (0x3c0 + 8 * j) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    have := V.frame_toNat (R0 := R0) (c := 0x3c0 + 8 * j) (by omega)
    exact hkF _ (by omega) (by omega) (.inr (by omega))
  · rw [e9]; simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using H1

end Vx

set_option maxRecDepth 4000 in
/-- **Labels 2242 to 2245 and 2472 to 2476**: the first `push` finds the claims full and grows them to four; to
`G6` at 2246. -/
theorem b25d (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nG : Nat}
    (hG : GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx nG) (hnG : 0x5d0 + nG ≤ need)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 : List Hole}
    (h : Tm3 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2)
    (hk : ∀ live' regs' m' bf',
      G6 env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm M tf liveV regsV mV b0 b1 bf' b2 →
      Run p i Q ret top rest m0 4492 regs' m') :
    Run p i Q ret top rest m0 4484 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hx2 := V.x2
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hae := V.hae
  have e308 : top + 18446744073709550904#64 = spOf R0 + 0x308#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e310 : top + 18446744073709550912#64 = spOf R0 + 0x310#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e318 : top + 18446744073709550920#64 = spOf R0 + 0x318#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have t308 := V.frame_toNat (R0 := R0) (c := 0x308) (by decide)
  have g308 := hdr_win V (nD := 0) (c := 0x308) V.need hw (by decide) (by decide)
  have g318 := hdr_win V (nD := 0) (c := 0x318) V.need hw (by decide) (by decide)
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  -- the claims' header
  have hcl := h.claims
  unfold ColumnClaimsAtH at hcl
  obtain ⟨cap, ptrW, buf, ebs, hc0, hp0, hl0', hle, hlt, hov, hbuf, hlen, -, hbs⟩ := hcl
  simp only [GenF.Layouts.ColumnClaim.byteSize, List.length_cons, List.length_nil] at hl0' hle hov hbuf
  have ec : cap = 2 := by
    have := congrArg BitVec.toNat (hc0.symm.trans h.cap)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; exact this
  subst ec
  rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · omega
  obtain ⟨rfl, hrest⟩ : bf = b ∧ b0 ++ b1 = ebs.flatten := by simpa using hbs
  have hbfe : bf = ⟨ptrW.toNat, alignSize (48 * 2)⟩ := by
    obtain ⟨x, y⟩ := bf; simp only at hba hbs'; rw [hba, hbs']
  have hbfl : bf ∈ live := h.heap.perm.symm.subset (by simp)
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hc0 hp0 hl0'
  -- the grow's site
  have hown : oldBlocks 2 ptrW.toNat 48 = [bf] := by simp [oldBlocks, hbfe]
  have hg := hG.siteHdr hae (g := g) (lv := live) hτg (a := top + 18446744073709550904#64) (cap := 2)
    (ptr := ptrW.toNat) (s := 48) (n := 4) hown
  have hB : spentTo l bc 7 + allocP (GenF.Layouts.E.byteSize * l.logMemory) + alignSize (48 * 4) ≤ vbbP l bc := by
    have := spentTo_le l bc (k := 9) (by decide)
    rw [spentTo_nine] at this
    simpa [GenF.Layouts.ColumnClaim.byteSize] using this
  have hAS : AllocAtS env m g live := AllocAtS.intro hA
  have hcap' : m.getMem (spOf R0 + 776#64) = 2#64 := hc0
  have hptr' : m.getMem (spOf R0 + 784#64) = ptrW := by rw [← hp0, BitVec.add_assoc]; rfl
  have hlen' : m.getMem (spOf R0 + 792#64) = 2#64 := by rw [← hl0', BitVec.add_assoc]; rfl
  have t784 : (spOf R0 + 784#64).toNat = (spOf R0 + 776#64).toNat + 8 := by
    rw [show (784#64 : Word) = BitVec.ofNat 64 0x310 from rfl, show (776#64 : Word) = BitVec.ofNat 64 0x308 from rfl,
      V.frame_toNat (by decide), V.frame_toNat (by decide)]
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [4492] with [hL, hnG] using [hg]
  all_goals subst hP
  all_goals simp only [e308, e310, e318] at *
  all_goals try first
    | exact V.static h.fr.frame
    | (rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega)
  · refine ⟨rfl, ?_, ?_, rfl, ?_⟩
    · show memNat m (spOf R0 + 776#64).toNat = 2
      rw [memNat_word rfl, hcap']; rfl
    · show memNat m ((spOf R0 + 776#64).toNat + 8) = ptrW.toNat
      rw [← t784, memNat_word rfl, hptr']
    · show max (2 * memNat m (spOf R0 + 776#64).toNat) 4 = 4
      rw [memNat_word rfl, hcap']; rfl
  · simpa using hbfl
  · intro fr st r' m' hs hacc
    exact V.hstop fr st r' m' ⟨hs.1, .inl (stop_room hs.2 hτ hB)⟩ hacc
  · obtain ⟨q, g', hN, hm4, hmq, hcp⟩ := hret1_16
    refine hk _ _ _ _ (V.g6_mk h hA hτ hbfe hcap' (fun a ha => hret1_14 a ha) hN hm4 hmq hcp
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x9 ..).trans hlen')
      ((Tactic.rf_get_x19 ..).trans ?_) ⟨Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
        Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩) (hret1_17.trans hcd)
    apply BitVec.eq_of_toNat_eq; rw [← memNat_word rfl, hm4]; rfl
  · exact absurd (hlen'.trans hcap'.symm) hc

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25d
