/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig.Grow

  What a `grow_one` of one of `derive_config`'s two vectors leaves, read off its contract's post
  (`GrowSpecT.contractTH`): the heap with the new buffer for the old (`hs_grow`, the allocator's top bounded by
  `post_hi`), the old words copied (`copied_word`).

  ## Main definitions

  * `spent`, `capOf`

  ## Main results

  * `post_hi`, `growLive_ne`, `hs_grow`, `copied_word`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.AllocR

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps (growLive Copied hdrCap hdrPtr)

/-- What a vector of capacity `c` has asked of the allocator so far: `1`, then `4`, then `8` words. -/
def spent (c : Nat) : Nat := if c = 1 then 16 else if c = 4 then 48 else 112

/-- The capacity with `n` levels at the loop's head. -/
def capOf (n : Nat) : Nat := if n ≤ 4 then 4 else 8

/-- **A heap post bounds the allocator's top**: at most `τ + D`, from the entry's bound. -/
theorem post_hi {ae : AllocEnv} {live own : List Hole} {τ D : Nat} {spec : List Hole → Prop} {m m' : MachineState}
    (hpre : HeapPre ae live own τ m) (hpost : HeapPost ae live own τ D spec m') (hbt : ae.bottom ≤ ae.top) :
    ∃ h' live', AllocAt ae m' h' live' ∧ PostRel live own τ D live' ∧ spec live' ∧ h'.list.hi ≤ τ + D := by
  have hb : ae.bottom ≤ τ := by
    obtain ⟨h, hat, -, hτ⟩ := hpre
    have := GhostOk.bottom_le_hi hat.1 hbt
    rw [hat.1.1] at this
    omega
  by_cases hr : τ + D ≤ ae.top
  · exact HeapPost.hi_le hpre hpost hr hb
  · obtain ⟨h', live', hat', hr', hs⟩ := hpost
    exact ⟨h', live', hat', hr', hs, by have := hat'.1.2.2.1.hi_le_top; have := hat'.1.2.1; omega⟩

/-- **A grow's live set**, the old buffer there. -/
theorem growLive_ne {lv : List Hole} {c p q nc : Nat} (hc : c ≠ 0) :
    growLive lv c p 8 q nc = (⟨q, alignSize (8 * nc)⟩ :: lv).erase ⟨p, alignSize (8 * c)⟩ := by
  simp [growLive, hc]

/-- **The heap after a grow**: the new buffer `new` for `old` among the vectors' blocks, new and ending at most the
grow's drift above the entry's bound. -/
theorem hs_grow {env : EnvH} {live lv lv' bufs bufs' : List Hole} {τ B D : Nat} {M' : MachineState} {g' : LHeap}
    {old new : Hole} (hA' : AllocAt env.alloc M' g' lv') (hr : PostRel lv [old] (τ + B) D lv')
    (hlv' : lv' = (new :: lv).erase old) (hnew : new ∉ lv) (hlv : lv.Perm (bufs ++ live)) (hold : old ∈ bufs)
    (hbufs' : (new :: bufs.erase old).Perm bufs') (hbuf : ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + B)
    (hhi : g'.list.hi ≤ τ + B + D) : HS env live τ (B + D) M' bufs' := by
  have holv : old ∈ lv := hlv.mem_iff.2 (List.mem_append_left _ hold)
  have hno : new ≠ old := fun e => hnew (e ▸ holv)
  have hlv'p : lv'.Perm (bufs' ++ live) := by
    rw [hlv', List.erase_cons_tail (by simpa using hno)]
    have h1 : (lv.erase old).Perm (bufs.erase old ++ live) := by
      have := hlv.erase old
      rwa [List.erase_append_left _ hold] at this
    exact (h1.cons new).trans (hbufs'.append_right live)
  refine ⟨g', lv', hA', hlv'p, fun b hb => ?_, by omega⟩
  rcases List.mem_cons.1 (hbufs'.symm.mem_iff.1 hb) with rfl | hb'
  · refine ⟨fun h => hnew (hlv.mem_iff.2 (List.mem_append_right _ h)), ?_⟩
    have := hr.2 b (hlv'p.mem_iff.2 (List.mem_append_left _ hb)) hnew
    omega
  · obtain ⟨h1, h2⟩ := hbuf b (List.mem_of_mem_erase hb')
    exact ⟨h1, by omega⟩

/-- **The words a grow copied**, at 8-aligned source and destination. -/
theorem copied_word {m m' : MachineState} {src dst : Word} {n : Nat} (hc : Copied m m' src.toNat dst.toNat n)
    (hs : src.toNat % 8 = 0) (hd : dst.toNat % 8 = 0) (hs' : src.toNat + n < 2 ^ 64) (hd' : dst.toNat + n < 2 ^ 64)
    {k : Nat} (hk : 8 * k + 8 ≤ n) :
    m'.getMem (dst + BitVec.ofNat 64 (8 * k)) = m.getMem (src + BitVec.ofNat 64 (8 * k)) := by
  have ed : dst + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (dst.toNat + 8 * k) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have es : src + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (src.toNat + 8 * k) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hdk : (BitVec.ofNat 64 (dst.toNat + 8 * k)).toNat = dst.toNat + 8 * k := by
    rw [BitVec.toNat_ofNat]; omega
  have hsk : (BitVec.ofNat 64 (src.toNat + 8 * k)).toNat = src.toNat + 8 * k := by
    rw [BitVec.toNat_ofNat]; omega
  rw [ed, es]
  apply eq_of_forall_extractByte
  intro j hj
  rw [← getByte_aligned (by rw [hdk]; omega) hj, ← getByte_aligned (by rw [hsk]; omega) hj,
    BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, Nat.add_assoc, Nat.add_assoc]
  exact hc (8 * k + j) (by omega)

/-- **A grow of one of the vectors** (`old`, `c` words at `pw`, its header at `a0`) through its contract's post:
the header's new capacity `max (2 c) 4` and pointer `q`, `q`'s block 8-aligned in the heap, the heap with it for
`old` among `bufs` (`bufs' q`), the old words copied. -/
theorem grow_step {env : EnvH} {live lv bufs : List Hole} {bufs' : Nat → List Hole} {τ B c : Nat}
    {M m1 : MachineState} {g : LHeap} {regs' r1 : Reg → Word} {pw : Word}
    (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ + B) (hlv : lv.Perm (bufs ++ live))
    (hbuf : ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + B) (hold : ⟨pw.toNat, alignSize (8 * c)⟩ ∈ bufs) (hc : c ≠ 0)
    (hcap : hdrCap regs' M = c) (hptr : hdrPtr regs' M = pw.toNat)
    (hpost : HeapPost env.alloc lv [⟨pw.toNat, alignSize (8 * c)⟩] (τ + B)
      (alignSize ((fun _ => 8) regs' * (fun regs m => max (2 * hdrCap regs m) 4) regs' M))
      (GrowPostH (fun _ => 8) (fun regs m => max (2 * hdrCap regs m) 4) lv [⟨pw.toNat, alignSize (8 * c)⟩]
        (τ + B) regs' M r1 m1) m1)
    (hbufs' : ∀ q, (⟨q, alignSize (8 * max (2 * c) 4)⟩ :: bufs.erase ⟨pw.toNat, alignSize (8 * c)⟩).Perm (bufs' q)) :
    ∃ q : Nat, memNat m1 (regs' .x10).toNat = max (2 * c) 4 ∧ memNat m1 ((regs' .x10).toNat + 8) = q ∧
      q % 8 = 0 ∧ env.alloc.bottom ≤ q ∧ q + alignSize (8 * max (2 * c) 4) ≤ env.alloc.top ∧
      HS env live τ (B + alignSize (8 * max (2 * c) 4)) m1 (bufs' q) ∧ Copied M m1 pw.toNat q (8 * c) := by
  simp only [hcap] at hpost
  have hpre : HeapPre env.alloc lv [⟨pw.toNat, alignSize (8 * c)⟩] (τ + B) M :=
    ⟨g, hA, fun b hb => by rw [List.mem_singleton.1 hb]; exact hlv.mem_iff.2 (List.mem_append_left _ hold), hτ⟩
  obtain ⟨g', lv', hA', hr, ⟨⟨hl', hnew⟩, hcp, hcopy⟩, hhi⟩ := post_hi hpre hpost env.alloc_ok.2.1
  simp only [hcap, hptr] at hl' hcp hcopy hnew
  rw [growLive_ne hc] at hl'
  refine ⟨_, hcp, rfl, ?_, ?_, ?_, hs_grow hA' hr hl' hnew hlv hold (hbufs' _) hbuf (by omega), hcopy⟩
  · have := hA'.1.2.2.1.block _ (by rw [hl']; exact (List.mem_erase_of_ne (by
      intro e; exact hnew (e ▸ hlv.mem_iff.2 (List.mem_append_left _ hold)))).2 (List.mem_cons_self ..))
    exact Nat.mod_eq_zero_of_dvd this.2.1
  · have := hA'.1.2.2.1.block _ (by rw [hl']; exact (List.mem_erase_of_ne (by
      intro e; exact hnew (e ▸ hlv.mem_iff.2 (List.mem_append_left _ hold)))).2 (List.mem_cons_self ..))
    have e1 := hA'.1.1
    simp only [Hole.stop] at this
    omega
  · have := hA'.1.2.2.1.block _ (by rw [hl']; exact (List.mem_erase_of_ne (by
      intro e; exact hnew (e ▸ hlv.mem_iff.2 (List.mem_append_left _ hold)))).2 (List.mem_cons_self ..))
    have e2 := hA'.1.2.1
    simp only [Hole.stop] at this
    omega

theorem hdrCap_of {regs : Reg → Word} {M : MachineState} {A w : Word} (h : regs .x10 = A) (hw : M.getMem A = w) :
    hdrCap regs M = w.toNat := by
  unfold hdrCap; rw [h, memNat_word rfl, hw]

theorem hdrPtr_of {regs : Reg → Word} {M : MachineState} {A B w : Word} (h : regs .x10 = A)
    (hB : B.toNat = A.toNat + 8) (hw : M.getMem B = w) : hdrPtr regs M = w.toNat := by
  unfold hdrPtr; rw [h, memNat_word hB, hw]

/-- **A larger bound.** -/
theorem HS.mono {env : EnvH} {live : List Hole} {τ B B' : Nat} {M : MachineState} {bufs : List Hole}
    (h : HS env live τ B M bufs) (hB : B ≤ B') : HS env live τ B' M bufs := by
  obtain ⟨g, lv, hA, hp, hb, hτ⟩ := h
  exact ⟨g, lv, hA, hp, fun b hm => ⟨(hb b hm).1, by have := (hb b hm).2; omega⟩, by omega⟩

/-- `log_n - 12` shifted right twice: the ladder's count of four-folds, `(a + 4) / 4` for `log_n = a + 16`. -/
theorem shr_c {x : Word} {a : Nat} (hx : x.toNat = a + 16) :
    (x + 18446744073709551604#64) >>> 2 = BitVec.ofNat 64 ((a + 4) / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hx,
    show (18446744073709551604#64 : Word).toNat = 18446744073709551604 from rfl, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- **A grow keeps the frame's words** at or above the caller's `sp` but its header's two. -/
theorem grow_keep_stk {env : EnvH} {lv own : List Hole} {regs' : Reg → Word} {M m1 : MachineState} {x : Word}
    (hF : FrameW (HeapW env lv own (fun regs _ a => a = regs .x10 ∨ a = regs .x10 + 8) regs' M) M m1)
    (hsl : env.stackLimit.toNat ≤ (regs' .x2).toNat) (hx1 : (regs' .x2).toNat ≤ x.toNat) (hx2 : x ≠ regs' .x10)
    (hx3 : x ≠ regs' .x10 + 8) : m1.getMem x = M.getMem x := by
  have hlay := env.layout
  have hss := env.stat_le_stack
  refine hF x fun hw => ?_
  rcases hw with h | h | h | h
  · omega
  · rcases h with h | h
    · exact hx2 h
    · exact hx3 h
  · omega
  · omega

/-- A header word read back as the number `memNat` gives. -/
theorem word_of_memNat {m : MachineState} {a : Word} {n : Nat} (h : memNat m a.toNat = n) (hn : n < 2 ^ 64) :
    m.getMem a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [← memNat_word rfl, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **A store on the stack or into one of the vectors' blocks keeps the heap.** -/
theorem HS.setMem {env : EnvH} {live : List Hole} {τ B : Nat} {M : MachineState} {bufs : List Hole} {x v : Word}
    (h : HS env live τ B M bufs) (hx : env.stackLimit.toNat ≤ x.toNat ∨ ∃ b ∈ bufs, b.Mem x.toNat) :
    HS env live τ B (M.setMem x v) bufs := by
  obtain ⟨g, lv, hA, hp, hb, hτ⟩ := h
  refine ⟨g, lv, ?_, hp, hb, hτ⟩
  rcases hx with hx | ⟨b, hb', hm⟩
  · exact allocAt_store hA hx
  · exact allocAt_blk hA (hp.mem_iff.2 (List.mem_append_left _ hb')) hm

/-- **A store into one of the vectors' blocks is in `Wp`.** -/
theorem HS.wp {env : EnvH} {live : List Hole} {τ B : Nat} {M : MachineState} {bufs : List Hole} {top sret x : Word}
    (h : HS env live τ B M bufs) {b : Hole} (hb : b ∈ bufs) (hx : b.Mem x.toNat) : Wp env live top sret x := by
  obtain ⟨g, lv, hA, hp, hbs, -⟩ := h
  exact Wp.blk hA (hp.mem_iff.2 (List.mem_append_left _ hb)) (hbs b hb).1
    (fun c hc => hp.mem_iff.2 (List.mem_append_right _ hc)) hx

end Rv64mc.ProofF.Whir.DeriveConfig
