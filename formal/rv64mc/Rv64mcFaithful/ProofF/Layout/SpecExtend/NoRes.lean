/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.NoRes

  **The outer loop's first state without a reserve** (`n ≤ cap - len`): the vector's own buffer, the entry's
  allocator and live set, the memory changed only in the frame since entry.

  ## Main results

  * `live_disj`, `own_perm`, `nores_ou`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Begin

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **Two blocks in use are apart.** -/
theorem live_disj {ae : AllocEnv} {m : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt ae m g lv)
    {a b : Hole} (ha : a ∈ lv) (hb : b ∈ lv) (hne : a ≠ b) : Disj a b := by
  have : Std.Symm Disj := ⟨fun _ _ h => h.symm⟩
  exact (List.pairwise_append.1 hA.1.2.2.1.disj).2.1.forall ha hb hne

/-- **The live set as the owned buffer and the rest.** -/
theorem own_perm {live : List Hole} {cap ptr sz : Nat} (h : ∀ b ∈ oldBlocks cap ptr sz, b ∈ live) :
    live.Perm (oldBlocks cap ptr sz ++ live.diff (oldBlocks cap ptr sz)) := by
  unfold oldBlocks at h ⊢
  split
  · simp
  · next hc =>
    simp only [hc, ↓reduceIte] at h
    rw [List.diff_cons, List.diff_nil, List.singleton_append]
    exact List.perm_cons_erase (h _ (List.mem_singleton_self _))

/-- The frame region of `spec_extend`. -/
abbrev FrR (top : Word) (a : Word) : Prop := top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat

/-- **No reserve**: the outer loop's first state over the vector's own buffer. -/
theorem nores_ou {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {h : LHeap}
    (hA : AllocAt env.alloc m0 h live) (hτ : h.list.hi ≤ τ) (hS0 : env.Static m0) {cap : Nat}
    (hcw : m0.getMem (R0 .x10) = BitVec.ofNat 64 cap) (hcapm : memNat m0 (R0 .x10).toNat = cap)
    (hlen : m0.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length) (hcap64 : cap < 2 ^ 64)
    (hpn : (m0.getMem (R0 .x10 + 8#64)).toNat + 24 * cap < 2 ^ 64)
    (hbuf : BufH (m0.getMem (R0 .x10 + 8#64)) (24 * cap) own)
    (harr : ArrH 24 FormAtH m0 (m0.getMem (R0 .x10 + 8#64)) fs ebsL)
    {M1 : MachineState} (hfr : FrameW (FrR top) m0 M1) (hsv : Saved top ret R0 M1)
    (s24 : M1.getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 src.length)
    (s32 : M1.getMem (top + 18446744073709551472#64) = R0 .x11) (hroom : src.length ≤ cap - fs.length)
    (hle : fs.length ≤ cap) {M2 : MachineState}
    (hk : ∀ y : Word, y.toNat ≠ top.toNat - 168 → y.toNat ≠ top.toNat - 160 → M2.getMem y = M1.getMem y)
    (hcode2 : M2.code = m0.code) :
    OuT env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL sbs 0
      cap (m0.getMem (R0 .x10 + 8#64)) own [] h live M2 := by
  have hw := F.win
  have hstk := F.stk
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  have hcan := hA.1.2.2.1
  have eb := hA.1.1
  have et := hA.1.2.1
  have hnd := F.nodup
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw hs8
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have hkf : ∀ y : Word, (y.toNat < top.toNat - 176 ∨ top.toNat ≤ y.toNat) → M1.getMem y = m0.getMem y :=
    fun y hy => hfr y fun ⟨h1, h2⟩ => by omega
  have hheap : ∀ b ∈ live, b.stop ≤ env.alloc.top := fun b hb => by
    obtain ⟨-, -, -, -, h2⟩ := hcan.block b hb
    omega
  have hown : ∀ b ∈ own, b ∈ live := F.hheap.choose_spec.2.1
  have hres : reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length = 0 := by
    rw [hcapm]; unfold reserveP; simp only [hroom, ↓reduceIte]
  have hfr2 : FrameW (FrR top) m0 M2 := fun a ha => by
    rw [hk a (by omega) (by omega)]
    exact hfr a ha
  have hc1 : M1.getMem (R0 .x10) = BitVec.ofNat 64 cap := (hkf (R0 .x10) (by omega)).trans hcw
  have hp1 : M1.getMem (R0 .x10 + 8#64) = m0.getMem (R0 .x10 + 8#64) := hkf (R0 .x10 + 8#64) (by rw [e8]; omega)
  have hl1 : M1.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length := (hkf (R0 .x10 + 16#64) (by rw [e16]; omega)).trans hlen
  have hle2 : fs.length + src.length ≤ cap := by omega
  refine ou_start F hsv s24 s32 hc1 hp1 hl1 hle2 hcap64 hpn hbuf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hk ?_ hcode2
  · -- the old elements: the buffer and the elements' blocks lie in the heap
    refine harr.keepF (by have := Nat.mul_le_mul_left 24 hle; omega) fun y hy => hkf y (.inl ?_)
    rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hm⟩
    · rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hb, hb1, hb2⟩
      · have : fs.length = 0 := by omega
        omega
      · have h3 := hheap b (hown b (by rw [hb]; exact List.mem_singleton_self b))
        have h4 := le_alignSize' (24 * cap)
        simp only [Hole.stop] at h3
        omega
    · have := hheap b (F.hebs b hb).1
      simp only [Hole.Mem, Hole.stop] at hm this
      omega
  · -- the source slice
    obtain ⟨ebs, hn, harrS, rfl⟩ := formSliceAtH_arr F.hsl
    have harrS' := harrS.keepF hn fun y hy => by
      refine hkf y ?_
      rcases hy with ⟨h1, h2⟩ | ⟨b, hb, hm⟩
      · rcases F.hsrc with h0 | ⟨-, ⟨h3, -⟩ | ⟨b, hb, -, h3, h4⟩⟩
        · omega
        · exact .inr (by omega)
        · have := hheap b hb
          exact .inl (by omega)
      · have := hheap b (F.hsbs b hb).1
        simp only [Hole.Mem, Hole.stop] at hm this
        exact .inl (by omega)
    exact ⟨ebs, hn, harrS'.1, harrS'.2, rfl⟩
  · exact allocAt_keep hA hfr fun a ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  · have h' := own_perm (live := live) (cap := memNat m0 (R0 .x10).toNat)
      (ptr := memNat m0 ((R0 .x10).toNat + 8)) (sz := 24) (by rw [← F.hown]; exact hown)
    rw [← F.hown] at h'
    exact h'
  · rw [hres]; omega
  · exact fun b hb => ⟨.inr hb, fun hl => absurd (hown b hb) hl⟩
  · -- the owned buffer is apart from the header
    intro b hb
    have hbl := hown b hb
    obtain ⟨-, hsw⟩ := F.self_where
    rcases hsw with ⟨h1, -⟩ | ⟨-, -, c, hc, hco, hc1, hc2⟩
    · have := hheap b hbl; omega
    · have hne : b ≠ c := fun e => hco (e ▸ hb)
      have := live_disj hA hbl hc hne
      simp only [Disj, Hole.stop] at this hc2 ⊢
      omega
  · exact hfr.mono fun a ⟨h1, h2⟩ => .inl ⟨by omega, by rw [F.hsp]; omega⟩
  · rw [hcapm]; unfold specExtendCap; simp only [hroom, ↓reduceIte]
  · exact EnvH.static_frameW hS0 hfr2 fun a ⟨h1, h2⟩ => .inr (by omega)

end Rv64mc.ProofF.Layout.SpecExtend
