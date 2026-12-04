/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.KKS

  **What `GKT`'s segments share**: the state `KM` at labels 850 and 872 (table `t`'s `vec![height; width]` built,
  before the kappas' `reserve` and `memcpy`), `Post0` through a free of one of its extra blocks (`post0_free`), through
  a call swapping its extra blocks (`post0_rsv`), at new registers (`post0_regs`), and the Model's kappas after one
  more table (`kap_succ`).

  ## Main results

  * `KM`, `post0_free`, `post0_rsv`, `post0_regs`, `base_cpyB`, `bufW_app`, `kap_succ`, `wd_pos`, `htt_le`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BIx
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl tab)

/-- Table `t`'s width. -/
abbrev wd (t : Nat) : Nat := (tab t).width

/-- Table `t`'s height, `heights[opcode]`. -/
abbrev htt (rows : List Word) (t : Nat) : Nat := (hts rows).getD (tab t).opcode 0

/-- The kappas' capacity before table `t`. -/
abbrev kc (t : Nat) : Nat := capAfter 5 5 ((tablesRust.take t).map (·.width))

/-- **Table `t`'s `vec![height; width]` built** (labels 850 and 872): `KT`'s facts with the kappas at capacity `c`,
the new buffer at `s9` (capacity `w = s3 = s7`, `s8 = 8 w`) holding `w` heights and owning `bt`, `s4 = 6`;
`TABLE_WIDTHS` at `s1` in the static data (`KT` states only its words in memory, which the part's writes may not
keep: see the report on `KT`). -/
def KM (V : Ent) (D t c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  t < 6 ∧ ∃ bK bt, Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bK ++ bt) r M g lv ∧
    M.getMem (sl V.sp 0x1c0) = BitVec.ofNat 64 c ∧ M.getMem (sl V.sp 0x1c8) = r .x21 ∧
    BufW 8 UEl M (r .x21) c (kapE V.R0 V.m0 V.rows t) bK ∧
    r .x22 = BitVec.ofNat 64 (kapE V.R0 V.m0 V.rows t).length ∧ M.getMem (sl V.sp 0x1d0) = r .x22 ∧
    BufW 8 UEl M (r .x25) (wd t) (List.replicate (wd t) (htt V.rows t)) bt ∧
    r .x19 = BitVec.ofNat 64 (wd t) ∧ r .x23 = BitVec.ofNat 64 (wd t) ∧ r .x24 = BitVec.ofNat 64 (8 * wd t) ∧
    r .x27 = tP V.sp M t ∧ r .x8 = tP V.sp M 6 ∧ r .x9 = 0xa0001258#64 ∧
    (∀ i, i < 6 → (r .x9 + BitVec.ofNat 64 (8 * i), BitVec.ofNat 64 (tableWidthsRust.getD i 0)) ∈ V.env.data) ∧
    r .x18 = 0x7ffffffffffffff8#64 ∧ r .x26 = 0xa0002010#64 ∧ r .x20 = 6#64

/-- Every table has columns. -/
theorem wd_pos : ∀ t, t < 6 → 0 < wd t := by decide +kernel

/-- Every height is at most `64`. -/
theorem htt_le (rows : List Word) (t : Nat) : htt rows t ≤ 64 := by
  have hall : ∀ x ∈ hts rows, x ≤ 64 := by
    intro x hx
    unfold hts at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hx
    have hb : b ∈ tableLogFloorsRust := (List.of_mem_zip hab).2
    have : b ≤ 9 := by simp [tableLogFloorsRust] at hb; omega
    have := FH.log_le a
    simp only; omega
  unfold htt
  rw [List.getD_eq_getElem?_getD]
  cases h : (hts rows)[(tab t).opcode]? with
  | none => simp
  | some x => simpa using hall x (List.mem_of_getElem? h)

/-- **The kappas after one more table**: table `t`'s width copies of its height appended. -/
theorem kap_succ (lm lb : Nat) (rows : List Word) {t : Nat} (ht : t < 6) :
    kap lm lb rows (t + 1) = kap lm lb rows t ++ List.replicate (wd t) (htt rows t) := by
  unfold kap columnKappasRust
  rw [take_succ_tab ht, List.foldl_append]
  rfl

/-- **A free site of one of `Post0`'s extra blocks**: after `deallocate` and the `used` update, `Post0` without the
block, and the frame slots and the words of the blocks still in use kept. -/
theorem post0_free {V : Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V.toEnt need fd) {D : Nat}
    {Bt : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {b : Hole}
    (hP : Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D Bt r M g lv) (hb : b ∈ Bt) {regs r1 : Reg → Word}
    {m1 : MachineState} (h2 : regs .x2 = V.sp) (h10 : (regs .x10).toNat = V.env.alloc.heap + 8)
    (h11 : (regs .x11).toNat = b.addr) (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) (r' : Reg → Word) (e2 : r' .x2 = V.sp) :
    ∃ g', Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (Bt.erase b) r'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b) ∧
      Frame.Kp lay V.toEnt (lv.erase b) M (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  obtain ⟨_, _, _, _, _, ⟨hB0, -⟩, -⟩ := id hP
  obtain ⟨-, -, hKp⟩ := Frame.free_post hC hB0 (b := b) (by simp [hb]) (Frame.Kp.refl lv M) h2 h10 h11 h13 hf hpost
    hS hc
  obtain ⟨g', hP1⟩ := post0_gen (Bt' := Bt.erase b) (r' := r') hP (fun X hX hB => by
      have hbX : b ∉ X := fun h => hX b h hb
      obtain ⟨g', hB', -⟩ := Frame.free_post hC hB (b := b) (by simp [hb]) (Frame.Kp.refl lv M) h2 h10 h11 h13 hf
        hpost hS hc
      refine ⟨g', ?_⟩
      have := hB' r' e2 trivial
      rwa [List.erase_append_right _ hbX] at this)
    (fun o ho => hKp.1 o (by
      simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; show o < 0x240; omega))
    (fun c hc hn y hy => hKp.2 c ((List.mem_erase_of_ne fun e => hn (by rw [e]; exact hb)).2 hc) y hy)
  exact ⟨g', hP1, hKp⟩

/-- **`Post0` through a call that swaps its extra blocks `Bt` for `Bt'`**: the base after the call over the same
other blocks `Bo`, `Post0`'s slots outside the call's `[o, o + n)` and the words of `Bo` kept. -/
theorem post0_rsv {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {rows : List Word} {D D' : Nat} {Bt Bt' Bo : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g g' : LHeap} {lv lv' : List Hole} (hP : Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv)
    (hB : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ Bt) r M g lv)
    (hB' : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D' (Bo ++ Bt') r' M' g' lv')
    {o n : Nat} (hK : Frame.KpO lay V Bo o n M M') (ho : ∀ o' ∈ p0slots, o' < o ∨ o + n ≤ o') :
    ∃ g'', Post0 V.env V.sp V.R0 V.m0 V.live V.τ rows D' Bt' r' M' g'' lv' := by
  have hkeep : ∀ c ∈ lv, c ∉ Bt → ∀ y : Word, c.Mem y.toNat → M'.getMem y = M.getMem y :=
      fun c hc hn y hy => by
    have := hB.heap.2.1.subset hc
    simp only [List.mem_append] at this
    rcases this with (h | h) | h
    · exact hK.2 c h y hy
    · exact absurd h hn
    · exact live_keep hC hB hB' h hy
  exact post0_gen (Bt' := Bt') (r' := r') (M' := M') (D' := D') (lv' := lv') hP
    (fun X _ hX => ⟨g', by
      have hp : X.Perm Bo := by
        have := hX.heap.2.1.symm.trans hB.heap.2.1
        rw [List.append_assoc, List.append_assoc] at this
        exact (List.perm_append_right_iff _).1 this
      exact Frame.base_perm hB' (hp.symm.append_right Bt')⟩)
    (fun o' ho' => hK.1 o' (by
      simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho'; show o' < 0x240; omega) (ho o' ho'))
    hkeep

/-- **`Post0` at new registers** keeping `sp`. -/
theorem post0_regs {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ : Nat}
    {rows : List Word} {D : Nat} {Bt : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hP : Post0 env sp R0 m0 live τ rows D Bt r M g lv) (h2 : r' .x2 = sp) :
    Post0 env sp R0 m0 live τ rows D Bt r' M g lv := by
  simpa using post0_trans (Bn := []) (r' := r') (M' := M) (D' := D) (g' := g) (lv' := lv) hP
    (fun B _ hB => by simpa using ({ hB with hsp := h2 } : Frame.BaseG lay env sp R0 m0 live τ D B r' M g lv))
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-- **A buffer of `usize`s extended within its capacity**: its first words kept, `w` copies of `h` after them. -/
theorem bufW_app {M M' : MachineState} {p : Word} {c : Nat} {K : List Nat} {bs : List Hole} {w h : Nat}
    (hK : BufW 8 UEl M p c K bs) (hr : K.length + w ≤ c) (hh : h < 2 ^ 64)
    (hkeep : ∀ i, i < K.length → M'.getMem (p + BitVec.ofNat 64 (8 * i)) = M.getMem (p + BitVec.ofNat 64 (8 * i)))
    (hnew : ∀ i, i < w → M'.getMem (p + BitVec.ofNat 64 (8 * (K.length + i))) = BitVec.ofNat 64 h) :
    BufW 8 UEl M' p c (K ++ List.replicate w h) bs := by
  obtain ⟨buf, ebs, hle, hc, hpc, hbuf, hl, hE, rfl⟩ := hK
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (hE k (hl ▸ hk) hk).2.2
  refine ⟨buf, List.replicate (K.length + w) [], by simp; omega, hc, hpc, hbuf, by simp, fun k hk _ => ?_,
    by simp [hfl]⟩
  by_cases hkK : k < K.length
  · rw [List.getElem_append_left hkK]
    have := hE k hkK (hl ▸ hkK)
    exact ⟨this.1, (hkeep k hkK).trans this.2.1, by simp⟩
  · rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_replicate]
    refine ⟨hh, ?_, by simp⟩
    have := hnew (k - K.length) (by simp at hk; omega)
    rwa [show K.length + (k - K.length) = k by omega] at this

/-- A word of a block in use is outside every other block in use. -/
theorem notMem_live {env : EnvH} {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt env.alloc M g lv)
    {b c : Hole} (hb : b ∈ lv) (hc : c ∈ lv) (hne : c ≠ b) {y : Word} (hy : c.Mem y.toNat) : ¬ b.Mem y.toNat :=
  fun h => store_out hA hb hc hne h hy rfl

/-- **`BaseG` through a copy into a block it lists**: writes inside the block and on the stack below `sp` (a
`memcpy`'s), the registers' invariant given. -/
theorem base_cpyB {Λ : Frame.Lay} {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}
    (hC : Frame.Ctx Λ V need fd) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {b : Hole}
    (hb : b ∈ B)
    (hf : FrameW (fun a => b.Mem a.toNat ∨ (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) (hkr : Λ.Kr V.R0 r') :
    Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv := by
  obtain ⟨-, hkm, -, ⟨hA, hp, hbs, hhi⟩, hF, hst, hcd⟩ := hB
  have hfr := hC.fr
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  have hbn : b ∉ V.live := (hbs b hb).1
  have hk := hA.1.2.2.1.block b hbl
  have hbot := hA.1.1
  have htp := hA.1.2.1
  have hlay := V.env.layout
  have hok := V.env.alloc_ok.2.2.2.2
  have hss := V.env.stat_le_stack
  have hae := hC.hae
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  simp only [Hole.stop, minSize] at hk
  have hbh := Frame.blk_heap hC hA hbl
  refine ⟨h2, hC.km M M' (fun o ho _ => hf _ fun hm => by
      have := Frame.sl_toNat hC ho; simp only [Hole.Mem, Hole.stop] at hm; omega) hkm, hkr,
    ⟨allocAt_keep' hA hf fun a ha => ⟨?_, fun h hh hm => ?_⟩, hp, hbs, hhi⟩,
    FrameW.trans hF hf fun a ha => ?_, V.env.static_frameW hst hf fun a ha => ?_, hc.trans hcd⟩
  · rcases ha with ha | ha
    · simp only [Hole.Mem, Hole.stop] at ha; rw [hae]; simp only [AllocEnv.image]; omega
    · rw [hae]; simp only [AllocEnv.image]; omega
  · rcases ha with ha | ha
    · exact (hole_free hA.1 hh hm).2.2 b hbl ha
    · have hk' := hA.1.2.2.1.hole h hh
      simp only [Hole.Mem, Hole.stop] at hm hk'
      omega
  · rcases ha with ha | ha
    · simp only [Hole.Mem, Hole.stop] at ha
      refine StepW.free (by omega) (by omega) fun c hc hm => ?_
      have hd := Layout.live_disj hA hbl (hp.symm.subset (List.mem_append_right _ hc))
        (fun h => hbn (h ▸ hc))
      simp only [Disj, Hole.Mem, Hole.stop] at hd hm
      omega
    · exact StepW.stack ha.1 (by rw [toNat_add_ofNat (by omega)]; omega)
  · rcases ha with ha | ha
    · simp only [Hole.Mem, Hole.stop] at ha; omega
    · omega

end Rv64mc.ProofF.Layout.BuildLayout
