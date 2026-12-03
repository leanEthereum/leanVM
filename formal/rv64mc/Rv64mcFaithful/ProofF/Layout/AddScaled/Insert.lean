/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Insert

  **The insert path, composed** (from the search's `INS` exit at label 167 to the outer loop's head, label 81, or the
  epilogue, label 308): `clone` (labels 167 to 193), `ins_mid` (the products, the grow, the dispatch), `shift` where
  the new term goes before the last, and `write`. Its exit (`InsPost`) chains the parts' memory relations: the
  clone's `CloneOut`, the grow's `MidMem` at the top bound raised by the clone's block, the shift's `ShiftMem` (or no
  change), and the term's and length's stores (`insMem`) at the term `ptr' + 40 idx` of the buffer `MidMem` names.

  ## Main definitions

  * `InsPost`

  ## Main results

  * `pw_disj`, `live_disj`, `notCloneW_stack`, `notCloneW_live`, `buf_room`, `mid_keep`, `term_addr`, `insert`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Shift
import Rv64mcFaithful.ProofF.Layout.AddScaled.Write
import Rv64mcFaithful.ProofF.Shared.Contracts.Layout

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Spec.Field
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)
open Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared.Contracts (bufCost)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **After the insert, before the loop's head**: the clone's memory `M1` (`CloneOut`), the grow's `M2` (`MidMem`,
the top bound raised by the clone's block), the shift's `M3` (`ShiftMem` where `idx < len`, else `M2`), and `M'` the
stores of the term `(b, e)` at `ptr' + 40 idx` (its buffer read from `sp + 0x28`) and of the length `len + 1`. -/
def InsPost (env : EnvH) (sp self v30 : Word) (lv : List Hole) (g : LHeap) (τ : Nat) (b : List Nat)
    (cap ptr len idx : Nat) (e : Word × Word) (M M' : MachineState) (g' : LHeap) (lv' : List Hole)
    (ptr' cap' : Nat) : Prop :=
  ∃ M1 g1 lv1 M2 M3, CloneOut env sp v30 lv g τ b M M1 g1 lv1 ∧
    MidMem env sp self lv1 g1 (τ + bufCost 8 b.length) cap ptr len M1 M2 g' lv' ptr' cap' ∧
    (idx < len → ShiftMem env sp ptr' idx len M2 M3) ∧ (len ≤ idx → M3 = M2) ∧
    M' = insMem M3 (BitVec.ofNat 64 (ptr' + 40 * idx)) self (BitVec.ofNat 64 b.length) (M3.getMem (sp + 40#64)) e
      (BitVec.ofNat 64 len + 1#64)

/-- Two distinct members of a list of pairwise apart blocks are apart. -/
theorem pw_disj :
    ∀ {l : List Hole}, l.Pairwise Disj → ∀ {c d : Hole}, c ∈ l → d ∈ l → c ≠ d → Disj c d
  | [], _, _, _, hc, _, _ => absurd hc List.not_mem_nil
  | x :: l, hp, c, d, hc, hd, hne => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.1 hc with h1 | h1 <;> rcases List.mem_cons.1 hd with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact hp.1 _ h2
    · subst h2; exact (hp.1 _ h1).symm
    · exact pw_disj hp.2 h1 h2 hne

/-- **Two blocks in use are apart.** -/
theorem live_disj {ae : AllocEnv} {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt ae M g lv)
    {c d : Hole} (hc : c ∈ lv) (hd : d ∈ lv) (hne : c ≠ d) : Disj c d :=
  pw_disj (List.pairwise_append.1 hA.1.2.2.1.disj).2.1 hc hd hne

/-- **A frame word the clone keeps**: at or above `sp`, below `sp + 0x28`, the length slot `sp + 0x38`, or above the
allocation's result slot. -/
theorem notCloneW_stack {lv : List Hole} {sp a : Word} (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (h1 : sp.toNat ≤ a.toNat)
    (h2 : a.toNat < sp.toNat + 0x28 ∨ a.toNat = sp.toNat + 0x38 ∨ sp.toNat + 0x58 ≤ a.toNat) :
    ¬ CloneW env lv sp a := by
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.1
  have hl := env.layout
  have ht := env.alloc_ok.2.2.2.2
  rintro ((⟨-, h⟩ | h | ⟨h3, h4⟩ | ⟨-, h4, -⟩) | ⟨h3, h4, h5⟩)
  · omega
  · exact h.elim
  · omega
  · omega
  · omega

/-- **A heap word inside a block in use the clone keeps.** -/
theorem notCloneW_live (hae : env.alloc = AllocEnv.image) {lv : List Hole} {sp a : Word} {c : Hole} (hc : c ∈ lv)
    (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (h1 : c.addr ≤ a.toNat) (h2 : a.toNat < c.stop) (htop : c.stop ≤ env.alloc.top) :
    ¬ CloneW env lv sp a := by
  have hss := env.stat_le_stack
  have hl := env.layout
  obtain ⟨Ih, -, -, -, -, -, -, -, -, -, -, It⟩ := imgFacts hae
  rintro ((⟨h3, -⟩ | h | ⟨h3, h4⟩ | ⟨-, -, hp⟩) | ⟨h3, -, -⟩)
  · omega
  · exact h.elim
  · omega
  · exact hp ⟨c, hc, by simp, h1, h2⟩
  · omega

/-- **The buffer `MidMem` names holds `len + 1` terms**, 8-aligned, in the heap. -/
theorem buf_room {sp self : Word} {lv : List Hole} {g g' : LHeap}
    {τ cap ptr len ptr' cap' : Nat} {M M' : MachineState} {lv' : List Hole}
    (hold : ∀ b ∈ oldBlocks cap ptr 40, b ∈ lv) (hlc : len ≤ cap)
    (hm : MidMem env sp self lv g τ cap ptr len M M' g' lv' ptr' cap') :
    ptr' % 8 = 0 ∧ env.alloc.bottom ≤ ptr' ∧ ptr' + 40 * (len + 1) ≤ env.alloc.top ∧
      (⟨ptr', alignSize (40 * cap')⟩ : Hole) ∈ lv' ∧ len + 1 ≤ cap' := by
  obtain ⟨-, -, -, hA', -, -, hc⟩ := hm
  have hblk : ∀ {q n : Nat}, (⟨q, alignSize (40 * n)⟩ : Hole) ∈ lv' →
      q % 8 = 0 ∧ env.alloc.bottom ≤ q ∧ q + 40 * n ≤ env.alloc.top := fun {q n} hq => by
    have hk := hA'.1.2.2.1.block _ hq
    rw [hA'.1.1, hA'.1.2.1] at hk
    have := alignSize_ge (40 * n)
    simp only [Hole.stop] at hk
    omega
  rcases hc with ⟨hne, -, hl, hp, hc', -⟩ | ⟨hlc', hc', -, hl, -, hfr, -⟩
  · have hcap : cap ≠ 0 := by omega
    have hin : (⟨ptr, alignSize (40 * cap)⟩ : Hole) ∈ lv := hold _ (by simp [oldBlocks, hcap])
    rw [← hl] at hin
    rw [hp, hc']
    obtain ⟨h1, h2, h3⟩ := hblk hin
    exact ⟨h1, h2, by omega, hin, by omega⟩
  · subst hlc' hc' hl
    have hin : (⟨ptr', alignSize (40 * max (2 * len) 4)⟩ : Hole) ∈
        growLive lv len ptr 40 ptr' (max (2 * len) 4) := by
      unfold growLive
      split
      · exact List.mem_cons_self ..
      · rename_i h0
        refine (List.mem_erase_of_ne fun he => hfr ?_).2 (List.mem_cons_self ..)
        rw [he]; exact hold _ (by simp [oldBlocks, h0])
    obtain ⟨h1, h2, h3⟩ := hblk hin
    exact ⟨h1, h2, by omega, hin, by omega⟩

/-- **The blocks in use the grow keeps**: a block in use before it, not the old buffer, is in use after it and is
not the buffer `MidMem` names. -/
theorem mid_keep {sp self : Word} {lv : List Hole} {g g' : LHeap} {τ cap ptr len ptr' cap' : Nat}
    {M M' : MachineState} {lv' : List Hole} (hlc : len ≤ cap)
    (hm : MidMem env sp self lv g τ cap ptr len M M' g' lv' ptr' cap') {c : Hole} (hc : c ∈ lv)
    (hco : c ∉ oldBlocks cap ptr 40) : c ∈ lv' ∧ c ≠ ⟨ptr', alignSize (40 * cap')⟩ := by
  obtain ⟨-, -, -, -, -, -, hcs⟩ := hm
  rcases hcs with ⟨hne, -, hl, hp, hc', -⟩ | ⟨hlc', hc', -, hl, -, hfr, -⟩
  · rw [hl, hp, hc']
    have hcap : cap ≠ 0 := by omega
    exact ⟨hc, fun he => hco (by rw [he]; simp [oldBlocks, hcap])⟩
  · subst hl
    refine ⟨?_, fun he => hfr (he ▸ hc)⟩
    unfold growLive
    split
    · exact List.mem_cons_of_mem _ hc
    · exact (List.mem_erase_of_ne fun he => hco (by rw [he]; simp [oldBlocks, *])).2 (List.mem_cons_of_mem _ hc)

/-- `ptr + 32 idx + 8 idx`, the term's address. -/
theorem term_addr (ptr idx : Nat) :
    BitVec.ofNat 64 ptr + (BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 (8 * idx)) =
      BitVec.ofNat 64 (ptr + 40 * idx) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The insert path** (labels 167 to 232, 298 to 307, 33 to 80): from the search's `INS` exit (`x19` the index
`idx ≤ len`, `x9`, `x20` its offsets, `x18` the monomial's length, `x23` `other`'s term in a block in use, `self`'s
header where `hhdr` says) to the loop's head with `x23` the next term, or to the epilogue past `other`'s last term;
the memory and heap `InsPost`. The stops: the clone's allocation failing (`galloc` on the entry's heap), the grow
failing (on the clone's heap, at most `τ` plus the clone's block). -/
theorem insert (F : Fx env p i L top m0) (hae : env.alloc = AllocEnv.image)
    (hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {needM needC needG needV : Nat}
    (hMc : BytecodeNew.MemcpyGH env p L.memcpy.idx needM)
    (hroomM : env.stackLimit.toNat + 0xc0 + needM ≤ top.toNat)
    (hC : Hyp.ClmulC env p L.clmul.idx needC) (hroomC : env.stackLimit.toNat + 0xc0 + needC ≤ top.toNat)
    (hG : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hroomG : env.stackLimit.toNat + 0xc0 + needG ≤ top.toNat)
    (hV : Hyp.MemmoveGH env p L.memmove.idx needV) (hroomV : env.stackLimit.toNat + 0xc0 + needV ≤ top.toNat)
    {M : MachineState} {r : Reg → Word} {g : LHeap} {lv : List Hole} {τ : Nat} {b : List Nat} {pb : Nat}
    {w0 w1 c0 c1 self : Word} {cap ptr len idx : Nat} {cg : Hole}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (h18 : r .x18 = BitVec.ofNat 64 b.length) (h19 : r .x19 = BitVec.ofNat 64 idx)
    (h9 : r .x9 = BitVec.ofNat 64 (32 * idx)) (h20 : r .x20 = BitVec.ofNat 64 (8 * idx))
    (hgp : M.getMem (r .x23 + 8#64) = BitVec.ofNat 64 pb)
    (hcg : cg ∈ lv) (hcg1 : cg.addr ≤ (r .x23).toNat) (hcg2 : (r .x23).toNat + 40 ≤ cg.stop)
    (hgt8 : (r .x23).toNat % 8 = 0)
    (hb : b = [] ∨ (UsizesAt M pb b ∧ ∃ c ∈ lv, c.addr ≤ pb ∧ pb + 8 * b.length ≤ c.stop))
    (hw0 : M.getMem (r .x2 + 16#64) = w0) (hw1 : M.getMem (r .x2 + 24#64) = w1)
    (hwx : M.getMem (r .x2) = w0 ^^^ w1) (hself : M.getMem (r .x2 + 32#64) = self)
    (hlen : M.getMem (r .x2 + 56#64) = BitVec.ofNat 64 len)
    (hc0 : M.getMem (r .x23 + 24#64) = c0) (hc1 : M.getMem (r .x23 + 32#64) = c1)
    (hcap : M.getMem self = BitVec.ofNat 64 cap) (hptr : M.getMem (self + 8#64) = BitVec.ofNat 64 ptr)
    (hcap64 : cap < 2 ^ 32) (hptr64 : ptr < 2 ^ 64) (hlc : len ≤ cap)
    (hs8 : self.toNat % 8 = 0)
    (hhdr : (top.toNat ≤ self.toNat ∧ self.toNat + 24 ≤ 0xc0000000) ∨
      ∃ c ∈ lv, c ∉ oldBlocks cap ptr 40 ∧ c.addr ≤ self.toNat ∧ self.toNat + 24 ≤ c.stop)
    (hold : ∀ b ∈ oldBlocks cap ptr 40, b ∈ lv) (hidx : idx ≤ len) (hsw : inWindow self 24 = true)
    (hstopA : ∀ fr st r' m', r' .x10 = 2 → b ≠ [] → galloc g (8 * b.length) 8 = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopG : ∀ (g1 : LHeap) (lv1 : List Hole), GhostOk env.alloc g1 lv1 → (∀ c ∈ lv, c ∈ lv1) →
      g1.list.hi ≤ τ + bufCost 8 b.length → ∀ fr st r' m', r' .x10 = 2 → len = cap →
      (GrowOvf (max (2 * cap) 4) 8 40 ∨ growStep g1 cap ptr (max (2 * cap) 4) 8 40 = none) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (k162 : ∀ r' M' g' lv' ptr' cap', InsPost env (r .x2) self (r .x24) lv g τ b cap ptr len idx
        (Model.eMul (w0, w1) (c0, c1)) M M' g' lv' ptr' cap' →
      r' .x2 = r .x2 → r' .x5 = self → r' .x8 = BitVec.ofNat 64 ptr' → r' .x23 = r .x24 → r' .x27 = 1#64 →
      r .x24 ≠ M.getMem (r .x2 + 8#64) → At p i Q ret top rest 162 r' M')
    (k616 : ∀ r' M' g' lv' ptr' cap', InsPost env (r .x2) self (r .x24) lv g τ b cap ptr len idx
        (Model.eMul (w0, w1) (c0, c1)) M M' g' lv' ptr' cap' →
      r' .x2 = r .x2 → r .x24 = M.getMem (r .x2 + 8#64) → At p i Q ret top rest 616 r' M') :
    At p i Q ret top rest 334 r M := by
  obtain ⟨wf1, -, -, -, -, -, wf7, wf8, -⟩ := F.win.winFacts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  have hroom := F.room
  have hal := F.al
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have hsl : env.stackLimit.toNat ≤ (r .x2).toNat := by omega
  have eS : ∀ {k : Nat}, k < 0xc0 → (r .x2 + BitVec.ofNat 64 k).toNat = (r .x2).toNat + k :=
    fun hk => toNat_addK (by omega)
  have hcgk := hA.1.2.2.1.block cg hcg
  rw [hA.1.1, hA.1.2.1, Ib, It] at hcgk
  simp only [Hole.stop] at hcgk hcg2
  have eg : ∀ {k : Nat}, k < 40 → (r .x23 + BitVec.ofNat 64 k).toNat = (r .x23).toNat + k :=
    fun hk => toNat_addK (by omega)
  -- where `self`'s header lies: above the frame or in a block in use
  have hsa : top.toNat ≤ self.toNat ∨ self.toNat + 24 ≤ 0x78000000 := by
    rcases hhdr with h | ⟨c, hc, -, -, h⟩
    · exact .inl h.1
    · have := hA.1.2.2.1.block c hc; rw [hA.1.1, hA.1.2.1, It] at this; simp only [Hole.stop] at h this; omega
  have hs24 : self.toNat + 24 ≤ 0xc0000000 := by
    rcases hhdr with h | ⟨c, hc, -, -, h⟩
    · exact h.2
    · have := hA.1.2.2.1.block c hc; rw [hA.1.1, hA.1.2.1, It] at this; simp only [Hole.stop] at h this; omega
  have es8 : (self + 8#64).toNat = self.toNat + 8 := toNat_addK (by omega)
  refine clone F hae hA8 hF hH hMc hroomM h2 hS hcode hA hτ h18 hgp (by omega) (by omega) hgt8 hb hstopA ?_
  intro r1 M1 g1 lv1 hco hkc
  have hco' := hco
  obtain ⟨q, -, hq30, hf1, hA1, hS1, hcd1, hcase⟩ := hco'
  obtain ⟨k2, k9, k18, k19, k20, k23, k24, k25, k26, k27⟩ := hkc
  have hsub : ∀ c ∈ lv, c ∈ lv1 := by
    rcases hcase with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl, -⟩
    · exact fun c hc => hc
    · exact fun c hc => List.mem_cons_of_mem _ hc
  have hτ1 : g1.list.hi ≤ τ + bufCost 8 b.length := by
    rcases hcase with ⟨-, -, rfl, -⟩ | ⟨hpos, -, -, -, hhi, -⟩
    · omega
    · have : bufCost 8 b.length = alignSize (8 * b.length) := ite_eq_right_iff.2 (fun h => absurd h (by omega))
      omega
  -- the words the clone keeps
  have kS : ∀ {k : Nat}, (k < 0x28 ∨ k = 0x38) →
      M1.getMem (r .x2 + BitVec.ofNat 64 k) = M.getMem (r .x2 + BitVec.ofNat 64 k) := fun hk =>
    hf1 _ (notCloneW_stack hsl (by rw [eS (by omega)]; omega) (by rw [eS (by omega)]; omega))
  have kG : ∀ {k : Nat}, k < 40 → M1.getMem (r .x23 + BitVec.ofNat 64 k) = M.getMem (r .x23 + BitVec.ofNat 64 k) :=
    fun hk => hf1 _ (notCloneW_live hae hcg hsl (by rw [eg hk]; omega) (by rw [eg hk]; simp only [Hole.stop]; omega)
      (by simp only [Hole.stop]; omega))
  have kH : ∀ {a : Word}, self.toNat ≤ a.toNat → a.toNat < self.toNat + 24 → M1.getMem a = M.getMem a := by
    intro a h1 h2
    rcases hhdr with h | ⟨c, hc, -, hc1, hc2⟩
    · exact hf1 _ (notCloneW_stack hsl (by omega) (.inr (.inr (by omega))))
    · have hk := hA.1.2.2.1.block c hc; rw [hA.1.1, hA.1.2.1] at hk
      exact hf1 _ (notCloneW_live hae hc hsl (by omega) (by omega) hk.2.2.2.2)
  have hhdr1 : HdrOk lv1 (oldBlocks cap ptr 40) top self.toNat := by
    refine ⟨hs8, ?_⟩
    rcases hhdr with h | ⟨c, hc, hco, hc1, hc2⟩
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr ⟨c, hsub c hc, hco, hc1, by omega⟩
  refine ins_mid F hae hC hroomC hG hroomG (M := M1) (r := r1) (g := g1) (lv := lv1) (w0 := w0) (w1 := w1)
    (c0 := c0) (c1 := c1) (self := self) (τ := τ + bufCost 8 b.length) (cap := cap) (ptr := ptr) (len := len)
    (idx := idx) (by rw [k2, h2]) hS1 (hcd1.trans hcode) hA1
    (by rw [k2, kS (k := 16) (by omega), hw0]) (by rw [k2, kS (k := 24) (by omega), hw1])
    (by have := kS (k := 0) (by omega); simp only [BitVec.add_zero] at this; rw [k2, this, hwx])
    (by rw [k2, kS (k := 32) (by omega), hself]) (by rw [k2, kS (k := 56) (by omega), hlen])
    (by rw [k23, kG (k := 24) (by omega), hc0]) (by rw [k23, kG (k := 32) (by omega), hc1])
    (by rw [k23]; omega) (by rw [k23]; omega) (by rw [k23]; exact hgt8)
    (by rw [kH (le_refl _) (by omega), hcap]) (by rw [kH (by omega) (by omega), hptr])
    hcap64 hptr64 hlc hhdr1 (fun b hb => hsub b (hold b hb)) (by rw [k19, h19]) hidx hτ1 hsw
    (fun fr st r' m' h10 hlc hg => hstopG g1 lv1 hA1.1 hsub hτ1 fr st r' m' h10 hlc hg) ?_ ?_
  all_goals
    intro r2 M2 g2 lv2 ptr' cap' hmr hmm hcmp
    obtain ⟨m2, m5, m6, m8, m9, m18, m19, m20, m21, m26, m25, m24, m22, m23, m27⟩ := hmr
    obtain ⟨hb8, hbb, hbt, hbin, hbc⟩ := buf_room (fun b hb => hsub b (hold b hb)) hlc hmm
    have hmm' := hmm
    obtain ⟨-, -, hf2, hA2, hS2, hcd2, -⟩ := hmm'
    -- the frame's words the grow keeps
    have kM : ∀ {k : Nat}, k < 0xb8 →
        M2.getMem (r .x2 + BitVec.ofNat 64 k) = M1.getMem (r .x2 + BitVec.ofNat 64 k) := by
      intro k hk
      have e := eS (k := k) (by omega)
      apply hf2
      rw [k2]
      exact notMidW (hsa.imp_right fun h => by omega) (by omega) (by omega) (by omega) (by omega)
    have hx21 : r2 .x21 = BitVec.ofNat 64 (ptr' + 40 * idx) := by
      rw [m21, k9, k20, h9, h20]; exact term_addr ptr' idx
    -- `self`'s header apart from the new term
    have hst : self.toNat + 24 ≤ ptr' + 40 * idx ∨ ptr' + 40 * idx + 40 ≤ self.toNat := by
      rcases hhdr with h | ⟨c, hc, hco, hc1, hc2⟩
      · omega
      · obtain ⟨hc2', hne⟩ := mid_keep hlc hmm (hsub c hc) hco
        have hd := live_disj hA2 hc2' hbin hne
        have := alignSize_ge (40 * cap')
        simp only [Disj, Hole.stop] at hd hc2
        have : 40 * idx + 40 ≤ 40 * cap' := by omega
        omega
    have e40 : (BitVec.ofNat 64 (ptr' + 40 * idx)).toNat = ptr' + 40 * idx := by
      rw [BitVec.toNat_ofNat]; omega
    -- the frame's slots `sp + 8` and `sp + 0x30` up to the write
    have s8 : M2.getMem (r .x2 + 8#64) = M.getMem (r .x2 + 8#64) := by
      rw [kM (k := 8) (by omega), kS (k := 8) (by omega)]
    have s48 : M2.getMem (r .x2 + 48#64) = r .x24 := by rw [kM (k := 48) (by omega), hq30]
  · -- no shift: straight to the write
    refine write F (M := M2) (r := r2) (w0 := w0) (w1 := w1) (c0 := c0) (c1 := c1) (by rw [m2, k2, h2])
      (hcd2.trans (hcd1.trans hcode)) m26 m25 m24 m22 m23 m27 (by rw [hx21, e40]; omega)
      (by rw [hx21, e40]; omega) (by rw [hx21, e40]; omega) (by rw [m5]; exact hsw) (by rw [m5]; exact hs8)
      (by rw [m5]; exact hsa) (by rw [m5, hx21, e40]; omega) ?_ ?_
    · intro r' e0 e1 he0 he1 r2' r5' r8' r23' r27' hne
      refine k162 r' _ g2 lv2 ptr' cap' ⟨M1, g1, lv1, M2, M2, hco, (by rw [← k2]; exact hmm),
        fun h => absurd h (by omega), fun _ => rfl,
        ?_⟩ (by rw [r2', m2, k2]) (by rw [r5', m5]) (by rw [r8', m8]) (by rw [r23', m2, k2, s48]) r27'
        (by rw [← s8, ← s48]; rw [m2, k2] at hne; exact hne)
      rw [hx21, m5, m18, k18, h18, m6, m2, k2, he0, he1]
    · intro r' e0 e1 he0 he1 r2' heq
      refine k616 r' _ g2 lv2 ptr' cap' ⟨M1, g1, lv1, M2, M2, hco, (by rw [← k2]; exact hmm),
        fun h => absurd h (by omega), fun _ => rfl,
        ?_⟩ (by rw [r2', m2, k2]) (by rw [← s8, ← s48]; rw [m2, k2] at heq; exact heq)
      rw [hx21, m5, m18, k18, h18, m6, m2, k2, he0, he1]
  · -- the shift, then the write
    refine shift F hae hV hroomV (M := M2) (r := r2) (ptr := ptr') (idx := idx) (len := len) (by rw [m2, k2, h2])
      hS2 (hcd2.trans (hcd1.trans hcode)) m6 (by rw [m19, k19, h19]) hx21 hcmp hb8 hbb hbt ?_
    intro r3 M3 hsh n2 n5 n6 n8 n9 n18 n19 n20 n21 n22 n23 n24 n25 n26 n27
    have hsh' := hsh
    obtain ⟨-, hk3, -, hcd3⟩ := hsh'
    rw [m2, k2] at hk3
    have kT : ∀ {k : Nat}, k < 0xb8 → (k % 8 = 0) →
        M3.getMem (r .x2 + BitVec.ofNat 64 k) = M2.getMem (r .x2 + BitVec.ofNat 64 k) := fun hk h8 =>
      hk3 _ (by rw [eS (by omega)]; omega) (by rw [eS (by omega)]; omega)
    have t5 : r3 .x5 = self := by rw [n5, m2, k2, kM (k := 32) (by omega), kS (k := 32) (by omega), hself]
    have t6 : r3 .x6 = BitVec.ofNat 64 len := by
      rw [n6, m2, k2, kM (k := 56) (by omega), kS (k := 56) (by omega), hlen]
    refine write F (M := M3) (r := r3) (w0 := w0) (w1 := w1) (c0 := c0) (c1 := c1) (by rw [n2, m2, k2, h2])
      (hcd3.trans (hcd2.trans (hcd1.trans hcode))) (n26.trans m26) (n25.trans m25) (n24.trans m24)
      (n22.trans m22) (n23.trans m23) (n27.trans m27) (by rw [n21, hx21, e40]; omega)
      (by rw [n21, hx21, e40]; omega) (by rw [n21, hx21, e40]; omega) (by rw [t5]; exact hsw) (by rw [t5]; exact hs8)
      (by rw [t5]; exact hsa) (by rw [t5, n21, hx21, e40]; omega) ?_ ?_
    · intro r' e0 e1 he0 he1 r2' r5' r8' r23' r27' hne
      refine k162 r' _ g2 lv2 ptr' cap' ⟨M1, g1, lv1, M2, M3, hco, (by rw [← k2]; exact hmm),
        fun _ => (by rw [← k2, ← m2]; exact hsh), fun h => absurd hcmp (by omega),
        ?_⟩ (by rw [r2', n2, m2, k2]) (by rw [r5', t5]) (by rw [r8', n8, m8])
        (by rw [r23', n2, m2, k2, kT (k := 48) (by omega) (by omega), s48]) r27'
        (by rw [n2, m2, k2, kT (k := 48) (by omega) (by omega), kT (k := 8) (by omega) (by omega), s8, s48] at hne;
            exact hne)
      rw [n21, hx21, t5, n18, m18, k18, h18, t6, n2, m2, k2, he0, he1]
    · intro r' e0 e1 he0 he1 r2' heq
      refine k616 r' _ g2 lv2 ptr' cap' ⟨M1, g1, lv1, M2, M3, hco, (by rw [← k2]; exact hmm),
        fun _ => (by rw [← k2, ← m2]; exact hsh), fun h => absurd hcmp (by omega),
        ?_⟩ (by rw [r2', n2, m2, k2])
        (by rw [n2, m2, k2, kT (k := 48) (by omega) (by omega), kT (k := 8) (by omega) (by omega), s8, s48] at heq;
            exact heq)
      rw [n21, hx21, t5, n18, m18, k18, h18, t6, n2, m2, k2, he0, he1]

end Rv64mc.ProofF.Layout.AddScaled

/-- info: 'Rv64mc.ProofF.Layout.AddScaled.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.AddScaled.insert
