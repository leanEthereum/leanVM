/-
  Rv64mcFaithful.ProofF.Layout.AddScaled.Grow

  **The insert path's products, grow and dispatch** (labels 194 to 221 and 298 to 307, from the clone's exit at
  label 194): the three `clmul`s of the weight and `other`'s coefficient (Karatsuba, `ClmulC`); where `self` is full
  (`len = cap`), `grow_one` for `RawVec<(Vec<usize>, E)>` (`GrowOneSpecT 8 40`, its exact model step `growStep`, the
  only stop `GrowStop`); then to label 222 (the tail to shift) or 33 (the new term goes last). Its exits: `MidRegs`
  (the registers: `self`, its length, the buffer, the new term's address, the products) and `MidMem` (the memory and
  the heap: no grow, or `growStep`'s new buffer with the old bytes copied, a `PostRel` at its aligned size).

  ## Main definitions

  * `MidW`, `MidMem`, `MidRegs`, `StackB`

  ## Main results

  * `grow_post`, `hdr_above`, `notMidW`, `ins_mid`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Clone
import Rv64mcFaithful.ProofF.Layout.AddScaled.Update
import Rv64mcFaithful.ProofF.Alloc.Hyps

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Spec.Field
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)
open Rv64mc.ProofF.Alloc.Hyps

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {top : Word} {m0 : MachineState}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The insert's write set up to the shift**: the stack below `sp`, `self`'s header's capacity and pointer, the
allocator's static, the heap outside the blocks in use but the old buffer (a grow's `GrowW`). -/
abbrev MidW (env : EnvH) (lv : List Hole) (cap ptr : Nat) (sp self : Word) : Word → Prop :=
  MayWriteH env.stackLimit env.alloc lv (oldBlocks cap ptr 40) sp fun a => a = self ∨ a = self + 8#64

/-- **The heap and memory at the shift** (labels 222 and 33): `self`'s header naming the buffer `ptr'` of capacity
`cap'`, the allocator in memory; either no grow (`len ≠ cap`), or `len = cap` and `growStep`'s new buffer (the old
bytes copied from a memory `Mc` that differs from `M` only below `sp`, a `PostRel` at its aligned size, fresh). -/
def MidMem (env : EnvH) (sp self : Word) (lv : List Hole) (g : LHeap) (τ cap ptr len : Nat) (M M' : MachineState)
    (g' : LHeap) (lv' : List Hole) (ptr' cap' : Nat) : Prop :=
  M'.getMem self = BitVec.ofNat 64 cap' ∧ M'.getMem (self + 8#64) = BitVec.ofNat 64 ptr' ∧
    FrameW (MidW env lv cap ptr sp self) M M' ∧ AllocAt env.alloc M' g' lv' ∧ env.Static M' ∧ M'.code = M.code ∧
    ((len ≠ cap ∧ g' = g ∧ lv' = lv ∧ ptr' = ptr ∧ cap' = cap) ∨
      (len = cap ∧ cap' = max (2 * cap) 4 ∧ growStep g cap ptr cap' 8 40 = some (ptr', g') ∧
        lv' = growLive lv cap ptr 40 ptr' cap' ∧ PostRel lv (oldBlocks cap ptr 40) τ (alignSize (40 * cap')) lv' ∧
        (⟨ptr', alignSize (40 * cap')⟩ : Hole) ∉ lv ∧
        ∃ Mc, (∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) → Mc.getMem a = M.getMem a) ∧
          Copied Mc M' ptr ptr' (40 * cap)))

/-- **The grow, in memory** (label 300): from `grow_one`'s frame and exact post on `M3` (which differs from `M` only
below `sp`), `MidMem`'s grow case. -/
theorem grow_post (hae : env.alloc = AllocEnv.image) {M M3 M4 : MachineState} {g : LHeap} {lv : List Hole}
    {τ cap ptr : Nat} {sp self top : Word} {R r4 : Reg → Word}
    (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ) (hS4 : env.Static M4) (hcd : M4.code = M.code)
    (hm3 : ∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) → M3.getMem a = M.getMem a)
    (hR10 : R .x10 = self) (hR2 : R .x2 = sp) (hspt : sp.toNat ≤ top.toNat)
    (hcap : M.getMem self = BitVec.ofNat 64 cap) (hptr : M.getMem (self + 8#64) = BitVec.ofNat 64 ptr)
    (hcap64 : cap < 2 ^ 32) (hptr64 : ptr < 2 ^ 64)
    (hhdr : HdrOk lv (oldBlocks cap ptr 40) top self.toNat) (hold : ∀ b ∈ oldBlocks cap ptr 40, b ∈ lv)
    (hf : FrameW (GrowW env 40 lv R M3) M3 M4)
    (hpost : GrowPost env 8 40 (max (2 * hdrCap R M3) 4) g R M3 r4 M4) :
    ∃ ptr' g', MidMem env sp self lv g τ cap ptr cap M M4 g' (growLive lv cap ptr 40 ptr' (max (2 * cap) 4)) ptr'
      (max (2 * cap) 4) := by
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hlay := env.layout
  obtain ⟨Ih, Is, -, -, -, -, -, -, -, -, Ib, It⟩ := imgFacts hae
  have hs8 : self.toNat + 16 ≤ 2 ^ 64 := by
    rcases hhdr.2 with h | ⟨b, hb, -, -, h⟩
    · omega
    · have := hA.1.2.2.1.block b hb; rw [hA.1.1, hA.1.2.1, It] at this; simp only [Hole.stop] at h this; omega
  have hkeep : ¬ (env.stackLimit.toNat ≤ self.toNat ∧ self.toNat < sp.toNat) := by
    rcases hhdr.2 with h | ⟨b, hb, -, -, h1⟩
    · omega
    · have := hA.1.2.2.1.block b hb; rw [hA.1.1, hA.1.2.1, It] at this; simp only [Hole.stop] at h1 this; omega
  have hkeep8 : ¬ (env.stackLimit.toNat ≤ (self + 8#64).toNat ∧ (self + 8#64).toNat < sp.toNat) := by
    rw [toNat_addK (by omega)]
    rcases hhdr.2 with h | ⟨b, hb, -, -, h1⟩
    · omega
    · have := hA.1.2.2.1.block b hb; rw [hA.1.1, hA.1.2.1, It] at this; simp only [Hole.stop] at h1 this; omega
  have ec : hdrCap R M3 = cap := by
    show (M3.getMem (BitVec.ofNat 64 (R .x10).toNat)).toNat = cap
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hR10, hm3 _ hkeep, hcap, BitVec.toNat_ofNat]; omega
  have ep : hdrPtr R M3 = ptr := by
    show (M3.getMem (BitVec.ofNat 64 ((R .x10).toNat + 8))).toNat = ptr
    have e : BitVec.ofNat 64 ((R .x10).toNat + 8) = self + 8#64 := by
      rw [hR10]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, toNat_addK (by omega)]; omega
    rw [e, hm3 _ hkeep8, hptr, BitVec.toNat_ofNat]; omega
  obtain ⟨-, hp⟩ := hpost
  rw [ec, ep] at hp
  rcases hgs : growStep g cap ptr (max (2 * cap) 4) 8 40 with _ | ⟨q, g'⟩
  · rw [hgs] at hp; exact hp.elim
  rw [hgs] at hp
  obtain ⟨hc4, hp4, hAM, hcp⟩ := hp
  have hA3 : AllocAt env.alloc M3 g lv := by
    refine allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) hA
      (fun a ha => hm3 a ha) fun a ha => ⟨by omega, by omega⟩
  obtain ⟨hg', hpr, hfr⟩ := growStep_post (own := oldBlocks cap ptr 40) (τ := τ) hA3.1 hτ ⟨1, rfl⟩ hold
    (fun b hb => hb) hgs
  have hw : ∀ {x : Word} {v : Nat}, memNat M4 x.toNat = v → M4.getMem x = BitVec.ofNat 64 v := fun h => by
    rw [memNat_word rfl] at h; rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e8 : (R .x10).toNat + 8 = (self + 8#64).toNat := by rw [hR10, toNat_addK (by omega)]
  refine ⟨q, g', hw (by rw [← hR10]; exact hc4), hw (by rw [← e8]; exact hp4), fun a ha => ?_, ⟨hg', hAM⟩, hS4, hcd,
    .inr ⟨rfl, rfl, hgs, rfl, hpr, hfr, M3, hm3, hcp⟩⟩
  have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) := fun h => ha (.inl h)
  rw [hf a fun hw' => ha ?_, hm3 a hns]
  unfold GrowW HeapW at hw'
  rw [ec, ep, hR2] at hw'; simp only [hR10] at hw'
  exact hw'

theorem keep3 {env : EnvH} {sp : Word} {M m1 m2 m3 : MachineState}
    (h1 : ∀ a : Word, ¬ StackW env sp (fun _ => False) a → m1.getMem a = M.getMem a)
    (h2 : ∀ a : Word, ¬ StackW env sp (fun _ => False) a → m2.getMem a = m1.getMem a)
    (h3 : ∀ a : Word, ¬ StackW env sp (fun _ => False) a → m3.getMem a = m2.getMem a) :
    ∀ a : Word, ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) → m3.getMem a = M.getMem a := fun a ha => by
  have h : ¬ StackW env sp (fun _ => False) a := fun h => by rcases h with h | h <;> [exact ha h; exact h]
  rw [h3 a h, h2 a h, h1 a h]

/-- **`self`'s header is above the function's stack**: on the caller's stack or in a block in use. -/
theorem hdr_above (hae : env.alloc = AllocEnv.image) {M : MachineState} {g : LHeap} {lv old : List Hole}
    {top self : Word} (hA : AllocAt env.alloc M g lv) (hhdr : HdrOk lv old top self.toNat) :
    self.toNat + 16 ≤ 0xc0000000 ∧ (top.toNat ≤ self.toNat ∨ self.toNat + 16 ≤ 0x78000000) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, It⟩ := imgFacts hae
  rcases hhdr.2 with h | ⟨b, hb, -, -, h1⟩
  · omega
  · have := hA.1.2.2.1.block b hb; rw [hA.1.1, hA.1.2.1, It] at this; simp only [Hole.stop] at h1 this; omega

/-- The stack below `sp`. -/
abbrev StackB (env : EnvH) (sp : Word) (a : Word) : Prop := env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat

theorem sbW {env : EnvH} {sp : Word} : ∀ a : Word, StackB env sp a →
    ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top) := fun a ha => by
  have := env.stat_le_stack; have := env.layout; have := env.alloc_ok.2.2.1; constructor <;> omega

theorem memNat_of {M M' : MachineState} {a : Word} {x v : Nat} (hx : a.toNat = x) (hk : M'.getMem a = M.getMem a)
    (hv : M.getMem a = BitVec.ofNat 64 v) (hv64 : v < 2 ^ 64) : memNat M' x = v := by
  rw [memNat_word hx, hk, hv, BitVec.toNat_ofNat]; omega

theorem nsW {env : EnvH} {sp a : Word} (h : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat)) :
    ¬ StackW env sp (fun _ => False) a := fun h' => by rcases h' with h' | h' <;> [exact h h'; exact h']

/-- **A word of the function's frame is outside `MidW`**: above `sp`, below `top`, apart from `self`'s header. -/
theorem notMidW {env : EnvH} {lv : List Hole} {cap ptr : Nat} {sp self top a : Word}
    (hab : top.toNat ≤ self.toNat ∨ self.toNat + 16 ≤ 0x78000000) (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (hsl' : 0x78000000 ≤ sp.toNat) (h1 : sp.toNat ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ top.toNat) : ¬ MidW env lv cap ptr sp self a := by
  have := env.stat_le_stack; have := env.layout; have := env.alloc_ok.2.2.1; have := env.stackLimit.isLt
  rintro (⟨-, h⟩ | (h | h) | ⟨-, h⟩ | ⟨-, h, -⟩)
  · omega
  · subst h; omega
  · subst h
    have : (self + 8#64).toNat = self.toNat + 8 ∨ (self + 8#64).toNat < 8 := by
      rw [BitVec.toNat_add]; have : (8#64 : Word).toNat = 8 := rfl; omega
    omega
  · omega
  · omega

set_option hygiene false in
/-- The registers of an exit of `ins_mid` (`MidRegs`' conjuncts), each closed from the run's facts. -/
local macro "midr" : tactic => `(tactic| try first
  | exact g32
  | (show self = self; rfl)
  | exact g56
  | exact s56
  | exact m3p
  | (show _ = _; rw [g32]; exact hmm.2.1)
  | (show _ + _ = _; rw [g32, hmm.2.1])
  | (show _ + _ = _; rw [m3p])
  | (show lo128 _ = _; rw [hw0, hc0]; done)
  | (show hi128 _ = _; rw [hw0, hc0]; done)
  | (show lo128 _ = _; rw [pw1, hc1]; done)
  | (show hi128 _ = _; rw [pw1, hc1]; done)
  | (show lo128 _ = _; rw [pwx, hc1, hc0]; done)
  | (show hi128 _ = _; rw [pwx, hc1, hc0]; done))

/-- **The registers at the shift** (labels 222 and 33): `self`, its length, the buffer `ptr'`, the new term's
offset `40 idx` (`x20`) and address (`x21`), and the three products of the weight `w0`, `w1` and `other`'s coefficient
`c0`, `c1`. -/
def MidRegs (r : Reg → Word) (sp self : Word) (len ptr' : Nat) (w0 w1 c0 c1 : Word) (r' : Reg → Word) : Prop :=
  r' .x2 = sp ∧ r' .x5 = self ∧ r' .x6 = BitVec.ofNat 64 len ∧ r' .x8 = BitVec.ofNat 64 ptr' ∧ r' .x9 = r .x9 ∧
    r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x20 = r .x9 + r .x20 ∧
    r' .x21 = BitVec.ofNat 64 ptr' + (r .x9 + r .x20) ∧
    r' .x26 = lo128 (Model.clmul w0 c0) ∧ r' .x25 = hi128 (Model.clmul w0 c0) ∧
    r' .x24 = lo128 (Model.clmul w1 c1) ∧ r' .x22 = hi128 (Model.clmul w1 c1) ∧
    r' .x23 = lo128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0)) ∧ r' .x27 = hi128 (Model.clmul (w0 ^^^ w1) (c1 ^^^ c0))

set_option linter.unusedTactic false in
/-- **The products, the grow where `self` is full, and the dispatch** (labels 194 to 221 and 298 to 307): out at
label 222 where the new term goes before the last (the shift), else at label 33. -/
theorem ins_mid (F : Fx env p i L top m0) (hae : env.alloc = AllocEnv.image) {needC needG : Nat}
    (hC : Hyp.ClmulC env p L.clmul.idx needC) (hroomC : env.stackLimit.toNat + 0xc0 + needC ≤ top.toNat)
    (hG : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hroomG : env.stackLimit.toNat + 0xc0 + needG ≤ top.toNat)
    {M : MachineState} {r : Reg → Word} {g : LHeap} {lv : List Hole} {w0 w1 c0 c1 self : Word}
    {τ cap ptr len idx : Nat}
    (h2 : r .x2 = top + 0xffffffffffffff40#64) (hS : env.Static M) (hcode : M.code = m0.code)
    (hA : AllocAt env.alloc M g lv)
    (hw0 : M.getMem (r .x2 + 16#64) = w0) (hw1 : M.getMem (r .x2 + 24#64) = w1)
    (hwx : M.getMem (r .x2) = w0 ^^^ w1) (hself : M.getMem (r .x2 + 32#64) = self)
    (hlen : M.getMem (r .x2 + 56#64) = BitVec.ofNat 64 len)
    (hc0 : M.getMem (r .x23 + 24#64) = c0) (hc1 : M.getMem (r .x23 + 32#64) = c1)
    (hgt : (r .x23).toNat + 40 ≤ 0x78000000) (hgt0 : 0x10000000 ≤ (r .x23).toNat) (hgt8 : (r .x23).toNat % 8 = 0)
    (hcap : M.getMem self = BitVec.ofNat 64 cap) (hptr : M.getMem (self + 8#64) = BitVec.ofNat 64 ptr)
    (hcap64 : cap < 2 ^ 32) (hptr64 : ptr < 2 ^ 32) (hlen64 : len ≤ cap)
    (hhdr : HdrOk lv (oldBlocks cap ptr 40) top self.toNat) (hold : ∀ b ∈ oldBlocks cap ptr 40, b ∈ lv)
    (h19 : r .x19 = BitVec.ofNat 64 idx) (hidx : idx ≤ len)
    (hτ : g.list.hi ≤ τ) (hsw : inWindow self 24 = true)
    (hstopG : ∀ fr st r' m', r' .x10 = 2 → (GrowOvf (max (2 * cap) 4) 8 40 ∨
        growStep g cap ptr (max (2 * cap) 4) 8 40 = none) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (k66 : ∀ r' M' g' lv' ptr' cap', MidRegs r (r .x2) self len ptr' w0 w1 c0 c1 r' →
      MidMem env (r .x2) self lv g τ cap ptr len M M' g' lv' ptr' cap' → len ≤ idx → At p i Q ret top rest 66 r' M')
    (k444 : ∀ r' M' g' lv' ptr' cap', MidRegs r (r .x2) self len ptr' w0 w1 c0 c1 r' →
      MidMem env (r .x2) self lv g τ cap ptr len M M' g' lv' ptr' cap' → idx < len →
      At p i Q ret top rest 444 r' M') :
    At p i Q ret top rest 388 r M := by
  have hp := F.hp
  have hL := F.hL
  have hG' := hG hae g lv
  obtain ⟨wf1, -, -, -, -, -, -, wf8, -⟩ := F.win.winFacts
  have hroom := F.room
  have hal := F.al
  have hsp : (r .x2).toNat = top.toNat - 192 := by rw [h2]; exact Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  unfold At
  have hss := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hlay := env.layout
  obtain ⟨hab1, hab2⟩ := hdr_above hae hA hhdr
  have hs8 := hhdr.1
  have hnb : ∀ {a : Word} {k : Nat}, a.toNat = self.toNat + k → k < 16 →
      ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (r .x2).toNat) := fun h _ ⟨h1, h2⟩ => by omega
  have es8 : (self + 8#64).toNat = self.toNat + 8 := toNat_addK (by omega)
  have nsp : ∀ {k : Nat}, k < 0xc0 → ¬ (env.stackLimit.toNat ≤ (r .x2 + BitVec.ofNat 64 k).toNat ∧
      (r .x2 + BitVec.ofNat 64 k).toNat < (r .x2).toNat) := fun hk ⟨_, h⟩ => by rw [toNat_addK (by omega)] at h; omega
  have hlen' : len < 2 ^ 64 := by omega
  have g32n : ¬ MidW env lv cap ptr (r .x2) self (r .x2 + 32#64) :=
    notMidW hab2 (by omega) (by omega) (by rw [toNat_addK (by omega)]; omega) (by rw [toNat_addK (by omega)]; omega)
  have g56n : ¬ MidW env lv cap ptr (r .x2) self (r .x2 + 56#64) :=
    notMidW hab2 (by omega) (by omega) (by rw [toNat_addK (by omega)]; omega) (by rw [toNat_addK (by omega)]; omega)
  have nsp0 : ¬ (env.stackLimit.toNat ≤ (r .x2).toNat ∧ (r .x2).toNat < (r .x2).toNat) := fun h => by omega
  rv_symT hp stop [444, 66] with [hL] using [hC, hG']
  all_goals try first
    | omega
    | exact hS
    | exact ⟨1, rfl⟩
    | exact (F.win.callee (by omega)).after hcode
    | exact (F.win.callee (by omega)).after (by rw [hret1_18, hcode])
    | exact (F.win.callee (by omega)).after (by rw [hret2_18, hret1_18, hcode])
    | exact (F.win.callee (by omega)).after (by rw [hret3_18, hret2_18, hret1_18, hcode])
  all_goals try have hm3 := keep3 hret1_14 hret2_14 hret3_14
  all_goals try have s32 : m3.getMem (r .x2 + 32#64) = self := by rw [hm3 _ (nsp (by omega)), hself]
  all_goals try have s56 : m3.getMem (r .x2 + 56#64) = BitVec.ofNat 64 len := by rw [hm3 _ (nsp (by omega)), hlen]
  all_goals try have hA3 : AllocAt env.alloc m3 g lv := allocAt_keep (W := StackB env (r .x2)) hA hm3 sbW
  all_goals try have ec : memNat m3 self.toNat = cap := memNat_of rfl (hm3 _ (hnb (k := 0) rfl (by omega))) hcap (by omega)
  all_goals try have ep : memNat m3 (self.toNat + 8) = ptr := memNat_of es8 (hm3 _ (hnb es8 (by omega))) hptr
                  (by omega)
  all_goals try simp only [hdrCap, hdrPtr, updReg, Tactic.rf_get_x10, reduceCtorEq, ↓reduceIte,
                  s32]
  all_goals try rw [ec, ep]
  all_goals try first
    | exact hA3.1.1
    | exact hA3.1.2.1
    | exact hA3.1.2.2.1
    | exact hA3.1.2.2.2
    | exact hA3.2.1
    | exact hA3.2.2.1
    | exact hA3.2.2.2.1
    | exact hA3.2.2.2.2.1
    | exact hA3.2.2.2.2.2.1
    | exact hA3.2.2.2.2.2.2
    | exact hold
    | exact hs8
    | (show 0 < 40; decide)
    | (rw [inWindow_iff] at hsw ⊢; omega)
    | (rcases hhdr.2 with h | h; exact .inl ⟨by omega, h.2⟩; exact .inr h)
  all_goals try (rw [es8]; omega)
  · rintro fr st r' m' ⟨h10, hst⟩ hacc
    simp only [hdrCap, hdrPtr, updReg, Tactic.rf_get_x10, reduceCtorEq, ↓reduceIte, ec, ep] at hst
    exact hstopG fr st r' m' h10 hst hacc
  all_goals have pw1 : m1.getMem (r .x2 + 24#64) = w1 := by rw [hret1_14 _ (nsW (nsp (by omega))), hw1]
  all_goals have pwx : m2.getMem (r .x2) = w0 ^^^ w1 := by rw [hret2_14 _ (nsW nsp0), hret1_14 _ (nsW nsp0), hwx]
  all_goals have m3s : m3.getMem self = BitVec.ofNat 64 cap := by rw [hm3 _ (hnb (k := 0) rfl (by omega)), hcap]
  all_goals have m3p : m3.getMem (self + 8#64) = BitVec.ofNat 64 ptr := by rw [hm3 _ (hnb es8 (by omega)), hptr]
  all_goals try (have hgr := grow_post (hR10 := by rw [← s32]; rfl) (hR2 := by rfl) (r4 := r4) hae hA hτ hret4_15
                  (by rw [hret4_18, hret3_18, hret2_18, hret1_18]) hm3 (by omega) hcap hptr hcap64 (by omega) hhdr hold
                  hret4_14 ⟨hret4_16, hret4_17⟩)
  all_goals try obtain ⟨ptr', g', hmm⟩ := hgr
  all_goals try have g32 : m4.getMem (r .x2 + 32#64) = self := by rw [hmm.2.2.1 _ g32n, hself]
  all_goals try have g56 : m4.getMem (r .x2 + 56#64) = BitVec.ofNat 64 len := by rw [hmm.2.2.1 _ g56n, hlen]
  all_goals try (rw [g32, inWindow_iff, es8]; rw [inWindow_iff] at hsw; omega)
  all_goals try (rw [g32, es8]; omega)
  all_goals have hidx64 : idx < 2 ^ 64 := by omega
  -- the grow's exits
  · have heq : len = cap := by rw [s56, s32, m3s, ofNat_inj (by omega) (by omega)] at hc_1; exact hc_1
    subst heq
    refine k66 _ _ g' _ ptr' _ ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hmm ?_
    all_goals midr
    rw [g56, h19] at hc; exact (le_ofNat (by omega) hidx64).1 hc
  · have heq : len = cap := by rw [s56, s32, m3s, ofNat_inj (by omega) (by omega)] at hc_1; exact hc_1
    subst heq
    refine k444 _ _ g' _ ptr' _ ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hmm ?_
    all_goals midr
    rw [g56, h19] at hc; exact (lt_ofNat hidx64 (by omega)).1 hc
  -- no grow
  all_goals have hne : len ≠ cap := fun h => hc_1 (by rw [s56, s32, m3s, h])
  all_goals have hmm : MidMem env (r .x2) self lv g τ cap ptr len M m3 g lv ptr cap :=
    ⟨m3s, m3p, fun a ha => hm3 a fun h => ha (.inl h), hA3, hret3_15, by rw [hret3_18, hret2_18, hret1_18],
      .inl ⟨hne, rfl, rfl, rfl, rfl⟩⟩
  · refine k66 _ _ g lv ptr cap ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hmm ?_
    all_goals midr
    rw [s56, h19] at hc; exact (le_ofNat (by omega) hidx64).1 hc
  · refine k444 _ _ g lv ptr cap ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hmm ?_
    all_goals midr
    rw [s56, h19] at hc; exact (lt_ofNat hidx64 (by omega)).1 hc

end Rv64mc.ProofF.Layout.AddScaled

/-- info: 'Rv64mc.ProofF.Layout.AddScaled.ins_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.AddScaled.ins_mid
