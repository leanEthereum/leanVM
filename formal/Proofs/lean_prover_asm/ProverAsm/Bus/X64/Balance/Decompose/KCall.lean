module

public import ProverAsm.Bus.X64.Balance.Decompose.KSend
public import ProverAsm.Bus.X64.Balance.Decompose.JobsModel
import ProverAsm.Bus.X64.Balance.Forms.State
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Edge

/-!
# `prove_balance`'s jobs loop: a side's facts across a call into the runtime

A call into the runtime (`__rust_alloc`, `grow_one`, `memcpy`, `free`) gives it a gift `G` on the entry's stack or in
some of the side's written or claims' blocks `X`, and may hand out new blocks. `PSideG.call`: the side's facts hold
after it with the written and claims' blocks `W' g'`, `C' g'`, each an old one not in `X` or a block live after the
call whose bytes were the runtime's, unmapped or `X`'s; every other byte the side reads keeps its value. The claims'
facts follow from `hC`, the cut's own from `hQ`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Commit.X64 (unm_of_kept)

@[expose] public section

/-- A list without duplicates whose distinct members are related is pairwise related. -/
theorem pairwise_of_nodup {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y) → l.Pairwise R
  | [], _, _ => .nil
  | z :: l, hnd, h => by
    obtain ⟨hz, hl⟩ := List.nodup_cons.mp hnd
    exact .cons (fun y hy => h z List.mem_cons_self y (List.mem_cons_of_mem _ hy) fun he => hz (he ▸ hy))
      (pairwise_of_nodup hl fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

/-- Ranges of positive size pairwise apart have no duplicates. -/
theorem nodup_of_apart {l : List (BitVec 64 × Nat)} (h : l.Pairwise fun x y => Apart x.1 x.2 y.1 y.2)
    (hpos : ∀ x ∈ l, 0 < x.2) : l.Nodup :=
  List.Pairwise.imp_of_mem (fun {x y} hx _ hap he => by subst he; unfold Apart at hap; have := hpos x hx; omega) h

/-- **A byte of the blocks after the first ones** is none of the first ones'. -/
theorem _root_.ProverAsm.Bus.X64.Balance.Forms.Blocks.not_left {σ0 : RtState} {m0 : MachineData} {σ : RtState}
    {d : MachineData} {W R : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d (W ++ R)) {q : BitVec 64}
    (hq : InBlk R q) : ¬InBlk W q := fun ⟨y, hy, hy1, hy2⟩ => by
  obtain ⟨x, hx, hx1, hx2⟩ := hq
  have := (List.pairwise_append.1 hB.1).2.2 y hy x hx
  unfold Apart at this
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A side's facts across a call into the runtime**, entered at the frame's base with `Sr` bytes of stack, the
runtime from `σ` to `σ'`, its gift `G` on the entry's stack or in the blocks `X` (among the written and claims'
blocks), the blocks not in `X` still live. After it the written and claims' blocks are `W' g'` and `C' g'`, no block
twice, each an old one not in `X` or a block live after the call whose bytes were the runtime's, unmapped or `X`'s;
the ghosts below 81 kept but the claims' (34 to 36). The claims' facts from `hC`, the cut's own from `hQ`, given the blocks' bytes but `X`'s kept. -/
theorem PSideG.call (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {s : Nat} (hs : s ≤ 3)
    {R : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)} {O : TrMod}
    {C W C' W' : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop} {X : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d1 d2 : MachineData} {σ σ' : RtState}
    (hP : PSideGIn rt S σ0 m0 a s R C W O Q σ g d1) (hin : InputsKept a m0 d1.dmem) (hag : ArgsG g m0)
    (hdf : d2.df = false) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hX : ∀ x ∈ X, x ∈ W g ++ C g)
    (hG : ∀ p, G p → scratchRet m0 S p ∨ InBlk X p) (hGo : ∀ p, G p → σ'.own p → InBlk X p)
    (hkl : ∀ x ∈ σ.live, x ∉ X → x ∈ σ'.live) (hnd : (W' g' ++ C' g').Nodup)
    (hmem : ∀ x ∈ W' g' ++ C' g', (x ∈ W g ++ C g ∧ x ∉ X) ∨ (0 < x.2 ∧ x ∈ σ'.live ∧ ∀ i < x.2,
      σ.own (x.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (x.1 + BitVec.ofNat 64 i)).isNone ∨
        InBlk X (x.1 + BitVec.ofNat 64 i)))
    (hg : ∀ j < 81, j ≠ 34 → j ≠ 35 → j ≠ 36 → g' j = g j)
    (hC : ∀ cs L, Blocks (widen a σ0) m0 σ d1 (W g ++ C g ++ L) →
      (∀ q, InBlk (W g ++ C g ++ L) q → ¬InBlk X q → d2.dmem.get? q = d1.dmem.get? q) →
      ClaimsInP d1.dmem (C g ++ L) L g cs → ClaimsInP d2.dmem (C' g' ++ L) L g' cs)
    (hQ : ∀ r cs L, DecStatic a (widen a σ0) m0 r.1 r.2.1 r.2.2 σ g d1 → Blocks (widen a σ0) m0 σ d1 (W g ++ C g ++ L) →
      (∀ q, InBlk (W g ++ C g ++ L) q → ¬InBlk X q → d2.dmem.get? q = d1.dmem.get? q) → Q r cs L g d1 →
      Q' r cs L g' d2) :
    PSideG rt S σ0 m0 a s R C' W' O Q' g' d2 := by
  obtain ⟨hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', L, hrun, ⟨pv, hps, hgr, hpb, hpr⟩,
    hWf, hB, hClm, hF, hO, hq⟩ := hP
  have hB' : Blocks (widen a σ0) m0 σ d1 ((W g ++ C g) ++ L) := hB
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hfr := hpost.2.2.2.1
  have hLD : ∀ x ∈ σ.live, ∀ y ∈ σ.live, x ≠ y → Apart x.1 x.2 y.1 y.2 := apart_of_pairwise hrt.2.1.1.2.1
  have hLD' : ∀ x ∈ σ'.live, ∀ y ∈ σ'.live, x ≠ y → Apart x.1 x.2 y.1 y.2 := apart_of_pairwise hpost.2.2.1.2.1
  have hBWC : Blocks (widen a σ0) m0 σ d1 (W g ++ C g) := ⟨(List.pairwise_append.1 hB'.1).1,
    fun x hx => hB'.2 x (List.mem_append_left _ hx)⟩
  -- the old blocks `X`: bytes handed out since the entry, none of the runtime's, live
  have hXB : ∀ p, InBlk X p → InBlk (W g ++ C g) p := fun p ⟨y, hy, h1, h2⟩ => ⟨y, hX y hy, h1, h2⟩
  have hXsrc : ∀ p, InBlk X p → ((widen a σ0).own p ∨ Unm m0 p) ∧ ¬σ.own p ∧ (d1.dmem.get? p).isSome := fun p hp =>
    blk_byte hBWC (hXB p hp)
  -- a byte none of the runtime's, data memory, off the entry's stack and not `X`'s: kept, not the runtime's
  have hkeep : ∀ p, ¬σ.own p → (d1.dmem.get? p).isSome → ¬scratchRet m0 S p → ¬InBlk X p →
      d2.dmem.get? p = d1.dmem.get? p ∧ ¬σ'.own p := fun p hno hmp hsc hW => by
    have hR : ¬(σ.own p ∨ scratch d1 Sr p ∨ G p ∨ (d1.dmem.get? p).isNone) := fun hc => by
      rcases hc with hc | hc | hc | hc
      · exact hno hc
      · exact hsc (scratch_byte h hSr hd hc).2
      · exact (hG p hc).elim hsc hW
      · rw [Option.isNone_iff_eq_none.mp hc] at hmp; cases hmp
    refine ⟨hfr p hR, fun ho => ?_⟩
    rcases hpost.2.2.2.2.1 p ho with hc | hc | hc
    · exact hR (.inl hc)
    · exact hR (.inr (.inr (.inr hc)))
    · exact hR (.inr (.inr (.inl hc)))
  have hkeepS : ∀ p, ((widen a σ0).own p ∨ Unm m0 p) → ¬σ.own p → (d1.dmem.get? p).isSome → ¬InBlk X p →
      d2.dmem.get? p = d1.dmem.get? p ∧ ¬σ'.own p := fun p hsrc hno hmp hW =>
    hkeep p hno hmp (fun hs => stack_srcW h hs hsrc) hW
  -- a live block not one of `X`: none of its bytes `X`'s
  have hXl : ∀ y ∈ X, y ∈ σ.live := fun y hy => (hBWC.2 y (hX y hy)).2.2
  have hnotX : ∀ x ∈ σ.live, x ∉ X → NoWrap x.1 x.2 → ∀ i < x.2, ¬InBlk X (x.1 + BitVec.ofNat 64 i) :=
    fun x hx hxX hnw i hi ⟨y, hy, h1, h2⟩ =>
      not_in_apart (hLD x hx y (hXl y hy) fun he => hxX (he ▸ hy)) hnw hi ⟨h1, h2⟩
  -- a block handed out since the entry, live and not one of `X`, after the call
  have hblk : ∀ x ∈ σ.live, NewBlk (widen a σ0) m0 σ d1 x.1 x.2 → x ∉ X →
      x ∈ σ'.live ∧ NewBlk (widen a σ0) m0 σ' d2 x.1 x.2 ∧
        ∀ i < x.2, d2.dmem.get? (x.1 + BitVec.ofNat 64 i) = d1.dmem.get? (x.1 + BitVec.ofNat 64 i) :=
    fun x hx hnb hxX => by
      have hc := fun i (hi : i < x.2) => hkeepS _ (hnb.2.2 i hi).1 (hnb.2.2 i hi).2 (hnb.1 i hi)
        (hnotX x hx hxX hnb.2.1 i hi)
      exact ⟨hkl x hx hxX, ⟨fun i hi => hk _ (hnb.1 i hi), hnb.2.1, fun i hi => ⟨(hnb.2.2 i hi).1, (hc i hi).2⟩⟩,
        fun i hi => (hc i hi).1⟩
  -- a base of a range of positive size, not `X`'s, is no range of `X`
  have hnotXb : ∀ x : BitVec 64 × Nat, ¬InBlk X x.1 → x ∉ X := fun x hx hxX =>
    hx ⟨x, hxX, le_rfl, Nat.lt_add_of_pos_right (hBWC.2 x (hX x hxX)).1⟩
  -- a byte none of the runtime's, data memory and none of the old blocks' is none of the new blocks'
  have hnotN : ∀ p, ¬σ.own p → (d1.dmem.get? p).isSome → ¬InBlk (W g ++ C g) p → ¬InBlk (W' g' ++ C' g') p := by
    intro p hno hmp hW ⟨y, hy, h1, h2⟩
    rcases hmem y hy with ⟨hyo, -⟩ | ⟨-, -, hnew⟩
    · exact hW ⟨y, hyo, h1, h2⟩
    · obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      rcases hnew i hi with hc | hc | hc
      · exact hno hc
      · rw [Option.isNone_iff_eq_none.mp hc] at hmp; cases hmp
      · exact hW (hXB _ hc)
  -- the blocks `L`: none of their bytes the old blocks'
  have hBL : Blocks (widen a σ0) m0 σ d1 L := hB'.right
  have hLW : ∀ q, InBlk L q → ¬InBlk (W g ++ C g) q := fun q ⟨x, hx, hx1, hx2⟩ ⟨y, hy, hy1, hy2⟩ => by
    have := (List.pairwise_append.1 hB'.1).2.2 y hy x hx
    unfold Apart at this
    omega
  have hLk : ∀ q, InBlk L q → d2.dmem.get? q = d1.dmem.get? q := fun q hq =>
    (hkeepS q (blk_byte hBL hq).1 (blk_byte hBL hq).2.1 (blk_byte hBL hq).2.2 fun hx => hLW q hq (hXB q hx)).1
  have hnwL := hBL.nw
  have hKX : ∀ q, InBlk (W g ++ C g ++ L) q → ¬InBlk X q → d2.dmem.get? q = d1.dmem.get? q := fun q hq hx =>
    (hkeepS q (blk_byte hB' hq).1 (blk_byte hB' hq).2.1 (blk_byte hB' hq).2.2 hx).1
  have hgs : ∀ j, 37 ≤ j → j < 78 → g' j = g j := fun j _ hj => hg j (by omega) (by omega) (by omega) (by omega)
  have hgl : ∀ j, j < 34 → g' j = g j := fun j hj => hg j (by omega) (by omega) (by omega) (by omega)
  have hgh : ∀ j, 37 ≤ j → j < 81 → g' j = g j := fun j h1 h2 => hg j h2 (by omega) (by omega) (by omega)
  have hgL : ∀ j ∈ liveGhosts, g' j = g j := fun j hj => by
    simp only [liveGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj
    exact hg j (by omega) (by omega) (by omega) (by omega)
  -- an old block not one of `X`, after the call
  have hold : ∀ x ∈ W g ++ C g ++ L, x ∉ X → 0 < x.2 ∧ NewBlk (widen a σ0) m0 σ' d2 x.1 x.2 ∧ x ∈ σ'.live :=
    fun x hx hxX => by
      obtain ⟨hxn, hnbx, hlv⟩ := hB'.2 x hx
      exact ⟨hxn, (hblk x hlv hnbx hxX).2.1, (hblk x hlv hnbx hxX).1⟩
  have hLX : ∀ x ∈ L, x ∉ X := fun x hx hxX => by
    have := (List.pairwise_append.1 hB'.1).2.2 x (hX x hxX) x hx
    have hpos := (hBL.2 x hx).1
    unfold Apart at this
    omega
  have hnew : ∀ x ∈ W' g' ++ C' g', 0 < x.2 ∧ NewBlk (widen a σ0) m0 σ' d2 x.1 x.2 ∧ x ∈ σ'.live := by
    intro x hx
    rcases hmem x hx with ⟨hxo, hxX⟩ | ⟨hpos, hl, hnb⟩
    · exact hold x (List.mem_append_left _ hxo) hxX
    · refine ⟨hpos, ⟨(hpost.2.2.1.2.2 _ hl).1, (hpost.2.2.1.2.2 _ hl).2.1, fun i hi => ⟨?_, hpost.2.2.1.1 _ hl i hi⟩⟩,
        hl⟩
      rcases hnb i hi with hc | hc | hc
      · exact hrt.2.2 _ hc
      · exact .inr (unm_of_kept hk0 hc)
      · exact (hXsrc _ hc).1
  have hBn : Blocks (widen a σ0) m0 σ' d2 (W' g' ++ C' g' ++ L) := by
    have hall : ∀ x ∈ W' g' ++ C' g' ++ L, 0 < x.2 ∧ NewBlk (widen a σ0) m0 σ' d2 x.1 x.2 ∧ x ∈ σ'.live :=
      fun x hx => (List.mem_append.mp hx).elim (hnew x) fun hx => hold x (List.mem_append_right _ hx) (hLX x hx)
    refine ⟨pairwise_of_nodup ?_ fun x hx y hy hne => hLD' x (hall x hx).2.2 y (hall y hy).2.2 hne, hall⟩
    refine List.nodup_append.2 ⟨hnd, nodup_of_apart hBL.1 fun x hx => (hBL.2 x hx).1, fun x hx y hy he => ?_⟩
    subst he
    have hpos := (hBL.2 x hy).1
    obtain ⟨-, hno, hmp⟩ := blk_byte hBL (inBlk_of hy (hBL.2 x hy).2.1.2.1 hpos)
    exact hnotN _ hno hmp (hLW _ (inBlk_of hy (hBL.2 x hy).2.1.2.1 hpos))
      (inBlk_of hx (hnew x hx).2.1.2.1 hpos)
  -- the `ProverState`'s bytes: none of the old blocks'
  have hPS : ∀ p, ProverAsm.Statement.TranscriptTier.InRegions ((g 30, ProverAsm.Statement.TranscriptTier.psSize) ::
      { a.ps.heap with proof := pv }.blocks) p → ¬InBlk (W g ++ C g) p := fun p hp hw =>
    (hpr p hp).2.2.2 (.inl hw.left)
  refine ⟨hdf, fun p hp => ?_, fun k hk8 => (hgl _ (by omega)).trans (hag k hk8), σ', ⟨hpost.2.1,
    ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun p hp => ?_⟩, hk0.trans hk, w, beta, zeta, sp, bytes, hM, ?_, fun j hj => ?_,
    fs, cs, sp', bytes', L, hrun, ⟨pv, ?_, hgr, hpb, fun p hp => ?_⟩, ⟨fun x hx i hi => ?_, fun j hj => ?_⟩, hBn,
    hC cs L hB hKX hClm, fun l hl => ?_, fun l h1 h2 => ?_, hQ (w, beta, zeta) cs L hS hB hKX hq⟩
  · -- the inputs
    obtain ⟨hno, hsc, hmp⟩ := input_facts h hp
    have hmp1 : (d1.dmem.get? p).isSome := by rw [hin p hp]; exact hmp
    refine (hkeep p (entry_not_ownW hrt hmp hno fun hb => (pb_facts h hb).2.2.2.1 hp) hmp1 hsc fun hW => ?_).1.trans
      (hin p hp)
    exact input_srcW h hp (hXsrc p hW).1
  · -- the runtime's bytes
    rcases hpost.2.2.2.2.1 p hp with hc | hc | hc
    · exact hrt.2.2 p hc
    · exact .inr (unm_of_kept hk0 hc)
    · exact (hXsrc p (hGo p hc hp)).1
  · -- the data
    refine (hS.frame (fun x hx hpos k hlv hnbk => ?_) hk (fun x hx hpos k hlv hnbk i hi => ?_)
      fun x hx i hi => ?_).ghosts hgs
    · exact (hblk (x.1, k) hlv hnbk (hnotXb _ fun hW =>
        hWf.1 x hx 0 hpos (by rw [BitVec.add_zero]; exact hXB _ hW))).1
    · exact (hblk (x.1, k) hlv hnbk (hnotXb _ fun hW =>
        hWf.1 x hx 0 hpos (by rw [BitVec.add_zero]; exact hXB _ hW))).2.1.2.2 i hi |>.2
    · rcases hS.held x hx with h0' | ⟨k, hn, hlv, hnbk⟩
      · omega
      · exact (hblk (x.1, k) hlv hnbk (hnotXb _ fun hW => hWf.1 x hx 0 (by omega)
          (by rw [BitVec.add_zero]; exact hXB _ hW))).2.2 i (by omega)
  · -- the blocks the drops free
    obtain ⟨n, hn, hlv, hnbk⟩ := hL j hj
    have := hblk (g j, n) hlv hnbk (hnotXb _ fun hw => hWf.2 j hj (hXB _ hw))
    exact ⟨n, hn, by rw [hgL j hj]; exact this.1, by rw [hgL j hj]; exact this.2.1⟩
  · -- the `ProverState`
    rw [hgl 30 (by decide)]
    refine ProverStateAt.keep hps (fun x hx hlv => hkl x hlv fun hxX => hPS x.1 ⟨x, List.mem_cons_of_mem _ hx,
      by
        have hpos := (hBWC.2 x (hX x hxX)).1
        have := inRange_off (a := x.1) hpos; rwa [BitVec.add_zero] at this⟩
      (hXB _ ⟨x, hxX, le_rfl, Nat.lt_add_of_pos_right (hBWC.2 x (hX x hxX)).1⟩)) hk hfr fun p hp hR => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hpr p hp
    rcases hR with hc | hc | hc | hc
    · exact h1 hc
    · exact h2 (scratch_byte h hSr hd hc).2
    · exact (hG p hc).elim h2 fun hw => hPS p hp (hXB p hw)
    · rw [Option.isNone_iff_eq_none.mp hc] at h3; cases h3
  · -- the `ProverState`'s bytes
    rw [hgl 30 (by decide)] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hpr p hp
    have h4' : ¬InBlk (W g ++ C g) p := hPS p hp
    have hnX : ¬InBlk X p := fun hw => h4' (hXB p hw)
    refine ⟨(hkeep p h1 h3 h2 hnX).2, h2, hk _ h3, fun hc => hc.elim (fun hb => not_inBlk_append
      (hnotN p h1 h3 h4') (fun hl => h4 (.inl hl.right)) hb) fun hA => h4 (.inr ?_)⟩
    rwa [decAvoid_ghosts fun j _ hj h34 h35 h36 => hg j (by omega) h34 h35 h36] at hA
  · -- the data's bytes, none of the new blocks'
    rw [staticRegs_ghosts hgs] at hx
    rcases hS.held x hx with h0' | ⟨k, hn, hlv, hnbk⟩
    · omega
    · exact hnotN _ (hnbk.2.2 i (by omega)).2 (hnbk.1 i (by omega)) (hWf.1 x hx i hi)
  · -- the blocks the drops free, none at the new blocks
    obtain ⟨n, hn, -, hnbk⟩ := hL j hj
    rw [hgL j hj]
    have h' := hnotN (g j + BitVec.ofNat 64 0) (hnbk.2.2 0 hn).2 (hnbk.1 0 hn)
      (by rw [BitVec.add_zero]; exact hWf.2 j hj)
    rwa [BitVec.add_zero] at h'
  · rw [hgh (78 + l) (by omega) (by omega)]
    exact (hF l hl).keep hnwL hLk
  · rw [hgh (78 + l) (by omega) (by omega)]
    exact SideOk.keep hnwL hLk (hO l h1 h2)

end

end

end ProverAsm.Bus.X64.Balance.Decompose
