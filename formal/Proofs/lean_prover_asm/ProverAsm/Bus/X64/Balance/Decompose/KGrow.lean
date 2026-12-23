module

public import ProverAsm.Bus.X64.Balance.Decompose.KNew
public import ProverAsm.Bus.X64.Balance.Decompose.WalkGrow
import ProverAsm.Bus.X64.Balance.Forms.State
import ProverAsm.Bus.X64.Balance.Decompose.Owned
import ProverAsm.Bus.X64.Balance.Forms.Step

/-!
# `prove_balance`'s coordinates loop: the jobs grown

At the jobs' scan's end with the jobs full (length their capacity), the code calls `RawVec<(usize, usize)>::grow_one`
on the jobs' `Vec` (5020). The call regrows the jobs' block `W g` into a new one at the new buffer and capacity, which
replaces it among the live blocks; every other block, the data `DecStatic` reads, the transcript and the blocks `L`
keep their bytes and stay live (`PSide.grow`): their bytes are none of `W g`'s, so none of the call's gift.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

@[expose] public section

/-- The jobs' block is not empty. -/
theorem jobsW_pos {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (hx : x ∈ jobsW g) : 0 < x.2 := by
  by_cases h0 : g 84 = 0
  · simp [jobsW, h0] at hx
  · simp only [jobsW, h0, ↓reduceIte, List.mem_singleton] at hx
    subst hx
    have : (g 84).toNat ≠ 0 := fun he => h0 (BitVec.eq_of_toNat_eq he)
    simp only
    omega

/-- A block of the jobs' blocks holds its own base. -/
theorem jobsW_base {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (hx : x ∈ jobsW g) : InBlk (jobsW g) x.1 :=
  ⟨x, hx, le_rfl, Nat.lt_add_of_pos_right (jobsW_pos hx)⟩

/-- Ranges pairwise apart: two of them that differ are apart. -/
theorem apart_of_pairwise : ∀ {l : List (BitVec 64 × Nat)}, l.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) →
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Apart x.1 x.2 y.1 y.2
  | [], _, _, hx, _, _, _ => nomatch hx
  | z :: l, h, x, hx, y, hy, hne => by
    obtain ⟨hz, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with hxz | hx' <;> rcases List.mem_cons.mp hy with hyz | hy'
    · exact absurd (hxz.trans hyz.symm) hne
    · subst hxz; exact hz y hy'
    · subst hyz; exact Or.symm (hz x hx')
    · exact apart_of_pairwise hl x hx' y hy' hne

/-- A byte of a range is in no range apart from it. -/
theorem not_in_apart {x y : BitVec 64 × Nat} (hap : Apart x.1 x.2 y.1 y.2) (hnw : NoWrap x.1 x.2) {i : Nat}
    (hi : i < x.2) : ¬(y.1.toNat ≤ (x.1 + BitVec.ofNat 64 i).toNat ∧ (x.1 + BitVec.ofNat 64 i).toNat < y.1.toNat + y.2) :=
  fun ⟨h1, h2⟩ => by
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A side's facts across a call that regrows the jobs' block**, entered at the frame's base with `Sr` bytes of
stack, the runtime from `σ` to `σ'`, its gift `G` on the entry's stack or in the jobs' block `W g`: the new block at
ghosts 82 and 84 (nonzero capacity) live, every other live block still live, its bytes the runtime's, not data memory
or the old block's before the call; the ghosts below 81 kept. The blocks `L` keep their bytes. -/
theorem PSide.grow (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {s : Nat} (hs : s ≤ 3)
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop} {g g' : Nat → BitVec 64} {d1 d2 : MachineData} {σ σ' : RtState}
    (hP : PSideIn rt S σ0 m0 a s jobsW Q σ g d1) (hin : InputsKept a m0 d1.dmem) (hag : ArgsG g m0)
    (hdf : d2.df = false) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hG : ∀ p, G p → scratchRet m0 S p ∨ InBlk (jobsW g) p)
    (hGo : ∀ p, G p → σ'.own p → InBlk (jobsW g) p) (h0 : g' 84 ≠ 0)
    (hnl : (g' 82, 16 * (g' 84).toNat) ∈ σ'.live) (hkl : ∀ x ∈ σ.live, x ∉ jobsW g → x ∈ σ'.live)
    (hnew : ∀ i < 16 * (g' 84).toNat, σ.own (g' 82 + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (g' 82 + BitVec.ofNat 64 i)).isNone ∨ InBlk (jobsW g) (g' 82 + BitVec.ofNat 64 i))
    (hg : ∀ j < 81, g' j = g j)
    (hQ : ∀ r cs L, Blocks σ0 m0 σ d1 (jobsW g ++ L) → (∀ q, InBlk L q → d2.dmem.get? q = d1.dmem.get? q) →
      Q r cs L g d1 → Q' r cs L g' d2) :
    PSide rt S σ0 m0 a s jobsW Q' g' d2 := by
  obtain ⟨hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', hrun, ⟨pv, hps, hgr, hpb, hpr⟩, hWf,
    L, hB, hC, hF, hO, hq⟩ := hP
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hfr := hpost.2.2.2.1
  have hLD : ∀ x ∈ σ.live, ∀ y ∈ σ.live, x ≠ y → Apart x.1 x.2 y.1 y.2 := apart_of_pairwise hrt.2.1.1.2.1
  -- the old block: its bytes handed out since the entry, none of the runtime's, live
  have hWsrc : ∀ p, InBlk (jobsW g) p → (σ0.own p ∨ Unm m0 p) ∧ ¬σ.own p ∧ (d1.dmem.get? p).isSome := fun p hp =>
    blk_byte hB hp.left
  have hWl : ∀ y ∈ jobsW g, y ∈ σ.live := fun y hy => (hB.2 y (List.mem_append_left _ hy)).2.2
  -- a byte none of the runtime's, data memory, off the entry's stack and not the old block's: kept, not the runtime's
  have hkeep : ∀ p, ¬σ.own p → (d1.dmem.get? p).isSome → ¬scratchRet m0 S p → ¬InBlk (jobsW g) p →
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
  have hkeepS : ∀ p, (σ0.own p ∨ Unm m0 p) → ¬σ.own p → (d1.dmem.get? p).isSome → ¬InBlk (jobsW g) p →
      d2.dmem.get? p = d1.dmem.get? p ∧ ¬σ'.own p := fun p hsrc hno hmp hW =>
    hkeep p hno hmp (fun hs => not_src (stack_entry h hs).1 (stack_entry h hs).2 hsrc) hW
  -- a live block not the old one: none of its bytes the old block's
  have hnotW : ∀ x ∈ σ.live, x ∉ jobsW g → NoWrap x.1 x.2 → ∀ i < x.2, ¬InBlk (jobsW g) (x.1 + BitVec.ofNat 64 i) :=
    fun x hx hxW hnw i hi ⟨y, hy, h1, h2⟩ =>
      not_in_apart (hLD x hx y (hWl y hy) fun he => hxW (he ▸ hy)) hnw hi ⟨h1, h2⟩
  -- a block handed out since the entry, live and not the old one, after the call
  have hblk : ∀ x ∈ σ.live, NewBlk σ0 m0 σ d1 x.1 x.2 → x ∉ jobsW g →
      x ∈ σ'.live ∧ NewBlk σ0 m0 σ' d2 x.1 x.2 ∧
        ∀ i < x.2, d2.dmem.get? (x.1 + BitVec.ofNat 64 i) = d1.dmem.get? (x.1 + BitVec.ofNat 64 i) :=
    fun x hx hnb hxW => by
      have hc := fun i (hi : i < x.2) => hkeepS _ (hnb.2.2 i hi).1 (hnb.2.2 i hi).2 (hnb.1 i hi)
        (hnotW x hx hxW hnb.2.1 i hi)
      exact ⟨hkl x hx hxW, ⟨fun i hi => hk _ (hnb.1 i hi), hnb.2.1, fun i hi => ⟨(hnb.2.2 i hi).1, (hc i hi).2⟩⟩,
        fun i hi => (hc i hi).1⟩
  -- the base of a range of positive size, not the old block's, is not the old block's base
  have hnotWb : ∀ x : BitVec 64 × Nat, ¬InBlk (jobsW g) x.1 → x ∉ jobsW g := fun x hx hxW => hx (jobsW_base hxW)
  -- the new block holds no byte none of the runtime's, data memory and not the old block's
  have hnb : NoWrap (g' 82) (16 * (g' 84).toNat) := (hpost.2.2.1.2.2 _ hnl).2.1
  have hnotN : ∀ p, ¬σ.own p → (d1.dmem.get? p).isSome → ¬InBlk (jobsW g) p → ¬InBlk (jobsW g') p := by
    intro p hno hmp hW ⟨y, hy, h1, h2⟩
    simp only [jobsW, h0, ↓reduceIte, List.mem_singleton] at hy
    subst hy
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    rcases hnew i hi with hc | hc | hc
    · exact hno hc
    · rw [Option.isNone_iff_eq_none.mp hc] at hmp; cases hmp
    · exact hW hc
  have hjw' : jobsW g' = [(g' 82, 16 * (g' 84).toNat)] := by simp only [jobsW, h0, ↓reduceIte]
  -- the blocks `L`: none of their bytes the old block's
  have hBL : Blocks σ0 m0 σ d1 L := hB.right
  have hLW : ∀ q, InBlk L q → ¬InBlk (jobsW g) q := fun q ⟨x, hx, hx1, hx2⟩ ⟨y, hy, hy1, hy2⟩ => by
    have := (List.pairwise_append.1 hB.1).2.2 y hy x hx
    unfold Apart at this
    omega
  have hLk : ∀ q, InBlk L q → d2.dmem.get? q = d1.dmem.get? q := fun q hq =>
    (hkeepS q (blk_byte hBL hq).1 (blk_byte hBL hq).2.1 (blk_byte hBL hq).2.2 (hLW q hq)).1
  have hnw := hBL.nw
  have hgs : ∀ j, 37 ≤ j → j < 78 → g' j = g j := fun j _ hj => hg j (by omega)
  refine ⟨hdf, fun p hp => ?_, fun k hk8 => (hg _ (by omega)).trans (hag k hk8), σ', ⟨⟨hpost.2.1,
    ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun p hp => ?_⟩, hk0.trans hk, w, beta, zeta, sp, bytes, hM, ?_, fun j hj => ?_,
    fs, cs, sp', bytes', hrun, ⟨pv, ?_, hgr, ?_, fun p hp => ?_⟩, ⟨fun x hx i hi => ?_, fun j hj => ?_⟩, L,
    ⟨?_, fun x hx => ?_⟩, ?_, fun l hl => ?_, fun l h1 h2 => ?_, hQ (w, beta, zeta) cs L hB hLk hq⟩⟩
  · -- the inputs
    obtain ⟨hno, hsc, hmp⟩ := input_facts h hp
    have hmp1 : (d1.dmem.get? p).isSome := by rw [hin p hp]; exact hmp
    refine (hkeep p (entry_not_own hrt hmp hno) hmp1 hsc fun hW => ?_).1.trans (hin p hp)
    exact not_src hmp hno (hWsrc p hW).1
  · -- the runtime's bytes
    rcases hpost.2.2.2.2.1 p hp with hc | hc | hc
    · exact hrt.2.2 p hc
    · exact .inr (unm_of_kept hk0 hc)
    · exact (hWsrc p (hGo p hc hp)).1
  · -- the data
    refine (hS.frame (fun x hx hpos k hlv hnbk => ?_) hk (fun x hx hpos k hlv hnbk i hi => ?_)
      fun x hx i hi => ?_).ghosts hgs
    · exact (hblk (x.1, k) hlv hnbk (hnotWb _ fun hW => hWf.1 x hx 0 hpos (by rwa [BitVec.add_zero]))).1
    · exact (hblk (x.1, k) hlv hnbk (hnotWb _ fun hW => hWf.1 x hx 0 hpos (by rwa [BitVec.add_zero]))).2.1.2.2 i
        hi |>.2
    · rcases hS.held x hx with h0' | ⟨k, hn, hlv, hnbk⟩
      · omega
      · exact (hblk (x.1, k) hlv hnbk (hnotWb _ fun hW => hWf.1 x hx 0 (by omega)
          (by rwa [BitVec.add_zero]))).2.2 i (by omega)
  · -- the blocks the drops free
    obtain ⟨n, hn, hlv, hnbk⟩ := hL j hj
    have hj81 : j < 81 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    have := hblk (g j, n) hlv hnbk (hnotWb _ (hWf.2 j hj))
    exact ⟨n, hn, by rw [hg j hj81]; exact this.1, by rw [hg j hj81]; exact this.2.1⟩
  · -- the `ProverState`
    have hPS : ∀ p, ProverAsm.Statement.TranscriptTier.InRegions ((g 30, ProverAsm.Statement.TranscriptTier.psSize) ::
        { a.ps.heap with proof := pv }.blocks) p → ¬InBlk (jobsW g) p := fun p hp => (hpr p hp).2.2.2
    rw [hg 30 (by decide)]
    refine ProverStateAt.keep hps (fun x hx hlv => hkl x hlv fun hxW => hPS x.1 ⟨x, List.mem_cons_of_mem _ hx,
      by have := inRange_off (a := x.1) (jobsW_pos hxW); rwa [BitVec.add_zero] at this⟩ (jobsW_base hxW)) hk hfr
      fun p hp hR => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hpr p hp
      rcases hR with hc | hc | hc | hc
      · exact h1 hc
      · exact h2 (scratch_byte h hSr hd hc).2
      · exact (hG p hc).elim h2 h4
      · rw [Option.isNone_iff_eq_none.mp hc] at h3; cases h3
  · -- the proof's block
    refine hpb.imp id fun hpb x hx => ?_
    obtain ⟨hlv, hnbk⟩ := hpb x hx
    have hxp : x ∈ { a.ps.heap with proof := pv }.blocks := List.mem_append_left _ (List.mem_append_left _ hx)
    have hxW : x ∉ jobsW g := fun hxW => by
      have hin : InRange x.1 x.2 x.1 := by
        have := inRange_off (a := x.1) (jobsW_pos hxW)
        rwa [BitVec.add_zero] at this
      exact (hpr x.1 ⟨x, List.mem_cons_of_mem _ hxp, hin⟩).2.2.2 (jobsW_base hxW)
    exact ⟨(hblk x hlv hnbk hxW).1, (hblk x hlv hnbk hxW).2.1⟩
  · -- the `ProverState`'s bytes
    rw [hg 30 (by decide)] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hpr p hp
    exact ⟨(hkeep p h1 h3 h2 h4).2, h2, hk _ h3, hnotN p h1 h3 h4⟩
  · -- the data's bytes, none of the new block's
    rw [staticRegs_ghosts hgs] at hx
    rcases hS.held x hx with h0' | ⟨k, hn, hlv, hnbk⟩
    · omega
    · exact hnotN _ (hnbk.2.2 i (by omega)).2 (hnbk.1 i (by omega)) (hWf.1 x hx i hi)
  · -- the blocks the drops free, none at the new block
    have hj81 : j < 81 := by simp only [liveGhosts, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    obtain ⟨n, hn, -, hnbk⟩ := hL j hj
    rw [hg j hj81]
    have h' := hnotN (g j + BitVec.ofNat 64 0) (hnbk.2.2 0 hn).2 (hnbk.1 0 hn) (by rw [BitVec.add_zero]; exact hWf.2 j hj)
    rwa [BitVec.add_zero] at h'
  · -- the blocks: the new one apart from `L`'s
    rw [hjw']
    refine List.Pairwise.cons (fun x hx => ?_) (List.pairwise_append.1 hB.1).2.1
    obtain ⟨hxn, hnbx, -⟩ := hBL.2 x hx
    have hpos' : 0 < 16 * (g' 84).toNat := by
      have : (g' 84).toNat ≠ 0 := fun he => h0 (BitVec.eq_of_toNat_eq he)
      omega
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos' hxn hap
    obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
    have hq : InBlk L (x.1 + BitVec.ofNat 64 j) := inBlk_of hx hnbx.2.1 hj
    obtain ⟨-, hno, hmp⟩ := blk_byte hBL hq
    exact hnotN _ hno hmp (hLW _ hq) (by rw [hjw']; exact ⟨_, List.mem_singleton_self _, by omega, by omega⟩)
  · rw [hjw'] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hpos' : 0 < 16 * (g' 84).toNat := by
        have : (g' 84).toNat ≠ 0 := fun he => h0 (BitVec.eq_of_toNat_eq he)
        omega
      refine ⟨hpos', ⟨(hpost.2.2.1.2.2 _ hnl).1, hnb, fun i hi => ⟨?_, hpost.2.2.1.1 _ hnl i hi⟩⟩, hnl⟩
      rcases hnew i hi with hc | hc | hc
      · exact hrt.2.2 _ hc
      · exact .inr (unm_of_kept hk0 hc)
      · exact (hWsrc _ hc).1
    · obtain ⟨hxn, hnbx, hlv⟩ := hBL.2 x hx
      have hxW : x ∉ jobsW g := fun hxW => by
        have := (List.pairwise_append.1 hB.1).2.2 x hxW x hx
        unfold Apart at this
        omega
      exact ⟨hxn, (hblk x hlv hnbx hxW).2.1, (hblk x hlv hnbx hxW).1⟩
  · -- the claims
    obtain ⟨h36, h34, hb, hc⟩ := ClaimsIn.keep hnw hLk hC
    exact ⟨by rw [hg 36 (by decide)]; exact h36, by rw [hg 34 (by decide)]; exact h34,
      by rw [hg 35 (by decide)]; exact hb, by rw [hg 35 (by decide)]; exact hc⟩
  · rw [hg (78 + l) (by omega)]
    exact (hF l hl).keep hnw hLk
  · rw [hg (78 + l) (by omega)]
    exact SideOk.keep hnw hLk (hO l h1 h2)

end

end

end ProverAsm.Bus.X64.Balance.Decompose
