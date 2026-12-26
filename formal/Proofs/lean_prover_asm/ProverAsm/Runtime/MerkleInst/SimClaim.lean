module

public import ProverAsm.Runtime.MerkleInst.SimSome
public import ProverAsm.Runtime.MerkleInst.Claim

/-!
# The simulation: a step that skips, and a claim

- `sim_skip`: a step past the tree's blocks, or of a block whose flag is set, does nothing, and the
  task is done;
- `sim_claim`: a claim (the flags allocated if their `Once` is not complete, the block's flag set), the
  task then held `claimed`, represents the model's first step of the block (`sim_some` the claimed
  block's step).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

section Sim

variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
  {Arena Free : BitVec 64 → Prop} {first : Nat} {fa : DataMem → BitVec 64}
theorem sim_skip (hL : Layout p base uptr N cut Arena Free) {c : Claim} {t : Nat} {d : DataMem}
    {ls : Claim → MLoc} {x : MerkleConf} (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x)
    (hc : ls c t = none) (hfree : ∀ c', c' ≠ c → ls c' t = none)
    (h1 : Skip cx p Arena d t) :
    Rep cx p base uptr N cut d0 Arena Free first
      (liftStep c (cstep cx p base uptr N cut Arena fa c t) (d, ls)) (cx.advStep t x) := by
  have e : liftStep c (cstep cx p base uptr N cut Arena fa c t) (d, ls) = (d, ls) := by
    have h2 : cstep cx p base uptr N cut Arena fa c t (d, ls c) = (d, ls c) := by
      simp only [cstep, hc]; rw [ite_eq_left h1]
    show ((cstep cx p base uptr N cut Arena fa c t (d, ls c)).1,
        fun c' ↦ if c' = c then (cstep cx p base uptr N cut Arena fa c t (d, ls c)).2 else ls c') = (d, ls)
    rw [h2]
    exact Prod.ext rfl (funext fun c' ↦ by by_cases h : c' = c <;> simp [h])
  have hR0 := hR
  obtain ⟨-, -, -, hF, hLoc, B0, C, B, φ, hRun⟩ := hR
  have hdone : x.2 t = .done := by
    by_cases hlt : t < cx.G0
    · rcases h1 with h1 | ⟨ho, hb⟩
      · omega
      · have hlen : flagsLen p d = cx.G0 := (len_word hL.hdr hR0 ((onceDone_iff hL.hdr hR0).mp ho)).2
        have hb : flagByte p d t ≠ 0 := hb.resolve_right fun h ↦ h ⟨⟨(hF ho).1, (hF ho).2.1⟩, hlen⟩
        have hall : ∀ c', ls c' t = none := fun c' ↦ by
          by_cases h : c' = c
          · subst h; exact hc
          · exact hfree c' h
        rcases hLoc.2 t hall with hs | hd
        · exfalso; apply hb
          unfold flagByte
          rw [(hF ho).2.2 t (by rw [hlen]; exact hlt)]
          simp [OutFlags, hs]
        · exact hd
    · exact hRun.outside t (by omega)
  rw [e, Ctx.advStep_done hdone]; exact hR0

/-- **A claim**: the flags allocated if their `Once` is not complete, the block's flag set, and the task
held `claimed`; the model's first step of the block, which claims it. -/
theorem sim_claim (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ d, NoWrap (fa d) cx.G0 ∧ ∀ i < cx.G0, Arena (fa d + BitVec.ofNat 64 i))
    {c : Claim} {t : Nat} {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x) (ht : t ∈ Ctx.claimBlocks first c)
    (hc : ls c t = none) (hfree : ∀ c', c' ≠ c → ls c' t = none)
    (h1 : ¬ Skip cx p Arena d t) :
    Rep cx p base uptr N cut d0 Arena Free first
      (liftStep c (cstep cx p base uptr N cut Arena fa c t) (d, ls)) (cx.advStep t x) := by
  have hR0 := hR
  obtain ⟨hM, hO, hP, hF, hLoc, B0, C, B, φ, hRun⟩ := hR
  have hI := hRun.inv
  have hlt : t < cx.G0 := Nat.lt_of_not_le fun h ↦ h1 (.inl h)
  have hnf : ¬ (OnceDone p d ∧ flagByte p d t ≠ 0) := fun h ↦ h1 (.inr ⟨h.1, .inl h.2⟩)
  have hiff := onceDone_iff hL.hdr hR0
  have hlen0 : OnceDone p d → flagsLen p d = cx.G0 := fun ho ↦ (len_word hL.hdr hR0 (hiff.mp ho)).2
  -- The task stands at its first step.
  have hat : AtStart (x.2 t) := by
    by_cases ho : OnceDone p d
    · have hb := (hF ho).2.2 t (by rw [hlen0 ho]; exact hlt)
      have h0 : flagByte p d t = 0 := Classical.byContradiction fun h ↦ hnf ⟨ho, h⟩
      unfold flagByte at h0
      rw [hb] at h0
      exact Classical.byContradiction fun hs ↦ by simp [OutFlags, hs] at h0
    · exact Classical.byContradiction fun hs ↦ ho (hiff.mpr ⟨t, hlt, hs⟩)
  have hfresh := fresh_of_run hRun hlt hat
  have hns' : ¬ AtStart (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) := by
    rintro ⟨_, _, h⟩; cases h
  have e : liftStep c (cstep cx p base uptr N cut Arena fa c t) (d, ls) =
      (claimMem cx p fa d t,
        fun c' ↦ if c' = c then setAt (ls c) t (some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) else ls c') := by
    simp only [liftStep, cstep, hc, h1, ↓reduceIte, memStep]
  rw [e]
  have hx1 : (cx.advStep t x).1 = x.1 := by rw [Ctx.advStep_start hfresh]
  have hx2 : (cx.advStep t x).2 = upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) := by
    rw [Ctx.advStep_start hfresh]
  obtain ⟨B', φ', hRun'⟩ := hRun.step t
  -- The flags before the `xchg`: allocated, `G0` of them, in `Arena`.
  obtain ⟨d', hd'⟩ : ∃ d', d' = preClaim cx p fa d := ⟨_, rfl⟩
  have hd'once : OnceDone p d' := by
    rw [hd']; unfold preClaim; split
    · assumption
    · exact initFlags_once d
  have hd'len : flagsLen p d' = cx.G0 := by
    rw [hd']; unfold preClaim; split
    · rename_i ho; exact hlen0 ho
    · exact initFlags_len d
  have hd'arena : NoWrap (flagsPtr p d') cx.G0 ∧ ∀ i < cx.G0, Arena (flagsPtr p d' + BitVec.ofNat 64 i) := by
    rw [hd']; unfold preClaim; split
    · rename_i ho; have := hF ho; rw [hlen0 ho] at this; exact ⟨this.1, this.2.1⟩
    · rw [initFlags_ptr]; exact hfa d
  have ha : Arena (flagsPtr p d' + BitVec.ofNat 64 t) := hd'arena.2 t hlt
  have hd1 : claimMem cx p fa d t = setFlag p d' t := by rw [hd']; rfl
  -- The claim keeps the builder's bytes and the header but the `OnceLock`.
  have hoff : ∀ q, ¬ Arena q → ¬ PtrWord p q → ¬ F p q → (claimMem cx p fa d t).get? q = d.get? q :=
    fun q h1' h2' h3' ↦ claimMem_get (hfa d).2 (by rw [← hd']; exact ha) h1' h2' h3'
  have hptrB : ∀ q, PtrWord p q → ¬ InBuilder base uptr N cut q := fun q h hb ↦ by
    have h' : (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := h
    have e := eq_hdr h'
    rw [e] at hb; exact (hL.hdr _ (by unfold mbBytes; unfold mbFlagsPtr at h' ⊢; omega)).1 hb
  have hFB : ∀ q, F p q → ¬ InBuilder base uptr N cut q := fun q h hb ↦ by
    have h' : (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 12 := h
    have e := eq_hdr h'
    rw [e] at hb; exact (hL.hdr _ (by unfold mbBytes; unfold mbFlagsLen at h' ⊢; omega)).1 hb
  have hB1 : ∀ q, InBuilder base uptr N cut q → (claimMem cx p fa d t).get? q = d.get? q :=
    fun q hq ↦ hoff q (fun h ↦ hL.arena q h hq) (fun h ↦ hptrB q h hq) (fun h ↦ hFB q h hq)
  have hd1hdr : ∀ i < mbBytes, (claimMem cx p fa d t).get? (p + BitVec.ofNat 64 i) =
      d'.get? (p + BitVec.ofNat 64 i) := fun i hi ↦ by rw [hd1]; exact setFlag_hdr hL ha hi
  have hw2 : ∀ o n, o + n ≤ mbBytes → wordOf (claimMem cx p fa d t) (p + BitVec.ofNat 64 o) n =
      wordOf d' (p + BitVec.ofNat 64 o) n :=
    fun o n hon ↦ wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact hd1hdr _ (by omega)
  have hbeg' : Begun cx (upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t))) :=
    ⟨t, hlt, by simp only [upd, ↓reduceIte]; exact hns'⟩
  refine ⟨?_, fun q h1' h2' h3' h4' ↦ ?_, fun i hi ↦ ?_, fun _ ↦ ?_, ?_, _, _, _, _, hRun'⟩
  · -- The builder: unchanged.
    rw [hx1]
    refine ⟨hM.numLeaves_eq, hM.cut_eq, fun j i hin k hk ↦ ?_, fun j u hin k hk ↦ ?_⟩
    · rw [hB1 _ (.inl ⟨j, i, hin, inRange_add hk⟩)]; exact hM.nodes_eq j i hin k hk
    · rw [hB1 _ (.inr ⟨j, u, hin, inRange_add hk⟩)]; exact hM.units_eq j u hin k hk
  · -- Off the builder: `Out`.
    rw [hx2]
    by_cases hf : F p q
    · have e := eq_hdr (o := mbFlagsLen) hf
      have hk : (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 12 := hf
      rw [e, hd1hdr _ (by unfold mbBytes; unfold mbFlagsLen at hk ⊢; omega), ← e]
      rw [hd']; unfold preClaim
      split
      · rename_i ho
        rw [hO q h1' h2' h3' h4', out_congr ((iff_true_intro hbeg').trans (iff_true_intro (hiff.mp ho)).symm)]
      · rw [initFlags_get]
        simp only [Out, hbeg', and_true, ↓reduceIte]
        by_cases h4 : (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4
        · rw [ite_eq_left h4, ite_eq_left (show InRange (p + BitVec.ofNat 64 mbOnce) 4 q from h4)]
        · rw [ite_eq_right h4, ite_eq_right (show ¬ InRange (p + BitVec.ofNat 64 mbOnce) 4 q from h4)]
          have h8 : (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 := by
            have := p.isLt; have := q.isLt
            simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, mbOnce, mbFlagsLen] at hk h4 ⊢
            omega
          rw [ite_eq_left h8, ite_eq_left (show InRange (p + BitVec.ofNat 64 mbFlagsLen) 8 q from h8)]
    · rw [hoff q h2' h4' hf, hO q h1' h2' h3' h4', out_off_F hf, out_off_F hf]
  · -- The pointer's bytes, mapped.
    rw [hd1hdr _ (by unfold mbFlagsPtr mbBytes; omega), hd']
    unfold preClaim; split
    · exact hP i hi
    · exact initFlags_ptr_mapped d hi
  · -- The flags.
    have hptr2 : flagsPtr p (claimMem cx p fa d t) = flagsPtr p d' := by
      simp only [flagsPtr]; rw [hw2 mbFlagsPtr 8 (by decide)]
    have hlen2 : flagsLen p (claimMem cx p fa d t) = cx.G0 := by
      rw [← hd'len]; exact hw2 mbFlagsLen 8 (by decide)
    rw [hptr2, hlen2, hx2]
    refine ⟨hd'arena.1, hd'arena.2, fun g hg ↦ ?_⟩
    rw [hd1, setFlag_get]
    by_cases hgt : g = t
    · subst hgt
      rw [ite_eq_left ((off_off_sub _ (Nat.lt_of_lt_of_le hg (G0_le cx)) (Nat.lt_of_lt_of_le hg (G0_le cx))).mpr rfl)]
      simp only [OutFlags, upd, ↓reduceIte]
      rw [ite_eq_right hns']
    · rw [ite_eq_right fun h ↦ hgt ((off_off_sub _ (Nat.lt_of_lt_of_le hg (G0_le cx))
        (Nat.lt_of_lt_of_le hlt (G0_le cx))).mp h)]
      have hu : upd x.2 t (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)) g = x.2 g := by
        simp [upd, hgt]
      rw [outFlags_congr (b := x.2) (by rw [hu])]
      rw [hd']; unfold preClaim
      split
      · rename_i ho
        exact (hF ho).2.2 g (by rw [hlen0 ho]; exact hg)
      · rename_i ho
        rw [initFlags_ptr, initFlags_get,
          ite_eq_right (arena_not_hdr hL ((hfa d).2 g hg) (by decide)),
          ite_eq_right (arena_not_hdr hL ((hfa d).2 g hg) (by decide)),
          ite_eq_right (arena_not_hdr hL ((hfa d).2 g hg) (by decide)),
          ite_eq_left (by rw [off_sub _ (Nat.lt_of_lt_of_le hg (Nat.le_trans (G0_le cx) (by decide)))]; exact hg)]
        have hs : AtStart (x.2 g) := Classical.byContradiction fun hs ↦ ho (hiff.mpr ⟨g, hg, hs⟩)
        simp [OutFlags, hs]
  · rw [hx2]; exact loc_after hLoc ht hfree hns'

end Sim

end MerkleInst

end

end ProverAsm.Runtime
