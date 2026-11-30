module

public import X86.Pilot.WhirCommitPDMTA
public import X86.Pilot.WhirCommitPDMTWalks
public import X86.Pilot.WhirCommitPDMFam
public import X86.Pilot.WhirCommitPDMHash
public import X86.Pilot.WhirCommitPBB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: a turn's parents

`tB`: from `F549`, `w549` stores the closure `[&children, parents, 1024, len, ceil(len / 1024)]` at `G + 336` and
calls `dispatch(ceil(len / 1024), New_call_24, &closure)` (`DispatchSpec D`, the family `MFam.fam`), to `D564`:
parent `u` of level `n` is Keccak-256 of children `2u`, `2u + 1` of level `n - 1` (`node_fin`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDMTWalks
open X86.Pilot.DispatchKit X86.Pilot.HashManyCall
open X86.End (stackWin)
open X86.Pilot.KeccakF (tbl)
open X86.Pilot.NC24Walks (zL)
open X86.Pilot.WhirCommitWalks (t24L)

@[expose] public section

/-- `ceil(len / 1024)` as the binary computes it. -/
theorem nch_eval [Labels] (E : Env) {x : Nat} (h : E.load 0 144 8 = BitVec.ofNat 64 x) (hx : x < 2 ^ 60) :
    nchS.eval E = BitVec.ofNat 64 ((x + 1023) / 1024) := by
  have hlo : lo10.eval E = BitVec.ofNat 64 (x % 1024) := by
    apply BitVec.eq_of_toNat_eq
    simp only [lo10, Sym.eval, h, BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, Width.bits]
    rw [show (1023 : Nat) % 2 ^ 32 % 2 ^ 32 = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hs : shiftCount .W64 (BitVec.ofNat 64 10) = 10 := rfl
  have hsh : BinOp.apply .shr .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (x / 1024) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, hs]
    rw [show (BitVec.ofNat 64 x).ushiftRight 10 = BitVec.ofNat 64 x >>> 10 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [nchS, Sym.eval, SBool.eval, h, hlo, hsh]
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : x % 1024 = 0
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (x % 1024)) (BitVec.ofNat 64 1) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, Width.bits]; omega
    simp only [hc, ite_true, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (x % 1024)) (BitVec.ofNat 64 1) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Width.bits]; omega
    simp only [hc, Bool.false_eq_true, ite_false, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega

section
variable [XHost] [AllocModel]

/-- What `dispatch` writes, in `Xf` and off what `Par` reads. -/
theorem hiw_ok {SX n : Nat} {m d : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : Par SX m n d)
    {q : BitVec 64} (hq : HiW SX m (fw m d.dmem 120) (32 * 2 ^ ((argsOf m).ld - n)) q) :
    Xf SX m q ∧ NotLv SX m n d.dmem q ∧ NotPar m q := by
  have g := geo hpre hSX
  have hL := h.lv
  have hpb := h.pb
  have hpos : 0 < 32 * 2 ^ ((argsOf m).ld - n) := by have := Nat.two_pow_pos ((argsOf m).ld - n); omega
  have ho := blk_out hpre hpb hpos
  have pnw := hpb.nw
  unfold NoWrap at pnw
  rcases hq with hq | hq
  · have hq' := hq
    rw [inRange_iff pnw] at hq'
    have hm0 : m.dmem.get? q = none := by
      have := hpb.fresh (q.toNat - (fw m d.dmem 120).toNat) (by omega)
      rwa [show fw m d.dmem 120 + BitVec.ofNat 64 (q.toNat - (fw m d.dmem 120).toNat) = q by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    have notB : ∀ (a : BitVec 64) (N : Nat), Apart a N (fw m d.dmem 120) (32 * 2 ^ ((argsOf m).ld - n)) →
        NoWrap a N → ¬InRange a N q := fun a N hap han hx => by
      unfold Apart at hap
      unfold NoWrap at han
      rw [inRange_iff han] at hx
      omega
    have outW : ∀ o, o ≤ 280 → ¬((B0 m).toNat + 16 + o ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 + o + 8) :=
      fun o ho' hx => by omega_only [hx, hq', ho, ho', g.hB, g.hW, g.sp, hSX]
    refine ⟨.inr (.inr hm0), ⟨fun o ho' => outW o (by
        simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega), notB _ _ h.pL hL.lb.nw,
      fun t ht => notB _ _ (h.pP t ht) (hL.lv t ht).blk.nw, notB _ _ h.pC hL.cB.nw⟩, fun o ho' => outW o (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; omega)⟩
  · have hG := g.hG
    obtain ⟨h1, h2⟩ := hq
    refine ⟨(notLv_win hpre hSX hL h1 (by omega_only [h2, hG, g.hB, g.sp, hSX]) fun o ho' hx => ?_).1,
      (notLv_win hpre hSX hL h1 (by omega_only [h2, hG, g.hB, g.sp, hSX]) fun o ho' hx => ?_).2, fun o ho' hx => ?_⟩
    · simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho'
      omega_only [hx, h2, hG, g.hB, g.sp, hSX, ho']
    · simp only [lvW, List.mem_cons, List.not_mem_nil, or_false] at ho'
      omega_only [hx, h2, hG, g.hB, g.sp, hSX, ho']
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
      omega_only [hx, h2, hG, g.hB, g.sp, hSX, ho']

end

end

end X86.Pilot.WhirCommit
