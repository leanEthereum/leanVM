/-
  LeanVM.Guest.B1.Main.AggKindsGuest

  `aggregate_claims`' family's token values in the guest, and its completeness owning its token cells on them.
-/

module

public import LeanVM.Guest.B1.Main.AggKSpec
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

/-!
# `aggregate_claims`' token values, in the guest

`aggKinds_guest`: the guest's token values (`guestTk`) are the family's (`AggKinds`), from the generated table, by
the kernel. `aggregate_claims_completeAtTBRKG`: `aggregate_claims_completeAtTBRKS` on them.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (BytecodeClaim gen)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value
open LeanVM.Guest.B1 (KeccakTokFn CompleteAtDTBR Returns)
open LeanVM.Node

@[expose] public section

/-- The bit set of a list of indices. -/
def bitsOf (L : List ℕ) : ℕ := L.foldl (fun B i => B ||| 1 <<< i) 0

theorem testBit_foldl : ∀ (L : List ℕ) (B i : ℕ),
    (L.foldl (fun B i => B ||| 1 <<< i) B).testBit i = (B.testBit i || decide (i ∈ L))
  | [], B, i => by simp
  | j :: L, B, i => by
    rw [List.foldl_cons, testBit_foldl L, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : j = i <;> simp [h, eq_comm]

theorem tkOf_bitsOf {f : FnId} {toks : List V} (h : tokBits f = bitsOf (toks.map V.idx)) (v : V) :
    guestTk f v = tkIn toks v := by
  simp [tkOf, tb, h, bitsOf, testBit_foldl, tkIn]

theorem agg_bits : tokBits fn_idx% «aggregate_claims» = bitsOf (acToks.map V.idx) ∧
    tokBits fn_idx% «aggregate_claims_loop0» = bitsOf (l0Toks.map V.idx) ∧
    tokBits fn_idx% «aggregate_claims_loop1» = 0 ∧ tokBits fn_idx% «aggregate_claims_loop2» = 0 ∧
    tokBits fn_idx% «batch_sumcheck__L23» = bitsOf (bsToks.map V.idx) := by
  decide +kernel

/-- **`aggregate_claims`' family's token values in the guest.** -/
theorem aggKinds_guest : AggKinds guestTk := by
  refine ⟨tkOf_bitsOf agg_bits.1, tkOf_bitsOf agg_bits.2.1, fun v => ?_, fun v => ?_, tkOf_bitsOf agg_bits.2.2.2.2⟩
  · show Nat.testBit (tokBits fn_idx% «aggregate_claims_loop1») v.idx = false
    rw [agg_bits.2.2.1, Nat.zero_testBit]
  · show Nat.testBit (tokBits fn_idx% «aggregate_claims_loop2») v.idx = false
    rw [agg_bits.2.2.2.1, Nat.zero_testBit]

/-- **`aggregate_claims_completeAtTBRKS` on the guest's token values.** -/
theorem aggregate_claims_completeAtTBRKG (fs : FnId → ℕ) (cert : FnId → V → ℕ) (SB SK : FnId → ℕ)
    (h25 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs
          fn_idx% «aggregate_claims_loop0»))
    (h26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
          fn_idx% «aggregate_claims_loop1»))
    (h27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
          fn_idx% «aggregate_claims_loop2»))
    (hbs : TotalLe coreProgram fs fn_idx% «batch_sumcheck__L23» (fun _ => SB fn_idx% «batch_sumcheck__L23»))
    {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) {cs : List ChildClaims} (hcl : cs.length = m) {h : BatchingHints}
    {out : BytecodeClaim} (hrl : h.sumcheckMessages.length = 23) (hb : Batch.batchCore cs h = some out)
    {cpi cfresh ccarried tabs : E} {ds : ℕ} {Lin : Layout} (tw : ℕ → E)
    (hcw : ∀ rd, MemL rd Lin → ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (htabs : ∀ rd, LowDef 16 rd → MemL rd Lin → WinTabs rd tabs)
    (htR : ∀ e < 2 ^ 11, ∃ i, (tabs * gen ^ e).limb 0 * addressOfIndex 0 = addressOfIndex i ∧ RegionL Lin i)
    (hdst : (ds, out.toWords) ∈ Lin) :
    CompleteAtDTBR fs cert 16 fn_idx% «aggregate_claims» Lin [gen ^ m, cpi, cfresh, ccarried, gen ^ ds, tabs]
      (Returns []) (fun rd t => (((aggHonest m cs h t ∧ t.pops coreProgram rd = Hints.batchPushes h) ∧
        t.Every (ExactAt coreProgram rd)) ∧ KeccakTokFn (l0Tok cs) t fn_idx% «aggregate_claims_loop0» ∧
          KeccakTokFn (bsTok (aggN cs h.lambdaGrindNonce)) t fn_idx% «batch_sumcheck__L23») ∧
        AggOwnerK guestTk t)
      (aggB fs SB SK m) :=
  aggregate_claims_completeAtTBRKS fs cert SB SK h25 h26 h27 hbs hm1 hm16 hcl hrl hb tw hcw htabs htR hdst
    aggKinds_guest

end

end LeanVM.Guest.B1.Main
