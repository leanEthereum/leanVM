/-
  LeanVM.Guest.B1.VerifySub.KnownAll

  `vsKnown_holds`: the first `vsKbAt` statements of `verify_sub` put `kappa_base`'s entries among `g^e`,
  `e < kbBound i`; `vsDimsKnown0_holds`: the first `vsDimsAt` put `dims_g[g^0]` below `g^34`.
-/

module

public import LeanVM.Guest.B1.VerifySub.Known
import LeanVM.Guest.B1.Placement.Certify
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.B1.VerifySub.Front
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# `verify_sub`'s cut obligations

Both hold on any reader `rd` of the memory image (`rd = L.read`), the guest's table reader
among them.

`vsKnown_holds`: `vsKnown_of` with `certify_placement`'s soundness (`certify_placement_holds`):
on a memory image of `2^κ` words, `minLogMem ≤ κ ≤ maxLogMem`, over the exponent table at
`verify_sub`'s argument `4`, its first `vsKbAt` statements (up to the call of
`check_opening_terminal`) put the `N_TABLES + 2` entries of `kappa_base` (`vsKb`) among `g^e`, `e < kbBound i`.

`vsDimsKnown0_holds`: on a memory image of `2^κ` words, `minLogMem ≤ κ ≤ maxLogMem`, the body's
first `vsDimsAt` statements (up to the call of `verify_tables`) put `dims_g[g^0] = g^logMem`,
`logMem ≤ 30`, below `g^34`: the head and the reads hand nothing on, and the sizes
(`vsSizesT_holds`) give it. The other `N_TABLES` words (`table_logs`) are a hint there, certified only
inside `verify_tables`, so no such bound holds of them before its call.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem vsFront_le_dimsAt : (vsHeadT ++ vsReadsT ++ vsSizesT).length ≤ End.vsDimsAt := by
  decide +kernel

theorem vsT_front : vsT = (vsHeadT ++ vsReadsT ++ vsSizesT) ++ (vsPushT ++ vsRootsT ++
    vsPlaceT ++ vsOodT ++ vsDepthT ++ vsFpwT ++ vsCallsT ++ vsMapsT ++ vsCtabT ++ vsLamT ++
    vsTailT) := by
  simp only [vsT, List.append_assoc]

/-- **`kappa_base`'s entries are below `kbBound`.** -/
theorem vsKnown_holds {κ : ℕ} (L : MemoryImage κ) (h16 : minLogMem ≤ κ) (h32 : κ ≤ maxLogMem)
    {rd : Reader} (hrd : rd = L.read) (σ : Val) (hexp : ExpTables L.read (σ (.n v% "g_squares")))
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ ((Fn.body fn% «verify_sub»).take End.vsKbAt)
        True (fun _ ↦ True)) :
    ∀ i < Tables.nTables + 2, ∃ e < kbBound i, LoadHolds L.read (σ (.n End.vsKb)) i (ofK (addressOfIndex e)) := by
  have hk := vsKnown_of L h16 h32 hrd (Tables.certify_placement_holds (h32.trans (by decide)) L rd hrd)
    σ (hrd ▸ hexp) h
  intro i hi
  obtain ⟨e, he, hl⟩ := hk i hi
  exact ⟨e, he, hrd ▸ hl⟩

/-- **`dims_g`'s first word** (the memory's log): the body's first `vsDimsAt` statements
(up to the call of `verify_tables`) put `dims_g[g^0] = g^logMem`, `logMem ≤ 30`, below `g^34`. -/
theorem vsDimsKnown0_holds {κ : ℕ} (L : MemoryImage κ) (_hmin : minLogMem ≤ κ)
    (h32 : κ ≤ maxLogMem) {rd : Reader} (hrd : rd = L.read) (σ : Val)
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ ((Fn.body fn% «verify_sub»).take End.vsDimsAt)
      True (fun _ ↦ True)) :
    ∃ e < 34, LoadHolds L.read (σ (.n End.vsDims)) 0 (ofK (addressOfIndex e)) := by
  have hκ : κ ≤ 32 := h32.trans (by decide)
  have hle : CallRel.Le (coreProgram.Rel rd) (coreProgram.Rel rd) := fun _ _ _ h ↦ h
  rw [show Fn.body fn% «verify_sub» = vsT from vs_body, vsT_front, List.take_append,
    List.take_of_length_le vsFront_le_dimsAt, holdsList_append, holdsList_append,
    holdsList_append] at h
  obtain ⟨-, -, -, h⟩ := vsHeadT_holds h
  obtain ⟨-, -, -, -, h⟩ := vsReadsT_holds h
  obtain ⟨-, logMem, -, -, -, -, -, hm30, -, -, ds, -, hd, -⟩ := vsSizesT_holds hκ L hrd hle h
  refine ⟨logMem, by omega, ?_⟩
  rw [← gen_pow_eq_ofK]
  exact hrd ▸ hd 0 (by simp)

end
end LeanVM.Guest.B1.VerifySub
