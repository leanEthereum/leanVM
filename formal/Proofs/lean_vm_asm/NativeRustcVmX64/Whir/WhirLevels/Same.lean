module

public import NativeRustcVm.Whir.Basis
public import NativeRustcVm.Top.Same

/-!
# WHIR's representations over bytes that stayed the same

A representation `whir_levels` carries across a block or a call holds in a memory whose bytes over
it are the same (`NativeRustcVm.Layout.Same`): the WHIR state, levels and basis.
-/

namespace NativeRustcVmX64.Whir.Levels

open NativeVm.Model NativeRustcVm NativeRustcVm.Whir NativeRustcVm.Layout NativeRustcVm.Ring
open NativeRustcVm.KeccakGkr
open NativeRustcVm.Transcript (off)

public section

variable {d d' : Mem 64}

theorem bufWordsAt_of_same {a : BitVec 64} {N : Nat} {xs : List UInt64} {n : Nat}
    (h : BufWordsAt d a N xs) (hs : Same d d' a n) (hl : 8 + 8 * N ≤ n) : BufWordsAt d' a N xs := by
  obtain ⟨hle, hw, he⟩ := h
  refine ⟨hle, WordAt.of_same hw hs (by omega), Tables.WordsAt.of_same he
    (hs.sub (o := 8) (k := 8 * N) (by omega)) (by omega)⟩

theorem gluedAt_of_same {a : BitVec 64} {g : GluedClaimW} (h : GluedAt d a g)
    (hs : Same d d' a gluedBytes) : GluedAt d' a g := by
  exact ⟨EWAt.of_same h.1 hs (by native_decide), h.2.1,
    WordAt.of_same h.2.2.1 (hs.sub (o := 24) (k := 8) (by native_decide)) le_rfl,
    BufEWAt.of_same h.2.2.2.1 (hs.sub (o := 32) (k := 728) (by native_decide)) (by native_decide),
    bufWordsAt_of_same h.2.2.2.2 (hs.sub (o := 760) (k := queryBufBytes) (by native_decide)) (by native_decide)⟩

/-- **WHIR's state** over bytes that stayed the same. -/
theorem WhirStateAt.of_same {p : BitVec 64} {w : WhirStateW} (h : WhirStateAt d p w)
    (hs : Same d d' p stateBytes) : WhirStateAt d' p w where
  claim := EWAt.of_same h.claim hs (by native_decide)
  alphas := BufEWAt.of_same h.alphas (hs.sub (o := alphasOff) (k := 728) (by native_decide)) (by native_decide)
  glued_le := h.glued_le
  glued_len := WordAt.of_same h.glued_len (hs.sub (o := gluedOff) (k := 8) (by native_decide)) le_rfl
  glued i hi := gluedAt_of_same (h.glued i hi) (hs.sub (o := gluedOff + 8 + gluedBytes * i) (k := gluedBytes) (by
    have := h.glued_le
    have hi' : i < w.glued.size := hi
    unfold gluedOff gluedBytes stateBytes gluedCap at *
    omega))

theorem LevelAt.of_same {p : BitVec 64} {l : LeanVM.Parameters.Whir.Level} (h : LevelAt d p l)
    (hs : Same d d' p levelBytes) : LevelAt d' p l :=
  ⟨h.1, h.2.1, h.2.2.1, Tables.WordsAt.of_same h.2.2.2 hs (by simp [levelBytes])⟩


/-- **The basis** over bytes that stayed the same. -/
theorem basisWAt_of_same {p : BitVec 64} {ba : BasisAddrs} {b : BasisW} (h : BasisWAt d p ba b)
    (hp : Same d d' p basisBytes) (hr : ∀ r ∈ ba.regions, Same d d' r.addr r.size) :
    BasisWAt d' p ba b := by
  have h0 := hr ⟨ba.scales, 24 * ba.count⟩ (by simp [BasisAddrs.regions])
  have h1 := hr ⟨ba.layout, layoutBytes⟩ (by simp [BasisAddrs.regions])
  have h2 := hr ⟨ba.ring, ringWBytes⟩ (by simp [BasisAddrs.regions])
  have h3 := hr ⟨ba.keccak, outBytes⟩ (by simp [BasisAddrs.regions])
  have h4 := hr ⟨ba.claims, claimsBytes⟩ (by simp [BasisAddrs.regions])
  have h5 := hr ⟨ba.ood, eqClaimBytes⟩ (by simp [BasisAddrs.regions])
  obtain ⟨hlt, hw, hsz, hsc, ⟨L, t, cs, pt, sl, ccs, z, v, hL, hLa, hR, hK, hC, hE, heq⟩⟩ := h
  refine ⟨hlt, Tables.WordsAt.of_same hw hp (by simp [basisBytes]), hsz,
    Tables.EWsAt.of_same hsc h0 (by simp [hsz]),
    ⟨⟨L, t, cs, pt, sl, ccs, z, v, hL, Tables.LayoutWAt.of_same hLa h1,
      Top.RingWAt.of_same hR h2, Top.KeccakOutAt.of_same hK h3, Tables.ClaimsWAt.of_same hC h4,
      Top.EqClaimAt.of_same hE h5, heq⟩⟩⟩

end

end NativeRustcVmX64.Whir.Levels
