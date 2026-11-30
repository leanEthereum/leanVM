module

public import X86Bridge.BatchADRun
public import X86Bridge.FieldGPow
public import X86.Pilot.ADDefs

/-!
# `aggregate_deferred_claims`' contract in `formal/`'s terms

`ADDefs.Post` states the result at the least passing nonce; `ADDefs.Pre` gives one below `u64::MAX`, the same nonce
(`isNonce_unique`). `inAt_of_pre` builds `InAt` from the precondition (the shapes, and the count's element `g_pow(npi)`
from the loaded image) and the facts a caller states of its arguments: the children, the label's lanes, the table and
the sums. `post_formal`: the result the Post describes is `formal/`'s `aggregateDeferredClaims`.
-/

@[expose] public section

namespace X86Bridge.BatchAD

open LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.FvEntry.Batch (aggregateDeferredClaims)
open LeanVM.Node (ChildClaims batchingLabel)
open X86.Pilot.SampleVecModel (Fs)
open X86.Pilot.ADModel (In run IsNonce)
open X86.Pilot.ADDefs (Pre Post inOf OutAt outOf nmB nsB)

/-- The least passing nonce is unique. -/
theorem isNonce_unique {f : Fs} {bits n n' : Nat} (h : IsNonce f bits n) (h' : IsNonce f bits n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with hl | he | hg
  · exact absurd h.2.1 (h'.2.2 n hl)
  · exact he
  · exact absurd h'.2.1 (h.2.2 n' hg)

section
variable {hHost : X86.XHost} {hA : X86.AllocModel}

/-- The count's element: `g_pow(npi)` is `formal/`'s `gpow npi`. -/
theorem cnt_eq {Ks Kc : Nat} {m : MachineData} (hpre : Pre Ks Kc m) :
    vE (inOf m).cnt = gpow (inOf m).npi := by
  let m1 : MachineData := { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 (X86.Pilot.ADDefs.npi m)) }
  have hg := X86Bridge.Field.gpowM_eq_of_image (m := m1) hpre.img
  have he : X86.Pilot.GPow.eOf m1 = X86.Pilot.ADDefs.npi m := by
    unfold X86.Pilot.GPow.eOf
    rw [X86.Sym.get64_set64_self, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide),
      Nat.mod_eq_of_lt hpre.n32]
  rw [he] at hg
  show vE (X86.Pilot.ADModel.ofW (X86.Pilot.ADDefs.gpowAt m (X86.Pilot.ADDefs.npi m))) = _
  rw [vE_ofW]
  unfold X86Bridge.Hash.eOf X86.Pilot.ADDefs.gpowAt
  rw [hg, ofLimbs_eq, ← X86Bridge.Field.ofK_addressOfIndex, show BF64.ofBitVec (0 : BitVec 64) = (0 : K) from rfl,
    ofK_zero, zero_mul, add_zero]
  rfl

/-- **`InAt` from the precondition** and what the caller states of the children, the label, the table and the
sums. -/
theorem inAt_of_pre {Ks Kc : Nat} {m : MachineData} (hpre : Pre Ks Kc m) {table : Array K}
    {children : List ChildClaims} {sums : List (Array E)} (hc : ChildrenAt (inOf m) children)
    (hlab : ∀ j < 4, (inOf m).h j =
      (X86.Model.Keccak.lane (X86.Pilot.HasherModel.keccak256L batchingLabel) j).toBitVec)
    (hs : table.size = (inOf m).nW) (htw : ∀ j < (inOf m).nW, table.getD j 0 = BF64.ofBitVec ((inOf m).tw j))
    (hsu : ARel (sums.foldl (· ++ ·) #[]) (inOf m).sums) : InAt (inOf m) table children sums where
  children := hc
  nc := hpre.c2
  cnt := cnt_eq hpre
  label := hlab
  size := hs
  table := htw
  sums := hsu
  sumsLen := by
    show (X86.Pilot.ADCallees.elV _ _ _).length = _
    rw [X86.Pilot.ADCallees.elV, List.length_map, List.length_range]
    exact hpre.s1024
  pow2 := hpre.pow2
  v10 := Nat.le_trans (by decide) hpre.v17
  ptLen i hi := by
    show (X86.Pilot.ADCallees.elV _ _ _).length = _
    rw [X86.Pilot.ADCallees.elV, List.length_map, List.length_range]
    exact hpre.ptLen i hi

/-- **The contract's result is `formal/`'s `aggregateDeferredClaims`**: the result at `outOf m` is the model's run at
a nonce `n` (the hints pushed, the challenges, the value), and `formal/` returns the hints with `nonceOf n`, messages
whose words are the pushed ones after the nonce, the value, and the claim of the challenges and the value. -/
theorem post_formal {Ks Kc : Nat} {m m' : MachineData} (hpre : Pre Ks Kc m) (hq : Post Ks m m') {table : Array K}
    {children : List ChildClaims} {sums : List (Array E)} (hI : InAt (inOf m) table children sums) :
    ∃ n msgs, OutAt m'.dmem (outOf m) (nmB m) (nsB m) (run X86.Pilot.ADCallees.gS (inOf m) n) ∧
      aggregateDeferredClaims table children sums =
        some (⟨LeanVM.Prover.nonceOf n, msgs, vE (run X86.Pilot.ADCallees.gS (inOf m) n).value⟩,
          ⟨(run X86.Pilot.ADCallees.gS (inOf m) n).chs.map vE, vE (run X86.Pilot.ADCallees.gS (inOf m) n).value⟩) ∧
      (run X86.Pilot.ADCallees.gS (inOf m) n).msgs.map vE =
        LeanVM.Prover.nonceOf n :: msgs.flatMap fun g => [g.1, g.2] := by
  obtain ⟨⟨n, hN, hout⟩, -⟩ := hq
  obtain ⟨n', hN', hn'⟩ := hpre.nonce
  rw [← isNonce_unique hN hN'] at hn'
  obtain ⟨msgs, h1, h2⟩ := aggregateDeferredClaims_eq hI hN hn'
  exact ⟨n, msgs, hout, h1, h2⟩

end

end X86Bridge.BatchAD

end
