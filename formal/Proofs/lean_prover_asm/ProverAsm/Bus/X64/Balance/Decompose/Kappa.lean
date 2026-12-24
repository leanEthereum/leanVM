module

public import ProverAsm.Bus.X64.Balance.Decompose.BkSkip
import ProverAsm.Model.End.WitnessFits

/-!
# `prove_balance`'s blocks loop: no framework block past `ζ`

`cBk s`'s walk checks a block with no owner against `ζ` (to 5036, `cKc s`) when `μ < κ`. No block reaches it
(`cKc_none`): the push and pull sides' blocks lie within their stack, `κ ≤ μ` (`kappa_le_mu`, `μ` the log-size of
their total), and every block of the count side has an owner (`count_owned`). Every side's blocks lie within its
layout's `μ` (`kappa_le_lay`: the count side's `μ` is the push side's, by `LayoutBounded` at least its own), and that
`μ` is at most `64` (`push_mu_le`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM LeanVM.Protocol.Verifier
open ProverAsm.Commit.X64 (word_of_bytes)

@[expose] public section

/-- **A block lies within its stack**: its log-height at most the layout's `μ`. -/
theorem kappa_le_layout {bs : List Block} {x : Block} (hx : x ∈ bs) : x.kappa ≤ (layout bs).mu := by
  have hmu : (layout bs).mu = log2Ceil ((bs.map (·.kappa)).map (2 ^ ·)).sum :=
    ProverAsm.Model.End.stackOffsets_snd _
  rw [hmu]
  have hle : 2 ^ x.kappa ≤ ((bs.map (·.kappa)).map (2 ^ ·)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hx))
  refine Nat.le_of_not_lt fun hlt => ?_
  have := (ProverAsm.Model.End.log2Ceil_le_iff ((bs.map (·.kappa)).map (2 ^ ·)).sum (x.kappa - 1)).mp (by omega)
  have := Nat.pow_lt_pow_right (a := 2) (by decide) (show x.kappa - 1 < x.kappa by omega)
  omega

/-- **A block lies within its side's stack**: on the push and pull sides, its log-height at most `μ`. -/
theorem kappa_le_mu {a : BalanceArgs} {s b : Nat} (hs : s < 2) (hb : b < (sideBlks a s).length) :
    ((sideBlks a s)[b]'hb).kappa ≤ (sideLay a s).mu := by
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · exact kappa_le_layout (bs := push a) (List.getElem_mem hb)
  · exact kappa_le_layout (bs := pull a) (List.getElem_mem hb)

/-- **A block lies within its side's `μ`** on every side: the count side's `μ` is the push side's, at least the count
side's own (`LayoutBounded`). -/
theorem kappa_le_lay {a : BalanceArgs} (hL : LayoutBounded a.L) {s b : Nat} (hs : s < 3)
    (hb : b < (sideBlks a s).length) : ((sideBlks a s)[b]'hb).kappa ≤ (sideLay a s).mu := by
  rcases Nat.lt_or_ge s 2 with h2 | h2
  · exact kappa_le_mu h2 hb
  · obtain rfl : s = 2 := by omega
    exact (kappa_le_layout (bs := count a) (List.getElem_mem hb)).trans hL.2.2.2.2.2.2.2.1

/-- **The push side's `μ` is at most `64`**: its blocks' sizes sum below `2^64` (`kappas_bounded`). -/
theorem push_mu_le {a : BalanceArgs} (hL : LayoutBounded a.L) : (layout (push a)).mu ≤ 64 := by
  have hmu : (layout (push a)).mu = log2Ceil (((push a).map (·.kappa)).map (2 ^ ·)).sum :=
    ProverAsm.Model.End.stackOffsets_snd _
  have hsum := (kappas_bounded hL (sidesOf a.L).1 List.mem_cons_self).2
  rw [hmu, ProverAsm.Model.End.log2Ceil_le_iff, List.map_map]
  exact Nat.le_of_lt hsum

/-- **Every block of the count side has an owner.** -/
theorem count_owned {a : BalanceArgs} {b : Nat} (hb : b < (sideOwners a 2).length) :
    (sideOwners a 2).getD b none ≠ none := by
  have e : sideOwners a 2 = a.L.count.map fun x => some (x.owner, globalColumnBases.getD x.owner 0) := by
    simp [sideOwners, ownersOfLayout, ownersOf]
  rw [e] at hb ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some, List.getElem_map]
  exact Option.some_ne_none _

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **No block with no owner past `ζ`**: at `cBk s` a `None` block (its tag's byte zero) has `κ ≤ μ`, so the walk's
leaf to `cKc s` (`μ < κ`) is never taken. -/
theorem cKc_none (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s b) g st)
    (hmu : (SBool.cmp .ult .W64 (.var 56) (.var 93)).eval ((cBk s).envAt k g st.data) = true)
    (htag : tagZ.eval ((cBk s).envAt k g st.data) = true) : False := by
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -,
    hbf⟩ := hA.p
  obtain ⟨hb, h81, h85, hzl, -, hbo, hown, -⟩ := hbf
  have hnone := owner_none hA h81 hbo (hown _ hin b hbo) htag
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · obtain ⟨-, -, h56, -, -, -, -, -, hsd, -⟩ := hDS
    have h85' : g 85 = off (sideBlocks m0 s).1 (40 * b) := by rw [h85, (hsd s hs).1]
    obtain ⟨-, h24, -⟩ := (side_blocks h hs hin).2 b hb
    have hk := hA.m.known ⟨8, 24, 8, .var 93⟩ (List.mem_append_right _ (by simp [blkW]))
    rw [cBk_base (r := 8) (j := 85) (n := 40) rfl, h85'] at hk
    have w1 := word_of_usizeAt h24
    have w2 := word_of_bytes (d := st.data.dmem) (a := off (off (sideBlocks m0 s).1 (40 * b)) 24) (x := g 93)
      fun i hi => by rw [off_off]; exact hk i hi
    rw [w2] at w1
    have h93 : (g 93).toNat = ((sideBlks a s)[b]'hb).kappa := by
      rw [w1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24.1]
    have h1 : (low .W64 (g 56)).ult (low .W64 (g 93)) = true := hmu
    rw [low_W64, low_W64] at h1
    have h2 := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp h1)
    have := kappa_le_mu (a := a) hs2 hb
    rw [h56, h93] at h2
    have hz : zeta.length = (sideLay a s).mu := hzl
    omega
  · obtain rfl : s = 2 := by omega
    exact count_owned hbo hnone

end

end

end ProverAsm.Bus.X64.Balance.Decompose
