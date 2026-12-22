module

public import ProverX64V3Clmul.BitFold.NibStep
public import ProverX64V3Clmul.BitFold.NibModel

/-!
# `BitFold::new`, x86v3clmul: the values of the nibble loop

- `lane_byte`: a byte of a lane the walk stores is the low byte of `nibByte`;
- `nibs_step`: a pass of the nibble loop writes entry `e` of the model's nibble tables at its place
  in the nibble block, keeping the earlier ones.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open LeanVM.Parameters

public section

/-- **A byte of a stored lane**: the low byte of `nibByte`. -/
theorem lane_byte [Kraken.Labels] {env : Env} (t0 : Nat) {q i : Nat} (hi : i < 8) :
    Sym.byteOf ((laneSym t0 q).eval env) i = UInt8.ofBitVec (lo ((nibByte t0 (8 * q + i)).eval env)) := by
  have hf : ∀ j, (lo ((nibByte t0 j).eval env)).toNat < 256 := fun j => (lo _).isLt
  unfold laneSym
  apply UInt8.toNat_inj.mp
  rw [Sym.byteOf, UInt8.toNat_ofNat', toNat_nibAsm t0 8 (8 * q) (le_refl _), Nat.pow_mul,
    show (2 : Nat) ^ 8 = 256 from rfl, asmVal_byte hf 8 (8 * q) i hi, UInt8.toNat_ofBitVec]

theorem nibbles_eq (c : Call) (e h i : Nat) :
    c.bf.nibbles e h i = nibbleEntry (wj c (e / 24)) (e % 24) h i := rfl

/-- **A pass of the nibble loop** at entry `e`, its place in the block region 6. -/
theorem nibs_step [Kraken.Labels] {c : Call} {env : Env} {S : SState} {d : MachineData}
    (hm : Match env S d) (hwf : env.WFRo) {N : BitVec 64} {e : Nat} (hel : e < 24 * c.nc)
    (hNnw : N.toNat + nibsLen c ≤ 2 ^ 64)
    (h6 : env.regions[6]? = some (N + BitVec.ofNat 64 (64 * e), 64))
    (h30 : env.vars 30 = BitVec.ofNat 64 (e % 24)) (hnibs : nibsOk S = true)
    (hw : ∀ t < 8, ∀ q < 3, env.load 5 (24 * t + 8 * q) 8 = eWord (wj c (e / 24) t) q)
    (h : NibsAt c N e env.mem0) {lim : List (Nat × Nat × Nat)} (hW : writesWithin S lim = true)
    (hlim : ∀ q ∈ lim, ∀ b n, env.regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ (q.1 = 6 ∨ ∀ i < nibsLen c, ∀ t < n, N + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 t)) :
    NibsAt c N (e + 1) d.dmem := by
  have e2 : nibsLen c = 1536 * c.nc := by simp only [nibsLen, entryBytes]; omega
  intro e' he' hh hhl i hi
  by_cases hee : e' < e
  · refine (hm.sameOutside_within hwf hW _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_).trans
      (h e' hee hh hhl i hi)
    obtain ⟨hle, h6' | hfar⟩ := hlim q hq b sz hb
    · rw [h6', h6] at hb
      cases hb
      have hN := toNat_add_ofNat N (64 * e) (by simp only [entryBytes] at *; omega)
      have hN' := toNat_add_ofNat N (entryBytes * e' + 32 * hh + i) (by simp only [entryBytes] at *; omega)
      simp only [off] at h1 h2
      rw [hN', hN] at h1
      simp only [entryBytes] at h1
      omega
    · obtain ⟨t, ht, hteq⟩ := addr_of_range (b := b) (a := off N (entryBytes * e' + 32 * hh + i))
        (n := sz) (by omega) (by omega)
      exact hfar _ (by simp only [entryBytes] at *; omega) t ht hteq
  · have hee' : e' = e := by omega
    subst hee'
    rw [show off N (entryBytes * e' + 32 * hh + i) = N + BitVec.ofNat 64 (64 * e') +
      BitVec.ofNat 64 (8 * (4 * hh + i / 8) + i % 8) by
        simp only [off, entryBytes]; rw [addr_add]; congr 2; omega,
      hm.mem 6 _ 64 h6 _ (by omega)]
    unfold memByte
    rw [nibs_of_ok hnibs _ (by omega) _ (by omega), show (4 * hh + i / 8) / 4 = hh by omega,
      show (4 * hh + i / 8) % 4 = i / 8 by omega]
    show some (Sym.byteOf _ _) = _
    rw [lane_byte _ (by omega), show 8 * (i / 8) + i % 8 = i by omega,
      nibByte_model (w := wj c (e' / 24)) (by omega) hhl h30 hw, nibbles_eq]

end

end ProverX64V3Clmul.BitFold
