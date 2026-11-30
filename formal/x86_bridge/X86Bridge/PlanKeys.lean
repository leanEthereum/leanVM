module

public import X86Bridge.PlanBridge

/-!
# Claims' bytes tell claims apart

`littleEndianBytes` is injective (`le_inj`), so a leanXMSS or leanSPHINCS claim is determined by its 64 bytes
(`xmssKey_injective`, `sphincsKey_injective`): `plan_eq`'s hypothesis on `formal/`'s claim types.
-/

@[expose] public section

namespace X86Bridge.Plan

open LeanVM.Node LeanVM.FvEntry

theorem le_inj {n : ℕ} {a b : BitVec (8 * n)} (h : HashSig.littleEndianBytes n a = HashSig.littleEndianBytes n b) :
    a = b := by
  unfold HashSig.littleEndianBytes at h
  have hf := List.ofFn_inj.mp h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hq : i / 8 < n := by omega
  have e := congrArg (fun u : UInt8 => u.toBitVec.getLsbD (i % 8)) (congrFun hf ⟨i / 8, hq⟩)
  simp only [BitVec.getLsbD_extractLsb'] at e
  rw [show 8 * (i / 8) + i % 8 = i by omega] at e
  simpa [show i % 8 < 8 by omega] using e

theorem le_length (n : ℕ) (a : BitVec (8 * n)) : (HashSig.littleEndianBytes n a).length = n := by
  simp [HashSig.littleEndianBytes]

theorem xmssKey_injective : Function.Injective xmssKey := by
  rintro ⟨⟨r1, p1⟩, m1⟩ ⟨⟨r2, p2⟩, m2⟩ h
  simp only [xmssKey, claimBytes, xmssPublicKeyBytes, List.append_assoc] at h
  obtain ⟨hr, h⟩ := List.append_inj h ((le_length 16 _).trans (le_length 16 _).symm)
  obtain ⟨hp, hm⟩ := List.append_inj h ((le_length 16 _).trans (le_length 16 _).symm)
  have e1 : r1 = r2 := le_inj hr
  have e2 : p1 = p2 := le_inj hp
  have e3 : m1 = m2 := le_inj hm
  rw [e1, e2, e3]

theorem sphincsKey_injective : Function.Injective sphincsKey := by
  rintro ⟨⟨s1, r1⟩, m1⟩ ⟨⟨s2, r2⟩, m2⟩ h
  simp only [sphincsKey, claimBytes, Sphincs.PublicKey.toBytes, List.append_assoc] at h
  obtain ⟨hs, h⟩ := List.append_inj h ((le_length 16 _).trans (le_length 16 _).symm)
  obtain ⟨hr, hm⟩ := List.append_inj h ((le_length 16 _).trans (le_length 16 _).symm)
  have e1 : s1 = s2 := le_inj hs
  have e2 : r1 = r2 := le_inj hr
  have e3 : m1 = m2 := le_inj hm
  rw [e1, e2, e3]

end X86Bridge.Plan

end
