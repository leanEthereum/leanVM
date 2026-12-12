module

public import NativeRustcX64.SphincsVerify.Digest.Loop
public import NativeRustcX64.SphincsVerify.Digest.Exec
public import NativeRustcX64.SphincsVerify.Spec
public import NativeRustc.Sphincs.Digest

/-!
# `H_msg` (x86-64)

From `AtHMsg` at `b28`: `keccak256::hash` of the 132 bytes at `120` into `1352` (`hash_step`), then
the alignment `b29` (`align_step`): at `b30` the digest `hdigest` (the model's `hMsg`) is at `1352`,
R12 is `0` and R14 `2000`, the loop's first turn (`LoopInv`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- `H_msg`'s digest, the model's `hMsg`. -/
def hdigest (r : Run) : List UInt8 := hMsg r.sig.randomizer r.seed r.pk.root r.msgB

/-- After `keccak256::hash`: what the digest keeps, R12 `0`, R14 `2000`, `hdigest` at `1352`. -/
def Hashed (r : Run) [Labels] (m : MachineData) : Prop :=
  Keep r m ∧ Run.RegIs m .r12 0 ∧ Run.RegIs m .r14 (r.off 2000) ∧
    BytesAt m.dmem (r.off 1352) (hdigest r)

end

public section

/-- **The `H_msg` input has 132 bytes.** -/
theorem length_hmsgInput (r : Run) : r.hmsgInput.length = 132 := by
  have h1 : r.sig.randomizer.length = 18 := SigMemBytes.length_randomizer r.sigB r.hsig
  have h2 : r.seed.length = 18 := by simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]
  have h3 : r.pk.root.length = 18 := by simp [Run.pk, PublicKey.fromBytes, r.hpk]
  have h4 : frame.length = 42 := rfl
  simp only [Run.hmsgInput, digestInput, List.length_append, h1, h2, h3, h4, r.hmsg]

theorem length_hdigest (r : Run) : (hdigest r).length = 32 := length_hMsg _ _ _ _

section
variable [Labels]

/-- **`keccak256::hash(o, d, n)`**'s precondition. -/
theorem hash_pre (r : Run) (hpre : r.Pre) {m : MachineData} (hc : r.AtCall m) {o d n : Nat}
    (h0 : Run.RegIs m .rdi (r.off o)) (h1 : Run.RegIs m .rsi (r.off d)) (h2 : (reg m .rdx).toNat = n)
    (hn : n < 136) (ho : o + 32 ≤ 14392) (hd : d + n ≤ 14392) : HashPre m := by
  simp only [HashPre]
  rw [h2, show reg m .rdi = r.off o from h0, show reg m .rsi = r.off d from h1]
  have hN : hashStack ≤ wotsLeafStack := by decide
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hc.2.2.2 ho
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hc.2.2.2 hd
  exact ⟨hn, r.stackOk hpre hc hN, r.rcAt hpre hc hN, m2, w2, m1, w1,
    r.apart_off_below hpre hc hd hN, r.apart_off_below hpre hc ho hN,
    r.gotAt hpre hc hN (by decide) (by intro l _ a ha; simp at ha)⟩

omit [Labels] in
/-- **After `keccak256::hash(o, d, n)`**: the 32 bytes at `o` the digest, the rest kept. -/
theorem hash_out (r : Run) {m m' : MachineData} {o d n : Nat} (h0 : Run.RegIs m .rdi (r.off o))
    (h1 : Run.RegIs m .rsi (r.off d)) (h2 : (reg m .rdx).toNat = n) (h : HashPost m m') :
    BytesAt m'.dmem (r.off o) (Keccak.hashBytes (bytesOf m.dmem (r.off d) n)) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m o 32 hashStack) ∧ Saved m m' := by
  simp only [HashPost] at h
  rw [h2, show reg m .rdi = r.off o from h0, show reg m .rsi = r.off d from h1] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

end

variable [Host]

/-- **`keccak256::hash` of the `H_msg` input.** -/
theorem hash_step (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hc : Callees)
    (hpre : r.Pre) {m : MachineData} (hA : r.AtHMsg m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b29Offset ∧ Hashed r st.data)
      ⟨m, r.pc b28Offset⟩ := by
  obtain ⟨hF, hI, hbx, h14, h12, hB⟩ := hA
  refine Run.frameCall r hp hpre b28_in_code (j' := b29Offset) b28_next run_b28 (by decide) rfl
    ⟨hF, hI⟩ (knownOK_ptr hbx (knownOK_nil m _)) hc.2.2.2.2.2 fun m₁ hm₁ hc₁ hI₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ (y := .rdi) (o := 1352) rfl
  have r1 := regIs_ptr hm₁ (y := .rsi) (o := 120) rfl
  have r2 := rdx_lit hm₁ (c := 132) rfl (by decide)
  have hl := length_hmsgInput r
  have hbs : BytesAt m₁.dmem (r.off 120) r.hmsgInput :=
    hkb 120 _ (by rw [hl]; omega) (by rw [hl]; decide) hB
  refine ⟨hash_pre r hpre hc₁ r0 r1 r2 (by omega) (by omega) (by omega), fun m₂ hsp hQ ↦ ?_⟩
  obtain ⟨hB', hout, hS⟩ := hash_out r r0 r1 r2 hQ
  have hK₂ := Keep.of_call hpre hc₁ hI₁ hS hsp (a := 1352) (n := 32) (N := hashStack)
    (by unfold Scratch; omega) (by decide) hout
  have e : bytesOf m₁.dmem (r.off 120) 132 = r.hmsgInput := by
    have := bytesOf_of_bytesAt hbs
    rwa [hl] at this
  rw [e] at hB'
  exact .done _ ⟨rfl, hK₂, regIs_of_saved hS rfl (regIs_keep hm₁ rfl h12),
    regIs_of_saved hS rfl (regIs_keep hm₁ rfl h14), hB'⟩

/-- **The alignment `b29`**: the loop's first turn. -/
theorem align_step (r : Run) (hp : Placed Sphincs.SphincsVerify.code r.k) (hpre : r.Pre)
    {m : MachineData} (hH : Hashed r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b30Offset ∧ LoopInv r (hdigest r) 0 st.data)
      ⟨m, r.pc b29Offset⟩ := by
  obtain ⟨hK, h12, h14, hD⟩ := hH
  refine Run.frameFall r hp hpre b29_in_code (j' := b30Offset) b29_next (by decide) run_b29
    (by decide) rfl hK (knownOK_nil m _) fun m₁ hm₁ hK₁ hkb ↦ ?_
  exact .done _ ⟨rfl, by decide, hK₁, regIs_keep hm₁ rfl h12, regIs_keep hm₁ rfl h14,
    hkb 1352 _ (by rw [length_hdigest]; omega) (by rw [length_hdigest]; decide) hD,
    fun i hi ↦ absurd hi (by rw [length_leavesBytes]; omega)⟩

end

end NativeRustcX64.SphincsVerifyProof.Digest
