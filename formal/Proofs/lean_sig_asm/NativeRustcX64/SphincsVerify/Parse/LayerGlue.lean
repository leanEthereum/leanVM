module

public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names

public import NativeRustcX64.SphincsVerify.Parse.OpenTurn

/-!
# What the layers' proofs share (x86-64)

- `memcpy_pure`: a pure frame block ending in `memcpy` of known bytes.
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

public section

theorem factsApart_mono {L : List (Nat × Nat × List UInt8)} {a n a' n' : Nat}
    (h : factsApart L a n = true) (h1 : a ≤ a') (h2 : a' + n' ≤ a + n) :
    factsApart L a' n' = true := by
  simp only [factsApart, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h ⊢
  intro p hp
  obtain ⟨h3, h4⟩ := h p hp
  exact ⟨h3, by omega⟩

/-- Decides the facts' checks on a literal layout. -/
macro "facts_dec" : tactic => `(tactic| (
  simp only [factsOK_layout, factsApart_layout, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.singleton_append]
  native_decide))

variable (r : Run) [Host]

/-- **A pure block, then `memcpy(a, s, n)` of known bytes**. -/
theorem memcpy_pure (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {ds : List Directive}
    {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (fS k) = some (S', .call NativeRustcX64.Common.Memcpy.entryLabel)) (hfw : Run.frameWrites S' = true)
    (hrsp : S'.reg .rsp = some (.ptr 0 (-8))) {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    {L : List (Nat × Nat × List UInt8)} (hL : Facts r m.dmem L) (hok : factsOK S' L = true)
    {a s n : Nat} (hap : factsApart L a n = true) {bs : List UInt8}
    (hsrc : BytesAt m.dmem (r.off s) bs) (hl : bs.length = n) (hsok : noW0 S' s n = true)
    (ha : a + n ≤ 16888) (hs : s + n ≤ 16936) (hd : a + n ≤ s ∨ s + n ≤ a)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ →
      Run.RegIs m₁ .rdi (r.off a) ∧ Run.RegIs m₁ .rsi (r.off s) ∧ (reg m₁ .rdx).toNat = n ∧
      ∀ m₂, r.Frame m₂ → Saved m₁ m₂ → Facts r m₂.dmem L → BytesAt m₂.dmem (r.off a) bs →
        Eventually (step1 Host.exe) R ⟨m₂, r.pc jn⟩) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  refine memcpy_block r hp hpre hc hb hjn hx hfw hrsp hF hk trivial ha hs hd fun m₁ hm₁ ↦ ?_
  obtain ⟨h0, h1, h2, hcont⟩ := h m₁ hm₁
  refine ⟨h0, h1, h2, fun m₂ hF₂ hS hB hout hc₁ ↦ hcont m₂ hF₂ hS ?_ ?_⟩
  · exact Facts.of_call r hpre hc₁ (by omega) (Nat.zero_le _) hout (Facts.of_block r rfl hm₁ hL hok)
      hap
  · have hs₁ := bytesAt_of_block r rfl hm₁ hsrc hsok hl.le (by omega)
    rwa [← hl, bytesOf_of_bytesAt hs₁] at hB

end

end NativeRustcX64.SphincsVerifyProof.Parse
