module

public import NativeRustcX64.SphincsVerify.ForsKey.Glue
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# A block of the frame ending in a call (x86-64)

A block of `sphincs_verify` run from `fS k` (the registers `k` known) ending in a call, then the
callee's contract: `Run.memsetCall`, `Run.updateCall`, `Run.finalizeCall`, each with its arguments
the frame's bytes the block's literal state gives. The proof continues at the return with the
frame's invariant, the callee-saved registers, and the frame's bytes the block and the call did
not change (`KB`, `KC`).
-/

namespace NativeRustcX64.SphincsVerifyProof.ForsKey

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The frame's bytes a block from `m` to `m₁` (literal state `S`) did not write are kept. -/
def KB (r : Run) (S : SState) (m m₁ : MachineData) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 16936 → Run.noWriteIn S o bs.length = true →
    BytesAt m.dmem (r.off o) bs → BytesAt m₁.dmem (r.off o) bs

/-- The frame's bytes apart from `a .. a + n` are kept from `m₁` to `m₂`. -/
def KC (r : Run) (m₁ m₂ : MachineData) (a n : Nat) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 16936 → (o + bs.length ≤ a ∨ a + n ≤ o) →
    BytesAt m₁.dmem (r.off o) bs → BytesAt m₂.dmem (r.off o) bs

/-- What follows a call returning in `m₂`. -/
abbrev After (r : Run) (m₁ : MachineData) (a n : Nat) (jn : Nat) (Res : MachineData → Prop)
    (R : MachineState → Prop) [Host] : Prop :=
  ∀ m₂, r.Frame m₂ → Saved m₁ m₂ → KC r m₁ m₂ a n → Res m₂ →
    Eventually (step1 Host.exe) R ⟨m₂, r.pc jn⟩

theorem kc_of_call {r : Run} [Labels] (hpre : r.Pre) {m₁ m₂ : MachineData} (hc : r.AtCall m₁)
    {a n N : Nat} (ha : a + n ≤ 16936) (hN : N ≤ wotsLeafStack)
    (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) : KC r m₁ m₂ a n :=
  fun _ _ ho hd h ↦ r.bytesAt_of_call hpre hc ha hN hout ho hd h

variable (r : Run) [Host]

/-- **A block of the frame ending in a call**, then `cont` at the call with the block's bytes
kept. -/
theorem call_block (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {jd jn : Nat}
    (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn) {k : List (Reg64 × Sym)}
    {bd : List (Sym × Nat)} {S' : SState} {l : Label}
    (hx : exec ds (fS k bd) = some (S', .call l)) (hfw : Run.frameWrites S' = true)
    (hrsp : S'.reg .rsp = some (.ptr 0 (-8))) {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    (hbd : AllOf (fun p ↦ (p.1.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)).toNat < p.2) bd)
    {R : MachineState → Prop}
    (cont : ∀ st : MachineState, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' st.data →
      PcOk (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) (.call l) (r.pc jn) st →
      r.AtCall st.data → KB r S' m st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc jn).toBitVec
  have hk' : ds.IsInfixAt (Host.prog) (r.k + jd) := hb.trans hp.1 (by rintro rfl; cases hx)
  refine exec_then hk' hx hwf (fun _ _ ↦ by rw [← hjn, Nat.add_assoc]; rfl)
    (r.match_frame hpre hF hk trivial hbd trivial) fun st hm₁ hpc ↦ ?_
  have hpc' : PcOk (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) (.call l) (r.pc jn) st := by
    rw [Run.pc, ← hjn, ← Nat.add_assoc]; exact hpc
  exact cont st hm₁ hpc' (Run.AtCall.of_match r hpre hF hm₁ hwf hrsp hfw)
    fun o bs ho hn h ↦ r.bytesAt_kept hpre hm₁ hwf ho h hn

/-- **`memset(a, 0, n)`** after a block. -/
theorem memsetCall (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {ds : List Directive}
    {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (fS k) = some (S', .call NativeRustcX64.Common.Memset.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    {a n : Nat} (h0 : S'.reg .rdi = some (.ptr 0 a)) (h1 : S'.reg .rsi = some (.lit 0))
    (h2 : S'.reg .rdx = some (.lit n)) (ha : a + n ≤ 16888) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ → KB r S' m m₁ →
      After r m₁ a n jn (fun m₂ ↦ BytesAt m₂.dmem (r.off a) (List.replicate n 0)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  refine call_block r hp hpre hb hjn hx hfw hrsp hF hk trivial fun st hm₁ hpc hc₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r2 := rdx_lit hm₁ h2 (by omega)
  have r1 : reg st.data .rsi = 0 := regIs_lit hm₁ h1
  refine call_then hpc hc.2.1 (r.memset_pre hpre hc₁ r0 r2 (by omega)) fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memset_out r0 r2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  rw [r1] at hB
  exact h st.data hm₁ hkb m₂ (r.frame_of_call hpre hc₁ hS hsp₂ ha (Nat.zero_le _) hout) hS
    (kc_of_call hpre hc₁ (by omega) (Nat.zero_le _) hout) hB

/-- **`memcpy(a, b, n)`** after a block, the bytes `bs` at `b`. -/
theorem memcpyCall (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {ds : List Directive}
    {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (fS k) = some (S', .call NativeRustcX64.Common.Memcpy.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    {a b n : Nat} (h0 : S'.reg .rdi = some (.ptr 0 a)) (h1 : S'.reg .rsi = some (.ptr 0 b))
    (h2 : S'.reg .rdx = some (.lit n)) (ha : a + n ≤ 16888) (hbn : b + n ≤ 16936)
    (hd : a + n ≤ b ∨ b + n ≤ a) {bs : List UInt8} (hl : bs.length = n) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ → KB r S' m m₁ →
      BytesAt m₁.dmem (r.off b) bs ∧
        After r m₁ a n jn (fun m₂ ↦ BytesAt m₂.dmem (r.off a) bs) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  refine call_block r hp hpre hb hjn hx hfw hrsp hF hk trivial fun st hm₁ hpc hc₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := rdx_lit hm₁ h2 (by omega)
  obtain ⟨hbs, hcont⟩ := h st.data hm₁ hkb
  refine call_then hpc hc.1 (r.memcpy_pre hpre hc₁ r0 r1 r2 (by omega) hbn hd) fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.memcpy_out r0 r1 r2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  rw [← hl, bytesOf_of_bytesAt hbs] at hB
  exact hcont m₂ (r.frame_of_call hpre hc₁ hS hsp₂ ha (Nat.zero_le _) hout) hS
    (kc_of_call hpre hc₁ (by omega) (Nat.zero_le _) hout) hB

/-- **`Hasher::update(a, b, n)`** after a block, the hasher at `a` having absorbed `x`, the bytes
`bs` at `b`. -/
theorem updateCall (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {ds : List Directive}
    {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (fS k) = some (S', .call NativeRustcX64.Common.Update.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    {a b n : Nat} (h0 : S'.reg .rdi = some (.ptr 0 a)) (h1 : S'.reg .rsi = some (.ptr 0 b))
    (h2 : S'.reg .rdx = some (.lit n)) (ha : a + 344 ≤ 16888) (hbn : b + n ≤ 16936)
    (hd : a + 344 ≤ b ∨ b + n ≤ a) {x bs : List UInt8} (hl : bs.length = n)
    {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧ BytesAt m₁.dmem (r.off b) bs ∧
        After r m₁ a 344 jn (fun m₂ ↦ HasherAt r m₂ a (x ++ bs)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  refine call_block r hp hpre hb hjn hx hfw hrsp hF hk trivial fun st hm₁ hpc hc₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  have r2 := rdx_lit hm₁ h2 (by omega)
  obtain ⟨hH, hbs, hcont⟩ := h st.data hm₁ hkb
  refine call_then hpc hc.2.2.1 (r.update_pre hpre hc₁ r0 r1 r2 (by omega) hbn hd hH.holds_some)
    fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hA, hout, hS⟩ := r.update_out r0 r1 r2 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  have hF₂ := r.frame_of_call hpre hc₁ hS hsp₂ ha (by native_decide) hout
  have hA' := hA x hH.holds
  rw [← hl, bytesOf_of_bytesAt hbs] at hA'
  exact hcont m₂ hF₂ hS (kc_of_call hpre hc₁ (by omega) (by native_decide) hout)
    ⟨_, NativeRustcX64.bytesAt_bytesOf (r.frame_mapped hpre hF₂.2.2.2 (by omega)).1, hA'⟩

/-- **`Hasher::finalize(o, a)`** after a block, the hasher at `a` having absorbed `x`. -/
theorem finalizeCall (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {ds : List Directive}
    {jd jn : Nat} (hb : ds.IsInfixAt code jd) (hjn : jd + ds.length = jn)
    {k : List (Reg64 × Sym)} {S' : SState}
    (hx : exec ds (fS k) = some (S', .call NativeRustcX64.Common.Finalize.entryLabel))
    (hfw : Run.frameWrites S' = true) (hrsp : S'.reg .rsp = some (.ptr 0 (-8)))
    {m : MachineData} (hF : r.Frame m)
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec)) k)
    {o a : Nat} (h0 : S'.reg .rdi = some (.ptr 0 o)) (h1 : S'.reg .rsi = some (.ptr 0 a))
    (ho : o + 32 ≤ 16888) (ha : a + 344 ≤ 16936) (hd : o + 32 ≤ a ∨ a + 344 ≤ o)
    {x : List UInt8} {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc jn).toBitVec) S' m₁ → KB r S' m m₁ →
      HasherAt r m₁ a x ∧
        After r m₁ o 32 jn (fun m₂ ↦ BytesAt m₂.dmem (r.off o) (Keccak.hashBytes x)) R) :
    Eventually (step1 Host.exe) R ⟨m, r.pc jd⟩ := by
  refine call_block r hp hpre hb hjn hx hfw hrsp hF hk trivial fun st hm₁ hpc hc₁ hkb ↦ ?_
  have r0 := regIs_ptr hm₁ h0
  have r1 := regIs_ptr hm₁ h1
  obtain ⟨hH, hcont⟩ := h st.data hm₁ hkb
  refine call_then hpc hc.2.2.2.1 (r.finalize_pre hpre hc₁ r0 r1 (by omega) ha hd hH.holds_some)
    fun st₂ hpc₂ hsp₂ hQ ↦ ?_
  obtain ⟨hB, hout, hS⟩ := r.finalize_out r0 r1 hQ
  obtain ⟨m₂, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  rw [Keccak.finalize_eq hH.holds] at hB
  exact hcont m₂ (r.frame_of_call hpre hc₁ hS hsp₂ ho (by native_decide) hout) hS
    (kc_of_call hpre hc₁ (by omega) (by native_decide) hout) hB

end

end NativeRustcX64.SphincsVerifyProof.ForsKey
