module

public import NativeRustcX64.SphincsVerify.Parse.Layer2
public import NativeRustcX64.SphincsVerify.Spec
public import NativeRustcX64.SphincsVerify.SigImage

/-!
# The parse, part 6: the assembly (`b23` to `b27`, x86-64)

`b23` copies the randomizer (`sigPtr`, 18 bytes) to `14324` and `memcpy`s the openings from `2000`
to `8696`; `b24` `memcpy`s layer 0's chain values from `5816` to `12368`; `b25` stores layer 0's
counter at `13016` and layer 1's at `13668` and `memcpy`s layer 2's chain values from `8048` to
`13672`; `b26` stores layer 2's counter at `14320` and `memcpy`s the paths from `848` to `11864`;
`b27` stores the `H_msg` input at `2000` (the randomizer, the key, `FRAME`, the message) and
`memcpy`s it to `120`. At `b28` the facts give `AtHMsg` (`assemble_spec`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b23`: the randomizer at `14324`, the openings at `8696`. -/
def L4a (r : Run) : List (Nat × Nat × List UInt8) :=
  L3 r ++ [(14324, 18, slice r.sigB 0 18)] ++ [(8696, 3168, opens r)]

/-- After `b24`: layer 0's chain values at `12368`. -/
def L4b (r : Run) : List (Nat × Nat × List UInt8) :=
  L4a r ++ [(12368, 648, slice r.sigB 3190 648)]

/-- After `b25`: layer 0's and layer 1's counters at `13016`, `13668`, layer 2's chain values at
`13672`. -/
def L4c (r : Run) : List (Nat × Nat × List UInt8) :=
  L4b r ++ [(13016, 4, (slice r.sigB 3186 4).reverse), (13668, 4, (slice r.sigB 3928 4).reverse),
    (13672, 648, slice r.sigB 4674 648)]

/-- After `b26`: layer 2's counter at `14320`, the paths at `11864`. -/
def L4d (r : Run) : List (Nat × Nat × List UInt8) :=
  L4c r ++ [(14320, 4, (slice r.sigB 4670 4).reverse), (11864, 504, pbytesB r.sigB)]

/-- What `b27` keeps: the message's address, the key, the parsed signature. -/
def LF (r : Run) : List (Nat × Nat × List UInt8) :=
  base3 r ++ [(8696, 3168, opens r), (11864, 504, pbytesB r.sigB), (12368, 648, slice r.sigB 3190 648),
    (13016, 4, (slice r.sigB 3186 4).reverse), (13020, 648, slice r.sigB 3932 648),
    (13668, 4, (slice r.sigB 3928 4).reverse), (13672, 648, slice r.sigB 4674 648),
    (14320, 4, (slice r.sigB 4670 4).reverse), (14324, 18, slice r.sigB 0 18)]

/-- The registers the assembly keeps. -/
def QA (r : Run) [Labels] (m : MachineData) : Prop :=
  RB r m ∧ Low4 (reg m .r14) (slice r.sigB 3186 4).reverse

end

public section

/-- Decides the assembly's facts' checks. -/
macro "facts_dec4" : tactic => `(tactic| (
  simp only [LF, L4d, L4c, L4b, L4a, L3, L3a, Lk, base3, List.cons_append, List.nil_append,
    List.singleton_append, List.append_assoc]
  facts_dec))

/-- A sublist of facts. -/
theorem facts_sub (r : Run) [Labels] {d : DataMem} {L : List (Nat × Nat × List UInt8)}
    (h : Facts r d L) {L' : List (Nat × Nat × List UInt8)} (hs : ∀ x ∈ L', x ∈ L) :
    Facts r d L' := by
  induction L' with
  | nil => trivial
  | cons x L' ih =>
    obtain ⟨o, n, bs⟩ := x
    exact ⟨h.mem (hs _ List.mem_cons_self), ih fun y hy ↦ hs y (List.mem_cons_of_mem _ hy)⟩

theorem inputs_of_LF (r : Run) [Labels] {m : MachineData} (h : Facts r m.dmem (LF r)) :
    r.Inputs m := by
  have hpk : BytesAt m.dmem (r.off 40) r.pkB := h.get (o := 40) (n := 36) (by simp [LF, base3])
  have hop : BytesAt m.dmem (r.off 8696) (opens r) := h.get (o := 8696) (n := 3168) (by simp [LF])
  have hpb : BytesAt m.dmem (r.off 11864) (pbytesB r.sigB) := h.get (o := 11864) (n := 504) (by simp [LF])
  have hch0 : BytesAt m.dmem (r.off 12368) (slice r.sigB 3190 648) :=
    h.get (o := 12368) (n := 648) (by simp [LF])
  have hc0 : BytesAt m.dmem (r.off 13016) (slice r.sigB 3186 4).reverse :=
    h.get (o := 13016) (n := 4) (by simp [LF])
  have hch1 : BytesAt m.dmem (r.off 13020) (slice r.sigB 3932 648) :=
    h.get (o := 13020) (n := 648) (by simp [LF])
  have hc1 : BytesAt m.dmem (r.off 13668) (slice r.sigB 3928 4).reverse :=
    h.get (o := 13668) (n := 4) (by simp [LF])
  have hch2 : BytesAt m.dmem (r.off 13672) (slice r.sigB 4674 648) :=
    h.get (o := 13672) (n := 648) (by simp [LF])
  have hc2 : BytesAt m.dmem (r.off 14320) (slice r.sigB 4670 4).reverse :=
    h.get (o := 14320) (n := 4) (by simp [LF])
  have hrd : BytesAt m.dmem (r.off 14324) (slice r.sigB 0 18) := h.get (o := 14324) (n := 18) (by simp [LF])
  refine ⟨hpk, ?_⟩
  show BytesAt m.dmem (r.off 8696) (sigMem (sigOfBytes r.sigB))
  rw [sigMem_eq_bytes r.hsig]
  have e0 : lbytesB r.sigB 0 = slice r.sigB 3190 648 ++ (slice r.sigB 3186 4).reverse := rfl
  have e1 : lbytesB r.sigB 1 = slice r.sigB 3932 648 ++ (slice r.sigB 3928 4).reverse := rfl
  have e2 : lbytesB r.sigB 2 = slice r.sigB 4674 648 ++ (slice r.sigB 4670 4).reverse := rfl
  have l4 : ∀ k, k + 4 ≤ 5646 → ((slice r.sigB k 4).reverse).length = 4 := fun k hk ↦ by
    rw [List.length_reverse]; exact sig_len r hk
  rw [e0, e1, e2, show ((List.range 16).map (obytesB r.sigB)).flatten = opens r from rfl]
  have s1 := bytesAt_cat (o' := 14324) hc2 (l4 _ (by decide)) rfl hrd
  have s2 := bytesAt_cat (o' := 14320) hch2 (sig_len r (by decide)) rfl s1
  have s3 := bytesAt_cat (o' := 13672) hc1 (l4 _ (by decide)) rfl s2
  have s4 := bytesAt_cat (o' := 13668) hch1 (sig_len r (by decide)) rfl s3
  have s5 := bytesAt_cat (o' := 13020) hc0 (l4 _ (by decide)) rfl s4
  have s6 := bytesAt_cat (o' := 13016) hch0 (sig_len r (by decide)) rfl s5
  have s7 := bytesAt_cat (o' := 12368) hpb (length_pbytesB r.hsig) rfl s6
  have s8 := bytesAt_cat (o' := 11864) hop (by unfold opens; rw [length_openingsB r.hsig le_rfl]) rfl s7
  simpa only [List.append_assoc] using s8

variable (r : Run) [Host]

/-- **`b23`**: the randomizer, the openings to `8696`. -/
theorem asm_b23 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS3 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b24Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4a r) ∧ QA r st.data) ⟨m, r.pc b23Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hlow⟩ := h
  have hopen : BytesAt m.dmem (r.off 2000) (opens r) :=
    hL.get (o := 2000) (n := 3168) (by simp [L3, L3a, Lk, base3])
  have hlo : (opens r).length = 3168 := by unfold opens; rw [length_openingsB r.hsig le_rfl]
  refine memcpy_block_sig r hp hpre hc b23_in_code (jn := b24Offset) rfl run_b23 (by decide) rfl hF hbp
    ⟨h15, trivial⟩ (a := 8696) (s := 2000) (n := 3168) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hR : BytesAt m₁.dmem (r.off 14324) (slice r.sigB 0 18) :=
      copy hm₁ (r := 0) (o := 14324) (r' := 4) (o' := 0) (n := 18) rfl (by decide) (by decide)
        (sig_len r (by decide))
        (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 0) (n := 18) (by decide))
    have hL₁ : Facts r m₁.dmem (L3 r ++ [(14324, 18, slice r.sigB 0 18)]) := by
      rw [facts_append]
      exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec4), ⟨sig_len r (by decide), hR⟩, trivial⟩
    have hopen₁ := bytesAt_of_block r rfl hm₁ hopen (N := 3168) (by decide) hlo.le (by decide)
    have hB' : BytesAt m₂.dmem (r.off 8696) (opens r) := by
      rwa [← hlo, bytesOf_of_bytesAt hopen₁] at hB
    rw [L4a, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec4),
      ⟨hlo, hB'⟩, trivial⟩
  · exact ⟨RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r12 _ rfl).trans h12, hm₁.regs .r15 _ rfl⟩,
      low4_saved hS rfl (hlow.of_eq (hm₁.regs .r14 _ rfl))⟩

/-- **`b24`**: layer 0's chain values to `12368`. -/
theorem asm_b24 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4a r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b25Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4b r) ∧ QA r st.data) ⟨m, r.pc b24Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hlow⟩ := h
  have hsrc : BytesAt m.dmem (r.off 5816) (slice r.sigB 3190 648) :=
    hL.get (o := 5816) (n := 648) (by simp [L4a, L3, L3a, Lk, base3])
  have hl : (slice r.sigB 3190 648).length = 648 := sig_len r (by decide)
  refine memcpy_pure r hp hpre hc b24_in_code (jn := b25Offset) rfl run_b24 (by decide) rfl hF
    ⟨h15, trivial⟩ hL (by facts_dec4) (a := 12368) (s := 5816) (n := 648) (by facts_dec4) hsrc hl
    (by decide) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · rw [L4b, facts_append]
    exact ⟨hL₂, ⟨hl, hB⟩, trivial⟩
  · exact ⟨RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12,
      hm₁.regs .r15 _ rfl⟩, low4_saved hS rfl (hlow.of_eq (hm₁.regs .r14 _ rfl))⟩

/-- **`b25`**: the counters to `13016`, `13668`, layer 2's chain values to `13672`. -/
theorem asm_b25 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4b r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b26Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4c r) ∧ RB r st.data) ⟨m, r.pc b25Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hlow⟩ := h
  have hsrc : BytesAt m.dmem (r.off 8048) (slice r.sigB 4674 648) :=
    hL.get (o := 8048) (n := 648) (by simp [L4b, L4a, L3, L3a, Lk, base3])
  have hc1m : BytesAt m.dmem (r.off 8) (slice r.sigB 3928 4).reverse :=
    hL.get (o := 8) (n := 4) (by simp [L4b, L4a, L3, L3a, Lk, base3])
  have hl : (slice r.sigB 4674 648).length = 648 := sig_len r (by decide)
  have hl4 : ((slice r.sigB 3928 4).reverse).length = 4 := by
    rw [List.length_reverse]; exact sig_len r (by decide)
  refine memcpy_block r hp hpre hc b25_in_code (jn := b26Offset) rfl run_b25 (by decide) rfl hF
    ⟨h15, trivial⟩ trivial (a := 13672) (s := 8048) (n := 648) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc0 : BytesAt m₁.dmem (r.off 13016) (slice r.sigB 3186 4).reverse :=
      bytesAt_low hm₁ (r := 0) (o := 13016) (sz := 14400)
        (v := .un .trunc .W32 (.reg .r14)) rfl (by decide) (by decide) hlow.trunc
    have hc1 : BytesAt m₁.dmem (r.off 13668) (slice r.sigB 3928 4).reverse :=
      copy hm₁ (r := 0) (o := 13668) (r' := 0) (o' := 8) (n := 4) rfl (by decide) (by decide) hl4
        (by rw [Run.env_base0]; exact hc1m)
    have hL₁ : Facts r m₁.dmem (L4b r ++ [(13016, 4, (slice r.sigB 3186 4).reverse),
        (13668, 4, (slice r.sigB 3928 4).reverse)]) := by
      rw [facts_append]
      exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec4),
        ⟨by rw [List.length_reverse]; exact sig_len r (by decide), hc0⟩, ⟨hl4, hc1⟩, trivial⟩
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 648) (by decide) hl.le (by decide)
    have hB' : BytesAt m₂.dmem (r.off 13672) (slice r.sigB 4674 648) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    have hL₂ := Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec4)
    rw [show L4c r = (L4b r ++ [(13016, 4, (slice r.sigB 3186 4).reverse),
      (13668, 4, (slice r.sigB 3928 4).reverse)]) ++ [(13672, 648, slice r.sigB 4674 648)] by
      simp [L4c], facts_append]
    exact ⟨hL₂, ⟨hl, hB'⟩, trivial⟩
  · exact RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12,
      hm₁.regs .r15 _ rfl⟩

/-- **`b26`**: layer 2's counter to `14320`, the paths to `11864`. -/
theorem asm_b26 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4c r) ∧ RB r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b27Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4d r) ∧ RB r st.data) ⟨m, r.pc b26Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩⟩ := h
  have e0 : BytesAt m.dmem (r.off 848) (slice r.sigB 3838 90) :=
    hL.get (o := 848) (n := 90) (by simp [L4c, L4b, L4a, L3, L3a, Lk, base3])
  have e1 : BytesAt m.dmem (r.off 938) (slice r.sigB 4580 90) :=
    hL.get (o := 938) (n := 90) (by simp [L4c, L4b, L4a, L3, L3a, Lk, base3])
  have e2 : BytesAt m.dmem (r.off 1028) (slice r.sigB 5322 324) :=
    hL.get (o := 1028) (n := 324) (by simp [L4c, L4b, L4a, L3, L3a, Lk, base3])
  have hc2m : BytesAt m.dmem (r.off 16) (slice r.sigB 4670 4).reverse :=
    hL.get (o := 16) (n := 4) (by simp [L4c, L4b, L4a, L3, L3a, Lk, base3])
  have hsrc : BytesAt m.dmem (r.off 848) (pbytesB r.sigB) :=
    bytesAt_cat e0 (sig_len r (by decide)) rfl (bytesAt_cat e1 (sig_len r (by decide)) rfl e2)
  have hl : (pbytesB r.sigB).length = 504 := length_pbytesB r.hsig
  have hl4 : ((slice r.sigB 4670 4).reverse).length = 4 := by
    rw [List.length_reverse]; exact sig_len r (by decide)
  refine memcpy_block r hp hpre hc b26_in_code (jn := b27Offset) rfl run_b26 (by decide) rfl hF
    ⟨h15, trivial⟩ trivial (a := 11864) (s := 848) (n := 504) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc2 : BytesAt m₁.dmem (r.off 14320) (slice r.sigB 4670 4).reverse :=
      copy hm₁ (r := 0) (o := 14320) (r' := 0) (o' := 16) (n := 4) rfl (by decide) (by decide) hl4
        (by rw [Run.env_base0]; exact hc2m)
    have hL₁ : Facts r m₁.dmem (L4c r ++ [(14320, 4, (slice r.sigB 4670 4).reverse)]) := by
      rw [facts_append]
      exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec4), ⟨hl4, hc2⟩, trivial⟩
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 504) (by decide) hl.le (by decide)
    have hB' : BytesAt m₂.dmem (r.off 11864) (pbytesB r.sigB) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    have hL₂ := Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec4)
    rw [show L4d r = (L4c r ++ [(14320, 4, (slice r.sigB 4670 4).reverse)]) ++
      [(11864, 504, pbytesB r.sigB)] by simp [L4d], facts_append]
    exact ⟨hL₂, ⟨hl, hB'⟩, trivial⟩
  · exact RB.saved hS ⟨(hm₁.regs .rbp _ rfl).trans hbp, (hm₁.regs .r12 _ rfl).trans h12,
      hm₁.regs .r15 _ rfl⟩


/-- **`b27`**: the `H_msg` input at `2000` and `120`. -/
theorem asm_b27 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4d r) ∧ RB r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b28Offset ∧ r.AtHMsg st.data) ⟨m, r.pc b27Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩⟩ := h
  have hLF : Facts r m.dmem (LF r) := by
    refine facts_sub r hL fun x hx ↦ ?_
    simp only [LF, base3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [L4d, L4c, L4b, L4a, L3, L3a, Lk, base3]
  have hm32 : BytesAt m.dmem (r.off 32) (wordBytes (UInt64.ofBitVec r.msgPtr)) :=
    hLF.get (o := 32) (n := 8) (by simp [LF, base3])
  have hpk : BytesAt m.dmem (r.off 40) r.pkB := hLF.get (o := 40) (n := 36) (by simp [LF, base3])
  have hpk' := bytesAt_split (xs := r.pkB.take 18) (ys := r.pkB.drop 18)
    (by rw [List.take_append_drop]; exact hpk)
  have hl18 : (r.pkB.take 18).length = 18 := by rw [List.length_take, r.hpk]; rfl
  have hl18' : (r.pkB.drop 18).length = 18 := by rw [List.length_drop, r.hpk]
  rw [hl18, off_add] at hpk'
  refine memcpy_block_msg r hp hpre hc b27_in_code (jn := b28Offset) rfl run_b27 (by decide) rfl hF hbp
    hm32 ⟨h15, trivial⟩ (a := 120) (s := 2000) (n := 132) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hR : BytesAt m₁.dmem (r.off 2000) (slice r.sigB 0 18) :=
    copy hm₁ (r := 0) (o := 2000) (r' := 4) (o' := 0) (n := 18) rfl (by decide) (by decide)
      (sig_len r (by decide))
      (by simpa [Env.base, regsMsg, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 0) (n := 18) (by decide))
  have hsd : BytesAt m₁.dmem (r.off 2018) (r.pkB.take 18) :=
    copy hm₁ (r := 0) (o := 2018) (r' := 0) (o' := 40) (n := 18) rfl (by decide) (by decide) hl18
      hpk'.1
  have hrt : BytesAt m₁.dmem (r.off 2036) (r.pkB.drop 18) :=
    copy hm₁ (r := 0) (o := 2036) (r' := 0) (o' := 58) (n := 18) rfl (by decide) (by decide) hl18'
      hpk'.2
  have hlit : BytesAt m₁.dmem (r.off 2054) frame :=
    bytesAt_lit hm₁ (r := 0) (o := 2054) (sz := 14400) rfl (by decide) (by decide +kernel)
  have hmg : BytesAt m₁.dmem (r.off 2096) r.msgB :=
    copy hm₁ (r := 0) (o := 2096) (r' := 5) (o' := 0) (n := 36) rfl (by decide) (by decide) r.hmsg
      (by simpa [Env.base, regsMsg, Run.frameRegs] using r.msg_at hpre hF.2.2.1)
  have e : r.hmsgInput = slice r.sigB 0 18 ++ (r.pkB.take 18 ++ (r.pkB.drop 18 ++ (frame ++ r.msgB))) := by
    simp [Run.hmsgInput, digestInput, Run.seed, Run.pk, PublicKey.fromBytes, Run.sig, Signature.fromBytes]
    rw [← List.append_assoc (List.take 18 r.pkB), List.take_append_drop]
  have hfl : frame.length = 42 := by decide
  have hlen : r.hmsgInput.length = 132 := by
    rw [e]
    simp only [List.length_append, hl18, hl18', hfl, r.hmsg, sig_len r (show 0 + 18 ≤ 5646 by decide)]
  have hin : BytesAt m₁.dmem (r.off 2000) r.hmsgInput := by
    rw [e]
    exact bytesAt_cat (o' := 2018) hR (sig_len r (by decide)) rfl
      (bytesAt_cat (o' := 2036) hsd hl18 rfl (bytesAt_cat (o' := 2054) hrt hl18' rfl
        (bytesAt_cat (o' := 2096) hlit hfl rfl hmg)))
  have hB' : BytesAt m₂.dmem (r.off 120) r.hmsgInput := by
    rwa [← hlen, bytesOf_of_bytesAt hin] at hB
  have hLF₂ : Facts r m₂.dmem (LF r) :=
    Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout
      (Facts.of_block r rfl hm₁ hLF (by facts_dec4)) (by facts_dec4)
  exact .done _ ⟨rfl, hF₂, inputs_of_LF r hLF₂, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl),
    regIs_saved hS rfl ((hm₁.regs .r12 _ rfl).trans h12), hB'⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
