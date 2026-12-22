module

public import NativeRustcX64.SphincsVerify.Parse.Layer2
public import NativeRustcX64.SphincsVerify.Spec
public import NativeRustcX64.SphincsVerify.SigImage

/-!
# The parse, part 6: the assembly (`b23` to `b28`, x86-64)

The parsed signature is assembled at `1568` in rustc's layout: the paths, the randomizer, the
openings, the layers. `b23` copies the randomizer (`sigPtr`, 20 bytes) to `2168` and `memcpy`s the
openings from `9944` to `2188`; `b24` `memcpy`s layer 0's chain values from `15288` to `5928`;
`b25` stores layer 0's counter at `6728` and `memcpy`s layer 1's chain values from `13688` to
`6732`; `b26` stores layer 1's counter at `7532` and `memcpy`s layer 2's chain values from `768`
to `7536`; `b27` stores layer 2's counter at `8336` and `memcpy`s the paths from `168` to `1568`;
`b28` stores the `H_msg` input at `9944` (the randomizer, the key, `FRAME`, the message) and
`memcpy`s it to `8344`. At `b29` the facts give `AtHMsg` (`asm_b28`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b23`: the randomizer at `2168`, the openings at `2188`. -/
def L4a (r : Run) : List (Nat × Nat × List UInt8) :=
  L3 r ++ [(2168, 20, slice r.sigB 0 20)] ++ [(2188, 3740, opens r)]

/-- After `b24`: layer 0's chain values at `5928`. -/
def L4b (r : Run) : List (Nat × Nat × List UInt8) :=
  L4a r ++ [(5928, 800, slice r.sigB 3764 800)]

/-- After `b25`: layer 0's counter at `6728`, layer 1's chain values at `6732`. -/
def L4c (r : Run) : List (Nat × Nat × List UInt8) :=
  L4b r ++ [(6728, 4, (slice r.sigB 3760 4).reverse), (6732, 800, slice r.sigB 4668 800)]

/-- After `b26`: layer 1's counter at `7532`, layer 2's chain values at `7536`. -/
def L4d (r : Run) : List (Nat × Nat × List UInt8) :=
  L4c r ++ [(7532, 4, (slice r.sigB 4664 4).reverse), (7536, 800, slice r.sigB 5572 800)]

/-- After `b27`: layer 2's counter at `8336`, the paths at `1568`. -/
def L4e (r : Run) : List (Nat × Nat × List UInt8) :=
  L4d r ++ [(8336, 4, (slice r.sigB 5568 4).reverse), (1568, 600, pbytesB r.sigB)]

/-- What `b28` keeps: the message's address, the key, the parsed signature. -/
def LF (r : Run) : List (Nat × Nat × List UInt8) :=
  base3 r ++ [(1568, 600, pbytesB r.sigB), (2168, 20, slice r.sigB 0 20), (2188, 3740, opens r),
    (5928, 800, slice r.sigB 3764 800), (6728, 4, (slice r.sigB 3760 4).reverse),
    (6732, 800, slice r.sigB 4668 800), (7532, 4, (slice r.sigB 4664 4).reverse),
    (7536, 800, slice r.sigB 5572 800), (8336, 4, (slice r.sigB 5568 4).reverse)]

/-- The registers the assembly keeps. -/
def QA (r : Run) [Labels] (m : MachineData) : Prop :=
  RB r m ∧ Low4 (reg m .rbx) (slice r.sigB 3760 4).reverse

end

public section

/-- Decides the assembly's facts' checks. -/
macro "facts_dec4" : tactic => `(tactic| (
  simp only [LF, L4e, L4d, L4c, L4b, L4a, L3, L3a, Lk, base3, List.cons_append, List.nil_append,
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
  have hpk : BytesAt m.dmem (r.off 40) r.pkB := h.get (o := 40) (n := 40) (by simp [LF, base3])
  have hpb : BytesAt m.dmem (r.off 1568) (pbytesB r.sigB) := h.get (o := 1568) (n := 600) (by simp [LF])
  have hrd : BytesAt m.dmem (r.off 2168) (slice r.sigB 0 20) := h.get (o := 2168) (n := 20) (by simp [LF])
  have hop : BytesAt m.dmem (r.off 2188) (opens r) := h.get (o := 2188) (n := 3740) (by simp [LF])
  have hch0 : BytesAt m.dmem (r.off 5928) (slice r.sigB 3764 800) :=
    h.get (o := 5928) (n := 800) (by simp [LF])
  have hc0 : BytesAt m.dmem (r.off 6728) (slice r.sigB 3760 4).reverse :=
    h.get (o := 6728) (n := 4) (by simp [LF])
  have hch1 : BytesAt m.dmem (r.off 6732) (slice r.sigB 4668 800) :=
    h.get (o := 6732) (n := 800) (by simp [LF])
  have hc1 : BytesAt m.dmem (r.off 7532) (slice r.sigB 4664 4).reverse :=
    h.get (o := 7532) (n := 4) (by simp [LF])
  have hch2 : BytesAt m.dmem (r.off 7536) (slice r.sigB 5572 800) :=
    h.get (o := 7536) (n := 800) (by simp [LF])
  have hc2 : BytesAt m.dmem (r.off 8336) (slice r.sigB 5568 4).reverse :=
    h.get (o := 8336) (n := 4) (by simp [LF])
  refine ⟨hpk, ?_⟩
  show BytesAt m.dmem (r.off 1568) (sigMem (sigOfBytes r.sigB))
  rw [sigMem_eq_bytes r.hsig]
  have e0 : lbytesB r.sigB 0 = slice r.sigB 3764 800 ++ (slice r.sigB 3760 4).reverse := rfl
  have e1 : lbytesB r.sigB 1 = slice r.sigB 4668 800 ++ (slice r.sigB 4664 4).reverse := rfl
  have e2 : lbytesB r.sigB 2 = slice r.sigB 5572 800 ++ (slice r.sigB 5568 4).reverse := rfl
  have l4 : ∀ k, k + 4 ≤ 6772 → ((slice r.sigB k 4).reverse).length = 4 := fun k hk ↦ by
    rw [List.length_reverse]; exact sig_len r hk
  rw [e0, e1, e2, show ((List.range 17).map (obytesB r.sigB)).flatten = opens r from rfl]
  have s1 := bytesAt_cat (o' := 8336) hch2 (sig_len r (by native_decide)) rfl hc2
  have s2 := bytesAt_cat (o' := 7536) hc1 (l4 _ (by native_decide)) rfl s1
  have s3 := bytesAt_cat (o' := 7532) hch1 (sig_len r (by native_decide)) rfl s2
  have s4 := bytesAt_cat (o' := 6732) hc0 (l4 _ (by native_decide)) rfl s3
  have s5 := bytesAt_cat (o' := 6728) hch0 (sig_len r (by native_decide)) rfl s4
  have s6 := bytesAt_cat (o' := 5928) hop (by unfold opens; rw [length_openingsB r.hsig le_rfl]) rfl s5
  have s7 := bytesAt_cat (o' := 2188) hrd (sig_len r (by native_decide)) rfl s6
  have s8 := bytesAt_cat (o' := 2168) hpb (length_pbytesB r.hsig) rfl s7
  simpa only [List.append_assoc] using s8

variable (r : Run) [Host]

/-- **`b23`**: the randomizer, the openings to `2188`. -/
theorem asm_b23 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS3 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b24Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4a r) ∧ QA r st.data) ⟨m, r.pc b23Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hlow⟩ := h
  have hopen : BytesAt m.dmem (r.off 9944) (opens r) :=
    hL.get (o := 9944) (n := 3740) (by simp [L3, L3a, Lk, base3])
  have hlo : (opens r).length = 3740 := by unfold opens; rw [length_openingsB r.hsig le_rfl]
  refine memcpy_block_sig r hp hpre hc b23_in_code (jn := b24Offset) rfl run_b23 (by native_decide) rfl hF hbp
    ⟨h15, trivial⟩ (a := 2188) (s := 9944) (n := 3740) (by native_decide) (by native_decide) (by native_decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hR : BytesAt m₁.dmem (r.off 2168) (slice r.sigB 0 20) :=
      copy hm₁ (r := 0) (o := 2168) (r' := 4) (o' := 0) (n := 20) rfl (by native_decide) (by native_decide)
        (sig_len r (by native_decide))
        (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 0) (n := 20) (by native_decide))
    have hL₁ : Facts r m₁.dmem (L3 r ++ [(2168, 20, slice r.sigB 0 20)]) := by
      rw [facts_append]
      exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec4), ⟨sig_len r (by native_decide), hR⟩, trivial⟩
    have hopen₁ := bytesAt_of_block r rfl hm₁ hopen (N := 3740) (by native_decide) hlo.le (by native_decide)
    have hB' : BytesAt m₂.dmem (r.off 2188) (opens r) := by
      rwa [← hlo, bytesOf_of_bytesAt hopen₁] at hB
    rw [L4a, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec4),
      ⟨hlo, hB'⟩, trivial⟩
  · exact ⟨RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]),
      (hm₁.regs .r13 _ rfl).trans h12, hm₁.regs .rbp _ rfl⟩,
      low4_saved hS rfl (hlow.of_eq (hm₁.regs .rbx _ rfl))⟩

/-- **`b24`**: layer 0's chain values to `5928`. -/
theorem asm_b24 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4a r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b25Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4b r) ∧ QA r st.data) ⟨m, r.pc b24Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hlow⟩ := h
  have hsrc : BytesAt m.dmem (r.off 15288) (slice r.sigB 3764 800) :=
    hL.get (o := 15288) (n := 800) (by simp [L4a, L3, L3a, Lk, base3])
  have hl : (slice r.sigB 3764 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_pure r hp hpre hc b24_in_code (jn := b25Offset) rfl run_b24 (by native_decide) rfl hF
    ⟨h15, trivial⟩ hL (by facts_dec4) (a := 5928) (s := 15288) (n := 800) (by facts_dec4) hsrc hl
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · rw [L4b, facts_append]
    exact ⟨hL₂, ⟨hl, hB⟩, trivial⟩
  · exact ⟨RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12,
      hm₁.regs .rbp _ rfl⟩, low4_saved hS rfl (hlow.of_eq (hm₁.regs .rbx _ rfl))⟩

/-- **`b25`**: layer 0's counter to `6728`, layer 1's chain values to `6732`. -/
theorem asm_b25 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4b r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b26Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4c r) ∧ RB r st.data) ⟨m, r.pc b25Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩, hlow⟩ := h
  have hsrc : BytesAt m.dmem (r.off 13688) (slice r.sigB 4668 800) :=
    hL.get (o := 13688) (n := 800) (by simp [L4b, L4a, L3, L3a, Lk, base3])
  have hl : (slice r.sigB 4668 800).length = 800 := sig_len r (by native_decide)
  refine memcpy_block r hp hpre hc b25_in_code (jn := b26Offset) rfl run_b25 (by native_decide) rfl hF
    ⟨h15, trivial⟩ trivial (a := 6732) (s := 13688) (n := 800) (by native_decide) (by native_decide) (by native_decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc0 : BytesAt m₁.dmem (r.off 6728) (slice r.sigB 3760 4).reverse :=
      bytesAt_low hm₁ (r := 0) (o := 6728) (sz := 16944)
        (v := .un .trunc .W32 (.reg .rbx)) rfl (by native_decide) (by native_decide) hlow.trunc
    have hL₁ : Facts r m₁.dmem (L4b r ++ [(6728, 4, (slice r.sigB 3760 4).reverse)]) := by
      rw [facts_append]
      exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec4),
        ⟨by rw [List.length_reverse]; exact sig_len r (by native_decide), hc0⟩, trivial⟩
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 800) (by native_decide) hl.le (by native_decide)
    have hB' : BytesAt m₂.dmem (r.off 6732) (slice r.sigB 4668 800) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    have hL₂ := Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec4)
    rw [show L4c r = (L4b r ++ [(6728, 4, (slice r.sigB 3760 4).reverse)]) ++
      [(6732, 800, slice r.sigB 4668 800)] by simp [L4c], facts_append]
    exact ⟨hL₂, ⟨hl, hB'⟩, trivial⟩
  · exact RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12,
      hm₁.regs .rbp _ rfl⟩

/-- **`b26`**: layer 1's counter to `7532`, layer 2's chain values to `7536`. -/
theorem asm_b26 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4c r) ∧ RB r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b27Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4d r) ∧ RB r st.data) ⟨m, r.pc b26Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩⟩ := h
  have hsrc : BytesAt m.dmem (r.off 768) (slice r.sigB 5572 800) :=
    hL.get (o := 768) (n := 800) (by simp [L4c, L4b, L4a, L3, L3a, Lk, base3])
  have hc1m : BytesAt m.dmem (r.off 8) (slice r.sigB 4664 4).reverse :=
    hL.get (o := 8) (n := 4) (by simp [L4c, L4b, L4a, L3, L3a, Lk, base3])
  have hl : (slice r.sigB 5572 800).length = 800 := sig_len r (by native_decide)
  have hl4 : ((slice r.sigB 4664 4).reverse).length = 4 := by
    rw [List.length_reverse]; exact sig_len r (by native_decide)
  refine memcpy_block r hp hpre hc b26_in_code (jn := b27Offset) rfl run_b26 (by native_decide) rfl hF
    ⟨h15, trivial⟩ trivial (a := 7536) (s := 768) (n := 800) (by native_decide) (by native_decide) (by native_decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc1 : BytesAt m₁.dmem (r.off 7532) (slice r.sigB 4664 4).reverse :=
      copy hm₁ (r := 0) (o := 7532) (r' := 0) (o' := 8) (n := 4) rfl (by native_decide) (by native_decide) hl4
        (by rw [Run.env_base0]; exact hc1m)
    have hL₁ : Facts r m₁.dmem (L4c r ++ [(7532, 4, (slice r.sigB 4664 4).reverse)]) := by
      rw [facts_append]
      exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec4), ⟨hl4, hc1⟩, trivial⟩
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 800) (by native_decide) hl.le (by native_decide)
    have hB' : BytesAt m₂.dmem (r.off 7536) (slice r.sigB 5572 800) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    have hL₂ := Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec4)
    rw [show L4d r = (L4c r ++ [(7532, 4, (slice r.sigB 4664 4).reverse)]) ++
      [(7536, 800, slice r.sigB 5572 800)] by simp [L4d], facts_append]
    exact ⟨hL₂, ⟨hl, hB'⟩, trivial⟩
  · exact RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12,
      hm₁.regs .rbp _ rfl⟩

/-- **`b27`**: layer 2's counter to `8336`, the paths to `1568`. -/
theorem asm_b27 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4d r) ∧ RB r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b28Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4e r) ∧ RB r st.data) ⟨m, r.pc b27Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩⟩ := h
  have e0 : BytesAt m.dmem (r.off 168) (slice r.sigB 4564 100) :=
    hL.get (o := 168) (n := 100) (by simp [L4d, L4c, L4b, L4a, L3, L3a, Lk, base3])
  have e1 : BytesAt m.dmem (r.off 268) (slice r.sigB 5468 100) :=
    hL.get (o := 268) (n := 100) (by simp [L4d, L4c, L4b, L4a, L3, L3a, Lk, base3])
  have e2 : BytesAt m.dmem (r.off 368) (slice r.sigB 6372 400) :=
    hL.get (o := 368) (n := 400) (by simp [L4d, L4c, L4b, L4a, L3, L3a, Lk, base3])
  have hc2m : BytesAt m.dmem (r.off 16) (slice r.sigB 5568 4).reverse :=
    hL.get (o := 16) (n := 4) (by simp [L4d, L4c, L4b, L4a, L3, L3a, Lk, base3])
  have hsrc : BytesAt m.dmem (r.off 168) (pbytesB r.sigB) :=
    bytesAt_cat e0 (sig_len r (by native_decide)) rfl (bytesAt_cat e1 (sig_len r (by native_decide)) rfl e2)
  have hl : (pbytesB r.sigB).length = 600 := length_pbytesB r.hsig
  have hl4 : ((slice r.sigB 5568 4).reverse).length = 4 := by
    rw [List.length_reverse]; exact sig_len r (by native_decide)
  refine memcpy_block r hp hpre hc b27_in_code (jn := b28Offset) rfl run_b27 (by native_decide) rfl hF
    ⟨h15, trivial⟩ trivial (a := 1568) (s := 168) (n := 600) (by native_decide) (by native_decide) (by native_decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc2 : BytesAt m₁.dmem (r.off 8336) (slice r.sigB 5568 4).reverse :=
      copy hm₁ (r := 0) (o := 8336) (r' := 0) (o' := 16) (n := 4) rfl (by native_decide) (by native_decide) hl4
        (by rw [Run.env_base0]; exact hc2m)
    have hL₁ : Facts r m₁.dmem (L4d r ++ [(8336, 4, (slice r.sigB 5568 4).reverse)]) := by
      rw [facts_append]
      exact ⟨Facts.of_block r rfl hm₁ hL (by facts_dec4), ⟨hl4, hc2⟩, trivial⟩
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 600) (by native_decide) hl.le (by native_decide)
    have hB' : BytesAt m₂.dmem (r.off 1568) (pbytesB r.sigB) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    have hL₂ := Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout hL₁ (by facts_dec4)
    rw [show L4e r = (L4d r ++ [(8336, 4, (slice r.sigB 5568 4).reverse)]) ++
      [(1568, 600, pbytesB r.sigB)] by simp [L4e], facts_append]
    exact ⟨hL₂, ⟨hl, hB'⟩, trivial⟩
  · exact RB.saved hS ⟨(hm₁.regs .r12 _ rfl).trans hbp, (hm₁.regs .r13 _ rfl).trans h12,
      hm₁.regs .rbp _ rfl⟩

/-- **`b28`**: the `H_msg` input at `9944` and `8344`. -/
theorem asm_b28 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4e r) ∧ RB r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b29Offset ∧ r.AtHMsg st.data) ⟨m, r.pc b28Offset⟩ := by
  obtain ⟨hF, hL, ⟨hbp, h12, h15⟩⟩ := h
  have hLF : Facts r m.dmem (LF r) := by
    refine facts_sub r hL fun x hx ↦ ?_
    simp only [LF, base3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [L4e, L4d, L4c, L4b, L4a, L3, L3a, Lk, base3]
  have hm32 : BytesAt m.dmem (r.off 32) (wordBytes (UInt64.ofBitVec r.msgPtr)) :=
    hLF.get (o := 32) (n := 8) (by simp [LF, base3])
  have hpk : BytesAt m.dmem (r.off 40) r.pkB := hLF.get (o := 40) (n := 40) (by simp [LF, base3])
  have hpk' := bytesAt_split (xs := r.pkB.take 20) (ys := r.pkB.drop 20)
    (by rw [List.take_append_drop]; exact hpk)
  have hl20 : (r.pkB.take 20).length = 20 := by rw [List.length_take, r.hpk]; rfl
  have hl20' : (r.pkB.drop 20).length = 20 := by rw [List.length_drop, r.hpk]
  rw [hl20, off_add] at hpk'
  refine memcpy_block_msg r hp hpre hc b28_in_code (jn := b29Offset) rfl run_b28 (by native_decide) rfl hF hbp
    hm32 ⟨h15, trivial⟩ (a := 8344) (s := 9944) (n := 120) (by native_decide) (by native_decide) (by native_decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by native_decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ ?_⟩
  have hR : BytesAt m₁.dmem (r.off 9944) (slice r.sigB 0 20) :=
    copy hm₁ (r := 0) (o := 9944) (r' := 4) (o' := 0) (n := 20) rfl (by native_decide) (by native_decide)
      (sig_len r (by native_decide))
      (by simpa [Env.base, regsMsg, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 0) (n := 20) (by native_decide))
  have hsd : BytesAt m₁.dmem (r.off 9964) (r.pkB.take 20) :=
    copy hm₁ (r := 0) (o := 9964) (r' := 0) (o' := 40) (n := 20) rfl (by native_decide) (by native_decide) hl20
      hpk'.1
  have hrt : BytesAt m₁.dmem (r.off 9984) (r.pkB.drop 20) :=
    copy hm₁ (r := 0) (o := 9984) (r' := 0) (o' := 60) (n := 20) rfl (by native_decide) (by native_decide) hl20'
      hpk'.2
  have hlit : BytesAt m₁.dmem (r.off 10004) frame :=
    bytesAt_lit hm₁ (r := 0) (o := 10004) (sz := 16944) rfl (by native_decide) (by native_decide)
  have hmg : BytesAt m₁.dmem (r.off 10024) r.msgB :=
    copy hm₁ (r := 0) (o := 10024) (r' := 5) (o' := 0) (n := 40) rfl (by native_decide) (by native_decide) r.hmsg
      (by simpa [Env.base, regsMsg, Run.frameRegs] using r.msg_at hpre hF.2.2.1)
  have e : r.hmsgInput = slice r.sigB 0 20 ++ (r.pkB.take 20 ++ (r.pkB.drop 20 ++ (frame ++ r.msgB))) := by
    simp [Run.hmsgInput, digestInput, Run.seed, Run.pk, PublicKey.fromBytes, Run.sig, Signature.fromBytes]
    rw [← List.append_assoc (List.take 20 r.pkB), List.take_append_drop]
  have hfl : frame.length = 20 := by native_decide
  have hlen : r.hmsgInput.length = 120 := by
    rw [e]
    simp only [List.length_append, hl20, hl20', hfl, r.hmsg, sig_len r (show 0 + 20 ≤ 6772 by native_decide)]
  have hin : BytesAt m₁.dmem (r.off 9944) r.hmsgInput := by
    rw [e]
    exact bytesAt_cat (o' := 9964) hR (sig_len r (by native_decide)) rfl
      (bytesAt_cat (o' := 9984) hsd hl20 rfl (bytesAt_cat (o' := 10004) hrt hl20' rfl
        (bytesAt_cat (o' := 10024) hlit hfl rfl hmg)))
  have hB' : BytesAt m₂.dmem (r.off 8344) r.hmsgInput := by
    rwa [← hlen, bytesOf_of_bytesAt hin] at hB
  have hLF₂ : Facts r m₂.dmem (LF r) :=
    Facts.of_call r hpre hc₁ (by native_decide) (Nat.zero_le _) hout
      (Facts.of_block r rfl hm₁ hLF (by facts_dec4)) (by facts_dec4)
  exact .done _ ⟨rfl, hF₂, inputs_of_LF r hLF₂, regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .r14) rfl),
    regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl),
    regIs_saved hS rfl ((hm₁.regs .r13 _ rfl).trans h12), hB'⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
