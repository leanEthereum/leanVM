module

public import NativeRustcX64.SphincsVerify.Fors.TreeModel

/-!
# What one FORS tree keeps (x86-64)

Through tree `c` the inputs, the key's tree and key pair words (`168`, `132`), the index (`10112`),
the 28 leaves (`10120`), the index's words (`Spills`) and the roots so far (`11408`) stay
(`Base`); the tree's spills (`TS`: `c` at `176`, the opening's address at `184`, the leaf index
at `192`); within a node's levels the node's address, children and height (`Rest`). `Keep0` is
`Base` and `TS`, `Keep1` also `Rest`.

A block whose literal state writes none of the kept bytes keeps them (`keepOK0`, `keepOK1`,
`KeptBy`); a call that changes only scratch bytes (`Scratch`: `208 .. 10112`) and its stack keeps
them (`CallClosed`, `KC`); `memset_then`, `memcpy_then`, `update_then`, `finalize_then`,
`keccakF_then` run a call from its block's end and continue at the return with the frame's
invariant, the predicate, the callee-saved registers and the bytes the call did not change.
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-- **What the tree loop keeps** before tree `c`. -/
structure Base (r : Run) (c : Nat) (m : MachineData) : Prop where
  hc : c < 28
  inputs : r.Inputs m
  w168 : BytesAt m.dmem (r.off 168) (be64 (r.key 0).tree)
  w132 : BytesAt m.dmem (r.off 132) (be32 (r.key 0).leaf)
  idx : r.WordAt m 10112 r.idx
  leaves : BytesAt m.dmem (r.off 10120) (wordsBytes (r.leaves.map Nat.toUInt64))
  spills : r.Spills m
  roots : BytesAt m.dmem (r.off 11408) (r.forsRoots c)

/-- **Tree `c`'s spills**: the secret's address, the opening's address, the leaf index. -/
structure TS (r : Run) (c : Nat) (m : MachineData) : Prop where
  p8 : r.WordAt m 8 (addr r (14688 + 198 * c))
  p184 : r.WordAt m 184 (addr r (14508 + 198 * c))
  l192 : r.WordAt m 192 (leafOf r c).toUInt64

/-- **The tree's counter** `c` at `176`. -/
def C176 (r : Run) (c : Nat) (m : MachineData) : Prop := r.WordAt m 176 c.toUInt64

/-- **A level's data**: the node's address, the children, the height. -/
structure Rest (r : Run) (c z : Nat) (m : MachineData) : Prop where
  adr : BytesAt m.dmem (r.off 11912) (nodeAdrsOf r c z)
  pair : BytesAt m.dmem (r.off 13208) (childrenOf r c z)
  w200 : r.WordAt m 200 z.toUInt64

/-- The frame's bytes the tree's calls change: `208 .. 10112`. -/
abbrev Scratch (a n : Nat) : Prop := 208 ≤ a ∧ a + n ≤ 10112

/-- The frame's bytes apart from `a .. a + n` are kept from `m₁` to `m₂`. -/
def KC (r : Run) (m₁ m₂ : MachineData) (a n : Nat) : Prop :=
  ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 25784 → (o + bs.length ≤ a ∨ a + n ≤ o) →
    BytesAt m₁.dmem (r.off o) bs → BytesAt m₂.dmem (r.off o) bs

/-- **Bytes a step keeps**, where its literal state does not write them. -/
def KeptBy (r : Run) (S : SState) (m m' : MachineData) : Prop :=
  ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 25784 → Run.noWriteIn S o bs.length = true →
    BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs

/-- A predicate on states that calls changing scratch bytes keep. -/
def CallClosed (r : Run) (K : MachineData → Prop) : Prop :=
  ∀ {m m' : MachineData} {a n : Nat}, K m → Scratch a n → KC r m m' a n → K m'

/-- A block's literal state keeps `Base`: its writes in the frame below the saved registers (or
the slots below it) and off the kept bytes. -/
def keepOKB (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 16 36 && Run.noWriteIn S 132 44 &&
    Run.noWriteIn S 10112 232 && Run.noWriteIn S 11408 504 && Run.noWriteIn S 14508 9930

/-- A block's literal state keeps `Base` and `TS`. -/
def keepOK0 (S : SState) : Bool := keepOKB S && Run.noWriteIn S 8 8 && Run.noWriteIn S 184 16

/-- A block's literal state keeps `Base`, `TS` and the counter. -/
def keepOK1 (S : SState) : Bool := keepOK0 S && Run.noWriteIn S 176 8

/-- A block's literal state keeps `Base`, `TS`, the counter and `Rest`. -/
def keepOK2 (S : SState) : Bool :=
  keepOK1 S && Run.noWriteIn S 200 8 && Run.noWriteIn S 11912 22 && Run.noWriteIn S 13208 36

/-- What the tree keeps after its head. -/
def Keep0 (r : Run) (c : Nat) (m : MachineData) : Prop := Base r c m ∧ TS r c m

/-- What the tree keeps from the first level on. -/
def Keep1 (r : Run) (c : Nat) (m : MachineData) : Prop := Keep0 r c m ∧ C176 r c m

/-- What the tree keeps within a level. -/
def Keep2 (r : Run) (c z : Nat) (m : MachineData) : Prop := Keep1 r c m ∧ Rest r c z m

theorem noWriteIn_mono {S : SState} {o n o' n' : Nat} (h : Run.noWriteIn S o n = true)
    (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : Run.noWriteIn S o' n' = true := by
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  intro w hw
  rcases h w hw with ⟨h0, h3⟩ | h3
  · exact Or.inl ⟨h0, by omega⟩
  · exact Or.inr h3

theorem length_leavesBytes (r : Run) : (wordsBytes (r.leaves.map Nat.toUInt64)).length = 224 := by
  rw [Proof.length_wordsBytes, List.length_map, length_leaves]

theorem length_be32' (v : UInt32) : (be32 v).length = 4 := rfl
theorem length_be64' (v : UInt64) : (be64 v).length = 8 := rfl

end

public section

variable {r : Run}

/-! ## The bytes a step keeps -/

theorem Spills.of_kept' {m m' : MachineData} (hS : r.Spills m)
    (k : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 25784 → (132 ≤ o ∧ o + bs.length ≤ 176) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs) : r.Spills m' := by
  obtain ⟨s160, s152, s144, w, s136, hw⟩ := hS
  have hl := NativeRustc.length_wordBytes
  exact ⟨k (by rw [hl]; omega) (by rw [hl]; omega) s160, k (by rw [hl]; omega) (by rw [hl]; omega) s152,
    k (by rw [hl]; omega) (by rw [hl]; omega) s144, w,
    k (by rw [hl]; omega) (by rw [hl]; omega) s136, hw⟩

/-- **`Base` through a step whose writes miss the kept bytes.** -/
theorem Base.of_kept {c : Nat} {m m' : MachineData} (hB : Base r c m) {S : SState}
    (hk : KeptBy r S m m') (hok : keepOKB S = true) : Base r c m' := by
  obtain ⟨hc, ⟨i1, i2⟩, s168, s132, idx, leaves, hS, roots⟩ := hB
  simp only [keepOKB, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨-, n1⟩, n2⟩, n4⟩, n5⟩, n6⟩ := hok
  have hrl := length_forsRoots r (c := c) (by omega)
  have hll := length_leavesBytes r
  have hpk : r.pkB.length = 36 := r.hpk
  have hsl := length_sigImage r
  have hk' : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 25784 →
      ((16 ≤ o ∧ o + bs.length ≤ 52) ∨ (132 ≤ o ∧ o + bs.length ≤ 176) ∨
        (10112 ≤ o ∧ o + bs.length ≤ 10344) ∨ (11408 ≤ o ∧ o + bs.length ≤ 11912) ∨
        (14508 ≤ o ∧ o + bs.length ≤ 24438)) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun hl ho h ↦ by
    refine hk hl ?_ h
    rcases ho with ho | ho | ho | ho | ho
    · exact noWriteIn_mono n1 (by omega) (by omega)
    · exact noWriteIn_mono n2 (by omega) (by omega)
    · exact noWriteIn_mono n4 (by omega) (by omega)
    · exact noWriteIn_mono n5 (by omega) (by omega)
    · exact noWriteIn_mono n6 (by omega) (by omega)
  have hl4 := length_be32' (r.key 0).leaf
  have hl8 := length_be64' (r.key 0).tree
  have hlw := NativeRustc.length_wordBytes r.idx
  refine ⟨hc, ⟨hk' (by omega) (Or.inl (by omega)) i1, hk' (by omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))) i2⟩,
    hk' (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)) s168,
    hk' (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩)) s132,
    hk' (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) idx,
    hk' (by omega) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) leaves,
    Spills.of_kept' hS (fun hl ho h ↦ hk' hl (Or.inr (Or.inl ho)) h),
    hk' (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) roots⟩

/-- **`TS` through a step whose writes miss the kept bytes.** -/
theorem TS.of_kept {c : Nat} {m m' : MachineData} (hT : TS r c m) {S : SState}
    (hk : KeptBy r S m m') (hok : keepOK0 S = true) : TS r c m' := by
  simp only [keepOK0, Bool.and_eq_true] at hok
  obtain ⟨⟨-, n8⟩, n184⟩ := hok
  have hl := NativeRustc.length_wordBytes
  exact ⟨hk (by rw [hl]; omega) (by rw [hl]; exact n8) hT.p8,
    hk (by rw [hl]; omega) (by rw [hl]; exact noWriteIn_mono n184 (by omega) (by omega)) hT.p184,
    hk (by rw [hl]; omega) (by rw [hl]; exact noWriteIn_mono n184 (by omega) (by omega)) hT.l192⟩

/-- **The counter through a step whose writes miss it.** -/
theorem C176.of_kept {c : Nat} {m m' : MachineData} (h : C176 r c m) {S : SState}
    (hk : KeptBy r S m m') (hok : keepOK1 S = true) : C176 r c m' := by
  simp only [keepOK1, Bool.and_eq_true] at hok
  have hl := NativeRustc.length_wordBytes
  exact hk (by rw [hl]; omega) (by rw [hl]; exact hok.2) h

/-- **`Rest` through a step whose writes miss the kept bytes.** -/
theorem Rest.of_kept {c z : Nat} {m m' : MachineData} (hR : Rest r c z m) {S : SState}
    (hk : KeptBy r S m m') (hok : keepOK2 S = true) (hc : c < 28) (hz : z < 10) :
    Rest r c z m' := by
  simp only [keepOK2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨-, n200⟩, n11912⟩, n13208⟩ := hok
  have hl := NativeRustc.length_wordBytes
  have ha := length_forsNodeAdrs r.idx c (z + 1) (leafOf r c >>> (z + 1))
  have hp := length_childrenOf r hc hz
  exact ⟨hk (by unfold nodeAdrsOf; omega) (by unfold nodeAdrsOf; rw [ha]; exact n11912) hR.adr,
    hk (by rw [hp]; omega) (by rw [hp]; exact n13208) hR.pair,
    hk (by rw [hl]; omega) (by rw [hl]; exact n200) hR.w200⟩

theorem keepOK1_keepOK0 {S : SState} (h : keepOK1 S = true) : keepOK0 S = true := by
  simp only [keepOK1, Bool.and_eq_true] at h
  exact h.1

theorem keepOK2_keepOK1 {S : SState} (h : keepOK2 S = true) : keepOK1 S = true := by
  simp only [keepOK2, Bool.and_eq_true] at h
  exact h.1.1.1

theorem keepOK0_keepOKB {S : SState} (h : keepOK0 S = true) : keepOKB S = true := by
  simp only [keepOK0, Bool.and_eq_true] at h
  exact h.1.1

theorem frameWrites_of {S : SState} (h : keepOKB S = true) : Run.frameWrites S = true := by
  simp only [keepOKB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem keptBy_of_match [Labels] (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) : KeptBy r S m m' :=
  fun ho hn h ↦ r.bytesAt_kept hpre hm hwf ho h hn

theorem Keep0.of_kept {c : Nat} {m m' : MachineData} (hK : Keep0 r c m) {S : SState}
    (hk : KeptBy r S m m') (hok : keepOK0 S = true) : Keep0 r c m' :=
  ⟨hK.1.of_kept hk (keepOK0_keepOKB hok), hK.2.of_kept hk hok⟩

theorem Keep1.of_kept {c : Nat} {m m' : MachineData} (hK : Keep1 r c m) {S : SState}
    (hk : KeptBy r S m m') (hok : keepOK1 S = true) : Keep1 r c m' :=
  ⟨hK.1.of_kept hk (keepOK1_keepOK0 hok), hK.2.of_kept hk hok⟩

theorem Keep2.of_kept {c z : Nat} {m m' : MachineData} (hK : Keep2 r c z m) {S : SState}
    (hk : KeptBy r S m m') (hok : keepOK2 S = true) (hz : z < 10) : Keep2 r c z m' :=
  ⟨hK.1.of_kept hk (keepOK2_keepOK1 hok), hK.2.of_kept hk hok hK.1.1.1.hc hz⟩

/-! ## Calls changing scratch bytes -/

theorem kc_of [Labels] (hpre : r.Pre) {m₁ m₂ : MachineData} (hc : r.AtCall m₁) {a n N : Nat}
    (ha : Scratch a n) (hN : N ≤ wotsLeafStack)
    (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) : KC r m₁ m₂ a n :=
  fun ho hd h ↦ r.bytesAt_of_call hpre hc (by unfold Scratch at ha; omega) hN hout ho hd h

theorem Base.of_call {c : Nat} {m m' : MachineData} (hB : Base r c m) {a n : Nat}
    (ha : Scratch a n) (hk : KC r m m' a n) : Base r c m' := by
  obtain ⟨hc, ⟨i1, i2⟩, s168, s132, idx, leaves, hS, roots⟩ := hB
  unfold Scratch at ha
  have hrl := length_forsRoots r (c := c) (by omega)
  have hll := length_leavesBytes r
  have hpk : r.pkB.length = 36 := r.hpk
  have hsl := length_sigImage r
  have hl4 := length_be32' (r.key 0).leaf
  have hl8 := length_be64' (r.key 0).tree
  have hlw := NativeRustc.length_wordBytes r.idx
  refine ⟨hc, ⟨hk (by omega) (by omega) i1, hk (by omega) (by omega) i2⟩, hk (by omega) (by omega) s168,
    hk (by omega) (by omega) s132, hk (by omega) (by omega) idx, hk (by omega) (by omega) leaves, ?_,
    hk (by omega) (by omega) roots⟩
  obtain ⟨s160, s152, s144, w, s136, hw⟩ := hS
  have hl := NativeRustc.length_wordBytes
  exact ⟨hk (by rw [hl]; omega) (by rw [hl]; omega) s160, hk (by rw [hl]; omega) (by rw [hl]; omega) s152,
    hk (by rw [hl]; omega) (by rw [hl]; omega) s144, w, hk (by rw [hl]; omega) (by rw [hl]; omega) s136, hw⟩

theorem TS.of_call {c : Nat} {m m' : MachineData} (hT : TS r c m) {a n : Nat}
    (ha : Scratch a n) (hk : KC r m m' a n) : TS r c m' := by
  unfold Scratch at ha
  have hl := NativeRustc.length_wordBytes
  exact ⟨hk (by rw [hl]; omega) (by rw [hl]; omega) hT.p8, hk (by rw [hl]; omega) (by rw [hl]; omega) hT.p184,
    hk (by rw [hl]; omega) (by rw [hl]; omega) hT.l192⟩

theorem C176.of_call {c : Nat} {m m' : MachineData} (h : C176 r c m) {a n : Nat}
    (ha : Scratch a n) (hk : KC r m m' a n) : C176 r c m' := by
  unfold Scratch at ha
  have hl := NativeRustc.length_wordBytes
  exact hk (by rw [hl]; omega) (by rw [hl]; omega) h

theorem Rest.of_call {c z : Nat} {m m' : MachineData} (hR : Rest r c z m) {a n : Nat}
    (ha : Scratch a n) (hk : KC r m m' a n) (hc : c < 28) (hz : z < 10) : Rest r c z m' := by
  unfold Scratch at ha
  have hl := NativeRustc.length_wordBytes
  have h1 := length_forsNodeAdrs r.idx c (z + 1) (leafOf r c >>> (z + 1))
  have h2 := length_childrenOf r hc hz
  exact ⟨hk (by unfold nodeAdrsOf; omega) (by unfold nodeAdrsOf; omega) hR.adr,
    hk (by rw [h2]; omega) (by rw [h2]; omega) hR.pair,
    hk (by rw [hl]; omega) (by rw [hl]; omega) hR.w200⟩

theorem Keep0.callClosed (c : Nat) : CallClosed r (Keep0 r c) :=
  fun hK ha hk ↦ ⟨hK.1.of_call ha hk, hK.2.of_call ha hk⟩

theorem Keep1.callClosed (c : Nat) : CallClosed r (Keep1 r c) :=
  fun hK ha hk ↦ ⟨(Keep0.callClosed c) hK.1 ha hk, hK.2.of_call ha hk⟩

theorem Keep2.callClosed (c z : Nat) (hz : z < 10) : CallClosed r (Keep2 r c z) :=
  fun hK ha hk ↦ ⟨(Keep1.callClosed c) hK.1 ha hk, hK.2.of_call ha hk hK.1.1.1.hc hz⟩

/-! ## A hasher in the frame -/

/-- A hasher that has absorbed `x` at the frame's byte `a`. -/
@[expose] def HasherAt (r : Run) (m : MachineData) (a : Nat) (x : List UInt8) : Prop :=
  ∃ h, BytesAt m.dmem (r.off a) h ∧ Keccak.HasherHolds h x

theorem HasherAt.keepC {m₁ m₂ : MachineData} {a' n : Nat} (hk : KC r m₁ m₂ a' n)
    {a : Nat} {x : List UInt8} (h : HasherAt r m₁ a x) (ha : a + 344 ≤ 25784)
    (hd : a + 344 ≤ a' ∨ a' + n ≤ a) : HasherAt r m₂ a x := by
  obtain ⟨b, hb, hh⟩ := h
  have hl := Keccak.length_of_holds hh
  exact ⟨b, hk (by omega) (by omega) hb, hh⟩

theorem HasherAt.holds_some {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : ∃ y, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) y := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact ⟨x, hh⟩

theorem HasherAt.holds {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact hh

/-! ## Calls -/

section
variable [Host]

/-- **`memset(a, 0, n)`** at a call, then on at `next`. -/
theorem memset_then (hpre : r.Pre) (hc : Callees) {K : MachineData → Prop}
    (hK : CallClosed r K) {env : Env} {next : Int64} {st : MachineState}
    (hpc : PcOk env (.call NativeRustcX64.Common.Memset.entryLabel) next st)
    (hA : r.AtCall st.data) (hKm : K st.data) {a n : Nat}
    (h0 : Run.RegIs st.data .rdi (r.off a)) (h1 : (reg st.data .rsi).toNat = 0)
    (h2 : (reg st.data .rdx).toNat = n) (ha : Scratch a n) {R : MachineState → Prop}
    (k : ∀ m₂, r.Frame m₂ → K m₂ → Saved st.data m₂ → KC r st.data m₂ a n →
      BytesAt m₂.dmem (r.off a) (List.replicate n 0) → Eventually (step1 Host.exe) R ⟨m₂, next⟩) :
    Eventually (step1 Host.exe) R st :=
  call_then hpc hc.2.1 (r.memset_pre hpre hA h0 h2 (by unfold Scratch at ha; omega))
    fun st₂ hpc₂ hrsp hpost ↦ by
      obtain ⟨hz, hout, hS⟩ := r.memset_out h0 h2 hpost
      rw [h1] at hz
      have hkc : KC r st.data st₂.data a n := kc_of hpre hA ha (by decide) hout
      exact pc_at hpc₂ (k _ (r.frame_of_call hpre hA hS hrsp (by unfold Scratch at ha; omega)
        (by decide) hout) (hK hKm ha hkc) hS hkc hz)

/-- **`memcpy(a, b, n)`** at a call, then on at `next` with the copy. -/
theorem memcpy_then (hpre : r.Pre) (hc : Callees) {K : MachineData → Prop}
    (hK : CallClosed r K) {env : Env} {next : Int64} {st : MachineState}
    (hpc : PcOk env (.call NativeRustcX64.Common.Memcpy.entryLabel) next st)
    (hA : r.AtCall st.data) (hKm : K st.data) {a b n : Nat}
    (h0 : Run.RegIs st.data .rdi (r.off a)) (h1 : Run.RegIs st.data .rsi (r.off b))
    (h2 : (reg st.data .rdx).toNat = n) (ha : Scratch a n) (hb : b + n ≤ 25784)
    (hd : a + n ≤ b ∨ b + n ≤ a) {R : MachineState → Prop}
    (k : ∀ m₂, r.Frame m₂ → K m₂ → Saved st.data m₂ → KC r st.data m₂ a n →
      BytesAt m₂.dmem (r.off a) (bytesOf st.data.dmem (r.off b) n) →
      Eventually (step1 Host.exe) R ⟨m₂, next⟩) :
    Eventually (step1 Host.exe) R st :=
  call_then hpc hc.1 (r.memcpy_pre hpre hA h0 h1 h2 (by unfold Scratch at ha; omega) hb hd)
    fun st₂ hpc₂ hrsp hpost ↦ by
      obtain ⟨hB, hout, hS⟩ := r.memcpy_out h0 h1 h2 hpost
      have hkc : KC r st.data st₂.data a n := kc_of hpre hA ha (by decide) hout
      exact pc_at hpc₂ (k _ (r.frame_of_call hpre hA hS hrsp (by unfold Scratch at ha; omega)
        (by decide) hout) (hK hKm ha hkc) hS hkc hB)

/-- **`Hasher::update(a, b, n)`** at a call, the hasher at `a` having absorbed `x`, then on at
`next`. -/
theorem update_then (hpre : r.Pre) (hc : Callees) {K : MachineData → Prop}
    (hK : CallClosed r K) {env : Env} {next : Int64} {st : MachineState}
    (hpc : PcOk env (.call NativeRustcX64.Common.Update.entryLabel) next st)
    (hA : r.AtCall st.data) (hKm : K st.data) {a b n : Nat}
    (h0 : Run.RegIs st.data .rdi (r.off a)) (h1 : Run.RegIs st.data .rsi (r.off b))
    (h2 : (reg st.data .rdx).toNat = n) (ha : Scratch a 344) (hb : b + n ≤ 25784)
    (hd : a + 344 ≤ b ∨ b + n ≤ a) {x bs : List UInt8} (hl : bs.length = n)
    (hH : HasherAt r st.data a x) (hbs : BytesAt st.data.dmem (r.off b) bs)
    {R : MachineState → Prop}
    (k : ∀ m₂, r.Frame m₂ → K m₂ → Saved st.data m₂ → KC r st.data m₂ a 344 →
      HasherAt r m₂ a (x ++ bs) → Eventually (step1 Host.exe) R ⟨m₂, next⟩) :
    Eventually (step1 Host.exe) R st :=
  call_then hpc hc.2.2.1
    (r.update_pre hpre hA h0 h1 h2 (by unfold Scratch at ha; omega) hb hd hH.holds_some)
    fun st₂ hpc₂ hrsp hpost ↦ by
      obtain ⟨hAx, hout, hS⟩ := r.update_out h0 h1 h2 hpost
      have hkc : KC r st.data st₂.data a 344 := kc_of hpre hA ha (by decide) hout
      have hF := r.frame_of_call hpre hA hS hrsp (by unfold Scratch at ha; omega) (by decide) hout
      have hA' := hAx x hH.holds
      rw [← hl, bytesOf_of_bytesAt hbs] at hA'
      exact pc_at hpc₂ (k _ hF (hK hKm ha hkc) hS hkc
        ⟨_, bytesAt_of_mapped (r.frame_mapped hpre hF.2.2.2 (by unfold Scratch at ha; omega)).1, hA'⟩)

/-- **`Hasher::finalize(o, a)`** at a call, the hasher at `a` having absorbed `x`, then on at
`next`. -/
theorem finalize_then (hpre : r.Pre) (hc : Callees) {K : MachineData → Prop}
    (hK : CallClosed r K) {env : Env} {next : Int64} {st : MachineState}
    (hpc : PcOk env (.call NativeRustcX64.Common.Finalize.entryLabel) next st)
    (hA : r.AtCall st.data) (hKm : K st.data) {o a : Nat}
    (h0 : Run.RegIs st.data .rdi (r.off o)) (h1 : Run.RegIs st.data .rsi (r.off a))
    (ho : Scratch o 32) (ha : a + 344 ≤ 25784) (hd : o + 32 ≤ a ∨ a + 344 ≤ o) {x : List UInt8}
    (hH : HasherAt r st.data a x) {R : MachineState → Prop}
    (k : ∀ m₂, r.Frame m₂ → K m₂ → Saved st.data m₂ → KC r st.data m₂ o 32 →
      BytesAt m₂.dmem (r.off o) (Keccak.hashBytes x) → Eventually (step1 Host.exe) R ⟨m₂, next⟩) :
    Eventually (step1 Host.exe) R st :=
  call_then hpc hc.2.2.2.1
    (r.finalize_pre hpre hA h0 h1 (by unfold Scratch at ho; omega) ha hd hH.holds_some)
    fun st₂ hpc₂ hrsp hpost ↦ by
      obtain ⟨hB, hout, hS⟩ := r.finalize_out h0 h1 hpost
      rw [Keccak.finalize_eq hH.holds] at hB
      have hkc : KC r st.data st₂.data o 32 := kc_of hpre hA ho (by decide) hout
      exact pc_at hpc₂ (k _ (r.frame_of_call hpre hA hS hrsp (by unfold Scratch at ho; omega)
        (by decide) hout) (hK hKm ho hkc) hS hkc hB)

/-- **`keccak_f(a)`** at a call, then on at `next`. -/
theorem keccakF_then (hpre : r.Pre) (hc : Callees) {K : MachineData → Prop}
    (hK : CallClosed r K) {env : Env} {next : Int64} {st : MachineState}
    (hpc : PcOk env (.call NativeRustcX64.Common.KeccakF.entryLabel) next st)
    (hA : r.AtCall st.data) (hKm : K st.data) {a : Nat}
    (h0 : Run.RegIs st.data .rdi (r.off a)) (ha : Scratch a 200) {R : MachineState → Prop}
    (k : ∀ m₂, r.Frame m₂ → K m₂ → Saved st.data m₂ → KC r st.data m₂ a 200 →
      BytesAt m₂.dmem (r.off a) (Keccak.keccakF (bytesOf st.data.dmem (r.off a) 200)) →
      Eventually (step1 Host.exe) R ⟨m₂, next⟩) :
    Eventually (step1 Host.exe) R st :=
  call_then hpc hc.2.2.2.2.1 (r.keccakF_pre hpre hA h0 (by unfold Scratch at ha; omega))
    fun st₂ hpc₂ hrsp hpost ↦ by
      obtain ⟨hB, hout, hS⟩ := r.keccakF_out h0 hpost
      have hkc : KC r st.data st₂.data a 200 := kc_of hpre hA ha (by decide) hout
      exact pc_at hpc₂ (k _ (r.frame_of_call hpre hA hS hrsp (by unfold Scratch at ha; omega)
        (by decide) hout) (hK hKm ha hkc) hS hkc hB)

end

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
