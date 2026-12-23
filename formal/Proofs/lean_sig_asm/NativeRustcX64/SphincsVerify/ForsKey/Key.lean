module

public import NativeRustcX64.SphincsVerify.ForsKey.Call
public import NativeRustcX64.SphincsVerify.ForsKey.Exec

/-!
# The FORS key (x86-64): `KeySpec`

From the end of the 17 trees (`AtRoots`, `b70`): the roots copied to `768` (`memcpy`), the address of
type `4` at `9144` (layer `0`, the tree word R14, the key pair EBP, the low four bytes of R10),
`memset` of hasher A (`9944`), `update` with `PK.seed`, the address and the 340 roots at `768`,
`finalize` to `8344`; `AtLayers` at `b76` (**`key_spec`**).
-/

namespace NativeRustcX64.SphincsVerifyProof.ForsKey

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The FORS key's address. -/
def keyAdrs (r : Run) : List UInt8 := (forsKeyOf r.idx).adrs 4 0 0

theorem keyAdrs_eq (r : Run) : keyAdrs r =
    0 :: (be64 (r.key 0).tree ++ 4 :: (be32 (r.key 0).leaf ++ (be32 0 ++ be32 0))) := rfl

theorem length_keyAdrs (r : Run) : (keyAdrs r).length = 22 := rfl

theorem length_seed (r : Run) : r.seed.length = 20 := by
  simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]

theorem length_forsRoots17 (r : Run) : (r.forsRoots 17).length = 340 := by
  rw [r.length_forsRoots]

/-- Bytes kept: the frame's bytes `o .. o + n` with `ok o n` are the same in `m'` as in `m`. -/
def Keeps (r : Run) (m m' : MachineData) (ok : Nat → Nat → Prop) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 16936 → ok o bs.length →
    BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs

/-- The index's words kept. -/
theorem Spills.of_keeps [Labels] {r : Run} {m m' : MachineData} {ok : Nat → Nat → Prop}
    (hk : Keeps r m m' ok) (h112 : ok 112 8) (h120 : ok 120 8) (h108 : ok 108 4)
    (h : r.Spills m) : r.Spills m' := by
  obtain ⟨a, b, c⟩ := h
  have W := NativeRustc.length_wordBytes
  have W4 : ∀ x : UInt64, ((wordBytes x).take 4).length = 4 := fun x ↦ by simp [W]
  exact ⟨hk 112 _ (by rw [W]; omega) (by rw [W]; exact h112) a,
    hk 120 _ (by rw [W]; omega) (by rw [W]; exact h120) b,
    hk 108 _ (by rw [W4]; omega) (by rw [W4]; exact h108) c⟩

/-- **What the key's blocks keep**: the key and signature, the roots, the index's words. -/
def Base [Labels] (r : Run) (m : MachineData) : Prop :=
  r.Inputs m ∧ BytesAt m.dmem (r.off 8344) (r.forsRoots 17) ∧ r.Spills m

theorem Base.of_keeps [Labels] {r : Run} {m m' : MachineData} {ok : Nat → Nat → Prop}
    (hk : Keeps r m m' ok) (h40 : ok 40 40) (h8696 : ok 1568 6772) (h6464 : ok 8344 340)
    (h112 : ok 112 8) (h120 : ok 120 8) (h108 : ok 108 4) (h : Base r m) : Base r m' := by
  obtain ⟨⟨i1, i2⟩, hr, hs⟩ := h
  refine ⟨⟨hk 40 _ (by rw [r.hpk]; omega) (by rw [r.hpk]; exact h40) i1,
    hk 1568 _ (by rw [r.length_sig]; omega) (by rw [r.length_sig]; exact h8696) i2⟩,
    hk 8344 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; exact h6464) hr,
    Spills.of_keeps hk h112 h120 h108 hs⟩

/-! ## The key's hash -/

/-- The kept bytes of a block then a call. -/
theorem keeps_bc {r : Run} {S : SState} {m m₁ m₂ : MachineData} {a n : Nat} (hb : KB r S m m₁)
    (hc : KC r m₁ m₂ a n) :
    Keeps r m m₂ (fun o l ↦ Run.noWriteIn S o l = true ∧ (o + l ≤ a ∨ a + n ≤ o)) :=
  fun o bs ho hok h ↦ hc o bs ho hok.2 (hb o bs ho hok.1 h)

theorem Base.of_bc [Labels] {r : Run} {S : SState} {m m₁ m₂ : MachineData} {a n : Nat}
    (hb : KB r S m m₁) (hc : KC r m₁ m₂ a n) (h : Base r m)
    (hok : ∀ p ∈ [(40, 40), (1568, 6772), (8344, 340), (112, 8), (120, 8), (108, 4)],
      Run.noWriteIn S p.1 p.2 = true ∧ (p.1 + p.2 ≤ a ∨ a + n ≤ p.1)) : Base r m₂ :=
  Base.of_keeps (keeps_bc hb hc) (hok (40, 40) (by simp)) (hok (1568, 6772) (by simp))
    (hok (8344, 340) (by simp)) (hok (112, 8) (by simp)) (hok (120, 8) (by simp))
    (hok (108, 4) (by simp)) h

section
variable (r : Run) [Host]

/-- A known register: RDI-style, the register `y` holds the frame's byte `o` in `m`. -/
theorem known_ptr {m : MachineData} {ret : BitVec 64} {y : Reg64} {o : Nat}
    (h : Run.RegIs m y (r.off o)) :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) ret)) [(y, Sym.ptr 0 o)] :=
  ⟨by show _ = (Sym.ptr 0 o).eval _; rw [eval_ptr0]; exact h, trivial⟩

omit [Host] in
/-- The low four bytes of a register set from another's low 32 bits (`movl`). -/
theorem take4_trunc32 (x : BitVec 64) :
    (wordBytes (UInt64.ofBitVec (UnOp.apply .trunc .W32 x))).take 4 =
      (wordBytes (UInt64.ofBitVec x)).take 4 := by
  rw [← bytes_word, ← List.map_take, List.take_range, show min 4 8 = 4 from rfl]
  exact bytes_trunc32 x

/-- **The FORS key**: from `AtRoots` at `b70`, `AtLayers` at `b76`. -/
theorem key_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtRoots m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b76Offset ∧ r.AtLayers st.data)
      ⟨m, r.pc b70Offset⟩ := by
  obtain ⟨hF, hI, hr14, hr10, hR, hS⟩ := h
  have hB : Base r m := ⟨hI, hR, hS⟩
  -- b70: the roots copied to `768`
  refine memcpyCall r hp hpre hc b70_in_code rfl run_b70 (by native_decide) rfl hF trivial
    (a := 768) (b := 8344) (n := 340) rfl rfl rfl (by omega) (by omega) (by omega)
    (bs := r.forsRoots 17) (length_forsRoots17 r) fun m₁ hm₁ hkb ↦
    ⟨hkb 8344 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; native_decide) hR,
      fun m₂ hF₂ hS₂ hkc hcp ↦ ?_⟩
  have gB : Base r m₂ := by
    refine Base.of_keeps (keeps_bc hkb hkc) ?_ ?_ ?_ ?_ ?_ ?_ hB <;> exact ⟨by native_decide, by omega⟩
  have gbx := regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .rbx) (o := 768) rfl)
  have e14 : reg m₂ .r14 = reg m .r14 := (hS₂.1 .r14 rfl).trans (hm₁.regs .r14 _ rfl)
  have gr14 : wordBytes (UInt64.ofBitVec (reg m₂ .r14)) = be64 (r.key 0).tree := by
    rw [e14]; exact hr14
  have ebp : reg m₂ .rbp = UnOp.apply .trunc .W32 (reg m .r10) :=
    (hS₂.1 .rbp rfl).trans (hm₁.regs .rbp _ rfl)
  have gbp : (wordBytes (UInt64.ofBitVec (reg m₂ .rbp))).take 4 = be32 (r.key 0).leaf := by
    rw [ebp, take4_trunc32, hr10]
    exact List.take_left' rfl
  -- b71: the address, `memset` of hasher A
  refine memsetCall r hp hpre hc b71_in_code rfl run_b71 (by native_decide) rfl hF₂ trivial
    (a := 9944) (n := 344) rfl rfl rfl (by omega) fun m₃ hm₃ hkb₃ m₄ hF₄ hS₄ hkc₄ hB₄ ↦ ?_
  have g681 := bytesAt_reg8 hm₃ (o := 9145) (y := .r14) (by native_decide) (by native_decide)
  rw [gr14] at g681
  have g690 := bytesAt_trunc4 hm₃ (o := 9154) (y := .rbp) (by native_decide) (by native_decide)
  rw [gbp] at g690
  have gAd : BytesAt m₃.dmem (r.off 9144) (keyAdrs r) := by
    rw [keyAdrs_eq]
    refine bytesAt_cat (bytesAt_lit1 hm₃ (o := 9144) (v := 0) (bs := [0]) (by native_decide) (by native_decide)
      (by native_decide)) rfl (rfl : 9144 + 1 = 9145) ?_
    refine bytesAt_cat g681 rfl (rfl : 9145 + 8 = 9153) ?_
    refine bytesAt_cat (bytesAt_lit1 hm₃ (o := 9153) (v := 4) (bs := [4]) (by native_decide) (by native_decide)
      (by native_decide)) rfl (rfl : 9153 + 1 = 9154) ?_
    exact bytesAt_cat g690 rfl (rfl : 9154 + 4 = 9158)
      (bytesAt_lit8 hm₃ (o := 9158) (v := 0) (bs := be32 0 ++ be32 0) (by native_decide) (by native_decide)
        (by native_decide))
  have g15 := regIs_of_saved hS₄ rfl (regIs_ptr hm₃ (y := .r15) (o := 9944) rfl)
  have gbx := regIs_of_saved hS₄ rfl (regIs_keep hm₃ (y := .rbx) rfl gbx)
  have gB := Base.of_bc hkb₃ hkc₄ gB (by native_decide)
  have gAd := hkc₄ 9144 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; omega) gAd
  have gCp := hkc₄ 768 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; omega)
    (hkb₃ 768 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; native_decide) hcp)
  have gH : HasherAt r m₄ 9944 [] := ⟨_, hB₄, Keccak.holds_new⟩
  -- b72: `PK.seed`
  refine updateCall r hp hpre hc b72_in_code rfl run_b72 (by native_decide) rfl hF₄ (known_ptr r g15)
    (a := 9944) (b := 40) (n := 20) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := []) (bs := r.seed) (length_seed r) fun m₅ hm₅ hkb₅ ↦ ?_
  have hseed : BytesAt m₅.dmem (r.off 40) r.seed :=
    bytesAt_take (hkb₅ 40 _ (by rw [r.hpk]; omega) (by rw [r.hpk]; native_decide) gB.1.1) 20
      (by rw [r.hpk]; omega)
  have hH₅ : HasherAt r m₅ 9944 [] := by
    obtain ⟨b, hb, hh⟩ := gH
    exact ⟨b, hkb₅ 9944 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; native_decide) hb, hh⟩
  refine ⟨hH₅, hseed, fun m₆ hF₆ hS₆ hkc₆ hH₆ ↦ ?_⟩
  have g14 := regIs_of_saved hS₆ rfl (regIs_ptr hm₅ (y := .r14) (o := 40) rfl)
  have g15 := regIs_of_saved hS₆ rfl (regIs_ptr hm₅ (y := .r15) (o := 9944) rfl)
  have gbx := regIs_of_saved hS₆ rfl (regIs_keep hm₅ (y := .rbx) rfl gbx)
  have gB := Base.of_bc hkb₅ hkc₆ gB (by native_decide)
  have gAd := hkc₆ 9144 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; omega)
    (hkb₅ 9144 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; native_decide) gAd)
  have gCp := hkc₆ 768 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; omega)
    (hkb₅ 768 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; native_decide) gCp)
  -- b73: the address
  refine updateCall r hp hpre hc b73_in_code rfl run_b73 (by native_decide) rfl hF₆ (known_ptr r g15)
    (a := 9944) (b := 9144) (n := 22) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed) (bs := keyAdrs r) (length_keyAdrs r) fun m₇ hm₇ hkb₇ ↦ ?_
  have hH₇ : HasherAt r m₇ 9944 ([] ++ r.seed) := by
    obtain ⟨b, hb, hh⟩ := hH₆
    exact ⟨b, hkb₇ 9944 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; native_decide) hb, hh⟩
  refine ⟨hH₇, hkb₇ 9144 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; native_decide) gAd,
    fun m₈ hF₈ hS₈ hkc₈ hH₈ ↦ ?_⟩
  have g14 := regIs_of_saved hS₈ rfl (regIs_keep hm₇ (y := .r14) rfl g14)
  have g15 := regIs_of_saved hS₈ rfl (regIs_ptr hm₇ (y := .r15) (o := 9944) rfl)
  have gbx := regIs_of_saved hS₈ rfl (regIs_keep hm₇ (y := .rbx) rfl gbx)
  have gB := Base.of_bc hkb₇ hkc₈ gB (by native_decide)
  have gCp := hkc₈ 768 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; omega)
    (hkb₇ 768 _ (by rw [length_forsRoots17]; omega) (by rw [length_forsRoots17]; native_decide) gCp)
  -- b74: the roots
  refine updateCall r hp hpre hc b74_in_code rfl run_b74 (by native_decide) rfl hF₈
    ⟨(known_ptr r g15).1, (known_ptr r gbx).1, trivial⟩
    (a := 9944) (b := 768) (n := 340) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed ++ keyAdrs r) (bs := r.forsRoots 17) (length_forsRoots17 r)
    fun m₉ hm₉ hkb₉ ↦ ?_
  have hH₉ : HasherAt r m₉ 9944 ([] ++ r.seed ++ keyAdrs r) := by
    obtain ⟨b, hb, hh⟩ := hH₈
    exact ⟨b, hkb₉ 9944 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; native_decide) hb, hh⟩
  refine ⟨hH₉, hkb₉ 768 _ (by rw [length_forsRoots17]; omega)
    (by rw [length_forsRoots17]; native_decide) gCp, fun m₁₀ hF₁₀ hS₁₀ hkc₁₀ hH₁₀ ↦ ?_⟩
  have g14 := regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ (y := .r14) rfl g14)
  have g15 := regIs_of_saved hS₁₀ rfl (regIs_ptr hm₉ (y := .r15) (o := 9944) rfl)
  have gB := Base.of_bc hkb₉ hkc₁₀ gB (by native_decide)
  -- b75: the digest
  refine finalizeCall r hp hpre hc b75_in_code rfl run_b75 (by native_decide) rfl hF₁₀ (known_ptr r g15)
    (o := 8344) (a := 9944) rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed ++ keyAdrs r ++ r.forsRoots 17) fun m₁₁ hm₁₁ hkb₁₁ ↦ ?_
  have hH₁₁ : HasherAt r m₁₁ 9944 ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 17) := by
    obtain ⟨b, hb, hh⟩ := hH₁₀
    exact ⟨b, hkb₁₁ 9944 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; native_decide) hb, hh⟩
  refine ⟨hH₁₁, fun m₁₂ hF₁₂ hS₁₂ hkc₁₂ hD ↦ ?_⟩
  have g14 := regIs_of_saved hS₁₂ rfl (regIs_keep hm₁₁ (y := .r14) rfl g14)
  have gbx := regIs_of_saved hS₁₂ rfl (regIs_ptr hm₁₁ (y := .rbx) (o := 8344) rfl)
  have hk := keeps_bc hkb₁₁ hkc₁₂
  have gI : r.Inputs m₁₂ :=
    ⟨hk 40 _ (by rw [r.hpk]; omega) (by rw [r.hpk]; exact ⟨by native_decide, by omega⟩) gB.1.1,
      hk 1568 _ (by rw [r.length_sig]; omega) (by rw [r.length_sig]; exact ⟨by native_decide, by omega⟩)
        gB.1.2⟩
  have gS : r.Spills m₁₂ :=
    Spills.of_keeps hk ⟨by native_decide, by omega⟩ ⟨by native_decide, by omega⟩ ⟨by native_decide, by omega⟩ gB.2.2
  refine .done _ ⟨rfl, hF₁₂, gI, g14, gbx, ?_, gS⟩
  have e : r.forsPk = (Keccak.hashBytes ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 17)).take 20 := by
    rw [r.forsPk_eq]; rfl
  rw [e]
  exact bytesAt_take hD 20 (by
    have : (Keccak.hashBytes ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 17)).length = 32 := by
      simp [Keccak.hashBytes, digestBytes, NativeRustc.length_wordBytes, List.length_flatMap]
    omega)

end

end

end NativeRustcX64.SphincsVerifyProof.ForsKey
