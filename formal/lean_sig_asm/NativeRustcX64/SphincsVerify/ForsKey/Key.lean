module

public import NativeRustcX64.SphincsVerify.ForsKey.Call
public import NativeRustcX64.SphincsVerify.ForsKey.Exec

/-!
# The FORS key (x86-64): `KeySpec`

From the end of the 28 trees (`AtRoots`, `b81`): the address of type `4` at `680` (layer `0`, the
tree word R12, the key pair EBP), `memset` of hasher A (`3272`), `update` with `PK.seed`, the
address and the 504 roots at `11408`, `finalize` to `72`; `AtLayers` at `b86` (**`key_spec`**).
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

theorem length_seed (r : Run) : r.seed.length = 18 := by
  simp [Run.seed, Run.pk, PublicKey.fromBytes, r.hpk]

theorem length_forsRoots28 (r : Run) : (r.forsRoots 28).length = 504 := by
  rw [r.length_forsRoots]

/-- Bytes kept: the frame's bytes `o .. o + n` with `ok o n` are the same in `m'` as in `m`. -/
def Keeps (r : Run) (m m' : MachineData) (ok : Nat → Nat → Prop) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 25784 → ok o bs.length →
    BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs

/-- The index's words kept. -/
theorem Spills.of_keeps [Labels] {r : Run} {m m' : MachineData} {ok : Nat → Nat → Prop}
    (hk : Keeps r m m' ok) (h136 : ok 136 8) (h144 : ok 144 8) (h152 : ok 152 8) (h160 : ok 160 8)
    (h : r.Spills m) : r.Spills m' := by
  obtain ⟨a, b, c, w, hw, hw2⟩ := h
  have W := NativeRustc.length_wordBytes
  refine ⟨hk 160 _ (by rw [W]; omega) (by rw [W]; exact h160) a,
    hk 152 _ (by rw [W]; omega) (by rw [W]; exact h152) b,
    hk 144 _ (by rw [W]; omega) (by rw [W]; exact h144) c,
    w, hk 136 _ (by rw [W]; omega) (by rw [W]; exact h136) hw, hw2⟩

/-- **What the key's blocks keep**: the key and signature, the roots, the index's words. -/
def Base [Labels] (r : Run) (m : MachineData) : Prop :=
  r.Inputs m ∧ BytesAt m.dmem (r.off 11408) (r.forsRoots 28) ∧ r.Spills m

theorem Base.of_keeps [Labels] {r : Run} {m m' : MachineData} {ok : Nat → Nat → Prop}
    (hk : Keeps r m m' ok) (h16 : ok 16 36) (h14 : ok 14508 9930) (h11 : ok 11408 504)
    (h136 : ok 136 8) (h144 : ok 144 8) (h152 : ok 152 8) (h160 : ok 160 8) (h : Base r m) :
    Base r m' := by
  obtain ⟨⟨i1, i2⟩, hr, hs⟩ := h
  refine ⟨⟨hk 16 _ (by rw [r.hpk]; omega) (by rw [r.hpk]; exact h16) i1,
    hk 14508 _ (by rw [r.length_sig]; omega) (by rw [r.length_sig]; exact h14) i2⟩,
    hk 11408 _ (by rw [length_forsRoots28]; omega) (by rw [length_forsRoots28]; exact h11) hr,
    Spills.of_keeps hk h136 h144 h152 h160 hs⟩

/-! ## The key's hash -/

/-- The kept bytes of a block then a call. -/
theorem keeps_bc {r : Run} {S : SState} {m m₁ m₂ : MachineData} {a n : Nat} (hb : KB r S m m₁)
    (hc : KC r m₁ m₂ a n) :
    Keeps r m m₂ (fun o l ↦ Run.noWriteIn S o l = true ∧ (o + l ≤ a ∨ a + n ≤ o)) :=
  fun o bs ho hok h ↦ hc o bs ho hok.2 (hb o bs ho hok.1 h)

theorem Base.of_bc [Labels] {r : Run} {S : SState} {m m₁ m₂ : MachineData} {a n : Nat}
    (hb : KB r S m m₁) (hc : KC r m₁ m₂ a n) (h : Base r m)
    (hok : ∀ p ∈ [(16, 36), (14508, 9930), (11408, 504), (136, 8), (144, 8), (152, 8), (160, 8)],
      Run.noWriteIn S p.1 p.2 = true ∧ (p.1 + p.2 ≤ a ∨ a + n ≤ p.1)) : Base r m₂ :=
  Base.of_keeps (keeps_bc hb hc) (hok (16, 36) (by simp)) (hok (14508, 9930) (by simp))
    (hok (11408, 504) (by simp)) (hok (136, 8) (by simp)) (hok (144, 8) (by simp))
    (hok (152, 8) (by simp)) (hok (160, 8) (by simp)) h

section
variable (r : Run) [Host]

/-- A known register: RDI-style, the register `y` holds the frame's byte `o` in `m`. -/
theorem known_ptr {m : MachineData} {ret : BitVec 64} {y : Reg64} {o : Nat}
    (h : Run.RegIs m y (r.off o)) :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) ret)) [(y, Sym.ptr 0 o)] :=
  ⟨by show _ = (Sym.ptr 0 o).eval _; rw [eval_ptr0]; exact h, trivial⟩

/-- **The FORS key**: from `AtRoots` at `b81`, `AtLayers` at `b86`. -/
theorem key_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtRoots m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b86Offset ∧ r.AtLayers st.data)
      ⟨m, r.pc b81Offset⟩ := by
  obtain ⟨hF, hI, h12, hbp, hR, hS⟩ := h
  have hB : Base r m := ⟨hI, hR, hS⟩
  -- b81: the address, `memset` of hasher A
  refine memsetCall r hp hpre hc b81_in_code rfl run_b81 (by decide) rfl hF trivial
    (a := 3272) (n := 344) rfl rfl rfl (by omega) fun m₁ hm₁ hkb m₂ hF₂ hS₂ hkc hB₂ ↦ ?_
  have g681 := bytesAt_reg8 hm₁ (o := 681) (y := .r12) (by decide) (by decide)
  rw [h12] at g681
  have g690 := bytesAt_trunc4 hm₁ (o := 690) (y := .rbp) (by decide) (by decide)
  have e4 : List.take 4 (be32 (r.key 0).leaf ++ [0, 0, 0, 0]) = be32 (r.key 0).leaf :=
    List.take_left' rfl
  rw [hbp, e4] at g690
  have gAd : BytesAt m₁.dmem (r.off 680) (keyAdrs r) := by
    rw [keyAdrs_eq]
    refine bytesAt_cat (bytesAt_lit1 hm₁ (o := 680) (v := 0) (bs := [0]) (by decide) (by decide)
      (by decide)) rfl (rfl : 680 + 1 = 681) ?_
    refine bytesAt_cat g681 rfl (rfl : 681 + 8 = 689) ?_
    refine bytesAt_cat (bytesAt_lit1 hm₁ (o := 689) (v := 4) (bs := [4]) (by decide) (by decide)
      (by decide)) rfl (rfl : 689 + 1 = 690) ?_
    exact bytesAt_cat g690 rfl (rfl : 690 + 4 = 694)
      (bytesAt_lit8 hm₁ (o := 694) (v := 0) (bs := be32 0 ++ be32 0) (by decide) (by decide)
        (by decide))
  have g12 := regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .r14) (o := 3272) rfl)
  have gB : Base r m₂ := by
    refine Base.of_keeps (keeps_bc hkb hkc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hB <;> exact ⟨by decide, by omega⟩
  have gAd := hkc 680 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; omega) gAd
  have gH : HasherAt r m₂ 3272 [] := ⟨_, hB₂, Keccak.holds_new⟩
  -- b82: `PK.seed`
  refine updateCall r hp hpre hc b82_in_code rfl run_b82 (by decide) rfl hF₂ (known_ptr r g12)
    (a := 3272) (b := 16) (n := 18) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := []) (bs := r.seed) (length_seed r) fun m₃ hm₃ hkb₃ ↦ ?_
  have hseed : BytesAt m₃.dmem (r.off 16) r.seed :=
    bytesAt_take (hkb₃ 16 _ (by rw [r.hpk]; omega) (by rw [r.hpk]; decide) gB.1.1) 18
      (by rw [r.hpk]; omega)
  have hH₃ : HasherAt r m₃ 3272 [] := by
    obtain ⟨b, hb, hh⟩ := gH
    exact ⟨b, hkb₃ 3272 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₃, hseed, fun m₄ hF₄ hS₄ hkc₄ hH₄ ↦ ?_⟩
  have g14 := regIs_of_saved hS₄ rfl (regIs_ptr hm₃ (y := .r14) (o := 3272) rfl)
  have gbx := regIs_of_saved hS₄ rfl (regIs_ptr hm₃ (y := .rbx) (o := 16) rfl)
  have gB := Base.of_bc hkb₃ hkc₄ gB (by decide)
  have gAd := hkc₄ 680 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; omega)
    (hkb₃ 680 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; decide) gAd)
  -- b83: the address
  refine updateCall r hp hpre hc b83_in_code rfl run_b83 (by decide) rfl hF₄ (known_ptr r g14)
    (a := 3272) (b := 680) (n := 22) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed) (bs := keyAdrs r) (length_keyAdrs r) fun m₅ hm₅ hkb₅ ↦ ?_
  have hH₅ : HasherAt r m₅ 3272 ([] ++ r.seed) := by
    obtain ⟨b, hb, hh⟩ := hH₄
    exact ⟨b, hkb₅ 3272 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₅, hkb₅ 680 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; decide) gAd,
    fun m₆ hF₆ hS₆ hkc₆ hH₆ ↦ ?_⟩
  have g14 := regIs_of_saved hS₆ rfl (regIs_ptr hm₅ (y := .r14) (o := 3272) rfl)
  have gbx := regIs_of_saved hS₆ rfl (regIs_keep hm₅ (y := .rbx) rfl gbx)
  have gB := Base.of_bc hkb₅ hkc₆ gB (by decide)
  -- b84: the roots
  refine updateCall r hp hpre hc b84_in_code rfl run_b84 (by decide) rfl hF₆ (known_ptr r g14)
    (a := 3272) (b := 11408) (n := 504) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed ++ keyAdrs r) (bs := r.forsRoots 28) (length_forsRoots28 r)
    fun m₇ hm₇ hkb₇ ↦ ?_
  have hH₇ : HasherAt r m₇ 3272 ([] ++ r.seed ++ keyAdrs r) := by
    obtain ⟨b, hb, hh⟩ := hH₆
    exact ⟨b, hkb₇ 3272 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₇, hkb₇ 11408 _ (by rw [length_forsRoots28]; omega)
    (by rw [length_forsRoots28]; decide) gB.2.1, fun m₈ hF₈ hS₈ hkc₈ hH₈ ↦ ?_⟩
  have g14 := regIs_of_saved hS₈ rfl (regIs_ptr hm₇ (y := .r14) (o := 3272) rfl)
  have gbx := regIs_of_saved hS₈ rfl (regIs_keep hm₇ (y := .rbx) rfl gbx)
  have gB := Base.of_bc hkb₇ hkc₈ gB (by decide)
  -- b85: the digest
  refine finalizeCall r hp hpre hc b85_in_code rfl run_b85 (by decide) rfl hF₈ (known_ptr r g14)
    (o := 72) (a := 3272) rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed ++ keyAdrs r ++ r.forsRoots 28) fun m₉ hm₉ hkb₉ ↦ ?_
  have hH₉ : HasherAt r m₉ 3272 ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 28) := by
    obtain ⟨b, hb, hh⟩ := hH₈
    exact ⟨b, hkb₉ 3272 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₉, fun m₁₀ hF₁₀ hS₁₀ hkc₁₀ hD ↦ ?_⟩
  have gbx := regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ (y := .rbx) rfl gbx)
  have g15 := regIs_of_saved hS₁₀ rfl (regIs_ptr hm₉ (y := .r15) (o := 72) rfl)
  have gB := Base.of_bc hkb₉ hkc₁₀ gB (by decide)
  refine .done _ ⟨rfl, hF₁₀, gB.1, gbx, g15, ?_, gB.2.2⟩
  have e : r.forsPk = (Keccak.hashBytes ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 28)).take 18 := by
    rw [r.forsPk_eq]; rfl
  rw [e]
  exact bytesAt_take hD 18 (by
    have : (Keccak.hashBytes ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 28)).length = 32 := by
      simp [Keccak.hashBytes, digestBytes, NativeRustc.length_wordBytes, List.length_flatMap]
    omega)

end

end

end NativeRustcX64.SphincsVerifyProof.ForsKey
