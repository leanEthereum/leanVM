module

public import NativeRustcX64.SphincsVerify.ForsKey.Call
public import NativeRustcX64.SphincsVerify.ForsKey.Exec

/-!
# The FORS key (x86-64): `KeySpec`

From the end of the 16 trees (`AtRoots`, `b68`): the address of type `4` at `120` (layer `0`, the
tree word RBX, the key pair EBP), `memset` of hasher A (`2000`), `update` with `PK.seed`, the
address and the 288 roots at `6464`, `finalize` to `80`; `AtLayers` at `b73` (**`key_spec`**).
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

theorem length_forsRoots16 (r : Run) : (r.forsRoots 16).length = 288 := by
  rw [r.length_forsRoots]

/-- Bytes kept: the frame's bytes `o .. o + n` with `ok o n` are the same in `m'` as in `m`. -/
def Keeps (r : Run) (m m' : MachineData) (ok : Nat → Nat → Prop) : Prop :=
  ∀ o (bs : List UInt8), o + bs.length ≤ 14392 → ok o bs.length →
    BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs

/-- The index's words kept. -/
theorem Spills.of_keeps [Labels] {r : Run} {m m' : MachineData} {ok : Nat → Nat → Prop}
    (hk : Keeps r m m' ok) (h808 : ok 808 8) (h800 : ok 800 8) (h792 : ok 792 8)
    (h : r.Spills m) : r.Spills m' := by
  obtain ⟨a, b, c⟩ := h
  have W := NativeRustc.length_wordBytes
  exact ⟨hk 808 _ (by rw [W]; omega) (by rw [W]; exact h808) a,
    hk 800 _ (by rw [W]; omega) (by rw [W]; exact h800) b,
    hk 792 _ (by rw [W]; omega) (by rw [W]; exact h792) c⟩

/-- **What the key's blocks keep**: the key and signature, the roots, the index's words. -/
def Base [Labels] (r : Run) (m : MachineData) : Prop :=
  r.Inputs m ∧ BytesAt m.dmem (r.off 6464) (r.forsRoots 16) ∧ r.Spills m

theorem Base.of_keeps [Labels] {r : Run} {m m' : MachineData} {ok : Nat → Nat → Prop}
    (hk : Keeps r m m' ok) (h40 : ok 40 36) (h8696 : ok 8696 5646) (h6464 : ok 6464 288)
    (h808 : ok 808 8) (h800 : ok 800 8) (h792 : ok 792 8) (h : Base r m) : Base r m' := by
  obtain ⟨⟨i1, i2⟩, hr, hs⟩ := h
  refine ⟨⟨hk 40 _ (by rw [r.hpk]; omega) (by rw [r.hpk]; exact h40) i1,
    hk 8696 _ (by rw [r.length_sig]; omega) (by rw [r.length_sig]; exact h8696) i2⟩,
    hk 6464 _ (by rw [length_forsRoots16]; omega) (by rw [length_forsRoots16]; exact h6464) hr,
    Spills.of_keeps hk h808 h800 h792 hs⟩

/-! ## The key's hash -/

/-- The kept bytes of a block then a call. -/
theorem keeps_bc {r : Run} {S : SState} {m m₁ m₂ : MachineData} {a n : Nat} (hb : KB r S m m₁)
    (hc : KC r m₁ m₂ a n) :
    Keeps r m m₂ (fun o l ↦ Run.noWriteIn S o l = true ∧ (o + l ≤ a ∨ a + n ≤ o)) :=
  fun o bs ho hok h ↦ hc o bs ho hok.2 (hb o bs ho hok.1 h)

theorem Base.of_bc [Labels] {r : Run} {S : SState} {m m₁ m₂ : MachineData} {a n : Nat}
    (hb : KB r S m m₁) (hc : KC r m₁ m₂ a n) (h : Base r m)
    (hok : ∀ p ∈ [(40, 36), (8696, 5646), (6464, 288), (808, 8), (800, 8), (792, 8)],
      Run.noWriteIn S p.1 p.2 = true ∧ (p.1 + p.2 ≤ a ∨ a + n ≤ p.1)) : Base r m₂ :=
  Base.of_keeps (keeps_bc hb hc) (hok (40, 36) (by simp)) (hok (8696, 5646) (by simp))
    (hok (6464, 288) (by simp)) (hok (808, 8) (by simp)) (hok (800, 8) (by simp))
    (hok (792, 8) (by simp)) h

section
variable (r : Run) [Host]

/-- A known register: RDI-style, the register `y` holds the frame's byte `o` in `m`. -/
theorem known_ptr {m : MachineData} {ret : BitVec 64} {y : Reg64} {o : Nat}
    (h : Run.RegIs m y (r.off o)) :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) ret)) [(y, Sym.ptr 0 o)] :=
  ⟨by show _ = (Sym.ptr 0 o).eval _; rw [eval_ptr0]; exact h, trivial⟩

/-- **The FORS key**: from `AtRoots` at `b68`, `AtLayers` at `b73`. -/
theorem key_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.AtRoots m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b73Offset ∧ r.AtLayers st.data)
      ⟨m, r.pc b68Offset⟩ := by
  obtain ⟨hF, hI, hbx, hbp, hR, hS⟩ := h
  have hB : Base r m := ⟨hI, hR, hS⟩
  -- b68: the address, `memset` of hasher A
  refine memsetCall r hp hpre hc b68_in_code rfl run_b68 (by decide) rfl hF trivial
    (a := 2000) (n := 344) rfl rfl rfl (by omega) fun m₁ hm₁ hkb m₂ hF₂ hS₂ hkc hB₂ ↦ ?_
  have g681 := bytesAt_reg8 hm₁ (o := 121) (y := .rbx) (by decide) (by decide)
  rw [hbx] at g681
  have g690 := bytesAt_trunc4 hm₁ (o := 130) (y := .rbp) (by decide) (by decide)
  have e4 : List.take 4 (be32 (r.key 0).leaf ++ [0, 0, 0, 0]) = be32 (r.key 0).leaf :=
    List.take_left' rfl
  rw [hbp, e4] at g690
  have gAd : BytesAt m₁.dmem (r.off 120) (keyAdrs r) := by
    rw [keyAdrs_eq]
    refine bytesAt_cat (bytesAt_lit1 hm₁ (o := 120) (v := 0) (bs := [0]) (by decide) (by decide)
      (by decide)) rfl (rfl : 120 + 1 = 121) ?_
    refine bytesAt_cat g681 rfl (rfl : 121 + 8 = 129) ?_
    refine bytesAt_cat (bytesAt_lit1 hm₁ (o := 129) (v := 4) (bs := [4]) (by decide) (by decide)
      (by decide)) rfl (rfl : 129 + 1 = 130) ?_
    exact bytesAt_cat g690 rfl (rfl : 130 + 4 = 134)
      (bytesAt_lit8 hm₁ (o := 134) (v := 0) (bs := be32 0 ++ be32 0) (by decide) (by decide)
        (by decide))
  have g12 := regIs_of_saved hS₂ rfl (regIs_ptr hm₁ (y := .r14) (o := 2000) rfl)
  have gB : Base r m₂ := by
    refine Base.of_keeps (keeps_bc hkb hkc) ?_ ?_ ?_ ?_ ?_ ?_ hB <;> exact ⟨by decide, by omega⟩
  have gAd := hkc 120 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; omega) gAd
  have gH : HasherAt r m₂ 2000 [] := ⟨_, hB₂, Keccak.holds_new⟩
  -- b69: `PK.seed`
  refine updateCall r hp hpre hc b69_in_code rfl run_b69 (by decide) rfl hF₂ (known_ptr r g12)
    (a := 2000) (b := 40) (n := 18) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := []) (bs := r.seed) (length_seed r) fun m₃ hm₃ hkb₃ ↦ ?_
  have hseed : BytesAt m₃.dmem (r.off 40) r.seed :=
    bytesAt_take (hkb₃ 40 _ (by rw [r.hpk]; omega) (by rw [r.hpk]; decide) gB.1.1) 18
      (by rw [r.hpk]; omega)
  have hH₃ : HasherAt r m₃ 2000 [] := by
    obtain ⟨b, hb, hh⟩ := gH
    exact ⟨b, hkb₃ 2000 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₃, hseed, fun m₄ hF₄ hS₄ hkc₄ hH₄ ↦ ?_⟩
  have g14 := regIs_of_saved hS₄ rfl (regIs_ptr hm₃ (y := .r14) (o := 2000) rfl)
  have gbx := regIs_of_saved hS₄ rfl (regIs_ptr hm₃ (y := .rbx) (o := 40) rfl)
  have gB := Base.of_bc hkb₃ hkc₄ gB (by decide)
  have gAd := hkc₄ 120 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; omega)
    (hkb₃ 120 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; decide) gAd)
  -- b70: the address
  refine updateCall r hp hpre hc b70_in_code rfl run_b70 (by decide) rfl hF₄ (known_ptr r g14)
    (a := 2000) (b := 120) (n := 22) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed) (bs := keyAdrs r) (length_keyAdrs r) fun m₅ hm₅ hkb₅ ↦ ?_
  have hH₅ : HasherAt r m₅ 2000 ([] ++ r.seed) := by
    obtain ⟨b, hb, hh⟩ := hH₄
    exact ⟨b, hkb₅ 2000 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₅, hkb₅ 120 _ (by rw [length_keyAdrs]; omega) (by rw [length_keyAdrs]; decide) gAd,
    fun m₆ hF₆ hS₆ hkc₆ hH₆ ↦ ?_⟩
  have g14 := regIs_of_saved hS₆ rfl (regIs_ptr hm₅ (y := .r14) (o := 2000) rfl)
  have gbx := regIs_of_saved hS₆ rfl (regIs_keep hm₅ (y := .rbx) rfl gbx)
  have gB := Base.of_bc hkb₅ hkc₆ gB (by decide)
  -- b71: the roots
  refine updateCall r hp hpre hc b71_in_code rfl run_b71 (by decide) rfl hF₆ (known_ptr r g14)
    (a := 2000) (b := 6464) (n := 288) rfl rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed ++ keyAdrs r) (bs := r.forsRoots 16) (length_forsRoots16 r)
    fun m₇ hm₇ hkb₇ ↦ ?_
  have hH₇ : HasherAt r m₇ 2000 ([] ++ r.seed ++ keyAdrs r) := by
    obtain ⟨b, hb, hh⟩ := hH₆
    exact ⟨b, hkb₇ 2000 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₇, hkb₇ 6464 _ (by rw [length_forsRoots16]; omega)
    (by rw [length_forsRoots16]; decide) gB.2.1, fun m₈ hF₈ hS₈ hkc₈ hH₈ ↦ ?_⟩
  have g14 := regIs_of_saved hS₈ rfl (regIs_ptr hm₇ (y := .r14) (o := 2000) rfl)
  have gbx := regIs_of_saved hS₈ rfl (regIs_keep hm₇ (y := .rbx) rfl gbx)
  have gB := Base.of_bc hkb₇ hkc₈ gB (by decide)
  -- b72: the digest
  refine finalizeCall r hp hpre hc b72_in_code rfl run_b72 (by decide) rfl hF₈ (known_ptr r g14)
    (o := 80) (a := 2000) rfl rfl (by omega) (by omega) (by omega)
    (x := [] ++ r.seed ++ keyAdrs r ++ r.forsRoots 16) fun m₉ hm₉ hkb₉ ↦ ?_
  have hH₉ : HasherAt r m₉ 2000 ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 16) := by
    obtain ⟨b, hb, hh⟩ := hH₈
    exact ⟨b, hkb₉ 2000 b (by rw [Keccak.length_of_holds hh]; omega)
      (by rw [Keccak.length_of_holds hh]; decide) hb, hh⟩
  refine ⟨hH₉, fun m₁₀ hF₁₀ hS₁₀ hkc₁₀ hD ↦ ?_⟩
  have gbx := regIs_of_saved hS₁₀ rfl (regIs_keep hm₉ (y := .rbx) rfl gbx)
  have g15 := regIs_of_saved hS₁₀ rfl (regIs_ptr hm₉ (y := .r15) (o := 80) rfl)
  have gB := Base.of_bc hkb₉ hkc₁₀ gB (by decide)
  refine .done _ ⟨rfl, hF₁₀, gB.1, gbx, g15, ?_, gB.2.2⟩
  have e : r.forsPk = (Keccak.hashBytes ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 16)).take 18 := by
    rw [r.forsPk_eq]; rfl
  rw [e]
  exact bytesAt_take hD 18 (by
    have : (Keccak.hashBytes ([] ++ r.seed ++ keyAdrs r ++ r.forsRoots 16)).length = 32 := by
      simp [Keccak.hashBytes, digestBytes, NativeRustc.length_wordBytes, List.length_flatMap]
    omega)

end

end

end NativeRustcX64.SphincsVerifyProof.ForsKey
