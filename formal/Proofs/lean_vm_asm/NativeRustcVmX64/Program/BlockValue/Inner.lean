module

public import NativeRustcVmX64.Program.BlockValue.Exit

/-!
# `block_value`: a word's positions (x86-64)

A value's context `Cx`: the values done `i` of the block's `cnt`, the block's value so far `B`, the
value `v`; what is left after the value's positions, the next values (`cont`). `b9` reads a
position of the packed word `P` (its low 16 bits) and checks it against `low`'s length, `b10` adds
its weight to the sum `S`, shifts `P` and counts down the positions `kk` left in the word
(`wordStep`), until none is left (`wordLoop`): `wordSum`, the model's loop over a word's
positions.
-/

namespace NativeRustcVmX64.Program.BlockValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVmX64.Vm.ProgramBlockValue
open NativeRustcVmX64.Transcript (after)
open NativeRustcVm (wordOf ewOf WordAt EWAt)

@[expose] public section

/-- A value's context: the values done `i` of the block's `cnt`, the block's value so far `B`,
the value `v`. -/
structure Cx where
  i : Nat
  cnt : Nat
  B : EW
  v : UInt64

/-- What is left after a value's positions: the next values. -/
def cont (m0 : MachineData) (c : Cx) (x : EW × Nat) : Option (EW × Nat) :=
  (prog m0).valuesSum (lowOf m0) (c.cnt - c.i - 1) x.2 (c.B + EW.scale c.v x.1)

/-- The values at a value's positions: the cursor `a`, its positions `left`, the sum `S`. -/
def s13 (c : Cx) (a left : Nat) (S : EW) : St :=
  { a := .ofNat 64 a, cnt := .ofNat 64 c.cnt, i := .ofNat 64 c.i, b0 := c.B.c0.toBitVec,
    b1 := c.B.c1.toBitVec, v := c.v.toBitVec, left := .ofNat 64 left, s0 := S.c0.toBitVec,
    s1 := S.c1.toBitVec, b2 := c.B.c2.toBitVec, s2 := S.c2.toBitVec }

/-- And in a word: the packed positions `P`, the word's `n`, `kk` of them left. -/
def s15 (c : Cx) (a left : Nat) (S : EW) (P : UInt64) (n kk : Nat) : St :=
  { s13 c a left S with p := P.toBitVec, n := .ofNat 64 n, k := .ofNat 64 kk }

/-- Before `b9`: `kk` of the word's `n` positions left. -/
def I15 (m0 : MachineData) (c : Cx) (a left n kk : Nat) (P : UInt64) (S : EW)
    (m : MachineData) : Prop :=
  WordAt m.dmem (cA m0) a.toUInt64 ∧ a ≤ wN m0 ∧ left < 2 ^ 64 ∧ n = min left 4 ∧ 1 ≤ kk ∧
    kk ≤ n ∧ res m0 = ((wordSum (lowOf m0) P kk S).bind fun s ↦
      (prog m0).positionsSum (lowOf m0) (left - n) a s).bind (cont m0 c)

/-- Before `b11`: the word's positions done. -/
def I11a (m0 : MachineData) (c : Cx) (a left n : Nat) (S : EW) (m : MachineData) : Prop :=
  WordAt m.dmem (cA m0) a.toUInt64 ∧ a ≤ wN m0 ∧ left < 2 ^ 64 ∧ n = min left 4 ∧ 1 ≤ n ∧
    res m0 = ((prog m0).positionsSum (lowOf m0) (left - n) a S).bind (cont m0 c)

end

public section

variable {m0 : MachineData} [Host] {k : Nat}

omit [Host] in
theorem envS_vars [Kraken.Labels] {F : Nat} {rs : List (BitVec 64 × Nat)} {vals : Nat → BitVec 64}
    {m : MachineData} {ret : BitVec 64} : (envS m0 m F rs vals ret).vars = vals := rfl

/-- **A position** (`b9`, `b10`): its weight added, back at `b9` or out at `b11`. -/
theorem wordStep (hp : Placed code k) (h : ProgramBlockValuePre m0) {c : Cx}
    {a left n kk : Nat} {P : UInt64} {S : EW} {st : MachineState}
    (hA : At m0 144 NB k b9Offset (rs0 m0) wr t15 (vv m0 (s15 c a left S P n kk))
      (I15 m0 c a left n kk P S) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨
      (∃ w, kk - 1 ≠ 0 ∧ At m0 144 NB k b9Offset (rs0 m0) wr t15
        (vv m0 (s15 c a left (S + w) (P >>> 16) n (kk - 1)))
        (I15 m0 c a left n (kk - 1) (P >>> 16) (S + w)) st') ∨
      (∃ w, kk - 1 = 0 ∧ At m0 144 NB k b11Offset (rs0 m0) wr t11a
        (vv m0 (s15 c a left (S + w) (P >>> 16) n (kk - 1)))
        (I11a m0 c a left n (S + w)) st')) st := by
  have hlN := lN_le h
  set idx := P.toNat % 2 ^ 16 with hidx
  have hi16 : idx < 2 ^ 16 := Nat.mod_lt _ (by decide)
  obtain ⟨-, -, -, hn4, hk1, hkn, -⟩ := hA.2.2
  refine (jcond hp (lay0 h) b9_in_code (by simp [b9]) b9_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_6_at) f_b9
    (vals' := vv m0 {s15 c a left S P n kk with idx := .ofNat 64 idx})
    (I' := I15 m0 c a left n kk P S) (b := decide ¬(idx < lN m0))
    (fun _ _ _ ↦ ?_) (fun _ _ _ _ ↦ ?_) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
    (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b9 hI.1, hI.2⟩) hA).bind
    fun st1 h1 ↦ ?_
  · simp only [SBool.eval, Sym.eval, envS_vars, vv, s15, s13, zext16, ult_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show P.toBitVec.toNat % 2 ^ 16 < 2 ^ 64 by omega), decide_not]
    rfl
  · wv
    simp only [Sym.eval, envS_vars, vv, s15, zext16]
    rfl
  obtain ⟨kk', rfl⟩ : ∃ kk', kk = kk' + 1 := ⟨kk - 1, by omega⟩
  have hinner : ∀ x, (lowOf m0)[(P &&& 0xffff).toNat]? = x → wordSum (lowOf m0) P (kk' + 1) S =
      x.bind fun w ↦ wordSum (lowOf m0) (P >>> 16) kk' (S + w) := fun x hx ↦ by
    rw [← hx, wordSum_succ]
  rw [idx_eq, getL, ← hidx] at hinner
  by_cases hil : idx < lN m0
  · rw [ite_df (not_not.mpr hil)] at h1
    simp only [hil, ↓reduceIte] at hinner
    simp only [Nat.add_sub_cancel]
    obtain ⟨w, hw⟩ : ∃ w, w = ewOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * idx)) := ⟨_, rfl⟩
    have h2 := h1.relay (rs' := rsL m0 idx) sw_t9p_t10 rfl (fun _ _ ↦ alL_ok rfl)
      (fun _ ↦ outs_same)
    refine (jcond hp (layL h hil) b10_in_code (by simp [b10]) b10_next
      (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_15_at) f_b10
      (vals' := vv m0 (s15 c a left (S + w) (P >>> 16) n kk'))
      (I' := fun m ↦ WordAt m.dmem (cA m0) a.toUInt64 ∧ a ≤ wN m0 ∧ left < 2 ^ 64 ∧
        n = min left 4 ∧ kk' + 1 ≤ n ∧ res m0 = ((wordSum (lowOf m0) (P >>> 16) kk' (S + w)).bind
          fun s ↦ (prog m0).positionsSum (lowOf m0) (left - n) a s).bind (cont m0 c))
      (b := decide ¬(kk' = 0)) (fun _ _ _ ↦ ?_) (fun m hB _ _ ↦ ?_) rfl rfl rfl
      (fun _ _ ↦ alB_ok) rfl (fun m m' _ hI hm ↦ ?_) h2).bind fun st2 h3 ↦ ?_
    · simp only [SBool.eval, Sym.eval, envS_vars, vv, s15, s13, eq_eq]
      rw [sub_ofNat (by omega) (by omega), Nat.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), decide_not]
      rfl
    · wv
      all_goals simp only [Sym.eval, envS_vars, vv, s15, s13, xor_eq, shr16v,
        loadL0 h hil hB, loadL1 h hil hB, loadL2 h hil hB]
      · rw [hw]; rfl
      · rw [sub_ofNat (by omega) (by omega), Nat.add_sub_cancel]
      · rw [hw]; rfl
      · rw [hw]; rfl
    · obtain ⟨hc, ha, hl, hn, -, hkn', hr⟩ := hI
      refine ⟨cell_keep hm rfl nc_b10 hc, ha, hl, hn, hkn', ?_⟩
      rw [hr, hinner (some w) (by rw [hw])]
      rfl
    · by_cases hk0 : kk' = 0
      · rw [ite_df (not_not.mpr hk0)] at h3
        have h4 := h3.relay (rs' := rs0 m0) sw_t15L_t11a rfl (fun _ _ ↦ alB_ok)
          (fun _ ↦ outs_same)
        refine .done _ (.inr (.inr ⟨w, hk0, h4.1, h4.2.1, ?_⟩))
        obtain ⟨hc, ha, hl, hn, hkn', hr⟩ := h4.2.2
        refine ⟨hc, ha, hl, hn, by omega, ?_⟩
        rw [hr, hk0, wordSum_zero]
        rfl
      · rw [ite_dt hk0] at h3
        have h4 := h3.relay (rs' := rs0 m0) sw_t15L_t15 rfl (fun _ _ ↦ alB_ok)
          (fun _ ↦ outs_same)
        obtain ⟨hc, ha, hl, hn, hkn', hr⟩ := h4.2.2
        exact .done _ (.inr (.inl ⟨w, hk0, h4.1, h4.2.1,
          ⟨hc, ha, hl, hn, by omega, by omega, hr⟩⟩))
  · rw [ite_dt hil] at h1
    refine (toFail hp h sw_t9p_t18 (fun m hI ↦ ?_) h1).mono fun _ g ↦ .inl g
    rw [hI.2.2.2.2.2.2, hinner none (by simp [hil])]
    rfl


/-- **A word's positions**: from `b9` with `kk` of them left, out at `b11` with their sum. -/
theorem wordLoop (hp : Placed code k) (h : ProgramBlockValuePre m0) {c : Cx} {a left n : Nat} :
    ∀ (kk : Nat) (P : UInt64) (S : EW) {st : MachineState},
      At m0 144 NB k b9Offset (rs0 m0) wr t15 (vv m0 (s15 c a left S P n kk))
        (I15 m0 c a left n kk P S) st →
      Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨ ∃ S' P',
        At m0 144 NB k b11Offset (rs0 m0) wr t11a (vv m0 (s15 c a left S' P' n 0))
          (I11a m0 c a left n S') st') st
  | 0, _, _, _, hA => absurd hA.2.2.2.2.2.2.1 (by omega)
  | kk + 1, P, S, _, hA => (wordStep hp h hA).bind fun st' h' ↦ by
    rcases h' with hg | ⟨w, hk, hA'⟩ | ⟨w, hk, hA'⟩
    · exact .done _ (.inl hg)
    · exact wordLoop hp h kk _ _ hA'
    · rw [Nat.add_sub_cancel] at hk
      subst hk
      exact .done _ (.inr ⟨_, _, hA'⟩)

end

end NativeRustcVmX64.Program.BlockValue
