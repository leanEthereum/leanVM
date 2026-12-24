module

public import ProverAsm.Bus.X64.Balance.Decompose.Keep
public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import ProverAsm.Contract.Bus.Equiv

/-!
# `prove_balance`'s decomposition: a side before its blocks

Part C1 leaves each side's forms `BusForm::new`'s (`SideOk`): that is `forms0` in memory (`formsIn_new`). A side
with no blocks proves nothing and sends nothing (`sideProve_empty`): the sides loop's next pass is its forms
`forms0` and the claims as they were (`sidesRun_succ_empty`); the sides loop's passes so far give one side's forms
each (`sidesRun_length`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

@[expose] public section

/-! ## The model -/

theorem transcriptRun_ret {α : Type} (x : α) (sp : Sponge) : transcriptRun (.ret x) sp = some (x, sp, []) := rfl

/-- **A side with no blocks** returns `BusForm::new`'s forms and the claims. -/
theorem sideProve_empty {a : BalanceArgs} {l : Nat} (h : sideBlks a l = []) (r : List E × E × List E)
    (cs : List ColumnClaim) : sideProve a r l cs = .ret (forms0, cs) := by
  rw [sideProve_eq, h]
  rfl

/-- **The sides loop's passes**, one side's forms each. -/
theorem sidesRun_length {a : BalanceArgs} {r : List E × E × List E} :
    ∀ {s : Nat} {sp sp' : Sponge} {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8},
      transcriptRun (sidesRun a r s) sp = some ((fs, cs), sp', bs) → fs.length = s
  | 0, sp, sp', fs, cs, bs, h => by
    rw [sidesRun, transcriptRun_ret] at h
    cases h
    rfl
  | s + 1, sp, sp', fs, cs, bs, h => by
    rw [sidesRun, transcriptRun_bind] at h
    rcases h1 : transcriptRun (sidesRun a r s) sp with _ | ⟨⟨fs0, cs0⟩, sp0, b0⟩
    · rw [h1] at h
      cases h
    · rw [h1, Option.bind_some, transcriptRun_bind] at h
      rcases h2 : transcriptRun (sideProve a r s cs0) sp0 with _ | ⟨⟨f1, c1⟩, sp1, b1⟩
      · rw [h2] at h
        cases h
      · rw [h2, Option.bind_some, transcriptRun_ret] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        rw [List.length_append, sidesRun_length h1]
        rfl

/-- **The sides loop's next pass at a side with no blocks**: its forms `forms0`, the claims as they were. -/
theorem sidesRun_succ_empty {a : BalanceArgs} {r : List E × E × List E} {s : Nat} (h : sideBlks a s = [])
    {sp sp' : Sponge} {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hr : transcriptRun (sidesRun a r s) sp = some ((fs, cs), sp', bs)) :
    transcriptRun (sidesRun a r (s + 1)) sp = some ((fs ++ [forms0], cs), sp', bs) := by
  rw [sidesRun, transcriptRun_bind, hr, Option.bind_some, sideProve_empty h]
  simp
  rfl

/-! ## `BusForm::new`'s forms in memory -/

theorem forms0_size : forms0.size = 6 := rfl

theorem forms0_get {t : Nat} (ht : t < forms0.size) : forms0[t] = BusForm.new (wd t) := by
  rw [forms0_size] at ht
  interval_cases t <;> rfl

theorem zero_toBytes : (0 : E).toBytes = List.replicate 24 0 := by decide

theorem flatMap_zero (n : Nat) : (List.replicate n (0 : E)).flatMap E.toBytes = List.replicate (24 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, zero_toBytes, show 24 * (n + 1) = 24 + 24 * n by omega,
      List.replicate_add]

/-- Zero bytes from three zero words. -/
theorem bytes_zero24 {d : DataMem} {a : BitVec 64}
    (h : ∀ j < 3, UsizeAt d (off a (8 * j)) 0) : BytesAt d a (List.replicate 24 0) := by
  intro i hi
  rw [List.length_replicate] at hi
  have hb := bytes_of_usizeAt (h (i / 8) (by omega)) (i % 8) (by omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  rw [hb, List.getElem_replicate]
  simp [byteOf]

variable {d : DataMem} {L : List (BitVec 64 × Nat)}

/-- **A finished table's form** is `BusForm::new(n_t)`, its coefficients' block one of `L`. -/
theorem formIn_new (hnw : ∀ x ∈ L, NoWrap x.1 x.2) {b : BitVec 64} {t : Nat} {p : BitVec 64}
    (hc : CoefOk d L p (wd t)) (hf : FormOk d b t p) : FormIn d L (off b (72 * t)) (BusForm.new (wd t)) := by
  obtain ⟨hpL, hp0, hp8, hpb⟩ := hc
  obtain ⟨h0, h8, h16, h24, h32, h40⟩ := hf
  have e : ∀ x k, off (off b x) k = off b (x + k) := fun x k => by
    rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hw : wd t < 2 ^ 63 := by
    have : wd t ≤ 137 := by unfold wd widths; rcases t with _ | _ | _ | _ | _ | _ | t <;> simp
    omega
  refine ⟨⟨p, ⟨⟨wd t, h0, by rw [e]; exact h8, ?_, ?_, hw, hp0, hp8⟩, ?_⟩, .inr ⟨_, hpL, le_rfl, ?_⟩⟩,
    ⟨BitVec.ofNat 64 8, ⟨0, by rw [e]; exact h24, by rw [e, e]; exact h32, ?_, le_rfl, by decide, by decide,
      by decide⟩, ⟨by unfold NoWrap; simp [BusForm.new], fun i hi => absurd hi (Nat.not_lt_zero _)⟩, .inl rfl⟩, ?_⟩
  · rw [e]
    simpa [BusForm.new] using h16
  · simp [BusForm.new]
  · refine ⟨?_, ?_⟩
    · simpa [BusForm.new] using hnw _ hpL
    · simpa [BusForm.new, flatMap_zero] using hpb
  · simp [BusForm.new]
  · rw [e, e, show 72 * t + 24 + 16 = 72 * t + 40 + 8 * 0 by omega]
    exact h40 0 (by decide)
  · show BytesAt d (off (off b (72 * t)) 48) (0 : E).toBytes
    rw [zero_toBytes]
    refine bytes_zero24 fun j hj => ?_
    rw [e, e, show 72 * t + 48 + 8 * j = 72 * t + 40 + 8 * (j + 1) by omega]
    exact h40 (j + 1) (by omega)

/-- **A finished side's forms** are `forms0`. -/
theorem formsIn_new (hnw : ∀ x ∈ L, NoWrap x.1 x.2) {b : BitVec 64} (h : SideOk d L b) : FormsIn d L b forms0 := by
  refine ⟨h.1, forms0_size, fun t ht => ?_⟩
  obtain ⟨p, hc, hf⟩ := h.2.2 t (by rw [forms0_size] at ht; exact ht)
  rw [forms0_get ht]
  exact formIn_new hnw hc hf

end

end ProverAsm.Bus.X64.Balance.Decompose
