module

public import NativeRustcVmX64.Program.BlockValue.Values

/-!
# `block_value` on x86-64

**`programBlockValue_spec`**: rustc's `Program::block_value(&self, at, low)`, placed anywhere in the
program, given `kmul`'s contract, stores at `out` the model's `blockValue` of the program from the
word at `at` (`NativeVm.Model.Program.blockValue`), and on `some` the word after the block at
`at`. The prologue `b0` checks the cursor against the words' count; `b1` reads the block's count
of values and moves the cursor past it; with no values `b21` gives the block's value `0`, else
`b2` starts the values' loop (`valLoop`): each value's word and count of positions, the sum of
their weights in `low`, the product by the value (`kmul`), added to the block's value; `b22`
stores `some` and `b20` returns. Each word read past the words' end, and each position past
`low`'s end, goes to `b19`, which stores `none`.
-/

namespace NativeRustcVmX64.Program.BlockValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVmX64.Vm.ProgramBlockValue
open NativeRustcVmX64.Transcript (after)
open NativeRustcVm (wordOf ewOf WordAt EWAt)

public section

variable {m0 : MachineData} [Host] {k : Nat}

/-- **The values' loop**, from value `i`: to the result. -/
theorem valLoop (hp : Placed code k) (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost) :
    ∀ (n cnt i a : Nat) (B : EW) {st : MachineState}, cnt - i = n →
      At m0 144 NB k b3Offset (rs0 m0) wr t5 (vv m0 (s5 cnt i a B)) (I5 m0 cnt i a B) st →
      Eventually (step1 Host.exe) (Goal m0) st
  | n, cnt, i, a, B, _, hn, hA => by
    obtain ⟨-, -, hic, hc64, -⟩ := hA.2.2
    refine (valStep hp h hA).bind fun st1 h1 ↦ ?_
    rcases h1 with g | ⟨v, a', S, h1⟩
    · exact .done _ g
    refine (prodStep hp h hkmul (c := ⟨i, cnt, B, v⟩) hic hc64 h1).bind fun st2 h2 ↦ ?_
    rcases h2 with g | ⟨-, h2⟩
    · exact .done _ g
    exact valLoop hp h hkmul (cnt - (i + 1)) cnt (i + 1) a' _ rfl h2
termination_by n => n
decreasing_by omega

/-- **`block_value` meets its contract.** -/
theorem programBlockValue_spec (hp : Placed code k)
    (hkmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel) ProgramBlockValuePre
      ProgramBlockValuePost := by
  intro m0 h
  rw [show Kraken.Labels.label! NativeRustcVmX64.Vm.ProgramBlockValue.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label NativeRustcVmX64.Vm.ProgramBlockValue.entry_at]
  have hwN := wN_le h
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = wordOf m0.dmem (cA m0) := ⟨_, rfl⟩
  have hc0 : WordAt m0.dmem (cA m0) w0 := hw0 ▸ NativeRustcVm.wordAt_of_mapped h.2.2.2.1.1.1
  have hres : res m0 = ((prog m0).words[w0.toNat]?).bind fun count ↦
      (prog m0).valuesSum (lowOf m0) count.toNat (w0.toNat + 1) 0 := by
    rw [hw0]; rfl
  -- the entry, then its aliases
  have hA0 : At m0 144 NB k b0Offset (rs0 m0) wr tE0 (vv m0 {}) (fun m ↦ m = m0)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ :=
    ⟨rfl, start rfl fun ret ↦ ⟨((Field.frame_rsp 144 0).trans (BitVec.add_zero _)).symm,
      rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, rfl⟩
  have hA := hA0.relay sw_tE0_tE rfl (fun _ _ ↦ alB_ok) (fun _ h ↦ h)
  set a0 := w0.toNat with ha0
  -- `b0`: the cursor in range
  refine (jcond hp (lay0 h) b0_in_code (by simp [b0]) b0_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_6_at) f_b0
    (vals' := vv m0 {a := .ofNat 64 a0}) (I' := fun m ↦ WordAt m.dmem (cA m0) w0)
    (b := decide ¬(a0 < wN m0)) (fun m _ hI ↦ ?_) (fun m _ hI _ ↦ ?_) rfl rfl rfl
    (fun _ _ ↦ alB_ok) rfl (fun m m' _ hI hm ↦ cell_keep hm rfl nc_b0 (hI ▸ hc0)) hA).bind
    fun st1 h1 ↦ ?_
  · subst hI
    simp only [SBool.eval, Sym.eval, ult_eq, cell_load hc0]
    rfl
  · subst hI
    wl
    simp only [Sym.eval, cell_load hc0, ha0, ofNat_toNat]
    rfl
  by_cases haw : a0 < wN m0
  swap
  · rw [ite_dt haw] at h1
    refine toFail hp h sw_tA0_t18 (fun _ _ ↦ ?_) h1
    rw [hres, getW]
    simp only [haw, ↓reduceIte]
    rfl
  rw [ite_df (not_not.mpr haw)] at h1
  -- `b1`: the block's count of values, the cursor past it
  obtain ⟨cw, hcw⟩ : ∃ cw, cw = wordOf m0.dmem (wA m0 + BitVec.ofNat 64 (8 * a0)) := ⟨_, rfl⟩
  have h2 := h1.relay (rs' := rsW m0 a0) sw_tA0_tA1 rfl (fun _ _ ↦ alW_ok rfl)
    (fun _ ↦ outs_same)
  refine (jcond hp (layW h haw) b1_in_code (by simp [b1]) b1_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_2_at) f_b1
    (vals' := vv m0 {a := .ofNat 64 (a0 + 1), cnt := cw.toBitVec})
    (I' := fun m ↦ WordAt m.dmem (cA m0) (a0 + 1).toUInt64)
    (b := decide (cw.toNat = 0)) (fun m hB _ ↦ ?_) (fun m hB _ _ ↦ ?_) rfl rfl rfl
    (fun _ _ ↦ alB_ok) rfl (fun m m' _ _ hm ↦ ?_) h2).bind fun st2 h3 ↦ ?_
  · simp only [SBool.eval, Sym.eval, eq_eq, and_self64, loadW h haw hB, BitVec.toNat_ofNat]
    rw [← hcw]
    rfl
  · wl
    all_goals simp only [Sym.eval, envS_vars, vv, add_ofNat, loadW h haw hB, ← hcw]
  · have hc' := cell_write hm rfl f_cellW.1
    simp only [Sym.eval, envS_vars, vv, add_ofNat] at hc'
    exact hc'
  have hres' : res m0 = (prog m0).valuesSum (lowOf m0) cw.toNat (a0 + 1) 0 := by
    rw [hres, getW]
    simp only [haw, ↓reduceIte, ← hcw]
    rfl
  have hcw64 := cw.toNat_lt
  by_cases hc0 : cw.toNat = 0
  · -- `b21`: no values, the block's value `0`
    rw [ite_dt hc0] at h3
    have h4 := h3.relay (rs' := rs0 m0) sw_tA2_tA20 rfl (fun _ _ ↦ alB_ok) (fun _ ↦ outs_same)
    refine (jfall hp (lay0 h) b21_in_code (by simp [b21]) b21_next f_b21
      (vals' := vv m0 (s5 0 0 (a0 + 1) 0))
      (I' := fun m ↦ res m0 = some (ewArg (s5 0 0 (a0 + 1) 0).b0 (s5 0 0 (a0 + 1) 0).b1 (s5 0 0 (a0 + 1) 0).b2, a0 + 1) ∧
        WordAt m.dmem (cA m0) (a0 + 1).toUInt64)
      (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
      (fun m m' _ hI hm ↦ ⟨?_, cell_keep hm rfl nc_b21 hI⟩) h4).bind
      fun st3 h5 ↦ done21 hp h h5
    rw [hres', hc0, valuesSum_zero]
    rfl
  · -- `b2`: the values' loop from value `0`
    rw [ite_df hc0] at h3
    have h4 := h3.relay (rs' := rs0 m0) sw_tA2_tA2p rfl (fun _ _ ↦ alB_ok) (fun _ ↦ outs_same)
    refine (jfall hp (lay0 h) b2_in_code (by simp [b2]) b2_next f_b2
      (vals' := vv m0 (s5 cw.toNat 0 (a0 + 1) 0)) (I' := I5 m0 cw.toNat 0 (a0 + 1) 0)
      (fun _ _ _ _ ↦ ?_) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
      (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b2 hI, by omega, by omega, hcw64, hres'⟩) h4).bind
      fun st3 h5 ↦ valLoop hp h hkmul _ _ _ _ _ rfl h5
    wl
    simp only [Sym.eval, envS_vars, vv, s5, ofNat_toNat]

end

end NativeRustcVmX64.Program.BlockValue
