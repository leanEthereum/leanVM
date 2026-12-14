module

public import NativeRustcVmX64.Program.BlockValue.Inner

/-!
# `block_value`: a value's positions (x86-64)

`b7` checks the cursor `a` against the words' count, `b8` reads the packed word there, moves the
cursor past it and takes the positions it holds (`min left 4`); after them (`wordLoop`), `b11`
counts them off `left` and comes back to `b7` while positions are left, else `b12` goes on to the
value's product (`posStep`, `posLoop`): the model's `positionsSum`.
-/

namespace NativeRustcVmX64.Program.BlockValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVmX64.Vm.ProgramBlockValue
open NativeRustcVmX64.Transcript (after)
open NativeRustcVm (wordOf ewOf WordAt EWAt)

@[expose] public section

/-- Before `b7`: `left` positions from the cursor `a`, the sum `S`. -/
def I13 (m0 : MachineData) (c : Cx) (a left : Nat) (S : EW) (m : MachineData) : Prop :=
  WordAt m.dmem (cA m0) a.toUInt64 ∧ a ≤ wN m0 ∧ left ≠ 0 ∧ left < 2 ^ 64 ∧
    res m0 = ((prog m0).positionsSum (lowOf m0) left a S).bind (cont m0 c)

/-- Before `b14`: the value's positions done, their sum `S`, the cursor `a`. -/
def I11 (m0 : MachineData) (c : Cx) (a : Nat) (S : EW) (m : MachineData) : Prop :=
  WordAt m.dmem (cA m0) a.toUInt64 ∧ a ≤ wN m0 ∧ res m0 = cont m0 c (S, a)

end

public section

variable {m0 : MachineData} [Host] {k : Nat}

private theorem wordDone (hp : Placed code k) (h : ProgramBlockValuePre m0) {c : Cx}
    {a left : Nat} {S : EW} {P : UInt64} {st : MachineState}
    (h5 : At m0 144 NB k b11Offset (rs0 m0) wr t11a
      (vv m0 (s15 c (a + 1) left S P (min left 4) 0))
      (I11a m0 c (a + 1) left (min left 4) S) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨
      (∃ a' left' S', left' < left ∧ At m0 144 NB k b7Offset (rs0 m0) wr t13
        (vv m0 (s13 c a' left' S')) (I13 m0 c a' left' S') st') ∨
      (∃ a' S', At m0 144 NB k b14Offset (rs0 m0) wr t11 (vv m0 (s13 c a' 0 S'))
        (I11 m0 c a' S') st')) st := by
  obtain ⟨-, -, hl, hn, hn1, -⟩ := h5.2.2
  refine (jcond hp (lay0 h) b11_in_code (by simp [b11]) b11_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_13_at) f_b11
    (vals' := vv m0 (s13 c (a + 1) (left - min left 4) S))
    (I' := fun m ↦ WordAt m.dmem (cA m0) (a + 1).toUInt64 ∧ a + 1 ≤ wN m0 ∧
      res m0 = ((prog m0).positionsSum (lowOf m0) (left - min left 4) (a + 1) S).bind
        (cont m0 c))
    (b := decide ¬(left = min left 4)) (fun _ _ _ ↦ ?_) (fun _ _ _ _ ↦ ?_) rfl rfl rfl
    (fun _ _ ↦ alB_ok) rfl
    (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b11 hI.1, hI.2.1, hn ▸ hI.2.2.2.2.2⟩) h5).bind
    fun st4 h6 ↦ ?_
  · simp only [SBool.eval, Sym.eval, envS_vars, vv, s15, s13, eq_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega), ← hn, decide_not]
  · wv
    simp only [Sym.eval, envS_vars, vv, s15, s13]
    rw [← hn, sub_ofNat (by omega) hl]
  by_cases hln : left = min left 4
  · rw [ite_df (not_not.mpr hln)] at h6
    rw [← hln, Nat.sub_self] at h6
    refine (jjump hp (lay0 h) b12_in_code (by simp [b12])
      (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_11_at) f_b12
      (vals' := vv m0 (s13 c (a + 1) 0 S)) (I' := I11 m0 c (a + 1) S)
      (fun _ _ _ _ ↦ by wv) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
      (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b12 hI.1, hI.2.1, ?_⟩) h6).mono
      fun _ g ↦ .inr (.inr ⟨_, _, g⟩)
    rw [hI.2.2, positionsSum_zero]
    rfl
  · rw [ite_dt hln] at h6
    exact .done _ (.inr (.inl ⟨a + 1, left - min left 4, S, by omega, h6.1, h6.2.1,
      h6.2.2.1, h6.2.2.2.1, by omega, by omega, h6.2.2.2.2⟩))

/-- **A word of positions** (`b7`, `b8`, its positions, `b11`, `b12`): back at `b7` with fewer
positions left, or on at `b14`. -/
theorem posStep (hp : Placed code k) (h : ProgramBlockValuePre m0) {c : Cx} {a left : Nat}
    {S : EW} {st : MachineState}
    (hA : At m0 144 NB k b7Offset (rs0 m0) wr t13 (vv m0 (s13 c a left S)) (I13 m0 c a left S) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨
      (∃ a' left' S', left' < left ∧ At m0 144 NB k b7Offset (rs0 m0) wr t13
        (vv m0 (s13 c a' left' S')) (I13 m0 c a' left' S') st') ∨
      (∃ a' S', At m0 144 NB k b14Offset (rs0 m0) wr t11 (vv m0 (s13 c a' 0 S'))
        (I11 m0 c a' S') st')) st := by
  have hwN := wN_le h
  obtain ⟨-, ha, hl0, hl, -⟩ := hA.2.2
  refine (jcond hp (lay0 h) b7_in_code (by simp [b7]) b7_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_6_at) f_b7
    (vals' := vv m0 (s13 c a left S)) (I' := I13 m0 c a left S) (b := decide (a = wN m0))
    (fun _ _ _ ↦ ?_) (fun _ _ _ _ ↦ by wv) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
    (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b7 hI.1, hI.2⟩) hA).bind fun st1 h1 ↦ ?_
  · simp only [SBool.eval, Sym.eval, envS_vars, vv, s13, eq_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  by_cases haw : a = wN m0
  · rw [ite_dt haw] at h1
    refine (toFail hp h sw_t13_t18 (fun m hI ↦ ?_) h1).mono fun _ g ↦ .inl g
    rw [hI.2.2.2.2, positionsSum_succ _ _ hl0, getW]
    simp only [show ¬a < wN m0 by omega, ↓reduceIte]
    rfl
  · rw [ite_df haw] at h1
    have hlt : a < wN m0 := by omega
    obtain ⟨P, hP⟩ : ∃ P, P = wordOf m0.dmem (wA m0 + BitVec.ofNat 64 (8 * a)) := ⟨_, rfl⟩
    have h2 := h1.relay (rs' := rsW m0 a) sw_t13_t8 rfl (fun _ _ ↦ alW_ok rfl) (fun _ ↦ outs_same)
    refine (jfall hp (layW h hlt) b8_in_code (by simp [b8]) b8_next f_b8
      (vals' := vv m0 (s15 c (a + 1) left S P (min left 4) (min left 4)))
      (I' := I15 m0 c (a + 1) left (min left 4) (min left 4) P S)
      (fun m hB _ _ ↦ ?_) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl (fun m m' _ hI hm ↦ ?_) h2).bind
      fun st2 h3 ↦ ?_
    · wv
      all_goals simp only [Sym.eval, SBool.eval, envS_vars, vv, s15, s13, add_ofNat,
        loadW h hlt hB, ite_min hl]
      rw [hP]
    · obtain ⟨hc, -, -, -, hr⟩ := hI
      have hc' := cell_write hm rfl f_cellW.2.2.2
      simp only [Sym.eval, envS_vars, vv, s13, add_ofNat] at hc'
      refine ⟨hc', by omega, hl, rfl, by omega, le_rfl, ?_⟩
      rw [hr, positionsSum_succ _ _ hl0, getW]
      simp only [hlt, ↓reduceIte, ← hP]
      rfl
    have h4 := h3.relay (rs' := rs0 m0) sw_t15w_t15 rfl (fun _ _ ↦ alB_ok) (fun _ ↦ outs_same)
    refine (wordLoop hp h _ _ _ h4).bind fun st3 h5 ↦ ?_
    rcases h5 with hg | ⟨S', P', h5⟩
    · exact .done _ (.inl hg)
    exact wordDone hp h h5


/-- **A value's positions**: from `b7`, on at `b14` with their sum. -/
theorem posLoop (hp : Placed code k) (h : ProgramBlockValuePre m0) {c : Cx} :
    ∀ (left a : Nat) (S : EW) {st : MachineState},
      At m0 144 NB k b7Offset (rs0 m0) wr t13 (vv m0 (s13 c a left S)) (I13 m0 c a left S) st →
      Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨ ∃ a' S',
        At m0 144 NB k b14Offset (rs0 m0) wr t11 (vv m0 (s13 c a' 0 S')) (I11 m0 c a' S') st') st
  | left, a, S, _, hA => (posStep hp h hA).bind fun st' h' ↦ by
    rcases h' with hg | ⟨a', left', S', hlt, hA'⟩ | hA'
    · exact .done _ (.inl hg)
    · exact posLoop hp h left' a' S' hA'
    · exact .done _ (.inr hA')
termination_by left => left

end

end NativeRustcVmX64.Program.BlockValue
