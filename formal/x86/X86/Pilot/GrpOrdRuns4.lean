module

public import X86.Pilot.GrpOrdRuns3

/-!
# `child::group_order`: a run's element written

`runs_prefix`: the runs so far are a prefix of all of them. `fromG`: from 156 (`AtG`), `runs` never grows (the
length is below the capacity); `(count(group), 0)` stored at the length; the runs' head at `i + 1`, or 180.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

theorem runs_prefix (f : Nat → El) {i i' : Nat} (h : i ≤ i') : ∃ l, runs f i' = runs f i ++ l := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨l, hl⟩ := ih
    rcases runs_succ f _ with e | e
    · exact ⟨l, e.trans hl⟩
    · exact ⟨l ++ [_], by rw [e, hl, List.append_assoc]⟩

theorem runs_getD (f : Nat → El) {i i' r : Nat} (h : i ≤ i') (hr : r < (runs f i).length) :
    (runs f i').getD r 0 = (runs f i).getD r 0 := by
  obtain ⟨l, hl⟩ := runs_prefix f h
  rw [hl]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]

section
variable [AllocModel] [XHostV]

/-- The element's environment: the frame, `runs`' element at the length. -/
abbrev E156 (k : Nat) (m : MachineData) (rb : BitVec 64) (c : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 160), (rb + BitVec.ofNat 64 (16 * c), 16)] (fun _ => 0) (Host.addrOf (k + 162)).toBitVec

theorem lenG {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : AtG k m ob rb i st) : runs (ord m) (i + 1) = runs (ord m) i ++ [(ord m i).2.2] ∧
      (runs (ord m) i).length + 1 ≤ gN m := by
  have e := runs_push hA.push
  refine ⟨e, ?_⟩
  have := runs_len_mono (ord m) (show i + 1 ≤ nOf m from hA.lt)
  rw [e, List.length_append, List.length_singleton] at this
  rw [← h.runsOk]
  exact this

theorem wf156 {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : AtG k m ob rb i st) : (E156 k m rb (runs (ord m) i).length st.data).WF := by
  obtain ⟨-, hl⟩ := lenG h hA
  have hg : gN m ≠ 0 := by omega
  obtain ⟨-, hF, -, -⟩ := hA.mem.blk.nz hg
  have p := hF.1
  unfold NoWrap at p
  have fo := AllocZeroed.fresh_apart hF (by omega) h.frame.1 (by decide) h.frame.2.1
  have fn := h.frame.2.1
  unfold Apart at fo
  unfold NoWrap at fn
  have e : (rb + BitVec.ofNat 64 (16 * (runs (ord m) i).length)).toNat = rb.toNat + 16 * (runs (ord m) i).length :=
    toNat_add_ofNat _ _ (by omega_only [p, hl])
  have m1 : Mapped st.data.dmem (rb + BitVec.ofNat 64 (16 * (runs (ord m) i).length)) 16 := hF.2.2.1.shift (by omega)
  have n1 : NoWrap (rb + BitVec.ofNat 64 (16 * (runs (ord m) i).length)) 16 := by
    unfold NoWrap; rw [e]; omega_only [p, hl]
  env_with [⟨h.frame.1.of_kept hA.mem.cf.kept, h.frame.2.1⟩, ⟨m1, n1⟩] [e, p, hl, fo, fn]

theorem match156 {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : AtG k m ob rb i st) : Match (E156 k m rb (runs (ord m) i).length st.data) S156 st.data := by
  have h0 : Match (E156 k m rb (runs (ord m) i).length st.data) (init [160, 16] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  obtain ⟨-, hl⟩ := lenG h hA
  refine (h0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)).withAlias ?_
  show BinOp.apply .add .W64 (reg st.data .rbp) (BinOp.apply .shl .W64 (reg st.data .r12) (BitVec.ofNat 64 4)) = _
  rw [Env.base_eq (show (E156 k m rb (runs (ord m) i).length st.data).regions[1]? =
      some (rb + BitVec.ofNat 64 (16 * (runs (ord m) i).length), 16) from rfl),
    show BitVec.ofInt 64 0 = 0 from rfl, hA.rbp, hA.r12,
    shl4 (by have a := h.n24; have b := gN_le h; omega_only [hl, a, b])]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.add_zero _).symm

end

end

end X86.Pilot.GrpOrd
