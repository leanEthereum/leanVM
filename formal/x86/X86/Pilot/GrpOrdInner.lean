module

public import X86.Pilot.GrpOrdAdv

/-!
# `child::group_order`: the insertion's head

From 64 (`At64 i j`): the bounds check passes (`i - 1 < i + 1`); entry `j - 1`'s place compared with member `i`'s
(`gt_ne`, `gt_eq`: `gtE`); not larger: 88 (`noSwap`); larger: the two entries swapped (`swapped`), then the head at
`j - 1` or, at `j = 1`, 88 (`inner`).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

theorem gt_ne {x e : El} (hne : x.1 ≠ e.1) : gtE x e = !(BitVec.ult x.1 e.1 || x.1 == e.1) := by
  have h2 : x.1.toNat ≠ e.1.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  have h1 : (x.1 == e.1) = false := beq_eq_false_iff_ne.mpr hne
  have h3 : (x.1 != e.1) = true := by simp [hne]
  rw [gtE, h1, h3]
  simp only [BitVec.ult, Bool.true_and, Bool.false_and, Bool.or_false]
  by_cases h : x.1.toNat < e.1.toNat
  · simp [h, show ¬e.1.toNat < x.1.toNat by omega]
  · simp [h, show e.1.toNat < x.1.toNat by omega]

theorem gt_eq {x e : El} (he : x.1 = e.1) : gtE x e = !(BitVec.ult x.2.1 e.2.1 || x.2.1 == e.2.1) := by
  have h3 : (x.1 != e.1) = false := by simp [he]
  have h1 : (x.1 == e.1) = true := by simp [he]
  rw [gtE, h1, h3]
  simp only [BitVec.ult, Bool.true_and, Bool.false_and, Bool.false_or]
  by_cases h : x.2.1.toNat < e.2.1.toNat
  · simp [h, show ¬e.2.1.toNat < x.2.1.toNat by omega]
  · by_cases h' : x.2.1.toNat = e.2.1.toNat
    · simp [BitVec.eq_of_toNat_eq h']
    · have hne : x.2.1 ≠ e.2.1 := fun e' => h' (congrArg BitVec.toNat e')
      simp [h, hne, show e.2.1.toNat < x.2.1.toNat by omega]

theorem m24 {j : Nat} (h1 : 1 ≤ j) (h : 24 * j < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (BitVec.ofNat 64 (24 * j)) =
      BitVec.ofNat 64 (24 * (j - 1)) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 18446744073709551592 + 24 * (j' + 1) = 24 * (j' + 1 - 1) + 2 ^ 64
    by omega_only [], Nat.add_mod_right]

section
variable [AllocModel] [XHostV]

/-- The insertion's environment: the frame, entries `j - 1` and `j`. -/
abbrev E64 (m : MachineData) (ob : BitVec 64) (j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 160), (ob + BitVec.ofNat 64 (24 * (j - 1)), 48)] (fun _ => 0) 0

theorem e64 {k : Nat} {m : MachineData} {ob : BitVec 64} {i j : Nat} {st : MachineState}
    (hA : At64 k m ob i j st) : (ob + BitVec.ofNat 64 (24 * (j - 1))).toNat = ob.toNat + 24 * (j - 1) ∧
      ob.toNat + 24 * nOf m ≤ 2 ^ 64 ∧ 24 * (j - 1) + 48 ≤ 24 * nOf m ∧ nOf m ≠ 0 ∧
      Fresh m.dmem st.data.dmem ob (24 * nOf m) := by
  have hn : nOf m ≠ 0 := by have := hA.lt; omega
  obtain ⟨-, hF, -, -⟩ := hA.mem.blk.nz hn
  have on := hF.1
  have hi := hA.lt
  have hj := hA.ji
  have hj1 := hA.j1
  unfold NoWrap at on
  exact ⟨toNat_add_ofNat _ _ (by omega_only [on, hi, hj, hj1]), on, by omega_only [hi, hj, hj1], hn, hF⟩

theorem wf64 {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i j : Nat} {st : MachineState}
    (hA : At64 k m ob i j st) : (E64 m ob j st.data).WF := by
  obtain ⟨ej, on, hb, hn, hF⟩ := e64 hA
  have fo := ob_apart h hF hn
  have fn := h.frame.2.1
  unfold Apart at fo
  unfold NoWrap at fn
  have m1 : Mapped st.data.dmem (ob + BitVec.ofNat 64 (24 * (j - 1))) 48 := hF.2.2.1.shift hb
  have n1 : NoWrap (ob + BitVec.ofNat 64 (24 * (j - 1))) 48 := by unfold NoWrap; rw [ej]; omega_only [on, hb]
  env_with [⟨h.frame.1.of_kept hA.mem.cf.kept, h.frame.2.1⟩, ⟨m1, n1⟩] [ej, on, hb, fo, fn]

theorem match64 {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i j : Nat} {st : MachineState}
    (hA : At64 k m ob i j st) : Match (E64 m ob j st.data) S64 st.data := by
  have hj1 := hA.j1
  have h0 : Match (E64 m ob j st.data) (init [160, 48] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hb : (E64 m ob j st.data).base 1 = ob + BitVec.ofNat 64 (24 * (j - 1)) := Env.base_eq rfl
  have hj : ob + BitVec.ofNat 64 (24 * j) = ob + BitVec.ofNat 64 (24 * (j - 1)) + BitVec.ofInt 64 24 := by
    rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 24 * (j - 1) + 24 = 24 * j by omega]
  refine ((h0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)).withAlias ?_).withAlias ?_
  · show BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .rcx) = _
    rw [hb, hA.rax, hA.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact hj
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592)
      (BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .rcx)) = _
    rw [hb, hA.rax, hA.rcx, show BitVec.ofInt 64 0 = 0 from rfl]
    refine Eq.trans ?_ (BitVec.add_zero _).symm
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg (ob + ·)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 24 * j + 18446744073709551592 = 24 * (j - 1) + 2 ^ 64 by
      omega_only [hj1], Nat.add_mod_right]

/-- The entries the insertion reads: entry `j - 1` of the sorted prefix, then member `i`'s. -/
theorem ld64 {k : Nat} {m : MachineData} (h : Pre m) {ob : BitVec 64} {i j : Nat} {st : MachineState}
    (hA : At64 k m ob i j st) :
    (E64 m ob j st.data).load 1 0 8 = (srt (elOf m) i (j - 1)).1 ∧
    (E64 m ob j st.data).load 1 8 8 = (srt (elOf m) i (j - 1)).2.1 ∧
    (E64 m ob j st.data).load 1 16 8 = (srt (elOf m) i (j - 1)).2.2 ∧
    (E64 m ob j st.data).load 1 24 8 = (elOf m i).1 ∧ (E64 m ob j st.data).load 1 32 8 = (elOf m i).2.1 ∧
    (E64 m ob j st.data).load 1 40 8 = (elOf m i).2.2 := by
  have hwf := wf64 h hA
  have hj1 := hA.j1
  have hji := hA.ji
  have hl : ∀ o, o + 8 ≤ 48 →
      (E64 m ob j st.data).load 1 o 8 = word st.data.dmem (ob + BitVec.ofNat 64 (24 * (j - 1) + o)) :=
    fun o ho => by rw [load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨a0, a8, a16⟩ := hA.srtd (j - 1) (by omega)
  obtain ⟨b0, b8, b16⟩ := hA.srtd j (by omega)
  rw [insAt_lt _ (by omega)] at a0 a8 a16
  rw [insAt_eq] at b0 b8 b16
  have e : ∀ o, 24 * (j - 1) + (24 + o) = 24 * j + o := fun o => by omega
  refine ⟨(hl 0 (by decide)).trans a0, (hl 8 (by decide)).trans a8, (hl 16 (by decide)).trans a16,
    (hl 24 (by decide)).trans ?_, (hl 32 (by decide)).trans ?_, (hl 40 (by decide)).trans ?_⟩
  · rw [e 0]; exact b0
  · rw [e 8]; exact b8
  · rw [e 16]; exact b16

end

end

end X86.Pilot.GrpOrd
