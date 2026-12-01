module

public import X86.Pilot.GrpOrdOuter

/-!
# `child::group_order`: the next member

From 88 (`At88 i`): `groups` counts member `i`'s `starts`, then the sort's head at `i + 1` or, past the last member,
103 (`adv`).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

theorem ofNat_add64 (a b : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

theorem step24 (s : BitVec 64) (i : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (s + BitVec.ofNat 64 (24 * i)) =
    s + BitVec.ofNat 64 (24 * (i + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 24 = 24 * (i + 1) by omega]

theorem add_inj64 (s : BitVec 64) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : s + BitVec.ofNat 64 a = s + BitVec.ofNat 64 b) : a = b :=
  ofNat_inj64 ha hb (by simpa using h)

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem MemS.congr {m : MachineData} {ob : BitVec 64} {d d' : MachineData} (h : MemS m ob d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : MemS m ob d' := by
  obtain ⟨⟨z, nz⟩, f, ⟨cw, cd, ck⟩, v⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, hdf.trans cd, ?_⟩, ?_⟩ <;> rw [hd] <;> assumption

/-- **The next member**: the sort's head at `i + 1`, or 103 past the last member. -/
theorem adv {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {ob : BitVec 64} {i : Nat}
    {st : MachineState} (hA : At88 k m ob i st) :
    Eventually (stepX) (fun st' => At33 k m ob (i + 1) st' ∨ At103 k m ob st') st := by
  have hi := hA.lt
  have hn24 := h.n24
  have hk := hA.mem.cf.kept
  let E := EF m st.data 0
  have hwf : E.WF := wf_F h hk 0
  have h0 : Match E (init [160] [(.rsp, .ptr 0 16)]) st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SB st.data := h0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)
  ok_split w88_ok with hsp h8 h11 h12 h13 h14 hks hmem hr
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨kax, kdi, k9, k10⟩ := hks
  have hc : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .r14)) (.reg .r10)).eval E = b →
      (b = true ↔ i + 1 = nOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [show E.regs .r14 = _ from hA.r14, show E.regs .r10 = _ from hA.r10, step24] at hb
    rw [← hb, beq_iff_eq]
    constructor
    · intro e
      have := add_inj64 (sOf m) (by omega_only [hi, hn24]) (by omega_only [hn24]) e
      omega
    · intro e
      rw [show 24 * (i + 1) = 24 * nOf m by rw [e]]
  have post : ∀ st1 : MachineState, Match E w88.S0 st1.data →
      st1.data.dmem = st.data.dmem ∧ MemS m ob st1.data ∧
        reg st1.data .r8 = BitVec.ofNat 64 (grp m (i + 1)) := by
    intro st1 hm1
    have hd := Match.dmem_eq hm1 hwf hmem
    refine ⟨hd, hA.mem.congr hd hm1.df, (hm1.regs _ _ h8).trans ?_⟩
    show BinOp.apply .add .W64 (E.load 0 24 8) (reg st.data .r8) = _
    rw [load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide), hA.e24, hA.r8, ofNat_add64, Nat.add_comm]
    rfl
  refine walk_then hp w88 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have e := (hc _ hc1.1).mp rfl
    obtain ⟨hd, hM, h8'⟩ := post st1 hm1
    refine ⟨hpc1, (hm1.regs _ _ hsp).trans (eval_ptr rfl 16), h8'.trans (by unfold gN; rw [e]),
      (hm1.regs _ _ k9).trans (hA.r9.trans (by rw [e])), by rw [hd, hA.len, e], hM, ?_⟩
    rw [hd]
    unfold ord
    rw [← e]
    exact hA.srtd
  · have e : i + 1 ≠ nOf m := fun e => absurd ((hc _ hc1.1).mpr e) (by decide)
    obtain ⟨hd, hM, h8'⟩ := post st1 hm1
    refine ⟨hpc1, by omega, (hm1.regs _ _ hsp).trans (eval_ptr rfl 16), (hm1.regs _ _ kax).trans hA.rax,
      (hm1.regs _ _ kdi).trans hA.rdi, h8', (hm1.regs _ _ k9).trans hA.r9, (hm1.regs _ _ k10).trans hA.r10,
      (hm1.regs _ _ h11).trans ?_, (hm1.regs _ _ h12).trans ?_, (hm1.regs _ _ h13).trans ?_,
      (hm1.regs _ _ h14).trans ?_, by rw [hd]; exact hA.e88, by rw [hd]; exact hA.len, hM, by rw [hd]; exact hA.srtd⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .r11) = _
      rw [hA.r11, ofNat_add64]
      congr 1
      omega
    · show BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = _
      rw [hA.r12, ofNat_add64]
    · show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = _
      rw [hA.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 i - 1 + 1 = BitVec.ofNat 64 (i + 1) - 1
      rw [BitVec.sub_add_cancel, BitVec.ofNat_add, show BitVec.ofNat 64 1 = (1 : BitVec 64) from rfl,
        BitVec.add_sub_cancel]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .r14) = _
      rw [hA.r14, step24]

end

end

end X86.Pilot.GrpOrd
