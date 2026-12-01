module

public import X86.Pilot.GrpOrdAlloc4

/-!
# `child::group_order`: the runs' loop, `g_pow`

`E146`, `wf146`, `match146`: the head's environment (the frame, entry `i`). `gtab`: `g_pow`'s tables as at the entry.
`gPre`: `g_pow`'s precondition at the call. `callG`: the call, back at 156 with `count(group)` (`AtG`).
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

def gpL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"

section
variable [AllocModel] [XHostV]

/-- At 156, back from `g_pow` on entry `i`'s group, which starts a run. -/
structure AtG (k : Nat) (m : MachineData) (ob rb : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 156)
  lt : i < nOf m
  push : ¬(i ≠ 0 ∧ (ord m (i - 1)).2.2 = (ord m i).2.2)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rax : reg st.data .rax = gpv m (ord m i).2.2
  rbx : reg st.data .rbx = ob
  rbp : reg st.data .rbp = rb
  r12 : reg st.data .r12 = BitVec.ofNat 64 (runs (ord m) i).length
  r13 : reg st.data .r13 = (ord m i).2.2
  r14 : reg st.data .r14 = BitVec.ofNat 64 (24 * nOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (24 * i)
  len : word st.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (runs (ord m) i).length
  mem : MemR m ob rb st.data
  srtd : OrdAt st.data.dmem ob (ord m) (nOf m)
  done : RunsAt m st.data.dmem rb (runs (ord m) i).length

/-- The head's environment: the frame, entry `i`. -/
abbrev E146 (k : Nat) (m : MachineData) (ob : BitVec 64) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 160), (ob + BitVec.ofNat 64 (24 * i), 24)] (fun _ => 0) (Host.addrOf (k + 156)).toBitVec

theorem ob146 {k : Nat} {m : MachineData} {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : At146 k m ob rb i st) : nOf m ≠ 0 ∧ Fresh m.dmem st.data.dmem ob (24 * nOf m) ∧
      (ob + BitVec.ofNat 64 (24 * i)).toNat = ob.toNat + 24 * i ∧ ob.toNat + 24 * nOf m ≤ 2 ^ 64 := by
  have hi := hA.lt
  have hn : nOf m ≠ 0 := by omega
  obtain ⟨-, hF, -⟩ := hA.mem.blk.onz hn
  have p := hF.1
  unfold NoWrap at p
  exact ⟨hn, hF, toNat_add_ofNat _ _ (by omega_only [p, hi]), p⟩

theorem wf146 {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : At146 k m ob rb i st) : (E146 k m ob i st.data).WF := by
  obtain ⟨hn, hF, e, p⟩ := ob146 hA
  have hi := hA.lt
  have fo := ob_apart h hF hn
  have fn := h.frame.2.1
  unfold Apart at fo
  unfold NoWrap at fn
  have m1 : Mapped st.data.dmem (ob + BitVec.ofNat 64 (24 * i)) 24 := hF.2.2.1.shift (by omega)
  have n1 : NoWrap (ob + BitVec.ofNat 64 (24 * i)) 24 := by unfold NoWrap; rw [e]; omega_only [p, hi]
  env_with [⟨h.frame.1.of_kept hA.mem.cf.kept, h.frame.2.1⟩, ⟨m1, n1⟩] [e, p, hi, fo, fn]

theorem match146 {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : At146 k m ob rb i st) : Match (E146 k m ob i st.data) S146 st.data := by
  have h0 : Match (E146 k m ob i st.data) (init [160, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlign (by show (B m).toNat % 2 ^ 4 = 0; exact al_F h)).withAlias ?_
  show BinOp.apply .add .W64 (reg st.data .rbx) (reg st.data .r15) = _
  rw [Env.base_eq (show (E146 k m ob i st.data).regions[1]? = some (ob + BitVec.ofNat 64 (24 * i), 24) from rfl),
    show BitVec.ofInt 64 0 = 0 from rfl, hA.rbx, hA.r15]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.add_zero _).symm

theorem grp146 {k : Nat} {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState}
    (hA : At146 k m ob rb i st) : (E146 k m ob i st.data).load 1 16 8 = (ord m i).2.2 := by
  rw [load_eq (r := 1) rfl ((wf146 h hA).mapped 1 _ _ rfl) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hA.srtd i hA.lt).2.2

/-- `g_pow`'s tables as at the entry. -/
theorem gtab {m d : MachineData} (h : Pre m) (hf : SameOutside m.dmem d.dmem (Fr m)) {x : Nat} (hx : x < 65536) :
    GPow.gLo d x = GPow.gLo m x ∧ GPow.gHi d x = GPow.gHi m x := by
  have keep : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → NoWrap a n → Apart a n base size →
      Apart a n (W m) (stack + 272) → ∀ o, o + 8 ≤ n → word d.dmem (a + BitVec.ofNat 64 o) =
        word m.dmem (a + BitVec.ofNat 64 o) := fun hM hN hG hW o ho => word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine hf _ fun hx => ?_
    rcases hx with hx | hx | hx
    · exact not_inRange_of_apart hG hN base_nw (by omega) hx
    · exact not_inRange_of_apart (hW.mono (Nat.le_refl _) (by omega)) hN (h.wNw.mono (by omega)) (by omega) hx
    · have := hM (o + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
  exact ⟨keep h.lMap h.lNw h.lG h.lW (8 * x) (by omega), keep h.hMap h.hNw h.hG h.hW (8 * x) (by omega)⟩

theorem gpow_eq {m d : MachineData} (h : Pre m) (hf : SameOutside m.dmem d.dmem (Fr m)) :
    GPow.gpowM d = gpv m (reg d .rdi) := by
  have e1 : (reg d .rdi).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold GPow.gpowM GPow.aOf GPow.bOf GPow.eOf gpv
  by_cases hz : (reg d .rdi).toNat % 2 ^ 32 / 65536 = 0
  · simp only [hz, ite_true]
    exact (gtab h hf (x := (reg d .rdi).toNat % 2 ^ 32) (by omega)).1
  · simp only [hz, ite_false]
    rw [(gtab h hf (x := (reg d .rdi).toNat % 2 ^ 32 % 65536) (by omega)).1,
      (gtab h hf (x := (reg d .rdi).toNat % 2 ^ 32 / 65536) (by omega)).2]

end

end

end X86.Pilot.GrpOrd
