module

public import X86.Pilot.GetOrInsertZLoop

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash loop, its head

`wR` from the head (65): after the last old slot, `RC n` at 93; else `RC i` at 68, before the old slot's read.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

/-- The rehash loop's end test `rcx == r14`, both multiples of 24. -/
theorem eq_test [Labels] {E : Env} {a b : Nat} (ha : E.regs .rcx = BitVec.ofNat 64 (24 * a))
    (hb : E.regs .r14 = BitVec.ofNat 64 (24 * b)) (h1 : 24 * a < 2 ^ 64) (h2 : 24 * b < 2 ^ 64) {c : Bool}
    (h : (SBool.cmp .eq .W64 (.reg .rcx) (.reg .r14)).eval E = c) : (c = true ↔ a = b) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, ha, hb] at h
  subst h
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2]
  omega

section
variable [AllocModel]

/-- `RC` at a machine with the same memory, DF and live registers. -/
theorem RC.keep {m : MachineData} {Q : BitVec 64} {i : Nat} {d d' : MachineData} (h : RC m Q i d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hr : ∀ q ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .r14], reg d' q = reg d q) (hsp : rspOf d' = rspOf d) :
    RC m Q i d' := by
  obtain ⟨gr, le, r14, rcx, rdi, rsi, rbx, rsp, cf, w20, w24, w32, w40, w48, w56, w64, h0, h8, h16, h24, p0, fresh,
    adds, tags, tbl, frame⟩ := h
  rw [← hd] at w20 w24 w32 w40 w48 w56 w64 h0 h8 h16 h24 tags tbl
  refine ⟨gr, le, (hr .r14 (by simp)).trans r14, (hr .rcx (by simp)).trans rcx, (hr .rdi (by simp)).trans rdi,
    (hr .rsi (by simp)).trans rsi, (hr .rbx (by simp)).trans rbx, hsp.trans rsp,
    ⟨fun p hp => hd ▸ cf.words p hp, hdf.trans cf.df, hd ▸ cf.kept⟩, w20, w24, w32, w40, w48, w56, w64, h0, h8,
    h16, h24, p0, hd ▸ fresh, hd ▸ adds, tags, tbl, hd ▸ frame⟩

variable [XHostV]

/-- The rehash's frame environment. -/
abbrev ER (m : MachineData) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(G m, 176)] (fun _ => 0) ret

omit [XHostV] in
theorem ER_wf {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (ER m d ret).WF := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have m0 := (stk hpre hk (b := G m) (n := 176) (by omega) (by omega)).1
  env_auto

theorem ER_match {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m + BitVec.ofNat 64 16)
    {ret : BitVec 64} : Match (ER m d ret) SR d := by
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gal := g.al
  match_auto using [SR] [hsp]

/-- **The head**: after the last old slot `RC n` at 93; else `RC i` at 68, `i < n`. -/
theorem rHead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat}
    {st : MachineState} (hR : RC m Q i st.data) (hpc : st.pc = Host.addrOf (k + 65)) :
    Eventually (stepX) (fun st' => (st'.pc = Host.addrOf (k + 93) ∧ RC m Q (nOf m) st'.data) ∨
      (st'.pc = Host.addrOf (k + 68) ∧ i < nOf m ∧ RC m Q i st'.data)) st := by
  have hwf := ER_wf hpre hR.cf.kept (ret := 0)
  have hm := ER_match hpre hR.rsp (ret := 0)
  ok_split wR_ok with a1 a2 a3 a4
  have hle := hR.le
  have hn := hpre.big
  have hnb : (nW m).toNat ≤ magic := hn
  unfold magic at hnb
  have hkeep : ∀ {st' : MachineState}, Match (ER m st.data 0) wR.S0 st'.data → RC m Q i st'.data := fun hm' =>
    hR.keep (Match.dmem_eq hm' hwf a3) hm'.df (fun q hq => reg_all hm' a1 hq)
      ((reg_of hm' a2).trans ((eval_ptr rfl 16).trans hR.rsp.symm))
  have hc_eq : ∀ b : Bool, (SBool.cmp .eq .W64 (.reg .rcx) (.reg .r14)).eval (ER m st.data 0) = b →
      (b = true ↔ i = nOf m) := fun b h =>
    (eq_test (E := ER m st.data 0) hR.rcx hR.r14 (by unfold nOf; omega) (by unfold nOf at hle; omega) h).trans
      eq_comm
  walk_leaves hp wR hwf hpc hm []
  · have h := (hc_eq _ hc.1).mp rfl
    subst h
    exact .done _ (.inl ⟨hpc', hkeep hm'⟩)
  · have h := hc_eq _ hc.1
    simp only [Bool.false_eq_true, false_iff] at h
    exact .done _ (.inr ⟨hpc', by omega, hkeep hm'⟩)

end

end

end X86.Pilot.GetOrInsert
