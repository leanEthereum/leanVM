module

public import X86.Pilot.FvPG0Entry

/-!
# `leanvm_fv_prove`'s guest: the header's kit

The model's header (`hdW`, `g0_none`, `ops0_run`, `opsAll0_run`, `nOp_eq`), the walk's conditions (`alZ`, `cntZ`),
`body29` (`Body` through a write of the frame's `[32, 504)` after `A29`), `hd_facts` (`hdOk` split).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPG0Walks

@[expose] public section

/-! ## The model -/

/-- The header's three words. -/
def hdW (g : List UInt8) : List Nat := (chunks 4 3 (g.take (4 * 3))).map Nat.ofBytes

theorem g0_none {g : List UInt8} (h : g.length < 12) : compiledOf g = none := by
  have hw := words_none (n := 3) (g := g) (by omega)
  unfold compiledOf programR
  rw [StateT.run_bind, hw]
  rfl

theorem ops0_run {g : List UInt8} (h : 12 ≤ g.length) : (opsPre 0).run g = some ((hdW g, []), g.drop 12) := by
  unfold opsPre
  exact FvPHd.run_bind.mpr ⟨_, _, words_run (n := 3) h,
    FvPHd.run_bind.mpr ⟨[], _, FvPHd.run_pure.mpr ⟨rfl, rfl⟩, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩⟩

theorem opsAll0_run {g : List UInt8} (h : 12 ≤ g.length) (h0 : (hdW g).getD 1 0 = 0) :
    opsAll.run g = some ((hdW g, []), g.drop 12) := by
  unfold opsAll
  refine FvPHd.run_bind.mpr ⟨_, _, words_run (n := 3) h, ?_⟩
  show (do return (hdW g, ← loopR opR ((hdW g).getD 1 0) [])).run _ = _
  rw [h0]
  exact FvPHd.run_bind.mpr ⟨[], _, FvPHd.run_pure.mpr ⟨rfl, rfl⟩, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩

theorem nOp_eq {m : MachineData} (h : 12 ≤ gN m) : nOp m = (hdW (guestOf m)).getD 1 0 := by
  unfold nOp
  rw [words_run (n := 3) (by rw [guest_len]; exact h)]
  rfl

theorem hd_get {g : List UInt8} (h : 12 ≤ g.length) {j : Nat} (hj : j < 3) :
    (hdW g).getD j 0 = Nat.ofBytes ((List.range 4).map fun t => g.getD (4 * j + t) 0) :=
  words_get (n := 3) h hj

theorem hd_lt {g : List UInt8} (j : Nat) : (hdW g).getD j 0 < 2 ^ 32 := by
  unfold hdW
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (chunks 4 3 (g.take (4 * 3)))[j]? with
  | none => simp
  | some c =>
    have hc := FvPHd.chunks_le 3 _ c (List.mem_of_getElem? h)
    have := natOfBytes_lt c
    simp only [Option.map_some, Option.getD_some]
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## The conditions -/

theorem alZ [Labels] (env : Sym.Env) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
      (low .W8 (env.regs .rax) == 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, ext, low]

theorem cntZ [Labels] (env : Sym.Env) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 1940 4) (.load 0 1940 4)) (.lit 0)).eval env =
      (env.load 0 1940 4 == 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, ext, low]

/-- `hdOk` split. -/
theorem hd_facts {S : SState} (h : hdOk S = true) : S.reg .rsp = some (Sym.ptr 0 16) ∧ S.regions = [19680] ∧
    writesWithin S [(0, 48, 520)] = true ∧ loadSym S.mem 0 48 8 = .load 0 1940 4 ∧
    loadSym S.mem 0 64 8 = .load 0 64 8 ∧
    loadSym S.mem 0 104 8 = .reg .r15 ∧ loadSym S.mem 0 120 4 = .load 0 1944 4 ∧
    loadSym S.mem 0 128 4 = .load 0 1936 4 ∧ loadSym S.mem 0 272 8 = .reg .rbx ∧
    loadSym S.mem 0 280 8 = .reg .r14 ∧ loadSym S.mem 0 496 8 = .lit 0 ∧ loadSym S.mem 0 504 8 = .lit 8 ∧
    loadSym S.mem 0 512 8 = .lit 0 := by
  simp only [hdOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, d'⟩, e⟩, f⟩, g⟩, i⟩, j⟩, l⟩, n⟩, o⟩ := h
  exact ⟨a, b, c, d, d', e, f, g, i, j, l, n, o⟩

section
variable [XHostV] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **`Body` after `A29`** through a write of the frame's `[32, 504)`. -/
theorem body29 (hpre : Pre K Kn M m) {st st3 : MachineState} (hA : A29 k K m st)
    (hs3 : SameOutside st.data.dmem st3.data.dmem (InRange (fa m 32) 472)) (hsp : rspOf st3.data = G m)
    (hdf : st3.data.df = st.data.df) (hk : Kept st.data.dmem st3.data.dmem) : Body K m st3 := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have h8 := FvPNode.g8_nat hpre
  have f32 := FvPNode.fa_nat hpre (o := 32) (by omega)
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [toNat_below (by omega)]
  refine ⟨hsp, hA.saves.keep hs3 fun p hp j hj h => ?_, hdf.trans hA.df, (hA.fr.trans hs3).mono fun q hq => ?_,
    hA.kept.trans hk⟩
  · have hp' : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    rw [← add_ofNat_add, inRange_iff (by rw [f32]; omega), f32, toNat_add_ofNat _ _ (by rw [hsa]; omega), hsa] at h
    omega
  · refine .inl ⟨(W K m, stack + K), by simp [wrL], ?_⟩
    dsimp only
    rw [inRange_iff (by rw [n4]; omega), n4]
    rcases hq with h | h
    · rw [inRange_iff (by rw [h8]; omega), h8] at h; omega
    · rw [inRange_iff (by rw [f32]; omega), f32] at h; omega

end

end

end X86.Pilot.FvPG
