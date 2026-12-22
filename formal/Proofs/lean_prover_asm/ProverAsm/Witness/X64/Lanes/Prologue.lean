module

public import ProverAsm.Witness.X64.Lanes.Call

/-!
# The `lanes` closure's prologue on the machine

From the closure's entry, the prologue pushes RBP and the callee-saved registers, aligns RSP down to
32 bytes (`andq $-32`) and reserves the 1248-byte frame, spills the arguments, zeroes the frame's
bytes `[96, 608)`, stores `∓200·mm` and `25·mm` and loads YMM9: the walk `wP`, from the template
`pT`, whose two aliases name RSP after `andq` and after `subq` (`andS`, `subS`) as the frame's
end and base.

- `pEnv`: the walk's environment at the entry: region 0 the frame `Call.F`, region 1 the pushes and
  the return address, region 2 `.LCPI214_5`;
- `prologue_spec`: the machine reaches the lane loop's head with `Call.LaneInv c 0`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)

@[expose] public section

section
variable [Kraken.Labels]

/-- `.LCPI214_5`'s address. -/
def lbl5 : BitVec 64 := (Kraken.label! ".LCPI214_5").toBitVec

/-- The prologue's regions: the frame, the pushes and the return address, `.LCPI214_5`. -/
def pRegions (c : Call) : List (BitVec 64 × Nat) :=
  [(c.F, 1248), (c.rsp0 - 48#64, 56), (lbl5, 2)]

/-- The prologue's ghosts: the arguments RDI, RSI, RDX, RCX and ZMM0's lanes. -/
def pVars (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 80 then m.regs.get64 .rdi else if j = 81 then m.regs.get64 .rsi
  else if j = 82 then m.regs.get64 .rdx else if j = 83 then m.regs.get64 .rcx
  else if 90 ≤ j then lane64 (m.zmms.get512 .mm0) (j - 90) else 0

/-- The prologue's environment at the entry. -/
def pEnv (c : Call) : Env := pT.env c.m0 (pRegions c) (pVars c.m0)

end

end

public section

/-- An address `b` bytes above `x - a`. -/
theorem sub_add_ofNat {x : BitVec 64} {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (a := a - b) (by omega)]
  omega

/-- YMM9's lanes as a leaf with the mask says them. -/
theorem ymm9_of_vregs [Kraken.Labels] {env : Env} {x : BitVec 512}
    (hv : ∀ j, 64 * j < 512 → lane64 x j = (vlaneAt mask8Lanes j).eval env) :
    ∀ j, 64 * j < 512 → lane64 x j = if j < 4 then BitVec.ofNat 64 mask8 else 0 := by
  intro j hj
  rw [hv j hj]
  rcases j with _ | _ | _ | _ | j
  all_goals first
    | (simp [mask8Lanes, vlaneAt, Sym.eval]; done)
    | (rw [ite_eq_right (by omega)]; rfl)

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

theorem toNat_push : (c.rsp0 - 48#64).toNat = c.rsp0.toNat - 48 := by
  have := h.rsp0_ge; have : c.S = c.S' + 1328 := rfl
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := c.rsp0.isLt; omega

/-- `.LCPI214_5`'s bytes. -/
theorem table5 : BytesAt c.m0.dmem (lbl5) [255, 0] ∧ NoWrap (lbl5) 2 := by
  have := h.tables (".LCPI214_5", [255, 0], 2) (by simp [lanesTables])
  exact ⟨this.1, this.2.1⟩

theorem table5_apart {a : BitVec 64} {n : Nat} (h1 : c.rsp0.toNat - c.S ≤ a.toNat)
    (h2 : a.toNat + n ≤ c.rsp0.toNat + 8) (hn : 0 < n) : Apart a n (lbl5) 2 :=
  h.apart_table h1 h2 hn (t := (".LCPI214_5", [255, 0], 2)) (by simp [lanesTables])

set_option maxRecDepth 4000 in
/-- **The prologue's environment is well formed.** -/
theorem pEnv_wf : (pEnv c).WFRo := by
  obtain ⟨hF0, hF1, hF2⟩ := h.F_facts
  have hS := h.rsp0_ge
  have ht := h.rsp0_top
  have hP := h.toNat_push
  have hSdef : c.S = c.S' + 1328 := rfl
  obtain ⟨hb5, hn5⟩ := h.table5
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [pRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨h.mapped_stack (a := c.F) (k := 1248) (by omega) (by omega),
        show c.F.toNat + 1248 ≤ 2 ^ 64 by omega⟩
    · exact ⟨h.mapped_stack (a := c.rsp0 - 48#64) (k := 56) (by omega) (by omega),
        show (c.rsp0 - 48#64).toNat + 56 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ by rw [hb5 i hi]; rfl, hn5⟩
  · have hr : r = 0 ∨ r = 1 := by
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [pRegions, List.length_cons, List.length_nil] at hlt
      have : r ≠ 2 := fun h2 ↦ hro (by subst h2; decide)
      omega
    have h5 : ∀ a n, c.rsp0.toNat - c.S ≤ a.toNat → a.toNat + n ≤ c.rsp0.toNat + 8 → 0 < n →
        Apart a n (lbl5) 2 := fun a n h1 h2 h3 ↦ h.table5_apart h1 h2 h3
    rcases hr with rfl | rfl <;> rcases r' with _ | _ | _ | r' <;>
      simp only [pRegions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb hb' <;>
      (try obtain ⟨rfl, rfl⟩ := hb) <;> (try obtain ⟨rfl, rfl⟩ := hb')
    · exact absurd rfl hne
    · unfold Apart; omega
    · exact h5 _ _ (by omega) (by omega) (by decide)
    · unfold Apart; omega
    · exact absurd rfl hne
    · exact h5 _ _ (by omega) (by omega) (by decide)

/-- **The template describes the entry.** -/
theorem pEnv_match : Match (pEnv c) pT.S c.m0 := by
  obtain ⟨hF0, hF1, hF2⟩ := h.F_facts
  have hS := h.rsp0_ge
  have hP := h.toNat_push
  obtain ⟨hb5, -⟩ := h.table5
  have hX : (c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32 = c.F + 1248#64 := by
    show _ = ((c.rsp0 - 48#64) &&& BitVec.ofNat 64 M32) - 1248#64 + 1248#64
    rw [BitVec.sub_add_cancel]
  refine Tpl.match_of (by simp [RegionsOk, pRegions, pT]) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun wr hw i hi ↦ ?_) (fun p hp ↦ ?_)
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show c.rsp0 = (c.rsp0 - 48#64) + BitVec.ofInt 64 48
      rw [BitVec.ofInt_ofNat, BitVec.sub_add_cancel]
    all_goals rfl
  · simp only [pT, List.mem_singleton] at hp
    subst hp
    rfl
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show c.F.toNat % 16 = 0
      omega
    · exact align_bound (r := 0) (k := 5) (by decide) hF0
  · simp only [pT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show andS.eval (pEnv c) = c.F + BitVec.ofInt 64 1248
      simp only [andS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show (c.rsp0 - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32 = _
      rw [BitVec.ofInt_ofNat, BitVec.ofInt_ofNat, BitVec.add_zero, hX]
    · show subS.eval (pEnv c) = c.F + BitVec.ofInt 64 0
      simp only [subS, andS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((c.rsp0 - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 1248 = _
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.add_zero]
      rfl
  · simp only [pT, List.mem_singleton] at hw
    subst hw
    show c.m0.dmem.get? (lbl5 + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add, hb5 i (by simpa using hi)]
    have hi2 : i < 2 := hi
    rcases i with _ | _ | i
    · show some (([255, 0] : List UInt8)[0]) = some (byteOf (BitVec.ofNat 64 255) 0)
      rfl
    · show some (([255, 0] : List UInt8)[1]) = some (byteOf (BitVec.ofNat 64 255) 1)
      rfl
    · omega
  · simp only [pT, List.mem_singleton] at hp
    subst hp
    intro j hj
    have hj8 : j < 8 := by
      have : 64 * j < 512 := hj
      omega
    show lane64 (c.m0.zmms.get512 .mm0) j =
      (vlaneAt ((List.range 8).map fun j ↦ Sym.var (90 + j)) j).eval (pEnv c)
    rw [show vlaneAt ((List.range 8).map fun j ↦ Sym.var (90 + j)) j = .var (90 + j) by
      unfold vlaneAt; simp [hj8]]
    show _ = pVars c.m0 (90 + j)
    unfold pVars
    simp only [show ¬ 90 + j = 80 by omega, show ¬ 90 + j = 81 by omega, show ¬ 90 + j = 82 by omega,
      show ¬ 90 + j = 83 by omega, show 90 ≤ 90 + j by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- RDX at the entry, `mm`. -/
theorem rdx_eq : c.m0.regs.get64 .rdx = BitVec.ofNat 64 c.mm := by
  apply BitVec.eq_of_toNat_eq
  rw [h.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← h.rdx]; exact BitVec.isLt _)]

theorem mm_lt : c.mm < 2 ^ 64 := by rw [← h.rdx]; exact BitVec.isLt _

theorem pEnv_x : (pEnv c).vars 82 = BitVec.ofNat 64 c.mm := h.rdx_eq

omit h in
/-- A word the prologue writes in its pushes. -/
theorem prologue_push {d : MachineData} (hm : Match (pEnv c) wP.S0 d) {o a : Nat} {r : Reg64}
    (ho : o + a = 48) (ha : 8 ≤ a) (hw : ∀ i < 8, findWrite 1 (o + i) wP.S0.mem = some (.reg r, i)) :
    WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 (c.m0.regs.get64 r).toNat := by
  have := wordAt_of_byteOf (hm.bytesAt_write (r := 1) (b := c.rsp0 - 48#64) (sz := 56) rfl
    (by omega) hw)
  rwa [sub_add_ofNat (by omega) (by decide), show 48 - o = a by omega] at this

omit h in
/-- A word the prologue writes in the frame. -/
theorem prologue_frame {d : MachineData} (hm : Match (pEnv c) wP.S0 d) {o : Nat} {v : Sym}
    (ho : o + 8 ≤ 1248) (hw : ∀ i < 8, findWrite 0 (o + i) wP.S0.mem = some (v, i)) :
    WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 (v.eval (pEnv c)).toNat :=
  wordAt_of_byteOf (hm.bytesAt_write (r := 0) (b := c.F) (sz := 1248) rfl ho hw)

omit h in
/-- The pushes after the prologue. -/
theorem prologue_pushes {d : MachineData} (hm : Match (pEnv c) wP.S0 d) :
    WordAt d.dmem (c.rsp0 - 48#64) 8 (c.m0.regs.get64 .rbx).toNat ∧
    WordAt d.dmem (c.rsp0 - 40#64) 8 (c.m0.regs.get64 .r12).toNat ∧
    WordAt d.dmem (c.rsp0 - 32#64) 8 (c.m0.regs.get64 .r13).toNat ∧
    WordAt d.dmem (c.rsp0 - 24#64) 8 (c.m0.regs.get64 .r14).toNat ∧
    WordAt d.dmem (c.rsp0 - 16#64) 8 (c.m0.regs.get64 .r15).toNat ∧
    WordAt d.dmem (c.rsp0 - 8#64) 8 (c.m0.regs.get64 .rbp).toNat := by
  obtain ⟨p0, p8, p16, p24, p32, p40⟩ := wP_pushes
  exact ⟨prologue_push (a := 48) hm rfl (by decide) p0, prologue_push (a := 40) hm rfl (by decide) p8,
    prologue_push (a := 32) hm rfl (by decide) p16, prologue_push (a := 24) hm rfl (by decide) p24,
    prologue_push (a := 16) hm rfl (by decide) p32, prologue_push (a := 8) hm rfl (by decide) p40⟩

/-- The frame's words after the prologue. -/
theorem prologue_words {d : MachineData} (hm : Match (pEnv c) wP.S0 d) :
    WordAt d.dmem (c.F + 32#64) 8 (BitVec.ofNat 64 (25 * c.mm)).toNat ∧
    WordAt d.dmem (c.F + 48#64) 8 c.cp.toNat ∧ WordAt d.dmem (c.F + 56#64) 8 c.gp.toNat ∧
    WordAt d.dmem (c.F + 64#64) 8 c.st.toNat ∧ c.LaneWords 0 d := by
  have hmm := h.mm_lt
  obtain ⟨w8, w16, w32, w48, w56, w64⟩ := wP_frame
  have e16 : (Sym.bin .mul .W64 (.var 82) (.lit 200)).eval (pEnv c) = BitVec.ofNat 64 (8 * c.s 0) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h.pEnv_x]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Call.s, Width.bits, Nat.reducePow, Nat.reduceMod]
    omega
  have e8 : (Sym.bin .mul .W64 (.var 82) (.lit 18446744073709551416)).eval (pEnv c) =
      -BitVec.ofNat 64 (8 * c.s 0) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h.pEnv_x]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_neg, Call.s, Width.bits,
      Nat.reducePow, Nat.reduceMod]
    omega
  have e32 : mm25S.eval (pEnv c) = BitVec.ofNat 64 (25 * c.mm) := by
    simp only [mm25S, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h.pEnv_x]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow,
      Nat.reduceMod]
    omega
  have f32 := prologue_frame hm (by decide) w32
  have f48 := prologue_frame hm (by decide) w48
  have f56 := prologue_frame hm (by decide) w56
  have f64 := prologue_frame hm (by decide) w64
  have f8 := prologue_frame hm (by decide) w8
  have f16 := prologue_frame hm (by decide) w16
  rw [e32] at f32
  rw [e8] at f8
  rw [e16] at f16
  rw [show (Sym.var 80).eval (pEnv c) = c.cp from h.rdi] at f48
  rw [show (Sym.var 81).eval (pEnv c) = c.gp from h.rsi] at f56
  rw [show (Sym.var 83).eval (pEnv c) = c.st from h.rcx] at f64
  exact ⟨f32, f48, f56, f64, f8, f16⟩

/-- Memory after the prologue: the entry's outside the frame and the pushes. -/
theorem prologue_same {d : MachineData} (hm : Match (pEnv c) wP.S0 d) :
    SameOutside c.m0.dmem d.dmem c.Changes := by
  obtain ⟨hF0, hF1, hF2⟩ := h.F_facts
  have hS := h.rsp0_ge
  have hSdef : c.S = c.S' + 1328 := rfl
  have hP := h.toNat_push
  refine (hm.sameOutside_within h.pEnv_wf wP_regs.2.2.2.2).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp only [pEnv, Tpl.env, Env.ofMachine, pRegions, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact h.changes_of (by simp only at h1; omega) (by simp only at h2; omega)
  · simp only [pEnv, Tpl.env, Env.ofMachine, pRegions, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact h.changes_of (by simp only at h1; omega) (by simp only at h2; omega)

omit h in
theorem prologue_rsp {d : MachineData} (hm : Match (pEnv c) wP.S0 d) : rspOf d = c.F := by
  rw [rspOf, hm.regs _ _ wP_regs.2.1]
  simp only [subS, andS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  show ((c.rsp0 - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 1248 = _
  rw [BitVec.ofInt_ofNat, BitVec.add_zero]
  rfl

omit h in
theorem prologue_rbp {d : MachineData} (hm : Match (pEnv c) wP.S0 d) :
    d.regs.get64 .rbp = c.rsp0 - 8#64 := by
  rw [hm.regs _ _ wP_regs.2.2.1]
  show c.rsp0 - 48#64 + BitVec.ofInt 64 40 = _
  rw [BitVec.ofInt_ofNat]
  exact sub_add_ofNat (by decide) (by decide)

/-- **The prologue's leaf**: the lane loop's head for lane `0`. -/
theorem prologue_leaf {d : MachineData} (hm : Match (pEnv c) wP.S0 d) : c.LaneInv 0 d := by
  obtain ⟨p0, p8, p16, p24, p32, p40⟩ := prologue_pushes hm
  obtain ⟨f32, f48, f56, f64, hw⟩ := h.prologue_words hm
  have hv := hm.vregs .mm9 _ wP_regs.2.2.2.1
  refine ⟨⟨prologue_rsp hm, prologue_rbp hm, p0, p8, p16, p24, p32, p40, ymm9_of_vregs hv, f32, f48,
    f56, f64, h.prologue_same hm, hm.kept_ro h.pEnv_wf, hm.df.trans h.df⟩, hw, by decide, ?_,
    fun l' hl' ↦ absurd hl' (Nat.not_lt_zero _)⟩
  rw [hm.regs _ _ wP_regs.1]
  rfl

end Call.Ok

section
variable [Host] {c : Call}

/-- **The prologue**: from the closure's entry, the machine reaches the lane loop's head for lane
`0`. -/
theorem prologue_spec {k : Nat} (hp : Placed code k) (h : c.Ok) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + laneAt) ∧ c.LaneInv 0 st.data)
      ⟨c.m0, Host.addrOf (k + 0)⟩ :=
  walk_then hp wP h.pEnv_wf ⟨trivial, trivial⟩ rfl h.pEnv_match ⟨fun _ hl ↦
    .done _ ⟨hl.2.2, h.prologue_leaf hl.1⟩, trivial⟩

end

end

end ProverAsm.Witness.X64.Lanes
