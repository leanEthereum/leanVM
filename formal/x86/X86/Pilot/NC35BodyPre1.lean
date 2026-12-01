module

public import X86.Pilot.NC35BodyKit
public import X86.Pilot.MallocKit
public import X86.Sym.Div
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the prelude through `from_elem`

From the task head (32): `n_ranges` tested, the division, the range's numbers stored, `from_elem` for `q`
(`patterns.len() * range.len()` zeros), back at 61 (`step32`: `w32`, `div_ok`, `w40`, the call).
-/

namespace X86.Pilot.NC35BodyPre1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit

@[expose] public section

/-! ## The frame's constants as a table -/

def cstT (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, cw m 24), (48, cw m 32), (320, cw m 0), (328, cw m 48), (344, cw m 16), (352, cw m 8), (360, cw m 40)]

theorem cst_ws {m : MachineData} {d : DataMem} (h : Cst m d) : WordsAt d (G m) (cstT m) := by
  intro p hp
  simp only [cstT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.c16
  · exact h.c48
  · exact h.c320
  · exact h.c328
  · exact h.c344
  · exact h.c352
  · exact h.c360

theorem ws_cst {m : MachineData} {d : DataMem} (h : WordsAt d (G m) (cstT m)) : Cst m d :=
  ⟨h (16, cw m 24) (by simp only [cstT, List.mem_cons, true_or]),
    h (48, cw m 32) (by simp only [cstT, List.mem_cons, true_or, or_true]),
    h (320, cw m 0) (by simp only [cstT, List.mem_cons, true_or, or_true]),
    h (328, cw m 48) (by simp only [cstT, List.mem_cons, true_or, or_true]),
    h (344, cw m 16) (by simp only [cstT, List.mem_cons, true_or, or_true]),
    h (352, cw m 8) (by simp only [cstT, List.mem_cons, true_or, or_true]),
    h (360, cw m 40) (by simp only [cstT, List.mem_cons, true_or, or_true])⟩

/-- The words `from_elem` for `q` leaves and those before it: the range (64, 72, 80), the task (336), its sequence
(368), `q` (1112, 1120, 1128). -/
def t61 (m : MachineData) (t : Nat) (qc qp : BitVec 64) : List (Nat × BitVec 64) :=
  [(64, BitVec.ofNat 64 (bS m t)), (72, BitVec.ofNat 64 (bE m t)), (80, BitVec.ofNat 64 (bL m t)),
    (336, BitVec.ofNat 64 t), (368, BitVec.ofNat 64 (seqOf m t)), (1112, qc), (1120, qp),
    (1128, BitVec.ofNat 64 (nq m t))]

section
variable [AllocModel]

/-- `q`'s block: capacity at least `nq`, fresh at `d0` when nonzero, its `2 nq` words zero. -/
structure QH (m : MachineData) (t : Nat) (d0 d : DataMem) (qc qp : BitVec 64) : Prop where
  qcap : nq m t ≤ qc.toNat
  q63 : qc.toNat * 16 < 2 ^ 63
  qb : qc ≠ 0 → NB d0 d qp (16 * qc.toNat)
  qz : ∀ i < 2 * nq m t, word d (qp + BitVec.ofNat 64 (8 * i)) = 0

variable [XHostV]

/-- **Back from `from_elem`** (61). -/
structure A61 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (qc qp : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 61)
  fx : Fx m t d0 st
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1696
  ws : WordsAt st.data.dmem (G m) (t61 m t qc qp)
  qh : QH m t d0 st.data.dmem qc qp

end

/-! ## Helpers -/

section
variable [AllocModel]

/-- The saves and the return address lie at `SA .. SA + 56`. -/
theorem sv_in {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    (SA m).toNat ≤ (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat ∧
      (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat < (SA m).toNat + 56 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega_only [h0, h1, h5, hp1])]; omega_only [h0, h1, h5, hp1,
    hj]), toNat_add_ofNat _ _ (by omega_only [h0, h1, h5, hp1])]
  omega_only [hp1, hj]

/-- The saves and the return address are outside a callee's frame below them, the registry and bytes that are not
data memory. -/
theorem sv_safe {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → q.toNat < (SA m).toNat ∨ InRange base size q ∨ d.get? q = none) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have kG := hpre.kG
  unfold Apart at kG
  intro p hp j hj h
  obtain ⟨i1, i2⟩ := sv_in hpre p hp j hj
  rcases hX _ h with h | h | h
  · omega_only [h, i1]
  · rw [inRange_iff (by have := AllocModel.base_nw; unfold NoWrap at this; omega_only [this])] at h
    omega_only [h, i1, i2, kG, h0, h1]
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hs := hmS (p.1 + j) (by omega_only [hp1, hj])
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, h] at hs
    exact absurd hs (by decide)

/-- **The frame's table through a change** whose bytes are below the frame, past it, or in windows `lim` (offsets from
`G m`) its entries miss (decided). -/
theorem ws_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {tbl : List (Nat × BitVec 64)}
    (h : WordsAt d (G m) tbl) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (lim : List (Nat × Nat))
    (hX : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) (os : List Nat) (hos : tbl.map Prod.fst = os)
    (hd : os.all (fun o => decide (o + 8 ≤ 5888) &&
      lim.all fun w => decide (o + 8 ≤ w.1) || decide (w.2 ≤ o)) = true) : WordsAt d' (G m) tbl := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  refine h.keep hf fun p hp i hi hx => ?_
  have hpd := List.all_eq_true.mp hd p.1 (hos ▸ List.mem_map_of_mem hp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hpd
  have e1 : (G m + BitVec.ofNat 64 p.1).toNat = (G m).toNat + p.1 :=
    toNat_add_ofNat _ _ (by omega_only [hpd.1, h4, h0, h1, h5])
  have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (G m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by omega_only [e1, hpd.1, h4, h0, h1, h5, hi]), e1]
  rcases hX _ hx with ⟨w, hw, a, b⟩ | a | a
  · have := hpd.2 w hw
    rw [e] at a b
    omega_only [this, a, b, hi]
  · rw [e] at a; omega_only [a]
  · rw [e] at a; omega_only [a, hpd.1, hi]

/-- A frame byte: in the stack, so in `W0`. -/
theorem w0_frame {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q : BitVec 64}
    (h : (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat + 56) : W0 m d0 q := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  refine .inl ?_
  rw [inRange_iff (by omega_only [h5])]
  omega_only [h, f1, h0, h1]

/-- `from_elem`'s precondition, called from `G m - 8` with `out` at frame offset `o`. -/
theorem fe_pre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = F m + BitVec.ofNat 64 24) {o : Nat} (ho : o + 24 ≤ 5888)
    (hdi : d.regs.get64 .rdi = G m + BitVec.ofNat 64 o) (hn : 16 * FromElemF128.nOf d ≤ 9223372036854775800)
    (hdf : d.df = false) : FromElemF128.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hr : (rspOf d).toNat = (F m).toNat + 24 := by rw [hsp, f_add hpre (by decide)]
  have hw : (FromElemF128.W d).toNat = (F m).toNat + 24 - (stack + 296) := by
    unfold FromElemF128.W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr]; omega_only [f1]
  have hout : (FromElemF128.outOf d).toNat = (G m).toNat + o := by
    unfold FromElemF128.outOf reg; rw [hdi, toNat_add_ofNat _ _ (by omega_only [g4, g5, g1, ho, g0])]
  have kG := hpre.kG
  have k0 := hpre.kNw
  unfold Apart at kG
  unfold NoWrap at k0
  have hmw : Mapped d.dmem (FromElemF128.W d) (stack + 304) :=
    (mapped_sub hpre.kMap hpre.kNw (by rw [hw]; omega_only [f1]) (by rw [hw]; omega_only [f1, f2, g0, g1])).of_kept hk
  have hmo : Mapped d.dmem (FromElemF128.outOf d) 24 :=
    (mapped_sub hpre.kMap hpre.kNw (by rw [hout]; omega_only [g3, f0]) (by rw [hout]; omega_only [g4, g0, g1, ho]))
      |>.of_kept hk
  refine ⟨by rw [hr]; omega_only [f1], by rw [hr]; omega_only [f0, g2, g3], hmw,
    by unfold NoWrap; rw [hw]; omega_only [f1, f2, g0, g1, g5],
    by unfold Apart; rw [hw]; omega_only [kG, f1, f2, g0, g1],
    hmo, by unfold NoWrap; rw [hout]; omega_only [g4, g0, g1, ho, g5],
    by unfold Apart; rw [hout, hw]; omega_only [f0, f1, g3], by unfold Apart; rw [hout]; omega_only [kG, g3, g4, g0,
      g1, ho], hn, hdf⟩

end

/-! ## Through `from_elem` -/

section
variable [AllocModel] [XHostV]

theorem fx0 {k : Nat} {m : MachineData} {t : Nat} {st : MachineState} (hH : AtH k m t st) :
    Fx m t st.data.dmem st :=
  ⟨hH.lo, hH.hi, hH.frame, hH.cf.kept, hH.rsp, hH.rbp, hH.r13, hH.r15, hH.cf, hH.cst, fun _ _ => rfl,
    fun _ h => h, fun _ _ => rfl⟩

end

end

end X86.Pilot.NC35BodyPre1
