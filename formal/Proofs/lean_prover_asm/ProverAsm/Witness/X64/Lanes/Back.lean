module

public import ProverAsm.Witness.X64.Lanes.Word
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# The `lanes` closure's back edges on the machine

From the second `memcpy`'s return (`call2Ret`) for lane `l` and word `w` (`Call.Mid`), the closure
steps the word loop's counters and reloads YMM9, then goes back to the word loop's head for word
`w + 1`, to the lane loop's head for lane `l + 1`, or returns: the walk `wC4`, from the template
`c4T` (region 0 the frame from 8 bytes below RSP, region 1 the pushes and the return address,
region 2 `.LCPI214_5`).

- `back_word`, `back_lane`, `back_ret`: each leaf's state, `Call.WordInv c l (w + 1)`,
  `Call.LaneInv c (l + 1)` and `LanesPost`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf load_of_wordAt wordOf_eq_ofBytes wordOf_lt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The back edge's environment at `d`: R13 the commit's, ghost `30`. -/
def bEnv (c : Call) (w : Nat) (d : MachineData) : Env :=
  c4T.env d [(c.F - 8#64, fSize), (c.rsp0 - 48#64, 56), (lbl5, 2)]
    (fun j ↦ if j = 30 then c.R w else 0)

end

end

public section

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

theorem h8F : 8 ≤ c.F.toNat := by have := h.F_ge; omega

omit h in
theorem table5_of {d : DataMem} (ht : TablesIn d lanesTables) : BytesAt d lbl5 [255, 0] :=
  (ht (".LCPI214_5", [255, 0], 2) (by simp [lanesTables])).1

theorem bEnv_wf {l w : Nat} {d : MachineData} (hm : c.Mid l w d) : (bEnv c w d).WFRo := by
  obtain ⟨hF0, hF1, hF2⟩ := h.F_facts
  have hS := h.rsp0_ge
  have ht := h.rsp0_top
  have hP := h.toNat_push
  have hSdef : c.S = c.S' + 1328 := rfl
  have h8 := h.h8F
  have hb5 := table5_of (h.tables_at hm.same)
  have hn5 := h.table5.2
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨fun i hi ↦ hm.kept _ (h.mapped_stack (a := c.F - 8#64) (k := fSize)
        (by rw [toNat_F8 h8]; omega) (by rw [toNat_F8 h8]; simp only [fSize]; omega) i hi),
        show (c.F - 8#64).toNat + fSize ≤ 2 ^ 64 by rw [toNat_F8 h8]; simp only [fSize]; omega⟩
    · exact ⟨fun i hi ↦ hm.kept _ (h.mapped_stack (a := c.rsp0 - 48#64) (k := 56) (by omega)
        (by omega) i hi), show (c.rsp0 - 48#64).toNat + 56 ≤ 2 ^ 64 by omega⟩
    · exact ⟨fun i hi ↦ by rw [hb5 i hi]; rfl, hn5⟩
  · have hr : r = 0 := by
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [List.length_cons, List.length_nil] at hlt
      refine Classical.byContradiction fun h0 ↦ hro ?_
      show r ∈ [1, 2]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    subst hr
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases r' with _ | _ | _ | r' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb'
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      rw [toNat_F8 h8]; simp only [fSize]; omega
    · obtain ⟨rfl, rfl⟩ := hb'
      exact h.table5_apart (by rw [toNat_F8 h8]; omega) (by rw [toNat_F8 h8]; simp only [fSize]; omega)
        (by decide)

theorem bEnv_match {l w : Nat} {d : MachineData} (hm : c.Mid l w d) : Match (bEnv c w d) c4T.S d := by
  have h8 := h.h8F
  have hb5 := table5_of (h.tables_at hm.same)
  refine Tpl.match_of (by simp [RegionsOk, c4T, fSize]) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by simp [c4T] at hp) (fun p hp ↦ by simp [c4T] at hp) (fun wr hw i hi ↦ ?_)
    (fun p hp ↦ by simp [c4T] at hp)
  · simp only [c4T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf d = (c.F - 8#64) + BitVec.ofInt 64 8
      rw [hm.rsp, BitVec.ofInt_ofNat, BitVec.sub_add_cancel]
    · exact hm.r13
    · show d.regs.get64 .rbp = (c.rsp0 - 48#64) + BitVec.ofInt 64 40
      rw [hm.rbp, BitVec.ofInt_ofNat]
      exact (sub_add_ofNat (a := 48) (b := 40) (by decide) (by decide)).symm
  · simp only [c4T, List.mem_singleton] at hp
    subst hp
    rfl
  · simp only [c4T, List.mem_singleton] at hw
    subst hw
    show d.dmem.get? (lbl5 + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add, hb5 i (by simpa using hi)]
    have hi2 : i < 2 := hi
    rcases i with _ | _ | i
    · show some (([255, 0] : List UInt8)[0]) = some (byteOf (BitVec.ofNat 64 255) 0)
      rfl
    · show some (([255, 0] : List UInt8)[1]) = some (byteOf (BitVec.ofNat 64 255) 1)
      rfl
    · omega

/-- A frame word at the back edge's start, as its environment loads it. -/
theorem bEnv_load {w : Nat} {d : MachineData} {o v : Nat} (hw : WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v) :
    (bEnv c w d).load 0 (o + 8) 8 = BitVec.ofNat 64 v :=
  load_of_wordAt (by rw [show (bEnv c w d).base 0 = c.F - 8#64 from rfl, f8_add h.h8F]; exact hw)

/-- A frame word a back edge's leaf writes. -/
theorem bEnv_write {w : Nat} {d d' : MachineData} {S : SState} (hm : Match (bEnv c w d) S d')
    {o : Nat} {v : Sym} (ho : o + 16 ≤ fSize) (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (v, i)) :
    WordAt d'.dmem (c.F + BitVec.ofNat 64 o) 8 (v.eval (bEnv c w d)).toNat := by
  have := hm.bytesAt_write (r := 0) (b := c.F - 8#64) (sz := fSize) rfl (by omega) hw
  rw [f8_add h.h8F] at this
  exact wordAt_of_byteOf this

/-- **`Base` from the commit's end**, under writes to the frame's words `[8, 32)`. -/
theorem base_of_mid {l w : Nat} {d d' : MachineData} (hm : c.Mid l w d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → c.F.toNat + 8 ≤ p.toNat ∧ p.toNat < c.F.toNat + 32)
    (hk : Kept d.dmem d'.dmem) (hrsp : rspOf d' = c.F) (hrbp : d'.regs.get64 .rbp = c.rsp0 - 8#64)
    (hy : ∀ j, 64 * j < 512 → lane64 (d'.zmms.get512 .mm9) j =
      if j < 4 then BitVec.ofNat 64 mask8 else 0) (hdf : d'.df = false) : c.Base d' := by
  have hF := h.F_facts; have := h.rsp0_ge; have := h.rsp0_top
  have hSdef : c.S = c.S' + 1328 := rfl
  have keepF : ∀ {o v}, 32 ≤ o → o + 8 ≤ 1248 → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦
    h.frame_keep hs h2 (fun p hp ↦ by have := hW p hp; omega) hw
  have keepP : ∀ {o v}, 8 ≤ o → o ≤ 48 → WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (c.rsp0 - BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦
    wordAt_keep hs (by rw [h.toNat_rsp0_sub h2]; omega)
      (fun p hp ↦ by have := hW p hp; rw [h.toNat_rsp0_sub h2]; omega) hw
  exact ⟨hrsp, hrbp, keepP (by decide) (by decide) hm.pRbx, keepP (by decide) (by decide) hm.pR12,
    keepP (by decide) (by decide) hm.pR13, keepP (by decide) (by decide) hm.pR14,
    keepP (by decide) (by decide) hm.pR15, keepP (by decide) (by decide) hm.pRbp, hy,
    keepF (by decide) (by decide) hm.f32, keepF (by decide) (by decide) hm.f48,
    keepF (by decide) (by decide) hm.f56, keepF (by decide) (by decide) hm.f64,
    (hm.same.trans hs).mono fun p hp ↦ hp.elim id fun hp ↦ by
      have := hW p hp; exact h.changes_of (by omega) (by omega),
    fun p hp ↦ hk p (hm.kept p hp), hdf⟩

/-- The leaves' writes, `[a, b)` of region 0. -/
theorem bEnv_within {w : Nat} {d d' : MachineData} {S : SState} (hm : Match (bEnv c w d) S d')
    (hwf : (bEnv c w d).WFRo) {a b : Nat} (hlim : writesWithin S [(0, a, b)] = true) :
    SameOutside d.dmem d'.dmem fun p ↦ c.F.toNat + a ≤ p.toNat + 8 ∧ p.toNat + 8 < c.F.toNat + b := by
  have h8 := h.h8F
  refine (hm.sameOutside_within hwf hlim).mono fun p ⟨q, hq, b', sz, hb, h1, h2⟩ ↦ ?_
  simp only [List.mem_singleton] at hq
  subst hq
  simp only [bEnv, Tpl.env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [toNat_F8 h8] at h1 h2
  omega

omit h in
theorem rsp_ptr08 {w : Nat} {d d' : MachineData} {S : SState} (hm : Match (bEnv c w d) S d')
    (hr : S.reg .rsp = some (.ptr 0 8)) : rspOf d' = c.F := by
  rw [rspOf, hm.regs _ _ hr]
  show c.F - 8#64 + BitVec.ofInt 64 8 = c.F
  rw [BitVec.ofInt_ofNat, BitVec.sub_add_cancel]

omit h in
theorem rbp_ptr140 {w : Nat} {d d' : MachineData} {S : SState} (hm : Match (bEnv c w d) S d')
    (hr : S.reg .rbp = some (.ptr 1 40)) : d'.regs.get64 .rbp = c.rsp0 - 8#64 := by
  rw [hm.regs _ _ hr]
  show c.rsp0 - 48#64 + BitVec.ofInt 64 40 = _
  rw [BitVec.ofInt_ofNat]
  exact sub_add_ofNat (a := 48) (b := 40) (by decide) (by decide)

omit [Kraken.Labels] h in
theorem shl9_succ (w : Nat) : BitVec.ofNat 64 (w + 1) <<< 9 = (BitVec.ofNat 64 w <<< 9) + 512#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The back edge to the word loop's head**: the word loop's head for word `w + 1`. -/
theorem back_word {l w : Nat} {d d' : MachineData} (hm : c.Mid l w d)
    (hm' : Match (bEnv c w d) wC4.S0 d') (hlt : w + 1 < 8) : c.WordInv l (w + 1) d' := by
  have hwf := h.bEnv_wf hm
  have hF := h.F_facts
  obtain ⟨hrax, hrsp, hrbp, hr13, hr14, hv9, hlim, hw24⟩ := wC4_S0
  have hs := h.bEnv_within hm' hwf hlim
  have keepF : ∀ {o v}, o + 8 ≤ 1248 → (o + 8 ≤ 24 ∨ 32 ≤ o) → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d'.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun h1 h2 hw ↦
    h.frame_keep hs h1 (fun p hp ↦ by omega) hw
  refine ⟨h.base_of_mid hm hs (fun p hp ↦ by omega) (hm'.kept_ro hwf)
    (rsp_ptr08 hm' hrsp) (rbp_ptr140 hm' hrbp) (ymm9_of_vregs (hm'.vregs .mm9 _ hv9))
    (hm'.df.trans hm.df), ⟨keepF (by decide) (by decide) hm.words.f8,
    keepF (by decide) (by decide) hm.words.f16⟩, hm.hl, hlt, ?_, ?_, ?_, ?_,
    keepF (by decide) (by decide) hm.f40, keepF (by decide) (by decide) hm.f72,
    fun l' hl' w' hw' hlw ↦ ?_⟩
  · rw [hm'.regs _ _ hrax]
    have l96 : (bEnv c w d).load 0 96 8 = _ := h.bEnv_load (o := 88) hm.f88
    show (bEnv c w d).load 0 96 8 = _
    rw [l96, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hm'.regs _ _ hr14]; exact hm.r14
  · rw [hm'.regs _ _ hr13]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 18446744073709551104 + c.R w = _
    unfold Call.R
    rw [shl9_succ, show BitVec.ofNat 64 18446744073709551104 = -512#64 by decide]
    ring
  · have := h.bEnv_write hm' (o := 24) (by decide) hw24
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    have l32 : (bEnv c w d).load 0 32 8 = _ := h.bEnv_load (o := 24) hm.f24
    rwa [l32, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show BitVec.ofNat 64 512 + (63#64 + (BitVec.ofNat 64 w <<< 9)) = 63#64 + (BitVec.ofNat 64 (w + 1) <<< 9)
        by rw [shl9_succ]; ring] at this
  · refine h.runs_of_stack hs (fun p hp ↦ ?_) hl' hw' (hm.runs l' hl' w' hw' (by omega))
    have := h.rsp0_ge
    have : c.S = c.S' + 1328 := rfl
    omega

/-- **The back edge to the lane loop's head**: the lane loop's head for lane `l + 1`. -/
theorem back_lane {l w : Nat} {d d' : MachineData} (hm : c.Mid l w d)
    (hm' : Match (bEnv c w d) wC4.S1 d') (hw7 : w = 7) (hl1 : l + 1 < 25) : c.LaneInv (l + 1) d' := by
  have hwf := h.bEnv_wf hm
  have hF := h.F_facts
  obtain ⟨hrax, hrsp, hrbp, hv9, hlim, hw8, hw16⟩ := wC4_S1
  have hs := h.bEnv_within hm' hwf hlim
  have e8 : BitVec.ofNat 64 (8 * c.s (l + 1)) = BitVec.ofNat 64 (8 * c.s l) + 8#64 := by
    unfold Call.s
    rw [show 8 * (25 * c.mm + (l + 1)) = 8 * (25 * c.mm + l) + 8 by ring, BitVec.ofNat_add]
  refine ⟨h.base_of_mid hm hs (fun p hp ↦ by omega) (hm'.kept_ro hwf)
    (rsp_ptr08 hm' hrsp) (rbp_ptr140 hm' hrbp) (ymm9_of_vregs (hm'.vregs .mm9 _ hv9))
    (hm'.df.trans hm.df), ⟨?_, ?_⟩, hl1, ?_, fun l' hl' w' hw' ↦ ?_⟩
  · have := h.bEnv_write hm' (o := 8) (by decide) hw8
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    have l16 : (bEnv c w d).load 0 16 8 = _ := h.bEnv_load (o := 8) hm.words.f8
    rwa [l16, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show BitVec.ofNat 64 18446744073709551608 + -BitVec.ofNat 64 (8 * c.s l) =
        -BitVec.ofNat 64 (8 * c.s (l + 1)) by
          rw [e8, show BitVec.ofNat 64 18446744073709551608 = -8#64 by decide]; ring] at this
  · have := h.bEnv_write hm' (o := 16) (by decide) hw16
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    have l24 : (bEnv c w d).load 0 24 8 = _ := h.bEnv_load (o := 16) hm.words.f16
    rwa [l24, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * c.s l) = BitVec.ofNat 64 (8 * c.s (l + 1)) by
        rw [e8]; ring] at this
  · rw [hm'.regs _ _ hrax]
    have l48 : (bEnv c w d).load 0 48 8 = _ := h.bEnv_load (o := 40) hm.f40
    show (bEnv c w d).load 0 48 8 = _
    rw [l48, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · refine h.runs_of_stack hs (fun p hp ↦ ?_) (by omega) hw' (hm.runs l' (by omega) w' hw' (by omega))
    have := h.rsp0_ge
    have : c.S = c.S' + 1328 := rfl
    omega

/-- A pushed word, as the back edge's environment loads it. -/
theorem bEnv_pload {w : Nat} {d : MachineData} {o a v : Nat} (ho : o ≤ 48) (hoa : 48 - o = a)
    (hw : WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 v) : (bEnv c w d).load 1 o 8 = BitVec.ofNat 64 v := by
  have := h.rsp0_ge; have : c.S = c.S' + 1328 := rfl
  refine load_of_wordAt ?_
  rw [show (bEnv c w d).base 1 = c.rsp0 - 48#64 from rfl,
    sub_add_ofNat (a := 48) (b := o) ho (by decide), hoa]
  exact hw

/-- **The return**: RSP past the return address, the callee-saved registers the entry's, every run
written, memory the entry's outside `Changes`, the return address the entry's. -/
theorem back_ret {l w : Nat} {d d' : MachineData} (hm : c.Mid l w d)
    (hm' : Match (bEnv c w d) wC4.S2 d') (hw7 : w = 7) (hl : l = 24) :
    rspOf d' = c.rsp0 + 8#64 ∧ (∀ r, calleeSaved r = true → d'.regs.get64 r = c.m0.regs.get64 r) ∧
      SameOutside c.m0.dmem d'.dmem c.Changes ∧ Kept c.m0.dmem d'.dmem ∧ d'.df = false ∧
      (∀ l' < 25, ∀ w' < 8, c.RunOk d'.dmem l' w') ∧
      (Sym.load 1 48 8).eval (bEnv c w d) = word c.m0.dmem (rspOf c.m0) := by
  have hwf := h.bEnv_wf hm
  have hF := h.F_facts; have := h.rsp0_ge; have := h.rsp0_top
  have hSdef : c.S = c.S' + 1328 := rfl
  obtain ⟨hrsp, hrbx, hr12, hr13, hr14, hr15, hrbp, hlim⟩ := wC4_S2
  have hs := h.bEnv_within hm' hwf hlim
  have hpop : ∀ {r : Reg64} {o a : Nat}, o ≤ 48 → 48 - o = a → wC4.S2.reg r = some (.load 1 o 8) →
      WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 a) 8 (c.m0.regs.get64 r).toNat →
      d'.regs.get64 r = c.m0.regs.get64 r := fun ho hoa hr hw ↦ by
    rw [hm'.regs _ _ hr]
    show (bEnv c w d).load 1 _ 8 = _
    rw [h.bEnv_pload ho hoa hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, fun r hr ↦ ?_, (hm.same.trans hs).mono fun p hp ↦ hp.elim id fun hp ↦
    h.changes_of (by omega) (by omega), fun p hp ↦ hm'.kept_ro hwf p (hm.kept p hp),
    hm'.df.trans hm.df, fun l' hl' w' hw' ↦ h.runs_of_stack hs (fun p hp ↦ by omega) hl' hw'
      (hm.runs l' hl' w' hw' (by omega)), ?_⟩
  · rw [rspOf, hm'.regs _ _ hrsp]
    show c.rsp0 - 48#64 + BitVec.ofInt 64 56 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_ofNat, BitVec.toNat_add, BitVec.toNat_add, h.toNat_push, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  · rcases List.mem_cons.mp (calleeSaved_mem hr) with rfl | hr
    · exact hpop (o := 0) (by decide) rfl hrbx hm.pRbx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hpop (o := 40) (by decide) rfl hrbp hm.pRbp
    · exact hpop (o := 8) (by decide) rfl hr12 hm.pR12
    · exact hpop (o := 16) (by decide) rfl hr13 hm.pR13
    · exact hpop (o := 24) (by decide) rfl hr14 hm.pR14
    · exact hpop (o := 32) (by decide) rfl hr15 hm.pR15
  · have hmap : Mapped c.m0.dmem c.rsp0 8 := h.mapped_stack (by omega) (by omega)
    have hw : WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 0) 8 (wordOf c.m0.dmem c.rsp0 8) := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact keepWord hm.same ⟨hmap, rfl⟩ (by unfold NoWrap; omega) h.notChanges_ret
    show (bEnv c w d).load 1 48 8 = _
    rw [h.bEnv_pload (o := 48) (by decide) rfl hw]
    exact (word_eq hmap).symm

end Call.Ok

end

end ProverAsm.Witness.X64.Lanes
