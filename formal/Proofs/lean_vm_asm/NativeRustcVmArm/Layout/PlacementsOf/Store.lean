module

public import NativeRustcVmArm.Layout.PlacementsOf.Loop2

/-!
# `placements_of`: a placement stored (`b17`, `b19`)

`b17` (a stacked column) stores column `c`'s placement `some ⟨κ c, offsets[c]⟩`, `b19` stores
`none`; each counts on and leaves the third loop after column `257` (`store17`, `store19`). `stored`
is what they share: the other bytes kept, the invariant at `c + 1`.
-/

namespace NativeRustcVmArm.Layout.PlacementsOf

open LeanVM (log2Ceil)
open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PlacementsOf
open NativeVm.Model NativeRustcVm.Layout LeanVM.Protocol.Verifier NativeVm.Math.Layout
open NativeRustcVm (WordAt WordsAt wordOf addr_add_add addr_add_zero toNat_add_ofNat)
open NativeRustcVmArm.Arrays (Body calleeRegs inSlots keepsAll restores)
open NativeRustcVmArm.Layout.BuildLayout (not_top_of_apart toNat_toUInt64')

public section

/-- The registers a block's run keeps, from its literal result. -/
theorem regs_of {S' : SState} {m m' : MachineData}
    (h : ∀ r, S'.reg r = some (.reg r) → m'.regs.getXReg r = m.regs.getXReg r) (rs : List XReg)
    (hrs : rs.all (fun r ↦ S'.reg r == some (.reg r)) = true) :
    ∀ r ∈ rs, m'.regs.getXReg r = m.regs.getXReg r := fun r hr ↦
  h r (beq_iff_eq.mp (List.all_eq_true.mp hrs r hr))

section
variable [Labels]

theorem I3.mono {m0 st st' : MachineData} {c : Nat} (h : I3 m0 c st) (hb : Bd m0 st')
    (hd : st'.dmem = st.dmem)
    (e : ∀ r ∈ [XReg.X8, .X9, .X20, .X22, .X23, .X24, .X25, .X21, .X19],
      st'.regs.getXReg r = st.regs.getXReg r) : I3 m0 c st' := by
  refine ⟨hb, h.le, ?_, ?_, h.keep.of (e .X20 (by simp)) (e .X22 (by simp)) (e .X24 (by simp)),
    ?_, ?_, hd ▸ h.offs, hd ▸ h.pl, ?_, (e .X19 (by simp)).trans h.x19, hd ▸ h.sizes⟩
  · rw [show st'.regs.X8 = st.regs.X8 from e .X8 (by simp)]; exact h.x8
  · rw [show st'.regs.X9 = st.regs.X9 from e .X9 (by simp)]; exact h.x9
  · rw [show st'.regs.X23 = st.regs.X23 from e .X23 (by simp)]; exact h.x23
  · rw [show st'.regs.X25 = st.regs.X25 from e .X25 (by simp)]; exact h.x25
  · rw [show st'.regs.X21 = st.regs.X21 from e .X21 (by simp)]; exact h.x21

end

theorem plAt_same {d d' : Mem 64} {a : BitVec 64} {p : Option Placement}
    (h : PlacementWAt d a p) (hs : Same d d' a 24) : PlacementWAt d' a p := by
  cases p with
  | none => exact WordAt.of_same (n := 24) h hs (by decide)
  | some q =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨WordAt.of_same h0 hs (by decide), h1, h2,
      WordAt.of_same h3 (hs.sub (o := 8) (k := 8) (by decide)) (Nat.le_refl _),
      WordAt.of_same h4 (hs.sub (o := 16) (k := 8) (by decide)) (Nat.le_refl _)⟩

theorem not_both {a b p : BitVec 64} {n m : Nat} (hA : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (h1 : InRange a n p) (h2 : InRange b m p) : False := by
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at hA
  omega

section
variable [Labels]

/-- Placement `c`'s bytes. -/
theorem pl_readable {m0 st : MachineData} (hF : Facts m0) (hb : Bd m0 st) {c : Nat}
    (hc : c < lit% columnCountW) : Readable st (pp m0 + BitVec.ofNat 64 (24 * c)) 24 :=
  Layout.readable_sub hF.pr hb.kept (by unfold placementsBytes placementBytes columnCountW; omega)

theorem pl_in {m0 : MachineData} (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW) {p : BitVec 64}
    (h : InRange (pp m0 + BitVec.ofNat 64 (24 * c)) 24 p) : InRange (pp m0) placementsBytes p :=
  NativeRustcVm.InRange.of_sub h hF.pr.2
    (by unfold placementsBytes placementBytes columnCountW; omega)

/-- **After a store** of placement `c`: the invariant at `c + 1`. -/
theorem stored {m0 st st' : MachineData} (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW)
    (hI : I3 m0 c st) (hb : Bd m0 st')
    (hs : ∀ p, ¬InRange (pp m0 + BitVec.ofNat 64 (24 * c)) 24 p → st'.dmem.get? p = st.dmem.get? p)
    (hnew : PlacementWAt st'.dmem (pp m0 + BitVec.ofNat 64 (24 * c)) (plF (κ m0) c))
    (x8 : st'.regs.X8.toNat = c + 1)
    (x9 : st'.regs.X9.toBitVec = pp m0 + BitVec.ofNat 64 (24 * (c + 1) + 16))
    (e : ∀ r ∈ [XReg.X20, .X22, .X23, .X24, .X25, .X21, .X19],
      st'.regs.getXReg r = st.regs.getXReg r) : I3 m0 (c + 1) st' := by
  have hnw := hF.pr.2
  have hpb : placementsBytes = 24 * lit% columnCountW := rfl
  refine ⟨hb, by omega, x8, x9, hI.keep.of (e .X20 (by simp)) (e .X22 (by simp))
    (e .X24 (by simp)), ?_, ?_, fun c' hc' ↦ ?_, fun c' hc' ↦ ?_, ?_,
    (e .X19 (by simp)).trans hI.x19, fun q hq ↦ ?_⟩
  · rw [show st'.regs.X23 = st.regs.X23 from e .X23 (by simp)]; exact hI.x23
  · rw [show st'.regs.X25 = st.regs.X25 from e .X25 (by simp)]; exact hI.x25
  · have h158 := lt_of_mem_blockList hc'
    refine NativeRustcVm.Layout.WordAt.of_same (hI.offs c' hc') (n := 8)
      (fun j hj ↦ hs _ fun hin ↦ ?_) (Nat.le_refl _)
    have hin2 := Arrays.inRange_add (NativeRustcVm.NoWrap.sub (fb_noWrap hF)
      (o := 2304 + 8 * c') (m := 8) (by omega)) hj
    obtain ⟨a1, -⟩ := frame_low hF (by omega) hin2
    exact not_both hF.po hnw (Arrays.stack_noWrap hF.stack) (pl_in hF hc hin) a1
  · rcases Nat.lt_or_ge c' c with h | h
    · refine plAt_same (hI.pl c' h) fun j hj ↦ ?_
      rw [addr_add_add]
      exact hs _ (NativeRustcVm.not_inRange_sub hnw (by omega) (by omega) (by omega))
    · obtain rfl : c' = c := by omega
      exact hnew
  · rw [show st'.regs.X21 = st.regs.X21 from e .X21 (by simp)]; exact hI.x21
  · refine NativeRustcVm.Layout.WordAt.of_same (hI.sizes q hq) (n := 8)
      (fun j hj ↦ hs _ fun hin ↦ ?_) (Nat.le_refl _)
    have hqlt : q < lit% stackedCount := by rw [← blockList_length]; exact hq
    have hin2 := Arrays.inRange_add (NativeRustcVm.NoWrap.sub (fb_noWrap hF)
      (o := lit% (8 * stackedCount) + 8 * q) (m := 8) (by omega)) hj
    obtain ⟨a1, -⟩ := frame_low hF (by omega) hin2
    exact not_both hF.po hnw (Arrays.stack_noWrap hF.stack) (pl_in hF hc hin) a1

end

variable [Host] {k : Nat}

/-- **`b17`**: a stacked column's placement `some ⟨κ c, offsets[c]⟩` stored. -/
theorem store17 (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b17Offset))
    (hI : I3 m0 c st.data) (hblk : c ∈ blockList)
    (hpl : plF (κ m0) c = some ⟨κ m0 c, sumF (κ m0) (keyF (κ m0) c)⟩) :
    Eventually (step1 Host.exe) (fun s ↦ (c + 1 < lit% columnCountW ∧ s.pc =
      Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset) ∧
      I3 m0 (c + 1) s.data) ∨ (c + 1 = lit% columnCountW ∧ s.pc =
        Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b20Offset) ∧
      I3 m0 lit% columnCountW s.data)) st := by
  have hb := hI.body
  have hr := pl_readable hF hb hc
  have hk := Layout.readable_sub (o := 8 * c) (j := 8) hF.kr hb.kept
    (by unfold kappasBytes columnCountW; omega)
  have hko := Layout.offStack_sub (o := 8 * c) (j := 8) hF.ko hF.kr.2
    (by unfold kappasBytes columnCountW; omega) (by omega)
  have hpo := Layout.offStack_sub (o := 24 * c) (j := 24) hF.po hF.pr.2
    (by unfold placementsBytes placementBytes columnCountW; omega) (by omega)
  have f1 := frame_readable hF hb (o := 2304 + 8 * c) (n := 8) (by omega)
  have hκ := hF.κ_le hc
  have hidx : sumF (κ m0) (keyF (κ m0) c) < 2 ^ 64 := by
    have := hF.sumF_le (keyF (κ m0) c); omega
  let env := Env.ofMachine st.data [(pp m0 + BitVec.ofNat 64 (24 * c), 24),
    (kk m0 + BitVec.ofNat 64 (8 * c), 8), (fb m0 + BitVec.ofNat 64 (2304 + 8 * c), 8)]
  have hap : Apart (pp m0 + BitVec.ofNat 64 (24 * c)) 24 (kk m0 + BitVec.ofNat 64 (8 * c)) 8 :=
    (Layout.apart_sub (o := 8 * c) (j := 8) (o' := 24 * c) (j' := 24) hF.ap hF.kr.2 hF.pr.2
      (by unfold kappasBytes columnCountW; omega)
      (by unfold placementsBytes placementBytes columnCountW; omega) (by omega) (by omega)).symm
  have hwf : env.WF := Env.wf_of ⟨⟨hr.1, hr.2⟩, ⟨hk.1, hk.2⟩, ⟨f1.1, f1.2⟩, trivial⟩
    (List.Pairwise.cons (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hap
        · exact (frame_apart_off hF (by omega) hpo).symm)
      (List.Pairwise.cons (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact (frame_apart_off hF (by omega) hko).symm)
        (List.Pairwise.cons nofun .nil)))
  have h8 : (st.data.regs.getXReg .X8).toBitVec.toNat = c := hI.x8
  have hm : Match env l17S st.data :=
    match_ofMachine ⟨rfl, nofun, rfl, nofun, rfl, nofun, trivial⟩ rfl ⟨by
      show _ = (pp m0 + BitVec.ofNat 64 (24 * c)) + BitVec.ofInt 64 16
      rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add_add]; exact hI.x9,
      trivial⟩ trivial trivial
      ⟨by
        show (idx .X20 .X8).eval env = _
        rw [idx_eval]
        simp only [env, Env.ofMachine_regs, Env.base_ofMachine_eq, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.getD_some, Layout.ofInt_zero,
          BitVec.add_zero, h8]
        rw [show st.data.regs.getXReg .X20 = m0.regs.X1 from hI.keep.x20],
       by
        show (idx .X25 .X8).eval env = _
        rw [idx_eval]
        simp only [env, Env.ofMachine_regs, Env.base_ofMachine_eq, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.getD_some, Layout.ofInt_zero,
          BitVec.add_zero, h8]
        rw [show (st.data.regs.getXReg .X25).toBitVec = fb m0 + BitVec.ofNat 64 2304 from hI.x25,
          addr_add_add], trivial⟩
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) run_b17 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨k17, w17, f0, f8, f16⟩ := Arrays.after_eq run_b17 ▸ b17_facts
  have hb1 : Bd m0 st1.data := Bd.of_write hF hb hm hm1 hwf rfl k17 fun p hw ↦ by
    obtain ⟨w, hw', b, sz, hb', hin⟩ := written_in hwf hw fun w hw b sz hb' ↦ by
      obtain ⟨h0, h1⟩ := w17 w hw
      rw [h0] at hb'
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      omega
    obtain ⟨h0, -⟩ := w17 w hw'
    rw [h0] at hb'
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have := pl_in hF hc hin
    exact ⟨.inl this, not_top_of_apart hF.stack (by decide) hF.po hF.pr.2 this⟩
  have hs := Layout.same_of_region hm1 hwf (r := 0) (b := pp m0 + BitVec.ofNat 64 (24 * c))
    (sz := 24) rfl w17
  have n0 := Layout.Match.wordAt_write hm1 (r := 0) (o := 0) rfl (by omega) f0
  have n8 := Layout.Match.wordAt_write hm1 (r := 0) (o := 8) rfl (by omega) f8
  have n16 := Layout.Match.wordAt_write hm1 (r := 0) (o := 16) rfl (by omega) f16
  rw [addr_add_zero] at n0
  have v11 : UInt64.ofBitVec ((Sym.load 1 0 8).eval env) = (κ m0 c).toUInt64 := by
    simp only [Sym.eval]
    rw [load_word', Env.ofMachine_mem0]
    simp only [env, Env.base_ofMachine_eq, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, addr_add_zero, UInt64.ofBitVec_toBitVec]
    rw [kap_same hF hb hc, κ_eq m0 hc, toUInt64_toNat']
  have v12 : UInt64.ofBitVec ((Sym.load 2 0 8).eval env) =
      (sumF (κ m0) (keyF (κ m0) c)).toUInt64 := by
    simp only [Sym.eval]
    rw [Layout.load_word (v := (sumF (κ m0) (keyF (κ m0) c)).toUInt64) (by
      simp only [env, Env.ofMachine_mem0, addr_add_zero]
      exact hI.offs c hblk)]
  rw [v11] at n8
  rw [v12] at n16
  have hnew : PlacementWAt st1.data.dmem (pp m0 + BitVec.ofNat 64 (24 * c)) (plF (κ m0) c) := by
    rw [hpl]
    generalize sumF (κ m0) (keyF (κ m0) c) = o at hidx n16 ⊢
    exact ⟨n0, show κ m0 c < 2 ^ 64 by omega, hidx, n8, n16⟩
  have e1 := Arrays.regs_eq_of hm hm1 [.X20, .X22, .X23, .X24, .X25, .X21, .X19] rfl
  have g8 := hm1.regs .X8 _ rfl
  have g9 := hm1.regs .X9 _ rfl
  sym_simp at g8 g9
  have e8 : env.regs .X8 = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    show st.data.regs.X8.toNat = _
    rw [hI.x8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hI' : I3 m0 (c + 1) st1.data := stored hF hc hI hb1 hs hnew (by
      show (st1.data.regs.getXReg .X8).toBitVec.toNat = _
      rw [g8, e8]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega) (by
      show (st1.data.regs.getXReg .X9).toBitVec = _
      rw [g9]
      show (pp m0 + BitVec.ofNat 64 (24 * c)) + BitVec.ofInt 64 40 = _
      rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add_add,
        show 24 * c + 40 = 24 * (c + 1) + 16 by omega]) e1
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [e8, show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) from
    (BitVec.ofNat_add _ _).symm, ofNat_beq' (by omega) (by decide)] at hpc1
  obtain ⟨f, t⟩ := Arrays.pc_cond hpc1
  by_cases hl : c + 1 = lit% columnCountW
  · refine .done _ (.inr ⟨hl, (f (by simp [hl])).trans (hp.label (j := NativeRustcVmArm.Vm.PlacementsOf.b20Offset) NativeRustcVmArm.Vm.PlacementsOf.label_15_at), ?_⟩)
    rw [← hl]; exact hI'
  · exact .done _ (.inl ⟨by omega, pc_of (t (by simp [hl])) (show k + NativeRustcVmArm.Vm.PlacementsOf.b17Offset + b17.length = k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b17_next]), hI'⟩)

/-- **`b19`**: placement `none` stored. -/
theorem store19 (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {c : Nat} (hc : c < lit% columnCountW)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b19Offset)) (hI : I3 m0 c st.data)
    (hpl : plF (κ m0) c = none) :
    Eventually (step1 Host.exe) (fun s ↦ (c + 1 < lit% columnCountW ∧ s.pc =
      Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b18Offset) ∧
      I3 m0 (c + 1) s.data) ∨ (c + 1 = lit% columnCountW ∧ s.pc =
        Host.addrOf (k + NativeRustcVmArm.Vm.PlacementsOf.b20Offset) ∧
      I3 m0 lit% columnCountW s.data)) st := by
  have hb := hI.body
  have hr := pl_readable hF hb hc
  have hwf := Arrays.wf_one hr.1 hr.2
  have hm : Match (Env.ofMachine st.data [(pp m0 + BitVec.ofNat 64 (24 * c), 24)]) stS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨by
      show _ = (pp m0 + BitVec.ofNat 64 (24 * c)) + BitVec.ofInt 64 16
      rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add_add]; exact hI.x9,
      trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) run_b19 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨k27, w27, f0⟩ := Arrays.after_eq run_b19 ▸ b19_facts
  have hb1 : Bd m0 st1.data := Bd.of_write hF hb hm hm1 hwf rfl k27 fun p hw ↦ by
    obtain ⟨w, hw', b, sz, hb', hin⟩ := written_in hwf hw fun w hw b sz hb' ↦ by
      obtain ⟨h0, h1⟩ := w27 w hw
      rw [h0] at hb'
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      omega
    obtain ⟨h0, -⟩ := w27 w hw'
    rw [h0] at hb'
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have := pl_in hF hc hin
    exact ⟨.inl this, not_top_of_apart hF.stack (by decide) hF.po hF.pr.2 this⟩
  have hs := Layout.same_of_region hm1 hwf (r := 0) (b := pp m0 + BitVec.ofNat 64 (24 * c))
    (sz := 24) rfl w27
  have n0 := Layout.Match.wordAt_write hm1 (r := 0) (o := 0) rfl (by omega) f0
  rw [addr_add_zero] at n0
  have hnew : PlacementWAt st1.data.dmem (pp m0 + BitVec.ofNat 64 (24 * c)) (plF (κ m0) c) := by
    rw [hpl]
    exact n0
  have e1 := Arrays.regs_eq_of hm hm1 [.X20, .X22, .X23, .X24, .X25, .X21, .X19] rfl
  have g8 := hm1.regs .X8 _ rfl
  have g9 := hm1.regs .X9 _ rfl
  sym_simp at g8 g9
  have e8 : (Env.ofMachine st.data [(pp m0 + BitVec.ofNat 64 (24 * c), 24)]).regs .X8 =
      BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    show st.data.regs.X8.toNat = _
    rw [hI.x8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hI' : I3 m0 (c + 1) st1.data := stored hF hc hI hb1 hs hnew (by
      show (st1.data.regs.getXReg .X8).toBitVec.toNat = _
      rw [g8, e8]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega) (by
      show (st1.data.regs.getXReg .X9).toBitVec = _
      rw [g9]
      show (pp m0 + BitVec.ofNat 64 (24 * c)) + BitVec.ofInt 64 40 = _
      rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, addr_add_add,
        show 24 * c + 40 = 24 * (c + 1) + 16 by omega]) e1
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  rw [e8, show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) from
    (BitVec.ofNat_add _ _).symm, ofNat_beq' (by omega) (by decide)] at hpc1
  obtain ⟨f, t⟩ := Arrays.pc_cond hpc1
  by_cases hl : c + 1 = lit% columnCountW
  · refine .done _ (.inr ⟨hl, pc_of (t (by simp [hl])) (show k + NativeRustcVmArm.Vm.PlacementsOf.b19Offset + b19.length = k + NativeRustcVmArm.Vm.PlacementsOf.b20Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.PlacementsOf.b19_next]), ?_⟩)
    rw [← hl]; exact hI'
  · exact .done _ (.inl ⟨by omega, (f (by simp [hl])).trans (hp.label (j := NativeRustcVmArm.Vm.PlacementsOf.b18Offset) NativeRustcVmArm.Vm.PlacementsOf.label_13_at), hI'⟩)

end

end NativeRustcVmArm.Layout.PlacementsOf
