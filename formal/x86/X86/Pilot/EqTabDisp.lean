module

public import X86.Pilot.EqTabDispWalk

/-!
# `multilinear::eq_table`: through `dispatch`

`DispatchSpec` over the bounded family runs `New_call_38` on every range; on the join every entry `i < 2^n` of the
output is `high[i >> 10] * low[i % 1024]`, which is `eqTab r n i` (`eqTab_ge`). `At116`: back from `dispatch`.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)
open X86.Pilot.LayerMulAdd (mulE)
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `dispatch`**: the output's entries `eqTab r n`, its capacity and pointer. -/
structure At116 (D k : Nat) (m : MachineData) (q h o : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 116)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (lenOf m)
  r15 : reg st.data .r15 = outOf m
  mid : Mid D m q h st.data
  l8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  l16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = q
  o0 : o ≠ 0
  oal : o.toNat % 16 = 0
  oF : Fresh m.dmem st.data.dmem o (szOf m)
  lo : live st.data.dmem o = some (szOf m)
  oq : Apart o (szOf m) q 16384
  oh : Apart o (szOf m) h (16 * 2 ^ (nOf m - 10))
  w0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  w8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = o
  rows : TblAt st.data.dmem o (eqTab (rV m) (nOf m)) (lenOf m)

/-- A product of the task, over `high` and `low`. -/
theorem prod_eq {D : Nat} {m d : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) {q h o : BitVec 64}
    (hD : AtD D m q h o d) {j : Nat} (hj : j < lenOf m) (hh : Nat) :
    EqTabFam.prod d j hh = mulE (eqTab (fun k => rV m (k + 10)) (nOf m - 10) (j / 1024)).1
      (eqTab (fun k => rV m (k + 10)) (nOf m - 10) (j / 1024)).2 (eqT (rV m) 10 (j % 1024)).1
      (eqT (rV m) 10 (j % 1024)).2 hh := by
  have hv := vals hpre hD
  have e2 := (dn hpre h16 hD).e2
  have hM := hD.mid
  unfold lenOf at hj
  have hjl : j / 1024 < 2 ^ (nOf m - 10) := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega_only [hj, e2])
  obtain ⟨a0, a1⟩ := hM.htbl (j / 1024) hjl
  obtain ⟨b0, b1⟩ := hM.ltbl (j % 1024) (Nat.mod_lt _ (by decide))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at a1 b1
  unfold EqTabFam.prod EqTabFam.aW EqTabFam.bW
  rw [hv.aP, hv.bP, hv.bLen]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  rw [a0, a1, b0, b1]

/-- **`dispatch`**: from `malloc`'s return, the closure, the tasks, the join. -/
theorem dispStep {D k : Nat} (hp : Placed code k) (hd : DispatchKit.DispatchSpec D)
    (h38 : Spec (Labels.label taskL) NC38.Pre NC38.Post) {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m)
    {q h o : BitVec 64} (st : MachineState) (hA : At102 D k m q h o st) :
    Eventually (stepX) (At116 D k m q h o) st := by
  refine toD hp hpre st hA fun st1 hD hpc1 hret1 => ?_
  have hM := hD.mid
  have hv := vals hpre hD
  obtain ⟨bN, zR, r8, kN, zB, oN, oK, hN, hK, qN, qK, oq, oh, tN, tK, oT, hp0, e2, n62⟩ := dn hpre h16 hD
  obtain ⟨-, -, hBn, hBG, hBo, -⟩ := frame hpre
  have hBo' := hBo
  have hBG' := hBG
  have oG' := hpre.oG
  have oW' := hpre.oW
  have hBn' := hBn
  have bg := base_nw (self := ‹AllocModel›)
  have w0' := hpre.wNw
  have wG' := hpre.wG
  unfold Apart at hBo' hBG' oG' oW' wG'
  unfold NoWrap at hBn' bg w0'
  have hW : (stackWin (D + 16) st1.data).toNat = (B m).toNat - (D + 16) := by
    unfold stackWin
    rw [hD.rsp]
    exact toNat_below (by omega_only [bN, zR, zB])
  /- A byte `dispatch` may write, as numbers. -/
  have wr : ∀ a, (EqTabFam.famB.out st1.data 0 (DispatchKit.nOf st1.data) a ∨
      DispatchKit.Win D EqTabFam.famB st1.data a) →
      (o.toNat ≤ a.toNat ∧ a.toNat < o.toNat + 16 * 2 ^ nOf m) ∨
        ((B m).toNat - (D + 16) ≤ a.toNat ∧ a.toNat < (B m).toNat) := fun a ha => by
    rcases ha with ha | ha
    · obtain ⟨-, ce, c1, c2⟩ := outN hpre h16 hD ha
      unfold lenOf at ce
      exact .inl ⟨by omega, by omega_only [c2, ce]⟩
    · have ha' : InRange (stackWin (D + 16) st1.data) (D + 16) a := ha
      rw [inRange_iff (by rw [hW]; omega_only [bN, zR, zB, r8]), hW] at ha'
      exact .inr ⟨ha'.1, by omega_only [ha', bN, zR, zB]⟩
  refine DispatchKit.dispatch_step (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 116) hd
    EqTabFam.famB hM.cf ⟨hpc1, hret1⟩ (preD hpre h16 hD h38) (fun w hw j hj hx => ?_)
    fun st5 hpc5 hsp5 hq5 hcf5 hcs5 => .done _ ?_
  · have ho : 80 ≤ w.1 ∧ w.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B m + BitVec.ofNat 64 (w.1 + j)).toNat = (B m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [hBn', ho, hj])
    rcases wr _ hx with c | c <;> rw [hb] at c <;> omega_only [c, ho, hj, oK, kN, zR, bN, zB, r8]
  obtain ⟨hJ, hf5, hcs, hk5, hdf5⟩ := hq5
  /- What `dispatch` wrote is within `Cx`. -/
  have hX : ∀ a, (EqTabFam.famB.out st1.data 0 (DispatchKit.nOf st1.data) a ∨
      DispatchKit.Win D EqTabFam.famB st1.data a) → Cx D m q h a := fun a ha => by
    rcases wr a ha with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have hin : InRange o (szOf m) a := (inRange_iff hD.oF.1).mpr ⟨c1, by unfold szOf lenOf; exact c2⟩
      refine .inr (.inr ⟨fresh_none hD.oF hin, fun hq => ?_, fun hh => ?_⟩)
      · rw [inRange_iff (by omega_only [qN])] at hq
        omega_only [hq, c1, c2, oq]
      · rw [inRange_iff hN] at hh
        omega_only [hh, c1, c2, oh]
    · refine .inl ?_
      rw [inRange_iff (by omega_only [kN, zR, zB, w0']), kN]
      have hz := z_rec D (n := nOf m) (by omega)
      omega_only [c1, c2, bN, zR, zB, hz]
  have hf5' : SameOutside st1.data.dmem st5.data.dmem (Cx D m q h) := hf5.mono hX
  have hlv5 : ∀ p, live st5.data.dmem p = live st1.data.dmem p := live_eq hf5 fun j hj hx => by
    rcases wr _ hx with c | c <;> rw [toNat_add_ofNat _ _ (by omega_only [bg, hj])] at c
    · have oGb := hD.oF.2.2.2
      unfold Apart szOf lenOf at oGb
      omega_only [c, hj, oGb]
    · omega_only [c, hj, wG', kN, zR, bN, zB]
  have hcs5' : ∀ r ∈ [Reg64.rbp, .r13], reg st5.data r = reg st1.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hcs5 .rbp rfl
    · exact hcs5 .r13 rfl
  have hM5 : Mid D m q h st5.data := hM.keep hpre (hf5'.mono fun a ha => .inl ha) hk5 hdf5
    (fun p _ => hlv5 p) hcs5'
  have ow : ∀ c, c + 8 ≤ 24 → word st5.data.dmem (outOf m + BitVec.ofNat 64 c) =
      word st1.data.dmem (outOf m + BitVec.ofNat 64 c) := fun c hc => hf5.word fun j hj hx => by
    have oo := AllocZeroed.fresh_apart hD.oF (by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega)
      hpre.oMap (by decide) hpre.oNw
    unfold Apart szOf lenOf at oo
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (outOf m + BitVec.ofNat 64 (c + j)).toNat = (outOf m).toNat + (c + j) := by
      have := hpre.oNw
      unfold NoWrap at this
      exact toNat_add_ofNat _ _ (by omega_only [this, hc, hj])
    rcases wr _ hx with c' | c' <;> rw [hb] at c' <;> omega_only [c', hc, hj, oo, oW', kN, zR, bN, zB]
  have e0 := ow 0 (by decide)
  rw [BitVec.add_zero] at e0
  refine ⟨hpc5, by rw [hsp5, hD.rsp], (hcs5 .rbx rfl).trans hD.rbx, (hcs5 .r15 rfl).trans hD.r15, hM5,
    (frameW hpre hf5' (o := 8) (by decide) (by decide)).trans hD.l8,
    (frameW hpre hf5' (o := 16) (by decide) (by decide)).trans hD.l16, hD.o0, hD.oal,
    ⟨hD.oF.1, hD.oF.2.1, hD.oF.2.2.1.of_kept hk5, hD.oF.2.2.2⟩, by rw [hlv5]; exact hD.lo, hD.oq, hD.oh,
    e0.trans hD.w0, (ow 8 (by decide)).trans hD.w8, fun j hj => ?_⟩
  obtain ⟨r0, r1⟩ := EqTabFam.rows (atFam hpre h16 hD) (EqTabFam.joined_of hJ) j (by rw [hv.n]; exact hj)
  unfold EqTabFam.rowA at r0 r1
  rw [hv.outP, prod_eq hpre h16 hD hj] at r0 r1
  rw [eqTab_ge (rV m) (by omega) j]
  exact ⟨r0, r1⟩

end

end

end X86.Pilot.EqTab
