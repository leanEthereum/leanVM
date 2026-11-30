module

public import X86.Pilot.LayoutOfMidStep
public import X86.Pilot.LayoutOfMidWalks

/-!
# `cpu::layout::layout_of`: from one `table_blocks` call to the next (`stepMid`)

Back from call `s` (280 or 289) to call `s + 1`: `&flushes` (the next side's `Vec<Vec<Coord>>` header) as the stack
argument, `out` the next side's `Vec<Block>` header, the arguments from the callee-saved registers. The walk writes
only the return address and the stack argument, below the headers (`MS.keepF`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (tbL tc3 VF mpc npc okMid mid_ok famM)
open X86.Code.F.Layout_layout_of (code jumps)

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem mpc_eq {s : Nat} (h1 : 1 ≤ s) (h2 : s < 3) : midPc s = mpc (s - 1) ∧ midPc (s + 1) = npc (s - 1) ∧
    hvO s = 80 + 64 * (s - 1) := by
  rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- **Back from call `s` to call `s + 1`.** -/
theorem stepMid {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {s : Nat}
    (hs2 : s < 3) (st : MachineState) (h : Mid k m t d0 s st) : Eventually stepX (TBc k m t d0 s) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs1 := h.s1
  obtain ⟨e1, e2, e3⟩ := mpc_eq hs1 hs2
  have hj : s - 1 < 2 := by omega_only [hs2]
  obtain ⟨⟨c, S, sp⟩, hw, hok⟩ :=
    famM (n := 2) (f := fun j => run code jumps tc3 (mpc j) VF) (P := okMid) mid_ok hj
  ok_split (show _ from by unfold okMid at hok; exact hok) with a0c a0s a1kp a1di a1si a1dx a1cx a1r8 a1r9 a1sp
    a1r13 a1ra a1w16 a1ww a1rg
  change c = [] at a0c
  change sp = _ at a0s
  subst a0c a0s
  have hk := h.cf.kept
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + npc (s - 1))).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.mr.r13
  have hal := fb_al hpre
  have hm : Match E VF st.data := by match_with using [VF] [hrsp, hr13] [hal]
  have hpc : st.pc = Host.addrOf (k + mpc (s - 1)) := by rw [h.pc, e1]
  walk_open hp hw hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  rw [← e2] at hpc1
  have hl : limOk [(0, 8, 24)] = true := by decide
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hXb : ∀ a : BitVec 64, (∃ q ∈ [((0 : Nat), (8 : Nat), (24 : Nat))],
      (Fb m).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + q.2.2) →
      (F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat + 8 := fun a ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only at h1 h2
    omega_only [h1, h2, g1, g2, g3, g5]
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq f1 fun i hi hx => by
    have := hpre.wG
    unfold Apart at this
    have hbw := AllocModel.base_nw
    unfold NoWrap at hbw
    have h2 := hXb _ hx
    rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at h2
    omega_only [this, h2, hi, g0, g1, g3, g5]
  have hX : LowW m (fun a => ∃ q ∈ [((0 : Nat), (8 : Nat), (24 : Nat))],
      (Fb m).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + q.2.2) := fun a ha => by
    have := hXb a ha
    refine ⟨?_, by omega_only [this]⟩
    rw [inRange_iff (by omega_only [hwn])]
    omega_only [this, g0, g1, g3, g5]
  have hms := h.ms.keepF hpre hX f1 (hm1.kept hwf) hlv
  have hW : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega_only [ho])
  have hkq : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st1.data r = reg st.data r := fun r hr =>
    reg_all hm1 a1kp hr
  have hr14 : rowP m st1.data.dmem = rowP m st.data.dmem := by
    unfold rowP
    exact f1.word fun i hi hx => by
      have := hXb _ hx
      rw [show (352#64 : BitVec 64) = BitVec.ofNat 64 352 from rfl, off2,
        toNat_add_ofNat _ _ (by omega_only [g1, g4, hi])] at this
      omega_only [this]
  refine .done _ ⟨⟨E, hpc1⟩, hs2, ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre),
    cf_unsh (CallFrame.walk1 (cf_sh h.cf) hm1 hwf a1ww rfl (by simp [wordsAvoid, wsh, ws]) (limOk_r hl)),
    of_wsh (WordsAt.walk1 (wsh_of h.fw) hm1 hwf a1ww rfl
      (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (limOk_r hl)), fun i hi => ?_,
    ⟨((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160), (hkq .rbp (by simp)).trans h.mr.rbp,
      (hkq .r12 (by simp)).trans h.mr.r12, (hkq .rbx (by simp)).trans h.mr.rbx,
      by rw [hr14]; exact (hkq .r14 (by simp)).trans h.mr.r14, (hkq .r15 (by simp)).trans h.mr.r15⟩, ?_, ?_,
    (reg_of hm1 a1si).trans h.mr.rbp, (reg_of hm1 a1dx).trans h.mr.r12, (reg_of hm1 a1cx).trans h.mr.rbx,
    by rw [hr14]; exact (reg_of hm1 a1r8).trans h.mr.r14, (reg_of hm1 a1r9).trans h.mr.r15, hms⟩
  · rw [f1 _ fun hx => by
      have := hXb _ hx
      rw [toNat_add_ofNat _ _ (by omega_only [g1, g4, hi])] at this
      omega_only [this]]
    exact h.od i hi
  · have := hW 0 (by omega_only [])
    rw [BitVec.add_zero] at this
    rw [this, a1w16, show (96 : Int) + 64 * ((s - 1 : Nat) : Int) = (((80 + 64 * (s - 1)) + 16 : Nat) : Int) by
      omega, eval_ptr rfl, Fb_add, ← e3]
    rfl
  · refine (reg_of hm1 a1di).trans ?_
    rw [show (312 : Int) + 24 * ((s - 1 : Nat) : Int) = (((272 + 24 * s) + 16 : Nat) : Int) by
      omega, eval_ptr rfl, Fb_add]
    rfl

end

end X86.Pilot.LayoutOf
