module

public import X86.Pilot.TWPCuts
public meta import X86.Code.F.Table_write_pairs
public meta import X86.Sym

/-!
# `write_pairs`: the entry to the join

`w0` pushes and stores the captures, the view, `n` and `blocks`; an empty `out` goes to the join with the dangling 16
(`toA45z`), else `malloc(64 blocks)` (`toA38`); `w38` stores the capacity and goes to the join (`step38`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs

@[expose] public section

/-- A word of a walk's table. -/
theorem wAt [Labels] {d : DataMem} {B : BitVec 64} {E : Env} {tbl : List (Nat × Sym)}
    (h : WordsAt d B (tbl.map fun p => (p.1, p.2.eval E))) {o : Nat} {s : Sym} (hs : (o, s) ∈ tbl) :
    word d (B + BitVec.ofNat 64 o) = s.eval E :=
  h _ (List.mem_map.mpr ⟨(o, s), hs, rfl⟩)

theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

section
variable [AllocModel] [XHost]

/-- The entry's values: `n`, `blocks`, `64 blocks`, `eq.len`. -/
structure V0 (m : MachineData) (E : Env) : Prop where
  n : nS.eval E = BitVec.ofNat 64 (nC m)
  t : tS.eval E = BitVec.ofNat 64 (nT m)
  sz : szS.eval E = BitVec.ofNat 64 (64 * nT m)

theorem v0 {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) (r : BitVec 64) :
    V0 m (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) := by
  have hN := nums h
  have hl := hN.l60
  have hn : nS.eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) = BitVec.ofNat 64 (nC m) := nS_eval _ hl
  have ht := tS_eval _ hn (by have := hN.c57; omega)
  exact ⟨hn, ht, szS_eval _ ht (by unfold nT at *; omega)⟩

/-- The words of the entry's stores, from the walk's table. -/
theorem entWords {D : Nat} {X : Ix} {m : MachineData} (h : Pre D X m) {r : BitVec 64}
    {d : DataMem} (hW : WordsAt d (B0 m) (wsEnt.map fun p => (p.1, p.2.eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0)
      r)))) (hret : word d (B0 m + BitVec.ofNat 64 336) = word m.dmem (rspOf m)) : WordsAt d (B0 m) (wsA m) := by
  obtain ⟨b0m, -, -, -, -⟩ := reg0 h
  have hV := v0 h r
  have e344 : (Sym.load 0 344 8).eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) = eqN m := by
    rw [show (Sym.load 0 344 8).eval (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r) =
      (Env.ofMachine m [(B0 m, 352)] (fun _ => 0) r).load 0 344 8 from rfl, load_eq rfl b0m (by decide)]
    unfold eqN
    rw [← b336 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  intro w hw
  simp only [wsA, wsS, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact (wAt (s := .reg .rdi) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .rbx) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r12) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r13) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r14) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r15) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .rbp) hW (by simp [wsEnt]))
  · exact hret
  · exact (wAt (s := nS) hW (by simp [wsEnt])).trans hV.n
  · exact (wAt (s := tS) hW (by simp [wsEnt])).trans hV.t
  · exact (wAt (s := .reg .rsi) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .rdx) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r9) hW (by simp [wsEnt]))
  · exact (wAt (s := .load 0 344 8) hW (by simp [wsEnt])).trans e344
  · exact (wAt (s := .reg .rcx) hW (by simp [wsEnt]))
  · exact (wAt (s := .lit 3200) hW (by simp [wsEnt]))
  · exact (wAt (s := .reg .r8) hW (by simp [wsEnt]))
  · exact (wAt (s := nS) hW (by simp [wsEnt])).trans hV.n
  · exact (wAt (s := .ptr 0 168) hW (by simp [wsEnt])).trans (eval_ptr rfl 168)
  · exact (wAt (s := .ptr 0 136) hW (by simp [wsEnt])).trans (eval_ptr rfl 136)

omit [AllocModel] [XHost] in
theorem entRegs_ok {S : SState} (h : entRegs S = true) : S.reg .rbp = some tS ∧ S.reg .r12 = some szS ∧
    S.reg .r13 = some (.reg .r8) ∧ S.reg .rbx = some (.ptr 0 168) ∧ S.reg .r15 = some (.ptr 0 136) ∧
    keeps S [.r14] = true := by
  simp only [entRegs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

omit [AllocModel] [XHost] in
theorem wsA_le {m : MachineData} : ∀ w ∈ wsA m, 112 ≤ w.1 ∧ w.1 + 8 ≤ 352 := by
  have h : (wsA m).all (fun w => decide (112 ≤ w.1 ∧ w.1 + 8 ≤ 352)) = true := rfl
  intro w hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

/-- **The entry**: `malloc`'s return, or the join for an empty `out`. -/
theorem entry {D k : Nat} {X : Ix} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {m : MachineData} (h : Pre D X m) :
    Eventually stepX (fun st => A38 D k X m st ∨ A45 D k X m st) ⟨m, Host.addrOf k⟩ := by
  have hN := nums h
  have bN := hN.bN
  have r16 := hN.r16
  have zR := hN.zR
  have z336 := hN.z336
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  have hV := v0 h (Host.addrOf (k + 38)).toBitVec
  let E := Env.ofMachine m [(B0 m, 352)] (fun _ => 0) (Host.addrOf (k + 38)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E T0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(b336 m).symm.trans (eval_ptr rfl 336).symm, trivial⟩ trivial trivial
      trivial
  ok_split w0_ok with e0 a_ax a_sp a_sy a_ww a_rg e1 b_di b_sp b_sy b_ret b_ww b_rg
  obtain ⟨a_bp, a_12, a_13, a_bx, a_15, a_k⟩ := entRegs_ok e0
  obtain ⟨b_bp, b_12, b_13, b_bx, b_15, b_k⟩ := entRegs_ok e1
  have hfK : ∀ p, InRange (B0 m + BitVec.ofNat 64 0) (336 - 0) p → InRange (K D X m) (Z D X) p := fun p hp => by
    rw [BitVec.add_zero, Nat.sub_zero] at hp
    exact inK h hp
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- An empty `out`: to the join.
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (m.regs.get64 .r8) (m.regs.get64 .r8))
      (BitVec.ofNat 64 0) = true := hc1.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at c1
    have hl0 : len m = 0 := by unfold len; rw [show reg m .r8 = _ from c1]; rfl
    have ht0 := hN.t0 hl0
    have hww : SameOutside m.dmem st1.data.dmem (InRange (B0 m + BitVec.ofNat 64 0) (336 - 0)) :=
      hm1.sameOutside_range hwf a_ww (r := 0) (sz := 352) (lo := 0) (hi := 336) rfl (b0n.mono (by decide))
        (by decide)
    have hWt := words_walk hm1 hwf (r := 0) (sz := 352) (by rw [a_rg]; rfl) rfl a_sy
    rw [List.map_cons] at hWt
    have hret : word st1.data.dmem (B0 m + BitVec.ofNat 64 336) = word m.dmem (rspOf m) := by
      rw [hww.word (a := B0 m + BitVec.ofNat 64 336) fun i hi hx => by
        rw [BitVec.add_zero, Nat.sub_zero, BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have := inN (b0n.mono (by decide)) hx
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega, b336]
    have hWA := entWords h (fun p hp => hWt p (List.mem_cons_of_mem _ hp)) hret
    have hlv : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hww fun i hi hx => by
      rw [BitVec.add_zero, Nat.sub_zero] at hx
      exact not_inRange_of_apart (b0g.mono (m := 336) (by decide) (Nat.le_refl _)).symm base_nw
        (b0n.mono (by decide)) hi hx
    refine ⟨hpc1, (hm1.regs .rsp _ a_sp).trans (eval_ptr rfl 8), fun ht => absurd ht (by omega),
      fun p _ => hlv p, (hm1.regs .rbp _ a_bp).trans hV.t,
      (hm1.regs .r12 _ a_12).trans hV.sz, hm1.regs .r13 _ a_13, (hm1.regs .rbx _ a_bx).trans (eval_ptr rfl 168),
      (hm1.regs .r15 _ a_15).trans (eval_ptr rfl 136), ⟨fun w hw => ?_, hm1.df, hm1.kept hwf⟩,
      hww.mono fun p hp => .inl (hfK p hp)⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [ht0]
      exact hWt _ List.mem_cons_self
    · exact hWA w hw
  · -- `malloc(64 blocks)`.
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (m.regs.get64 .r8) (m.regs.get64 .r8))
      (BitVec.ofNat 64 0) = false := hc1.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne] at c1
    have hl1 : 0 < len m := by
      unfold len
      refine Nat.pos_of_ne_zero fun e => c1 ?_
      exact BitVec.eq_of_toNat_eq (by rw [show (m.regs.get64 .r8).toNat = 0 from e]; rfl)
    have ht1 := hN.t1 hl1
    have t128 := hN.t128
    have hs := stk h
    have hsp1 : rspOf st1.data = R 336 m := (hm1.regs .rsp _ b_sp).trans (ptr0 rfl)
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hww : SameOutside m.dmem st1.data.dmem (InRange (B0 m + BitVec.ofNat 64 0) (336 - 0)) :=
      hm1.sameOutside_range hwf b_ww (r := 0) (sz := 352) (lo := 0) (hi := 336) rfl (b0n.mono (by decide))
        (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hww
    have hret : word st1.data.dmem (B0 m + BitVec.ofNat 64 336) = word m.dmem (rspOf m) := by
      rw [hww.word (a := B0 m + BitVec.ofNat 64 336) fun i hi hx => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        have := inN (b0n.mono (by decide)) hx
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega, b336]
    have hWA := entWords h (words_walk hm1 hwf (r := 0) (sz := 352) (by rw [b_rg]; rfl) rfl b_sy) hret
    have cf1 : CallFrame m (B0 m) (wsA m) st1.data := ⟨hWA, hm1.df, hk1⟩
    have hdi : (reg st1.data .rdi).toNat = 64 * nT m := by
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ b_di, hV.sz, BitVec.toNat_ofNat]
      omega
    refine call_leaf hpc1 hmal (mallocPre hs hsp1 hk1 (hm1.df.trans rfl)) fun st2 hpc2 hsp2 hq => .done _ (.inl ?_)
    obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs hsp1 hk1 hww hq
    rw [hdi] at hF hadd hfr hfr1
    have hWn : (W 336 m).toNat = (rspOf m).toNat - (stack + 336) := toNat_below (by omega)
    have cf2 : CallFrame m (B0 m) (wsA m) st2.data := cf1.call hsv hfr1 fun w hw j hj hx => by
      have ho := wsA_le w hw
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (b0m _ (by omega)) hx
      · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
      · have hb : (B0 m + BitVec.ofNat 64 (w.1 + j)).toNat = (B0 m).toNat + (w.1 + j) :=
          toNat_add_ofNat _ _ (by omega)
        have := (inRange_iff (x := W 336 m) (n := stack) (by rw [hWn]; omega)).mp hx
        rw [hb, hWn] at this
        omega
    refine ⟨hpc2, by rw [hsp2, hsp1]; rfl, hl1, hp0, hF, hadd.1, fun p hp => hadd.2 p fun e => ?_,
      (hsv.1 .rbp rfl).trans ((hm1.regs .rbp _ b_bp).trans hV.t),
      (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ b_12).trans hV.sz), (hsv.1 .r13 rfl).trans (hm1.regs .r13 _ b_13),
      (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ b_bx).trans (eval_ptr rfl 168)),
      (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ b_15).trans (eval_ptr rfl 136)), cf2, hfr.mono fun q hq => ?_⟩
    · have := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hp
      exact absurd hp (by decide)
    · rcases hq with hq | hq | hq
      · exact .inr (.inr (fresh_none hF hq))
      · exact .inr (.inl hq)
      · refine .inl ?_
        have hw := h.wNw
        unfold NoWrap at hw
        have kN := hN.kN
        have := (inRange_iff (hs.wNw.mono (by omega))).mp hq
        rw [hWn] at this
        refine (inRange_iff (x := K D X m) (n := Z D X) (by omega)).mpr ?_
        omega

end

end

end X86.Pilot.TWP
