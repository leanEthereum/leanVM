module

public import X86.Pilot.ExecScalarsFetchA

/-!
# `cpu::execute::execute_scalars`: the fetch's arm leaf

`post_wA`: the arm's cut from the leaf of `wA t` that reaches it.
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLiveKit
open X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsHeadStep

@[expose] public section

variable [AllocModel] [XHostV]

/-- The fetch's frame writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 16, 24), (0, 68, 72), (0, 520, 636)]

theorem post_wA {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {x : MemW × S.G × AdvW}
    {st : MachineState} (hF : F1At GR k m s x st) (hj : JtOk m) {t : Nat} (ht : t < 6) (hlt : s.pc < (ctx m).nops)
    (htag : (wordN m.dmem (opA m s.pc) 1).toNat = t) {S' : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0) S' st1.data)
    (hl : aLeaf S' = true) (hr10 : aR10 S' t = true) (hk : aK S' = true)
    (hpc1 : st1.pc = Host.addrOf (k + armD t)) :
    ArmAt GR k m (preStep s x) st1 := by
  have bd := hF.bd
  have hs := bd.stk
  have hr := bd.rep
  have hP := bd.prog
  have hwf := envA bd hj ht hlt
  simp only [aLeaf, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩, g12⟩ := hl
  simp only [aK, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hk
  have hF8 := f8_map hs bd
  have e3 := f8_nat hs
  have e1 := fr_nat hs
  have hFw := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  -- the count
  have hbB : vblk st.data.dmem (at' (Fr m) 880) 4 ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops :=
    mem_O GR _ _ _ (by simp)
  have hle := hr.bc.le
  have hbl := hr.bcLen
  have hcap : capAt st.data.dmem (at' (Fr m) 880) ≠ 0 := by omega
  have hblk : (vblk st.data.dmem (at' (Fr m) 880) 4).2 = capAt st.data.dmem (at' (Fr m) 880) * 4 := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hcap, ↓reduceIte]
  obtain ⟨-, -, bM, bN, -, -⟩ := hr.bc.own hcap
  have bN' := bN
  unfold NoWrap at bN'
  have eA : (bcA st.data.dmem m s.pc).toNat = (ptrAt st.data.dmem (at' (Fr m) 880)).toNat + 4 * s.pc :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hAnw : (bcA st.data.dmem m s.pc).toNat + 4 ≤ 2 ^ 64 := by omega
  have p1 : Mapped st.data.dmem (bcA st.data.dmem m s.pc) 4 :=
    (part_ok bM bN (Kept.refl _) (b := bcA st.data.dmem m s.pc) (n := 4) (by omega) (by omega)).1
  have nA : ∀ q, (m.dmem.get? q).isSome → ¬InRange (bcA st.data.dmem m s.pc) 4 q := fun q hm0 hin => by
    rw [X86.Sym.inRange_iff hAnw] at hin
    have hq : q = ptrAt st.data.dmem (at' (Fr m) 880) + BitVec.ofNat 64 (4 * s.pc + (q.toNat -
        (bcA st.data.dmem m s.pc).toNat)) := by
      apply BitVec.eq_of_toNat_eq
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    have h2 : m.dmem.get? (ptrAt st.data.dmem (at' (Fr m) 880) + BitVec.ofNat 64 (4 * s.pc + (q.toNat -
        (bcA st.data.dmem m s.pc).toNat))) = none := hr.fresh _ hbB _ (by rw [hblk]; omega)
    rw [hq, h2] at hm0
    exact absurd hm0 (by decide)
  have hbcv : u32 st.data.dmem (bcA st.data.dmem m s.pc) = s.tr.bc s.pc := by
    rw [← hF.dec.2.2.2]
    show _ = (if s.pc < lenAt st.data.dmem (at' (at' (Fr m) 736) 144) then _ else _)
    rw [at_add]
    simp only [show s.pc < lenAt st.data.dmem (at' (Fr m) (736 + 144)) by
      show s.pc < lenAt st.data.dmem (at' (Fr m) 880); omega, ↓reduceIte]
    rfl
  have hbc32 : s.tr.bc s.pc + 1 < 2 ^ 32 := by
    have := hF.ok.bc s.pc
    have := hF.ok.steps
    have : maxSteps = 153391689 := rfl
    omega
  -- the program's bytes
  obtain ⟨rM, rN, rW, rG, rH⟩ := hP.recs s.pc hlt
  have aR := agree_m bd rM rN rW rG
  have p3 : Mapped st.data.dmem (opA m s.pc) 40 := Agree.mapped aR rM
  -- the writes
  have hsw := hm1.sameOutside_within hwf g3
  have hX : SameOutside st.data.dmem st1.data.dmem fun q => (∃ p ∈ lim0, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2) ∨ InRange (bcA st.data.dmem m s.pc) 4 q :=
    hsw.mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [Env.ofMachine_regions, List.mem_cons, List.not_mem_nil, or_false] at hp hb
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [RA, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ⟨_, List.mem_cons_self .., h1, h2⟩
      · simp only [RA, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1, h2⟩
      · simp only [RA, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h1, h2⟩
      · simp only [RA, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        refine .inr ?_
        rw [X86.Sym.inRange_iff hAnw]
        dsimp only at h1 h2
        omega
  have hXs : SameOutside st.data.dmem st1.data.dmem fun q => Scr m q ∨ InRange (bcA st.data.dmem m s.pc) 4 q :=
    hX.mono fun q h => h.elim (fun h' => .inl (scr_of8 hs (lim := lim0) (by decide) h')) .inr
  have fA : ∀ o n, o + n ≤ 1744 → offL lim0 o n = true → Agree st.data.dmem st1.data.dmem (at' (Fr m) o) n :=
    fun o n hon hoff i hi => hX _ fun h => by
      rcases h with ⟨p, hp, h1, h2⟩ | hin
      · simp only [offL, lim0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hoff
        simp only [lim0, List.mem_cons, List.not_mem_nil, or_false] at hp
        have eq : (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + o + i := by
          unfold at'
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
          omega
        rw [eq] at h1 h2
        rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
      · exact nA _ (win_some bd (fr_win hs hon hi)) hin
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have h896 := fA 896 8 (by decide) (by decide)
  have hlen1 : lenAt st1.data.dmem (at' (Fr m) 880) = lenAt st.data.dmem (at' (Fr m) 880) := by
    unfold lenAt
    have e2 : at' (Fr m) 880 + 16#64 = at' (Fr m) 896 := at_add _ 880 16
    rw [e2, h896.wd (Nat.le_refl 8)]
  have hVX : SameOutside st.data.dmem st1.data.dmem (VX m st.data.dmem 6) := hXs.mono fun q h => h.elim .inl
    fun hin => by
      refine .inr (.inr ?_)
      rw [X86.Sym.inRange_iff hAnw] at hin
      show InRange (ptrAt st.data.dmem (at' (Fr m) 880)) (blkAt st.data.dmem (at' (Fr m) 880) 4) q
      unfold blkAt
      simp only [hcap, ↓reduceIte]
      rw [X86.Sym.inRange_iff bN']
      omega
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_vec bd (t := 6) (by decide) hVX hk1 (show lenAt st1.data.dmem (at' (Fr m) 880) ≤
    capAt st.data.dmem (at' (Fr m) 880) by omega) (fun _ => hlen1) (fun h => absurd h (by decide)) hF.dec hm1.df
    hrsp1
  -- the count after the walk
  have hl1 : (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 1 0 4 =
      BitVec.ofNat 64 (s.tr.bc s.pc) := by
    rw [load_eqN (r := 1) rfl p1 (by decide), BitVec.add_zero, ← hbcv]
    unfold u32
    exact (ofNat_toNat' _).symm
  have hv : u32 st1.data.dmem (bcA st.data.dmem m s.pc) = s.tr.bc s.pc + 1 := by
    unfold u32
    have h := match_wordN hm1 hwf (r := 1) (sz := 4) (o := 0) (n := 4) (by rw [g2]; rfl) rfl (by decide) (by decide)
    have e0 : bcA st.data.dmem m s.pc + BitVec.ofNat 64 0 = bcA st.data.dmem m s.pc := BitVec.add_zero _
    rw [e0, g6] at h
    rw [h]
    show (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      ((Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 1 0 4) (BitVec.ofNat 64 1))).toNat = _
    rw [hl1]
    simp [UnOp.apply, BinOp.apply, ext, low]
    omega
  have htr := tr_bump bd hF.dec.2.2.2 hlt hXs hv
  rw [htr] at d1
  -- registers
  have hld : ∀ o n, o + n ≤ 40 → n ≤ 8 →
      (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 o n =
        wordN m.dmem (opA m s.pc + BitVec.ofNat 64 o) n := fun o n h1 h2 => by
    rw [load_eqN (r := 3) rfl p3 h1]
    exact (aR.sub (o := o) (k := n) h1).wdN (Nat.le_refl n)
  have hwd : ∀ o, o + 8 ≤ 40 →
      (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 o 8 =
        word m.dmem (opA m s.pc + BitVec.ofNat 64 o) := fun o h1 => by
    rw [load_eq (r := 3) rfl p3 h1]
    exact aR.atR h1
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r14], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g12 q hq))
  have hpc32 := hF.ok.pc
  have hsm := hP.small
  obtain ⟨y1, -, hy1⟩ := wordN1_eq (d := m.dmem) (a := at' (opA m s.pc) 1) (fun i hi => rM (1 + i) (by omega) |>
    fun h => by unfold at'; rwa [BitVec.add_assoc, ← BitVec.ofNat_add])
  refine ⟨hpc1.trans (by
      show Host.addrOf (k + armD t) = Host.addrOf (k + armDir (opOf m.dmem (opA m s.pc)))
      rw [armDir_op htag ht]), b1, hlt, ?_, ?_, ?_, ?_, ?_, ?_, by show s.tr.bc s.pc < 2 ^ 32; omega, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, d1, ⟨hF.ok.pc, hF.ok.fp, hF.ok.steps, hF.ok.bc, hF.ok.fpc, hF.ok.rl⟩, ?_, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (reg_of hm1 g7).trans ?_
    show (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 4 4 = _
    rw [hld 4 4 (by decide) (by decide)]
    exact (ofNat_toNat' _).symm
  · exact (reg_of hm1 g8).trans (hwd 8 (by decide))
  · rw [← f8_at hs 8, Sym.Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
    show BinOp.apply .shr .W64 ((Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 8 8)
      (BitVec.ofNat 64 32) = _
    rw [shr32, hwd 8 (by decide)]
    rfl
  · exact (reg_of hm1 g9).trans (hwd 16 (by decide))
  · refine (reg_of hm1 g11).trans ?_
    show UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 _
      (UnOp.apply .trunc .W8 ((Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 1 1))) = _
    rw [hld 1 1 (by decide) (by decide)]
    refine zext_merge2 ?_
    show (wordN m.dmem (at' (opA m s.pc) 1) 1).toNat < 256
    rw [hy1]
    simp only [BitVec.toNat_ofNat]
    have := y1.toNat_lt
    omega
  · exact (reg_of hm1 g10).trans hl1
  · rw [reg, hkp .rbx (by simp)]; exact hF.rbx
  · rw [reg, hkp .rbp (by simp)]; exact hF.rbp
  · rw [reg, hkp .r14 (by simp)]; exact hF.r14
  · unfold u32
    rw [← f8_at hs 60, match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide) (by decide), g5]
    show (BinOp.apply .add .W32 ((Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 0 432 8)
      (BitVec.ofNat 64 1)).toNat = _
    rw [load_eq (r := 0) rfl hF8.1 (by decide)]
    have h424 : word st.data.dmem (F8 m + BitVec.ofNat 64 432) = BitVec.ofNat 64 s.pc :=
      (congrArg (word st.data.dmem) (f8_at hs 424)).trans hF.sv.1
    rw [h424]
    exact add32 (by omega)
  · exact ((fA 424 8 (by decide) (by decide)).wd (Nat.le_refl 8)).trans hF.sv.1
  · exact ((fA 504 8 (by decide) (by decide)).wd (Nat.le_refl 8)).trans hF.sv.2
  · rw [reg, reg_of hm1 (beq_iff_eq.mp hr10)]
    show low .W8 (BinOp.apply .merge .W8 (st.data.regs.get64 .r10) (BitVec.ofNat 64 t)) = _
    simp only [BinOp.apply]
    rw [X86.Sym.Gf2.low8_replaceLow]
    exact congrArg (fun n => low .W8 (BitVec.ofNat 64 n)) htag.symm
  · refine (reg_of hm1 k1).trans ?_
    show (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 24 4 = _
    rw [hld 24 4 (by decide) (by decide)]
    exact (ofNat_toNat' _).symm
  · refine (reg_of hm1 k2).trans ?_
    show (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 28 4 = _
    rw [hld 28 4 (by decide) (by decide)]
    exact (ofNat_toNat' _).symm
  · refine (reg_of hm1 k3).trans ?_
    show (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 32 4 = _
    rw [hld 32 4 (by decide) (by decide)]
    exact (ofNat_toNat' _).symm
  · rw [reg, reg_of hm1 k4]
    show low .W8 (BinOp.apply .merge .W8 (st.data.regs.get64 .r15) (UnOp.apply .trunc .W8
      ((Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 2 1))) = _
    simp only [BinOp.apply]
    rw [X86.Sym.Gf2.low8_replaceLow, hld 2 1 (by decide) (by decide)]
    simp only [UnOp.apply, low_ext]
    rfl
  · rw [reg, reg_of hm1 k5]
    show low .W8 (BinOp.apply .merge .W8 _ (UnOp.apply .trunc .W8
      ((Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 3 3 1))) = _
    simp only [BinOp.apply]
    rw [X86.Sym.Gf2.low8_replaceLow, hld 3 1 (by decide) (by decide)]
    simp only [UnOp.apply, low_ext]
    rfl
  · intro i hi
    have hz := beq_iff_eq.mp (List.all_eq_true.mp k6 i (List.mem_range.mpr hi))
    unfold u32
    rw [← f8_at hs (512 + 4 * i), show 8 + (512 + 4 * i) = 520 + 4 * i by omega,
      match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega) (by decide), hz]
    rfl

end

end X86.Pilot.ExecScalarsFetch
