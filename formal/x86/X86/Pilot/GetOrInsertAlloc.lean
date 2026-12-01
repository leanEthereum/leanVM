module

public import X86.Pilot.GetOrInsertEntry
public import X86.Pilot.FromElemUsize

/-!
# `cpu::hints::WordMap::get_or_insert`'s new block

From `wA`'s leaf at directive 29 (a rehash): `wA2` to `__rust_alloc(24 size, 8)` (the nonnull contract), then `wB` to
the zeroing loop's head (`ZH 0`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- The new size as the binary computes it. -/
theorem szS_eval [Labels] {E : Env} {m : MachineData} (hL : E.load 1 16 8 = nW m) (hb : nOf m ≤ magic) :
    szS.eval E = BitVec.ofNat 64 (szOf m) := by
  apply BitVec.eq_of_toNat_eq
  have hb' : (nW m).toNat ≤ magic := hb
  unfold magic at hb'
  simp only [szS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hL, BitVec.ult]
  unfold szOf newSize nOf
  split
  · rename_i h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits,
      Nat.reducePow, Nat.reduceMod] at h
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rename_i h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod] at h
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

section
variable [AllocModel] [XHostV]

/-- `wA2`'s environment: the frame. -/
abbrev EA2 (k : Nat) (m : MachineData) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 176)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec

/-- `wB`'s environment: the frame, the header. -/
abbrev EB (m : MachineData) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 176), (selfOf m, 32)] (fun _ => 0) 0

omit [AllocModel] [XHostV] in
theorem g8 (m : MachineData) : G m + BitVec.ofNat 64 8 = R 160 m := by
  unfold G R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

/-- **After `__rust_alloc`**, at directive 34: the new block `Q`. -/
structure AfterAlloc (m : MachineData) (Q : BitVec 64) (d : MachineData) : Prop where
  gr : grOf m
  rax : reg d .rax = Q
  p0 : Q ≠ 0
  rbx : reg d .rbx = valOf m
  r12 : reg d .r12 = BitVec.ofNat 64 (szOf m)
  r13 : reg d .r13 = nW m
  r14 : reg d .r14 = selfOf m
  r15 : reg d .r15 = lenW m
  rsp : rspOf d = G m + BitVec.ofNat 64 16
  cf : CallFrame m (G m) (ws m) d
  w48 : word d.dmem (G m + BitVec.ofNat 64 48) = keyOf m
  fresh : Fresh m.dmem d.dmem Q (24 * szOf m)
  adds : Adds m.dmem d.dmem Q (24 * szOf m)
  frame : SameOutside m.dmem d.dmem (FZ m Q)

/-- **The new block**: from `wA`'s leaf at 29, `wA2` and `__rust_alloc(24 size, 8)`. -/
theorem toAlloc {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {st1 : MachineState} (hm1 : Match (EA k m) wA.S1 st1.data) (hpc1 : st1.pc = Host.addrOf (k + 29))
    (hg : grOf m) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 34) ∧ ∃ Q, AfterAlloc m Q st.data) st1 := by
  have hwf := EA_wf (k := k) hpre
  ok_split wA_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have hsz : 16 ≤ szOf m ∧ 24 * szOf m < 2 ^ 63 := by
    have := hpre.big
    unfold szOf newSize magic at *
    omega
  have hf1 := EA_frame hpre hm1 b10 (by decide)
  have hk1 := hm1.kept hwf
  have cf1 : CallFrame m (G m) (ws m) st1.data := ⟨EA_words hpre hm1 b9 b11, hm1.df, hk1⟩
  have h12 : reg st1.data .r12 = BitVec.ofNat 64 (szOf m) :=
    (reg_of hm1 b4).trans (szS_eval (EA_load hpre (o := 16) (by decide)) hpre.big)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 16 := (reg_of hm1 b3).trans (eval_ptr rfl 16)
  have hm0 := (stk hpre hk1 (b := G m) (n := 176) (by omega) (by omega)).1
  have hwf2 : (EA2 k m st1.data).WF := by env_auto
  have hm2 : Match (EA2 k m st1.data) SR st1.data := by match_auto using [SR] [hsp1]
  have hw48 : word st1.data.dmem (G m + BitVec.ofNat 64 48) = keyOf m := by
    rw [hm1.word hwf (r := 0) (sz := 176) (by rw [b11]; rfl) rfl (o := 48) (by decide), b8]
    rfl
  ok_split wA2_ok with c1 c2 c3 c4 c5 c6
  walk_leaves hp wA2 hwf2 hpc1 hm2 []
  have hsp2 : rspOf st'.data = R 160 m := (reg_of hm' c3).trans ((eval_ptr rfl 8).trans (g8 m))
  have hk2 : Kept m.dmem st'.data.dmem := hk1.trans (hm'.kept hwf2)
  have hf2' := frR hm' hwf2 c5 (r := 0) rfl rfl
  have hf2 : SameOutside m.dmem st'.data.dmem (InRange (R 160 m) 160) := (hf1.trans hf2').mono fun q hq => by
    have gr := g.r
    rw [inRange_iff (by omega)]
    rcases hq with hq | ⟨pr, hpr, h1, h2⟩
    · omega
    · simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      omega
  have hdi : (reg st'.data .rdi).toNat = 24 * szOf m := by
    rw [show reg st'.data .rdi = _ from reg_of hm' c1]
    show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (reg st1.data .r12) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (reg st1.data .r12) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat
      = _
    rw [h12]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hsi : (reg st'.data .rsi).toNat = 8 := by rw [show reg st'.data .rsi = _ from reg_of hm' c2]; rfl
  have hpre1 := rustAllocPre hpre.stk hsp2 hk2 (hm'.df.trans hm1.df)
    (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA2 k m st1.data) (k := k) (i := 34) hpc' hra hpre1 fun st3 hpc3 hsp3 hq => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hpre.stk hsp2 hk2 hf2 hq
  rw [hdi] at hF hadd hfr
  have kG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  have wnw := hpre.stk.wNw
  unfold NoWrap at b0 wnw
  unfold Apart at kG
  have hst : ∀ q : BitVec 64, (G m).toNat + 8 ≤ q.toNat → q.toNat < (G m).toNat + 176 →
      ¬(InRange (reg st3.data .rax) (reg st'.data .rdi).toNat q ∨ InRange base size q ∨
        InRange (WR 160 m) (stack + 32) q) := fun q h1 h2 hx => by
    rcases hx with hx | hx | hx
    · rw [hdi] at hx
      have hq : q = G m + BitVec.ofNat 64 (q.toNat - (G m).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      rw [hq] at hx
      exact RustAlloc.not_fresh hF
        ((stk hpre (Kept.refl _) (b := G m) (n := 176) (by omega) (by omega)).1 _ (by omega)) hx
    · rw [inRange_iff base_nw] at hx; omega
    · rw [inRange_iff (hpre.stk.wNw.mono (by omega))] at hx; omega
  have cf2 : CallFrame m (G m) (ws m) st'.data :=
    X86.Cfg.CallFrame.walk1 (st := st') (r := 0) (sz := 176) cf1 hm' hwf2 c5 rfl rfl rfl
  have hreg : ∀ q, calleeSaved q = true → reg st3.data q = reg st'.data q := fun q hq => hsv.1 q hq
  refine .done _ ⟨hpc3, reg st3.data .rax, hg, rfl, hp0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF, hadd,
    hfr.mono fun q hq => ?_⟩
  · exact (hreg .rbx rfl).trans ((reg_all hm' c4 (by simp)).trans (reg_of hm1 b1))
  · exact (hreg .r12 rfl).trans ((reg_all hm' c4 (by simp)).trans h12)
  · exact (hreg .r13 rfl).trans ((reg_all hm' c4 (by simp)).trans ((reg_of hm1 b5).trans
      (EA_load hpre (by decide))))
  · exact (hreg .r14 rfl).trans ((reg_all hm' c4 (by simp)).trans ((reg_of hm1 b6).trans (ptr0 rfl)))
  · exact (hreg .r15 rfl).trans ((reg_all hm' c4 (by simp)).trans ((reg_of hm1 b7).trans
      (EA_load hpre (by decide))))
  · rw [hsp3, hsp2, ← g8, BitVec.add_assoc]
    rfl
  · refine cf2.call hsv hfr1 fun pr hpr j hj => hst _ ?_ ?_
    · have ho : 120 ≤ pr.1 ∧ pr.1 ≤ 168 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · have ho : 120 ≤ pr.1 ∧ pr.1 ≤ 168 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · rw [hfr1.word fun j hj => hst _ ?_ ?_, hf2'.word fun j hj hx => ?_]
    · exact hw48
    · obtain ⟨pr, hpr, h1, h2⟩ := hx
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at h1 h2
      omega
    · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr ((show InRange (WR 160 m) (stack + 32 + 160) q from hq).mono (by omega)))

end

end

end X86.Pilot.GetOrInsert
