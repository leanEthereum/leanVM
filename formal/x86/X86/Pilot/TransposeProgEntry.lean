module

public import X86.Pilot.TransposeProgJoin

/-!
# `Folded::transpose`: the entry to the join

The entry `w0` to the `DIV` (`div_ok`, a nonzero `n_lanes`), `w13` to the join (a zero size, the dangling 8), to
`__rust_alloc` (`allocPath`, then `w40` to the join) or to the capacity trap the precondition excludes; then
`fromJ`. The contract `spec`.
-/

namespace X86.Pilot.TransposeProg

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.TransposeProgWalks X86.Pilot.TransposeDispatch
open X86.Code.F.Transpose

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

section
variable [AllocModel] [XHost]

/-- The frame's words after a walk from the entry that wrote them. -/
theorem cfOf {D : Nat} {m : MachineData} (h : Pre D m) {r : BitVec 64} {S : SState} {d : MachineData}
    (hm : Match (Env.ofMachine m [(B0 m, 136)] (fun _ => 0) r) S d)
    (hwf : (Env.ofMachine m [(B0 m, 136)] (fun _ => 0) r).WF) (hf : frameOk S = true) (hr : S.regions = [136]) :
    CallFrame m (B0 m) (ws m) d := by
  have hN := nums h
  unfold frameOk at hf
  ok_split hf with f8 f16 f24 f80 f88 f96 f104 f112 f120 f128
  have hw : ∀ o, o + 8 ≤ 136 → word d.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(B0 m, 136)] (fun _ => 0) r) :=
    fun o ho ↦ hm.word hwf (r := 0) (sz := 136) (by rw [hr]; rfl) rfl ho
  refine ⟨fun w hw' ↦ ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hw 8 (by decide), f8]; exact lS_eval
  · rw [hw 16 (by decide), f16]; exact strS_eval hN
  · rw [hw 24 (by decide), f24]; rfl
  · rw [hw 80 (by decide), f80]; rfl
  · rw [hw 88 (by decide), f88]; rfl
  · rw [hw 96 (by decide), f96]; rfl
  · rw [hw 104 (by decide), f104]; rfl
  · rw [hw 112 (by decide), f112]; rfl
  · rw [hw 120 (by decide), f120]; rfl
  · rw [hw 128 (by decide), f128]
    show (Env.ofMachine m [(B0 m, 136)] (fun _ => 0) r).load 0 128 8 = _
    rw [load_eq (r := 0) rfl (reg0 h).1 (by decide), b0_add]

omit [AllocModel] [XHost] in
/-- A strict `seta` flag on numbers that are not above. -/
theorem gtF {x c : Nat} (hx : x ≤ c) (hc : c < 2 ^ 64) :
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 c) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 c)) = false := by
  rcases Nat.lt_or_eq_of_le hx with h1 | rfl
  · simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (Nat.lt_trans h1 hc), h1, decide_true, Bool.not_true, Bool.false_and]
  · simp only [CmpOp.apply, beq_self_eq_true, Bool.not_true, Bool.and_false]

/-- **`__rust_alloc(16 n_lanes stride, 8)`** (a nonzero size), the null test, to the join. -/
theorem allocPath {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D m)
    {st3 : MachineState} (hm3 : Match (Env.ofMachine m [(B0 m, 136)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec)
      w13.S1 st3.data)
    (hwf : (Env.ofMachine m [(B0 m, 136)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec).WF)
    (hpc3 : Stop.Ok (Env.ofMachine m [(B0 m, 136)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec) k st3
      (.call raL 40)) (htot : tot m ≠ 0) :
    Eventually (stepX) (fun st ↦ ∃ p, At49 D k m p st) st3 := by
  have hN := nums h
  have tb := hN.tb
  have bN := hN.bN
  have zR := hN.zR
  have kN := hN.kN
  unfold Z at zR kN
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  ok_split w13_ok with z_bx z_bp z_12 z_13 z_14 z_15 z_k z_sp z_fr z_ww z_rg a_di a_si a_bx a_12 a_13 a_14 a_15 a_k
    a_sp a_fr a_ww a_rg
  have hs := stk h
  have hsp3 : rspOf st3.data = R 128 m := (hm3.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hk3 : Kept m.dmem st3.data.dmem := hm3.kept hwf
  have hf3 : SameOutside m.dmem st3.data.dmem (InRange (R 128 m) 128) := by
    have h' := hm3.sameOutside_range hwf a_ww (r := 0) (sz := 136) (lo := 0) (hi := 128) rfl (b0n.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hcf3 := cfOf h hm3 hwf a_fr a_rg
  have hal : RustAlloc.alignOf st3.data = 2 ^ (RustAlloc.alignOf st3.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st3.data .rsi = _ from hm3.regs .rsi _ a_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre hs hsp3 hk3 hm3.df hal
  refine call_leaf hpc3 hra hpre1 fun st4 hpc4 hsp4 hq ↦ ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hsp3 hk3 hf3 hq
  have hdi : (reg st3.data .rdi).toNat = 16 * tot m := by
    rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ a_di, byS_eval hN, BitVec.toNat_ofNat]
    omega
  rw [hdi] at hF hadd hfr hfr1
  have hWR : (WR 128 m).toNat = (rspOf m).toNat - (stack + 160) := toNat_below (by omega)
  have hcf4 : CallFrame m (B0 m) (ws m) st4.data := hcf3.call hsv hfr1 fun w hw j hj hx ↦ by
    have ho : 8 ≤ w.1 ∧ w.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (b0m _ (by omega)) hx
    · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
    · have hb : (B0 m + BitVec.ofNat 64 (w.1 + j)).toNat = (B0 m).toNat + (w.1 + j) :=
        toNat_add_ofNat _ _ (by omega_only [b0nw, ho, hj])
      have := inN (by rw [hWR]; omega_only [zR, hN.r8]) hx
      rw [hb, hWR] at this
      have h2 := this.2
      omega_only [h2, bN, zR, ho]
  have hd4 : rspOf st4.data = B0 m + BitVec.ofNat 64 8 := hsp4.trans (by rw [hsp3]; rfl)
  have hk4 := hcf4.kept
  let E := Env.ofMachine st4.data [(B0 m, 136)] (fun _ => 0) 0
  have hwf4 : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk4, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm4 : Match E S40 st4.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hd4.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w40_ok with e_si e_bp e_13 e_sp e_k e_mem e_rg
  refine walk_then hp w40 hwf4 (by walk_ret) hpc4 hm4
    ⟨fun st5 ⟨_, hc, _⟩ ↦ ?_, fun st5 ⟨hm5, _, hpc5⟩ ↦ .done _ ?_, trivial⟩
  · exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st4.data .rax) (reg st4.data .rax))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
    exact hp0 h1
  have hd : st5.data.dmem = st4.data.dmem := Match.dmem_eq hm5 hwf4 e_mem
  have hcs : ∀ q, calleeSaved q = true → reg st4.data q = reg st3.data q := hsv.1
  have k5 : ∀ q ∈ [Reg64.rbx, .r12, .r14, .r15], reg st5.data q = reg st4.data q := fun q hq ↦ keepR hm5 e_k hq
  refine ⟨reg st4.data .rax, hpc5, (hm5.regs .rsp _ e_sp).trans (eval_ptr rfl 8),
    ((k5 .rbx (by simp)).trans (hcs .rbx rfl)).trans (hm3.regs .rbx _ a_bx), hm5.regs .rbp _ e_bp,
    ((hm5.regs .rsi _ e_si).trans (hcs .r13 rfl)).trans (hm3.regs .r13 _ a_13),
    ((k5 .r12 (by simp)).trans (hcs .r12 rfl)).trans ((hm3.regs .r12 _ a_12).trans (chS_eval hN)),
    ((hm5.regs .r13 _ e_13).trans (hcs .r12 rfl)).trans ((hm3.regs .r12 _ a_12).trans (chS_eval hN)),
    ((k5 .r14 (by simp)).trans (hcs .r14 rfl)).trans ((hm3.regs .r14 _ a_14).trans (totS_eval hN)),
    ((k5 .r15 (by simp)).trans (hcs .r15 rfl)).trans (hm3.regs .r15 _ a_15),
    ⟨fun w hw ↦ hd ▸ hcf4.words w hw, hm5.df.trans hcf4.df, hd ▸ hcf4.kept⟩,
    fun _ ↦ ⟨hp0, hd ▸ hF, hd ▸ hadd.1⟩, fun h0 ↦ absurd h0 htot, fun q hq ↦ hd ▸ hadd.2 q hq,
    fun q hq ↦ (hd ▸ hfr) q fun hx ↦ ?_⟩
  rcases hx with hx | hx | hx
  · exact hq (.inr (.inr (fresh_none hF hx)))
  · exact hq (.inl hx)
  · refine hq (.inr (.inl ?_))
    have kz : NoWrap (K D m) (Z D) := h.wNw.mono (by omega)
    have := (inRange_iff (hs.wNw.mono (by omega))).mp hx
    rw [hWR] at this
    refine (inRange_iff kz).mpr ?_
    rw [kN]
    unfold Z
    omega_only [this, zR]

/-- **The entry to the join**: the `DIV`, the capacity check, the zero size or `__rust_alloc`. -/
theorem toJoin {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D m) :
    Eventually stepX (fun st ↦ ∃ p, At49 D k m p st) ⟨m, Host.addrOf k⟩ := by
  have hN := nums h
  have tb := hN.tb
  have ct := hN.ct
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  let E := Env.ofMachine m [(B0 m, 136)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨(b0_add m).symm.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial
      trivial
  ok_split w0_ok with a_dx a_k
  refine walk_then hp w0 hwf (by walk_ret) (by rw [Nat.add_zero]) hm
    ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp w0_d
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp : (divD .W64 .rcx :: code.drop 13).IsInfixAt Host.prog (k + 12) :=
    List.IsInfixAt.trans (show (divD .W64 .rcx :: code.drop 13).IsInfixAt code 12 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ ↦ ?_
  · rw [hm1.getR a_dx]
    rfl
  · rw [get_low, keepR hm1 a_k (List.mem_singleton_self _), low_W64]
    exact h.nz
  have hst : S13 = S' := by
    unfold S13
    rw [l0, hS']
    rfl
  ok_split w13_ok with z_bx z_bp z_12 z_13 z_14 z_15 z_k z_sp z_fr z_ww z_rg a_di a_si a_bx a_12 a_13 a_14 a_15 a_k
    a_sp a_fr a_ww a_rg
  refine walk_then hp w13 hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, hc, hpc3⟩ ↦ .done _ ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ ↦ ?_, fun st3 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · -- The zero size: the dangling buffer.
    have hz : tot m = 0 := by
      have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (byS.eval E) (byS.eval E))
        (BitVec.ofNat 64 0) = true := hc.1
      rw [byS_eval hN] at h1
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h1
      have h2 := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have hfr : SameOutside m.dmem st3.data.dmem (InRange (B0 m + BitVec.ofNat 64 8) 120) :=
      hm3.sameOutside_range hwf z_ww (r := 0) (sz := 136) (lo := 8) (hi := 128) rfl (b0n.mono (by decide))
        (by decide)
    have bN := hN.bN
    have zR := hN.zR
    have kN := hN.kN
    unfold Z at zR kN
    have hb8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := toNat_add_ofNat _ _ (by
      have := b0n; unfold NoWrap at this; omega)
    have g8 : Apart base size (B0 m + BitVec.ofNat 64 8) 120 := by
      have g := b0g
      unfold Apart at g ⊢
      rw [hb8]
      omega
    refine ⟨8#64, hpc3, (hm3.regs .rsp _ z_sp).trans (eval_ptr rfl 8), hm3.regs .rbx _ z_bx, hm3.regs .rbp _ z_bp,
      keepR hm3 z_k (List.mem_singleton_self _), (hm3.regs .r12 _ z_12).trans (chS_eval hN),
      (hm3.regs .r13 _ z_13).trans (by rw [show chunks m = 0 by omega]; rfl),
      (hm3.regs .r14 _ z_14).trans (totS_eval hN), hm3.regs .r15 _ z_15, cfOf h hm3 hwf z_fr z_rg,
      fun h0 ↦ absurd hz h0, fun _ ↦ rfl,
      fun q _ ↦ live_eq hfr (fun i hi hx ↦
        not_inRange_of_apart g8 base_nw (b0n.shift (by decide) (by decide)) hi hx) q,
      hfr.mono fun q hq ↦ ?_⟩
    refine .inr (.inl ((inRange_iff (h.wNw.mono (by omega))).mpr ?_))
    have := (inRange_iff (b0n.shift (o := 8) (n' := 120) (by decide) (by decide))).mp hq
    rw [hb8] at this
    rw [kN]
    unfold Z
    omega_only [this, bN, zR]
  · -- `__rust_alloc`.
    have hz : tot m ≠ 0 := by
      have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (byS.eval E) (byS.eval E))
        (BitVec.ofNat 64 0) = false := hc.1
      rw [byS_eval hN] at h1
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne] at h1
      intro h0
      apply h1
      rw [h0]
    exact allocPath hp hra h hm3 hwf hpc3 hz
  · -- The capacity trap: excluded.
    exfalso
    have hby : byS.eval E = BitVec.ofNat 64 (16 * tot m) := byS_eval hN
    have hto : totS.eval E = BitVec.ofNat 64 (tot m) := totS_eval hN
    have g1 : (gtC byS 9223372036854775800).eval E = false := by
      simp only [gtC, SBool.eval, Sym.eval, hby]
      exact gtF (by omega) (by decide)
    have g2 : (gtC totS 1152921504606846968).eval E = false := by
      simp only [gtC, SBool.eval, Sym.eval, hto]
      exact gtF (by omega) (by decide)
    have h1 : capC.eval E = false := hc.1
    have h2 : capC.eval E = true := by
      simp only [capC, SBool.eval, Sym.eval, g1, g2, Bool.false_eq_true, ↓reduceIte]
      decide +kernel
    rw [h2] at h1
    exact absurd h1 (by decide)

/-- **The contract**: placed anywhere, `Folded::transpose` with `__rust_alloc`'s contract (a nonnull block),
`dispatch`'s (`DispatchSpec D`) and `New_call_32`'s at the task's label. -/
theorem spec {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) (hd : DispatchSpec D)
    (h32 : Spec (Labels.label taskL) NC32.Pre NC32.Post) : Spec (Host.addrOf k) (Pre D) (Post D) := fun _ h ↦
  Eventually.bind (toJoin hp hra h) fun _ ⟨_, hJ⟩ ↦ fromJ hp hd h32 h hJ

end

end

end X86.Pilot.TransposeProg
