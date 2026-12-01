module

public import X86.Pilot.NC26Pre

/-!
# `New_call_26`: the entry

`wE` from the entry: an empty range returns at once; otherwise the pushes, the closure's fields and the first task's
registers, the loop's head (`entryStep`).
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_7e7516b8 X86.Pilot.NC26Walks
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

theorem b80 (m : MachineData) : B m + BitVec.ofNat 64 80 = rspOf m := BitVec.sub_add_cancel _ _

theorem b88 (m : MachineData) : B m + BitVec.ofNat 64 88 = rspOf m + 8#64 := by
  unfold B
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The range test: `e ≤ s`. -/
theorem rng [Labels] {E : Env} {b : Bool}
    (h : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b) :
    b = true ↔ (E.regs .rdx).toNat ≤ (E.regs .rsi).toNat := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult] at h
  rw [← h]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]

theorem word_ofNat (d : DataMem) (a : BitVec 64) : word d a = BitVec.ofNat 64 (word d a).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [AllocModel] [XHostV]

/-- The entry's environment: the frame (region 0), the closure (1). -/
abbrev EE (m : MachineData) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 88), (envOf m, 48)] (fun _ => 0) 0

theorem ee_wf {m : MachineData} (hpre : Pre m) : (EE m m).WF := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have em := hpre.env.map
  have en := hpre.env.nw
  have ek := hpre.env.ks
  unfold NoWrap at fn en
  unfold Apart at ek
  have hbe : (envOf m).toNat + 48 ≤ (B m).toNat ∨ (B m).toNat + 88 ≤ (envOf m).toNat := by
    omega_only [ek, g0, g1, g2]
  clear ek
  env_auto

/-- The frame words after the pushes. -/
theorem cf_entry {m : MachineData} (hpre : Pre m) {S : SState} {st : MachineState}
    (hm : Match (EE m m) S st.data) (hr : S.regions = [88, 48])
    (h32 : loadSym S.mem 0 32 8 = .reg .rbx) (h40 : loadSym S.mem 0 40 8 = .reg .r12)
    (h48 : loadSym S.mem 0 48 8 = .reg .r13) (h56 : loadSym S.mem 0 56 8 = .reg .r14)
    (h64 : loadSym S.mem 0 64 8 = .reg .r15) (h72 : loadSym S.mem 0 72 8 = .reg .rbp)
    (hww : writesWithin S [(0, 8, 80)] = true) :
    CallFrame m (B m) (ws m) st.data := by
  have hwf := ee_wf hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hW : ∀ o, o + 8 ≤ 88 →
      word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m m) :=
    fun o ho => hm.word hwf (r := 0) (sz := 88) (by rw [hr]; rfl) rfl ho
  refine ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW 32 (by decide), h32]; rfl
  · rw [hW 40 (by decide), h40]; rfl
  · rw [hW 48 (by decide), h48]; rfl
  · rw [hW 56 (by decide), h56]; rfl
  · rw [hW 64 (by decide), h64]; rfl
  · rw [hW 72 (by decide), h72]; rfl
  · have hf := (hm.sameOutside_within hwf hww)
    refine (hf.word fun i hi ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_).trans
      (show word m.dmem (B m + BitVec.ofNat 64 80) = word m.dmem (rspOf m) by rw [b80])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold NoWrap at fn
    have e : (B m + BitVec.ofNat 64 80 + BitVec.ofNat 64 i).toNat = (B m).toNat + (80 + i) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    subst hp
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    omega

/-- The entry walk's writes: in the stack. -/
theorem fr_entry {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData} (hm : Match (EE m m) S d)
    {lo : Nat} (hlo : lo < 80) (hww : writesWithin S [(0, lo, 80)] = true) :
    SameOutside m.dmem d.dmem (fun q => InRange (K m) (stack + 272) q) := by
  have hwf := ee_wf hpre
  refine (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [inRange_iff (by omega_only [g0, g2, g3])]
  omega_only [h1, h2, g0, g1, g2, hlo]

/-- **The entry**: the return for an empty range, else the head of task `s`. -/
theorem entryStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Hd k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hwf := ee_wf hpre
  have hm : Match (EE m m) SE m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (b80 m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have es : (m.regs.get64 .rsi).toNat = sOf m := rfl
  have ee : (m.regs.get64 .rdx).toNat = eOf m := rfl
  have ld : ∀ o, o + 8 ≤ 48 → (EE m m).load 1 o 8 = word m.dmem (envOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hpre.env.map ho
  ok_split wE_ok with s0cs s0sp s0ww s0r e1ax e1bx e1bp e1sp e18 e113 e115 m8 m16 m24 m32 m40 m48 m56 m64 m72
    e1ww e1r
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hle : eOf m ≤ sOf m := (rng hc.1).mp rfl
    have hk := hm'.kept hwf
    have hfr := fr_entry hpre hm' (by decide) s0ww
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (by rw [b80]) hpc', exit_rsp hm' rfl s0sp (b88 m),
      fun i h1 h2 => absurd h2 (by omega), hfr.mono fun _ h => .inr (.inl h),
      rk_frame hpre (fun _ _ => rfl) hfr, hm'.calleeSaved s0cs, hk, hm'.df⟩
  · have hlt : sOf m < eOf m := Nat.lt_of_not_le fun h => absurd ((rng hc.1).mpr h) (by decide)
    have hc0 := cs_pos hpre
    have hfu := hpre.full
    have hcs : cs m * sOf m + cs m ≤ tot m := by
      have := Nat.mul_le_mul_left (cs m) (show sOf m + 1 ≤ eOf m from hlt)
      rw [Nat.mul_succ] at this
      omega
    simp only [Stop.Ok] at hpc'
    have hk := hm'.kept hwf
    have hfr := fr_entry hpre hm' (by decide) e1ww
    have hw32 : word m.dmem (envOf m + BitVec.ofNat 64 32) = BitVec.ofNat 64 (cs m) := word_ofNat _ _
    have hw40 : word m.dmem (envOf m + BitVec.ofNat 64 40) = BitVec.ofNat 64 (tot m) := word_ofNat _ _
    have hcl : cs m < 2 ^ 64 := BitVec.isLt _
    have htl : tot m < 2 ^ 64 := BitVec.isLt _
    have hsl : sOf m < 2 ^ 64 := BitVec.isLt _
    have p64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
    have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 (cs m)) (m.regs.get64 .rsi) =
        BitVec.ofNat 64 (cs m * sOf m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [es, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt (by omega_only [hcs, htl])]
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rax _ e1ax).trans ?_,
      (hm'.regs .rbx _ e1bx).trans ((ld 32 (by decide)).trans hw32), (hm'.regs .r8 _ e18).trans ?_,
      (hm'.regs .rbp _ e1bp).trans (ld 8 (by decide)), (hm'.regs .r13 _ e113).trans ?_,
      (hm'.regs .r15 _ e115).trans ?_, (hm'.regs .rsp _ e1sp).trans (eval_ptr rfl 8), ?_, ?_, ?_,
      cf_entry hpre hm' e1r m32 m40 m48 m56 m64 m72 e1ww, fun i h1 h2 => absurd h2 (by omega),
      hfr.mono fun _ h => .inr (.inl h), rk_frame hpre (fun _ _ => rfl) hfr⟩
    · show m.regs.get64 .rsi = _
      rw [← es, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show BinOp.apply .sub .W64 ((EE m m).load 1 40 8)
        (BinOp.apply .mul .W64 ((EE m m).load 1 32 8) (m.regs.get64 .rsi)) = _
      rw [ld 40 (by decide), ld 32 (by decide), hw40, hw32, hmul]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      have e1 : (BitVec.ofNat 64 (cs m * sOf m)).toNat = cs m * sOf m := lt64 (by omega_only [hcs, htl])
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e1, lt64 htl]; omega), e1, lt64 htl,
        lt64 (n := tot m - cs m * sOf m) (by omega_only [htl])]
    · show BinOp.apply .shl .W64 ((EE m m).load 1 32 8) (BitVec.ofNat 64 4) = _
      rw [ld 32 (by decide), hw32]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
        BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      rw [Nat.mod_eq_of_lt hcl]
      omega
    · show BinOp.apply .add .W64 ((EE m m).load 1 24 8) (BinOp.apply .shl .W64
        (BinOp.apply .mul .W64 ((EE m m).load 1 32 8) (m.regs.get64 .rsi)) (BitVec.ofNat 64 4)) = _
      rw [ld 24 (by decide), ld 32 (by decide), hw32, hmul]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
        BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      rw [Nat.mod_eq_of_lt (show cs m * sOf m < 2 ^ 64 by omega_only [hcs, htl]), Nat.mul_comm]
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 8) (by decide), m8]
      show (EE m m).load 1 0 8 = _
      rw [ld 0 (by decide), BitVec.add_zero]
      rfl
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 16) (by decide), m16]
      show (EE m m).load 1 16 8 = _
      rw [ld 16 (by decide)]
      rfl
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 24) (by decide), m24]
      rfl

end

end

end X86.Pilot.NC26
