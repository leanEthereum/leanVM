module

public import X86.Pilot.WhirCommitPDMRKit
public import X86.Pilot.WhirCommitPDMRStep

/-!
# `New_call_24`: the entry

`wE` from the entry: an empty range returns at once; otherwise the pushes, the closure's fields and the first chunk's
registers, the loop's head (`entryStep`).
-/

namespace X86.Pilot.NC24.R

open X86.Sym X86.Pilot.HashManyCall X86.Cfg X86.Code.F.New_call_de135192 X86.Pilot.NC24Walks
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

omit [XHostV] in
theorem b80 (m : MachineData) : B m + BitVec.ofNat 64 80 = rspOf m := BitVec.sub_add_cancel _ _

omit [XHostV] in
theorem b88 (m : MachineData) : B m + BitVec.ofNat 64 88 = rspOf m + 8#64 := by
  unfold B
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
/-- The range test: `e ≤ s`. -/
theorem rng [Labels] {E : Env} {b : Bool}
    (h : (SBool.or (.cmp .ult .W64 (.reg .rdx) (.reg .rsi)) (.cmp .eq .W64 (.reg .rdx) (.reg .rsi))).eval E = b) :
    b = true ↔ (E.regs .rdx).toNat ≤ (E.regs .rsi).toNat := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult] at h
  rw [← h]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
  omega

omit [XHostV] in
theorem shl_ofNat (x : BitVec 64) {k : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (2 ^ k * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [shl_toNat x hs, BitVec.toNat_ofNat, Nat.mul_comm]

/-- The entry's environment: the frame (region 0), the closure (1). -/
abbrev EE (m : MachineData) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 88), (envOf m, 32)] (fun _ => 0) 0

theorem ee_wf {m : MachineData} (hpre : PreR m) : (EE m m).WF := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have em := hpre.eMap
  have en := hpre.eNw
  have ek := hpre.eK
  unfold NoWrap at fn en
  unfold Apart at ek
  have hbe : (envOf m).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 88 ≤ (envOf m).toNat := by omega
  clear ek
  env_auto

/-- The frame words after the pushes. -/
theorem cf_entry {m : MachineData} (hpre : PreR m) {S : SState} {st : MachineState}
    (hm : Match (EE m m) S st.data) (hr : S.regions = [88, 32])
    (h32 : loadSym S.mem 0 32 8 = .reg .rbx) (h40 : loadSym S.mem 0 40 8 = .reg .r12)
    (h48 : loadSym S.mem 0 48 8 = .reg .r13) (h56 : loadSym S.mem 0 56 8 = .reg .r14)
    (h64 : loadSym S.mem 0 64 8 = .reg .r15) (h72 : loadSym S.mem 0 72 8 = .reg .rbp)
    (hww : writesWithin S [(0, 8, 16), (0, 32, 80)] = true) :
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
    rcases hp with rfl | rfl <;>
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      omega

/-- A write of the entry walks: inside the stack below the return address. -/
theorem in_K {m : MachineData} (hpre : PreR m) {a : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 80) (hlo : lo < hi)
    (h : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) a) : InRange (K m) 3104 a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hb : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), hb] at h
  rw [inRange_iff (by omega)]
  omega

/-- **The entry**: the return for an empty range, else the head of chunk `s`. -/
theorem entryStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) :
    Eventually (stepX) (fun st => Hd k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre (Kept.refl _)
  have hwf := ee_wf hpre
  have hm : Match (EE m m) SE m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (b80 m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have es : (m.regs.get64 .rsi).toNat = sOf m := rfl
  have ee : (m.regs.get64 .rdx).toNat = eOf m := rfl
  have ld : ∀ o, o + 8 ≤ 32 → (EE m m).load 1 o 8 = word m.dmem (envOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hpre.eMap ho
  ok_split wE_ok with s0cs s0sp s0ww s0r e1bx e1di e1bp e1sp e18 e112 e113 e114 e115 m8 m32 m40 m48 m56 m64 m72
    e1ww e1r
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hle : eOf m ≤ sOf m := (rng hc.1).mp rfl
    have hk := hm'.kept hwf
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (by rw [b80]) hpc', exit_rsp hm' rfl s0sp (b88 m),
      fun i h1 h2 => absurd h2 (by omega), ?_, hm'.calleeSaved s0cs, hk, hm'.df⟩
    refine (hm'.sameOutside_within hwf s0ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => .inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    unfold InRange
    unfold NoWrap at fn
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  · have hlt : sOf m < eOf m := Nat.lt_of_not_le fun h => absurd ((rng hc.1).mpr h) (by decide)
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := chunk hpre (Nat.le_refl _) hlt
    simp only [Stop.Ok] at hpc'
    have hk := hm'.kept hwf
    have hw16 : word m.dmem (envOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (wd m) := word_ofNat _ _
    have hw24 : word m.dmem (envOf m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (plen m) := word_ofNat _ _
    have hwd : wd m < 2 ^ 64 := BitVec.isLt _
    have hpl : plen m < 2 ^ 64 := BitVec.isLt _
    have hsl : sOf m < 2 ^ 64 := BitVec.isLt _
    have hel : eOf m < 2 ^ 64 := BitVec.isLt _
    have p64 : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
    have hmul : (BinOp.apply .mul .W64 (BitVec.ofNat 64 (wd m)) (m.regs.get64 .rsi)).toNat = wd m * sOf m := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [es, Nat.mod_eq_of_lt hwd, Nat.mod_eq_of_lt (by omega)]
    have hfr : SameOutside m.dmem st'.data.dmem (Wr m (sOf m)) :=
      (hm'.sameOutside_within hwf e1ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        unfold NoWrap at fn
        rcases hp with rfl | rfl <;>
        · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only at h1 h2
          unfold InRange
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
          omega)
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rbx _ e1bx).trans ?_, (hm'.regs .rbp _ e1bp).trans ?_,
      (hm'.regs .rdi _ e1di).trans ?_, (hm'.regs .r8 _ e18).trans ?_,
      (hm'.regs .r12 _ e112).trans ((ld 16 (by decide)).trans hw16), (hm'.regs .r13 _ e113).trans ?_,
      (hm'.regs .r14 _ e114).trans ?_, (hm'.regs .r15 _ e115).trans ((ld 0 (by decide)).trans (by
        rw [add_ofNat_zero]; rfl)), (hm'.regs .rsp _ e1sp).trans (eval_ptr rfl 8), ?_,
      cf_entry hpre hm' e1r m32 m40 m48 m56 m64 m72 e1ww, fun i h1 h2 => absurd h2 (by omega), hfr⟩
    · show BinOp.apply .sub .W64 (m.regs.get64 .rdx) (m.regs.get64 .rsi) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), BitVec.toNat_ofNat, ee, es]
      try simp only [p64]
      omega
    · show BinOp.apply .sub .W64 (BitVec.ofNat 64 2048) (BinOp.apply .shl .W64 (m.regs.get64 .rsi)
        (BitVec.ofNat 64 11)) = _
      rw [shl_ofNat _ rfl, es]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 16) = _
      rw [shl_ofNat _ rfl, es]
    · show BinOp.apply .add .W64 ((EE m m).load 1 8 8)
        (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 ((EE m m).load 1 16 8) (m.regs.get64 .rsi))
          (BitVec.ofNat 64 5)) = _
      rw [ld 8 (by decide), ld 16 (by decide), hw16, shl_ofNat _ rfl, hmul]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 2 ^ 5 * (wd m * sOf m) = 32 * (wd m * sOf m + 0) by omega]
      rfl
    · show BinOp.apply .sub .W64 ((EE m m).load 1 24 8)
        (BinOp.apply .mul .W64 ((EE m m).load 1 16 8) (m.regs.get64 .rsi)) = _
      rw [ld 24 (by decide), ld 16 (by decide), hw16, hw24]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      have hm2 : (BitVec.ofNat 64 (wd m) * m.regs.get64 .rsi).toNat = wd m * sOf m := by
        simpa only [BinOp.apply, low_W64, ext_W64] using hmul
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm2, BitVec.toNat_ofNat]; try simp only [p64]; omega), hm2,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      try simp only [p64]
      omega
    · show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 11) = _
      rw [shl_ofNat _ rfl, es]
    · rw [hm'.word hwf (r := 0) (sz := 88) (by rw [e1r]; rfl) rfl (o := 8) (by decide), m8]
      show BinOp.apply .shl .W64 ((EE m m).load 1 16 8) (BitVec.ofNat 64 5) = _
      rw [ld 16 (by decide), hw16, shl_ofNat _ rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwd]

end

end

end X86.Pilot.NC24.R
