module

public import X86.Pilot.TfBTic
public import X86.Pilot.AllocZeroed

/-!
# `transform_block`: the entry

Walk `w0` to the division `len / num_ntts` (`num_ntts = 0`, a trap, excluded), the division, walk `w22`: `num_ntts >
len` (a trap, excluded by the shape), path A (`tic33`, `tail33`) or the division at 65 (`At65`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa

@[expose] public section

/-- `num_ntts > len`, `chunks_exact`'s panic. -/
def gtC : SBool := .and (.not (.cmp .ult .W64 (.reg .r9) (.reg .rdx))) (.not (.cmp .eq .W64 (.reg .r9) (.reg .rdx)))

/-- Neither one row nor at most `CHUNK` words: path B. -/
def bigC : SBool := .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx)
  (.ite (.cmp .eq .W64 (.bin .udiv .W64 (.reg .rdx) (.reg .r9)) (.lit 1)) (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.bin .umod .W64 (.reg .rdx) (.reg .r9))
    (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 16385)) (.lit 1) (.lit 0)))) (.lit 0)

theorem bigC_eval [Labels] (E : Env) : bigC.eval E =
    (!(CmpOp.apply .eq .W64 (BinOp.apply .udiv .W64 (E.regs .rdx) (E.regs .r9)) (BitVec.ofNat 64 1)) &&
      !(CmpOp.apply .ult .W64 (E.regs .rdx) (BitVec.ofNat 64 16385))) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (E.regs .rcx) (if (SBool.cmp .eq .W64
    (.bin .udiv .W64 (.reg .rdx) (.reg .r9)) (.lit 1)).eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (BinOp.apply .umod .W64 (E.regs .rdx) (E.regs .r9)) (if (SBool.cmp .ult .W64
    (.reg .rdx) (.lit 16385)).eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = _
  rw [AllocZeroed.orflags]
  rfl

theorem gtC_eval [Labels] (E : Env) : gtC.eval E =
    (!(CmpOp.apply .ult .W64 (E.regs .r9) (E.regs .rdx)) && !(CmpOp.apply .eq .W64 (E.regs .r9) (E.regs .rdx))) :=
  rfl

theorem gt_nat {x y : BitVec 64} (h : (!(CmpOp.apply .ult .W64 x y) && !(CmpOp.apply .eq .W64 x y)) = true) :
    y.toNat < x.toNat := by
  simp only [CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, BitVec.ult,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, Nat.not_lt] at h
  obtain ⟨h1, h2⟩ := h
  have : x.toNat ≠ y.toNat := fun e => h2 (BitVec.eq_of_toNat_eq e)
  omega

theorem big_nat {x y : BitVec 64} (h : (!(CmpOp.apply .eq .W64 (BinOp.apply .udiv .W64 x y) (BitVec.ofNat 64 1)) &&
    !(CmpOp.apply .ult .W64 x (BitVec.ofNat 64 16385))) = true) : x.toNat / y.toNat ≠ 1 ∧ 16384 < x.toNat := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne, Nat.not_lt] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun e => h1 (BitVec.eq_of_toNat_eq ?_), ?_⟩
  · rw [BitVec.toNat_udiv, e]; rfl
  · have e : (BitVec.ofNat 64 16385).toNat = 16385 := rfl
    rw [e] at h2; omega

section
variable [AllocModel] [XHostV]

/-- **The entry**: path A to the return, path B to the division at 65. -/
theorem entry {k : Nat} (hp : Placed code k)
    (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafHashShim.Post) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ At65 k m st) ⟨m, Host.addrOf k⟩ := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, -, -, -⟩ := hpre.win (b := Bm m) (k := 216) (by omega) (by unfold wN; omega)
  have hwf : (E0 k m).WF := Env.wf_of ⟨⟨rM, rN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (E0 k m) S0 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 176).trans ((bm_add m 0 176 rfl).trans (BitVec.add_zero _))).symm, trivial⟩ trivial trivial
    trivial
  have hnn := hpre.nn1
  have hsh := hpre.shape
  have hnn' : nnOf m = (m.regs.get64 .r9).toNat := rfl
  have hlen' : lenOf m = (m.regs.get64 .rdx).toNat := rfl
  have hnz : (m.regs.get64 .r9).toNat ≠ 0 := by omega
  ok_split w0_ok with hdx0 h150
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_,
    trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (m.regs.get64 .r9) (m.regs.get64 .r9))
        (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hnz (by rw [h]; rfl)
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp w0_d
  have hdp : (divD .W64 .r15 :: code.drop 22).IsInfixAt Host.prog (k + 21) :=
    List.IsInfixAt.trans (show (divD .W64 .r15 :: code.drop 22).IsInfixAt code 21 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [get_low, low_W64, hm1.regs _ _ hdx0]; rfl
  · rw [get_low, low_W64, hm1.regs _ _ h150]; exact hnz
  have hst : (divState .W64 .r15 (leafState (run code jumps cuts 0 S0) 1 S0)).getD S0 = S' := by
    rw [w0_l1, hS']; rfl
  refine walk_then hp w22 hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ => .done _ (.inr ⟨hpc3, ?_, ?_, hm3⟩),
    fun st3 ⟨hm3, _, hpc3⟩ => Eventually.mono (Eventually.bind (tic33 htic hpre hm3 hpc3) fun _ h4 =>
      tail33 hp hdn hpre h4) fun _ h => .inl h, trivial⟩
  · exfalso
    have h : gtC.eval (E0 k m) = true := hc.1
    rw [gtC_eval] at h
    have h1 := gt_nat h
    have h2 : nnOf m * 1 ≤ nnOf m * 2 ^ rOf m := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
    change lenOf m < nnOf m at h1
    omega
  · have h : bigC.eval (E0 k m) = true := hc.2.1
    rw [bigC_eval] at h
    exact (big_nat h).2
  · have h : bigC.eval (E0 k m) = true := hc.2.1
    rw [bigC_eval] at h
    have h1 := (big_nat h).1
    change lenOf m / nnOf m ≠ 1 at h1
    refine Nat.pos_of_ne_zero fun h0 => h1 ?_
    rw [hsh, h0, Nat.pow_zero, Nat.mul_one, Nat.div_self (by omega)]

end

end

end X86.Pilot.TfB
