module

public import X86.Pilot.TfBKTail
public import X86.Pilot.TfBEntry

/-!
# `transform_block` keeping the registry: the entry

`entry` with path A's return through `tail33K`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Transform_block_d4d1c2fa

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The entry**, with `RegKept` on path A. -/
theorem entryK {k : Nat} (hp : Placed code k)
    (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafHashShim.Post) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => RetK m st ∨ At65 k m st) ⟨m, Host.addrOf k⟩ := by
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
      tail33K hp hdn hpre h4) fun _ h => .inl h, trivial⟩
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
