module

public import X86.Pilot.NC4BodySteps3
public import X86.Pilot.Block

/-!
# `skip::sums`' fold body (`New_call_4`), stage 1: `layer.task(j)`

From 81: the closure's words to `held`, the trap on a zero `held` refuted (`BP1`), the `DIV` at 64 or 32 bits
(`div_ok`), then `Layer::state` (`vcall`), back at 110 (`vstep`).
-/

namespace X86.Pilot.NC4BodySteps4

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodySteps3

@[expose] public section

theorem andz {x : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true) :
    x = 0 := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
  exact h

theorem mod32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ext .W32 (low .W32 x % low .W32 y) = x % y := by
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_umod, Width.bits]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))

section
variable [XHostV]

/-- **`layer.task(j)`**: from 81 back from `Layer::state` at 110. -/
theorem vstep {k : Nat} (hp : Placed code k) (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP1 m) {i j : Nat} (ht : TP m j) (st : MachineState)
    (hV : V81 k c m i j st) : Eventually (stepX) (R110 k c m i j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hV.bk
  have hI := hB.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC := hb.fMap.of_kept hk
  have hmL := hb.lMap.of_kept hk
  have hmW := hb.wMap.of_kept hk
  have hc0 := rdW hpre hle hI.dn.frame hb.fNw hb.fK hb.fO (o := 0) (by decide)
  have hl0 := rdW hpre hle hI.dn.frame hb.lNw hb.lK hb.lO (o := 0) (by decide)
  have hw16 := rdW hpre hle hI.dn.frame hb.wNw hb.wK hb.wO (o := 16) (by decide)
  have nC := hb.fNw
  have nL := hb.lNw
  have nW := hb.wNw
  have aC := hb.fK
  have aL := hb.lK
  have aW := hb.wK
  have aCL := hb.fl
  have aCW := hb.fwt
  have aLW := hb.lw
  rw [NoWrap] at hnF hnS nC nL nW
  unfold Apart at aC aL aW aCL aCW aLW
  pre_facts hpre
  let E := Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 110)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SV st.data := by
    have h0 : Match E (init [92032, 56, 40, 16, 56] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40)]) st.data := by
      match_auto [hI.rsp, hI.fx.rbp]
    have h1 := (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withAlias
      (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c32)
    exact (h1.withAlias
      (alias_ld rfl hmC (by decide) rfl (hc0.trans (by rw [BitVec.add_zero]; rfl)))).withAlias
      (alias_ld rfl hmL (by decide) rfl (hl0.trans (by rw [BitVec.add_zero]; rfl)))
  have hhd : (Sym.load 4 16 8).eval E = hd m := by
    rw [show (Sym.load 4 16 8).eval E = E.load 4 16 8 from rfl, load_eq rfl hmW (by decide), hw16]; rfl
  have hr8 : (Sym.reg .r8).eval E = BitVec.ofNat 64 j := hV.r8
  have hjl : j < 2 ^ 64 := Nat.lt_trans hB.lt (hiV m i).isLt
  have hj : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
  ok_split wV_ok with ax1 ax2 cx1 cx2 dx1 dx2 mm1 mm2
  ok_split wV_dx with dl1 dl2
  walk_leaves hp wV hwf hV.pc hm [] as st1 hm1 hc1 hpc1
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 4 16 8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [hhd] at h
    exact absurd (andz h) hb.hdPos
  · -- `DIV` at 32 bits
    have h1 : BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.reg .r8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.reg .r8).eval E)
          ((Sym.load 4 16 8).eval E)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc1.1
      simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
    rw [hr8, hhd] at h1
    obtain ⟨hx, hy⟩ := Block.lt32 h1
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d32
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W32 .rcx :: b14.drop 4).IsInfixAt Host.prog (k + 101) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W32 .rcx :: b14.drop 4).IsInfixAt b14 3 from ⟨[], rfl⟩)
        b14_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx1).trans hhd
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl1]; rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      have := hb.hdPos
      rw [Nat.mod_eq_of_lt hy]
      exact fun h0 => this (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W32 .rcx (leafState (run code jumps [94, 101] 81 SV) 1 SV)).getD SV = S' := by
      rw [lV1, hS']; rfl
    walk_leaves hp wV32 hwf hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcall hls hpre hb ht hV rfl hwf wV32_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 ((Sym.reg .r8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [hr8, hhd, Block.div32 hx hy]; rfl
    · show BinOp.apply .umod .W32 (UnOp.apply .trunc .W32 ((Sym.reg .r8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [hr8, hhd, mod32 hx hy]; rfl
  · -- `DIV` at 64 bits
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d64
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W64 .rcx :: b12.drop 3).IsInfixAt Host.prog (k + 94) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b12.drop 3).IsInfixAt b12 2 from ⟨[], rfl⟩)
        b12_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx2).trans hhd
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl2]; rfl
    · rw [get_low, hcx, low_W64]
      exact fun h0 => hb.hdPos (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W64 .rcx (leafState (run code jumps [94, 101] 81 SV) 2 SV)).getD SV = S' := by
      rw [lV2, hS']; rfl
    walk_leaves hp wV64 hwf hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcall hls hpre hb ht hV rfl hwf wV64_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W64 ((Sym.reg .r8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hr8, hhd]; rfl
    · show BinOp.apply .umod .W64 ((Sym.reg .r8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hr8, hhd]; rfl

end

end

end X86.Pilot.NC4BodySteps4
