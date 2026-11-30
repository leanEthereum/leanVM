module

public import X86.Pilot.NC3BodyS93Call
public import X86.Pilot.NC3BodyS93Walks
public import X86.Pilot.NC3BodyIface
public import X86.Pilot.Block

/-!
# `product::polynomial`'s pool task (`New_call_3`): `layer.task(j)`

From 93: the closure's words to `held`, the trap on a zero `held` refuted (`B93`), the `DIV` at 64 or 32 bits
(`div_ok`), then `Layer::state` (`vcall`), back at 127 (`s93`).
-/

namespace X86.Pilot.NC3BodyS93

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS93Defs
open X86.Pilot.NC3BodyS93Call X86.Pilot.NC3BodyS93Walks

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

/-- A region aliased at a loaded pointer. -/
theorem alias_ld [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r0 r : Nat} {B b : BitVec 64} {N n o : Nat} (h0 : R[r0]? = some (B, N)) (hmap : Mapped d.dmem B N)
    (ho : o + 8 ≤ N) (hr : R[r]? = some (b, n)) (hw : word d.dmem (B + BitVec.ofNat 64 o) = b) :
    (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hr, show (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) =
    (Env.ofMachine d R vars ret).load r0 o 8 from rfl, load_eq h0 hmap ho, hw]
  simp

variable [AllocModel] [XHost]

/-- **`layer.task(j)`**: from 93 back from `Layer::state` at 127. -/
theorem vstep {k : Nat} (hp : Placed code k) (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    {c : Cf} {m : MachineData} (hpre : Pre m) (hb : B93 m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    (st : MachineState) (hM : M93 k c m i j d0 sp bp st) : Eventually stepX (R127 k c m i j d0 sp bp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hM.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC := hb.f.map.of_kept hk
  have hmL := hb.l.map.of_kept hk
  have hmW := hb.w.map.of_kept hk
  have hmV := hb.v.map.of_kept hk
  have rd0 : ∀ {a : BitVec 64} {n : Nat}, Rd m a n → ∀ {o : Nat}, o + 8 ≤ n →
      word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun {_ _} hr {_} ho =>
    rdW hpre hI hr (SameOutside.refl _ fun _ => False) (fun _ h => h.elim) ho
  have nC := hb.f.nw
  have nL := hb.l.nw
  have nW := hb.w.nw
  have nV := hb.v.nw
  have aC := hb.f.k
  have aL := hb.l.k
  have aW := hb.w.k
  have aV := hb.v.k
  have a1 := hb.fl
  have a2 := hb.fw
  have a3 := hb.fv
  have a4 := hb.lw
  have a5 := hb.lv
  have a6 := hb.wv
  rw [NoWrap] at hnF hnS nC nL nW nV
  unfold Apart KN at aC aL aW aV
  unfold Apart at a1 a2 a3 a4 a5 a6
  let E := Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E NC3BodyWalks1.SV st.data := by
    have h0 : Match E (fr [32, 16, 56, 24]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
    have h1 := (h0.withAlias (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c88)).withAlias
      (alias_ld (r0 := 2) (r := 3) rfl hmC (by decide) rfl (rd0 hb.f (o := 8) (by decide)))
    exact (h1.withAlias (alias_ld (r0 := 3) (r := 4) rfl hmL (by decide) rfl
      ((rd0 hb.l (o := 0) (by decide)).trans (by rw [BitVec.add_zero]; rfl)))).withAlias
      (alias_ld (r0 := 2) (r := 5) rfl hmC (by decide) rfl
        ((rd0 hb.f (o := 0) (by decide)).trans (by rw [BitVec.add_zero]; rfl)))
  have hhd : (Sym.load 4 16 8).eval E = hd m := by
    rw [show (Sym.load 4 16 8).eval E = E.load 4 16 8 from rfl, load_eq rfl hmW (by decide), rd0 hb.w (by decide)]
    rfl
  have h96 : (Sym.load 0 96 8).eval E = BitVec.ofNat 64 j := by
    rw [show (Sym.load 0 96 8).eval E = E.load 0 96 8 from rfl, load_eq rfl hmF (by decide)]
    exact hB.w96
  ok_split wV_ok with ax1 ax2 cx1 cx2
  ok_split wV_dx with dl1 dl2
  walk_leaves hp wV hwf hM.pc hm [] as st1 hm1 hc1 hpc1
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 4 16 8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [hhd] at h
    exact absurd (andz h) hb.hdPos
  · -- `DIV` at 32 bits
    have h1 : BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.load 0 96 8).eval E) ((Sym.load 4 16 8).eval E))
        (BitVec.ofNat 64 32) = BitVec.ofNat 64 0 := by
      have h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.load 0 96 8).eval E)
          ((Sym.load 4 16 8).eval E)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc1.1
      simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h
    rw [h96, hhd] at h1
    obtain ⟨hx, hy⟩ := Block.lt32 h1
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d32
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W32 .rcx :: b22.drop 4).IsInfixAt Host.prog (k + 119) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W32 .rcx :: b22.drop 4).IsInfixAt b22 3 from ⟨[], rfl⟩) b22_in_code
        (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx1).trans hhd
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl1]; rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      have := hb.hdPos
      rw [Nat.mod_eq_of_lt hy]
      exact fun h0 => this (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W32 .rcx (leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 1
        NC3BodyWalks1.SV)).getD NC3BodyWalks1.SV = S' := by
      rw [lV1, hS']; rfl
    walk_leaves hp NC3BodyWalks1.wV32 hwf hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcall hls hpre hb hM rfl hwf NC3BodyWalks1.wV32_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 ((Sym.load 0 96 8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [h96, hhd, Block.div32 hx hy]; rfl
    · show BinOp.apply .umod .W32 (UnOp.apply .trunc .W32 ((Sym.load 0 96 8).eval E)) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, UnOp.apply, low_ext]
      rw [h96, hhd, mod32 hx hy]; rfl
  · -- `DIV` at 64 bits
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wV_d64
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W64 .rcx :: b20.drop 3).IsInfixAt Host.prog (k + 112) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W64 .rcx :: b20.drop 3).IsInfixAt b20 2 from ⟨[], rfl⟩) b20_in_code
        (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = hd m := (hm1.regs .rcx _ cx2).trans hhd
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR dl2]; rfl
    · rw [get_low, hcx, low_W64]
      exact fun h0 => hb.hdPos (BitVec.eq_of_toNat_eq h0)
    have hst : (divState .W64 .rcx (leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 2
        NC3BodyWalks1.SV)).getD NC3BodyWalks1.SV = S' := by
      rw [lV2, hS']; rfl
    walk_leaves hp NC3BodyWalks1.wV64 hwf hpc2 (hst ▸ hm2) [] as st3 hm3 hc3 hpc3
    refine vcall hls hpre hb hM rfl hwf NC3BodyWalks1.wV64_ok hm3 hpc3 ?_ ?_
    · show BinOp.apply .udiv .W64 ((Sym.load 0 96 8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h96, hhd]; rfl
    · show BinOp.apply .umod .W64 ((Sym.load 0 96 8).eval E) ((Sym.load 4 16 8).eval E) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h96, hhd]; rfl

/-- **`layer.task(j)`** under any body precondition giving `B93`. -/
theorem s93 {k : Nat} (hp : Placed code k) (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    {BP : MachineData → Prop} (hbp : ∀ m, BP m → B93 m) : NC3BodyIface.S93 k BP :=
  fun m hpre h _ _ _ _ _ st hM => vstep hp hls hpre (hbp m h) st hM

end

end X86.Pilot.NC3BodyS93
