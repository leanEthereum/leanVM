module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: both runs read

`step101`: `src[i]` and `src[j]` read, each below `n` (the source a permutation: the bounds checks refuted); the
comparison starts at byte 0 of half 0 of their claims (122), whose bytes are distinct element regions (`src[i]` and
`src[j]` differ). Ghosts 25 to 44 kept.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- Claim `src[x]`'s address. -/
def claS (r : Nat) : Sym := .bin .add .W64 (.var Reg64.rsi.idx) (.bin .shl .W64 (.load r 0 8) (.lit 6))

/-- The edge's new byte regions. -/
def σ101 : List (Nat × Sym) := [(47, .bin .add .W64 (claS 1) (.lit 0)), (48, .bin .add .W64 (claS 2) (.lit 0))]

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **Both runs read**. -/
theorem step101 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c101 (P101 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) c122 (P122 m0) g' st' ∧
      ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j) st := by
  obtain ⟨hpb, ord, t, lo, hsrc, hblk, hsl, hil, hjh⟩ := hA.p
  obtain ⟨hlen, hlt, hne⟩ := ord_facts hsrc.1
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c101) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hN : (g Reg64.rdx.idx).toNat = nOf m0 := by rw [hA.fixed.regs .rdx]; rfl
  have hcl : g Reg64.rsi.idx = clOf m0 := hA.fixed.regs .rsi
  have hin : (g 43).toNat < nOf m0 := by omega
  have hjn : (g 44).toNat < nOf m0 := by omega
  let E := c101.envAt k g st.data
  have hval : ∀ (r x : Nat) (b : BitVec 64), (c101.regions g)[r]? = some (b, 8) →
      b = g 25 + BitVec.ofNat 64 (8 * x) → x < nOf m0 → E.load r 0 8 = BitVec.ofNat 64 (ord.getD x 0) := by
    intro r x b hb hbx hx
    have hl := load_eq (m := st.data) (R := c101.regions g) (vars := g)
      (ret := (Host.addrOf (k + c101.ret)).toBitVec) (r := r) (off := 0) hb (hA.wf.mapped r _ _ hb) (by decide)
    rw [BitVec.add_zero, hbx] at hl
    exact hl.trans (hsrc.2 _ hx)
  have hb1 : (c101.regions g)[1]? = some (g 45, 8) := rfl
  have hb2 : (c101.regions g)[2]? = some (g 46, 8) := rfl
  have hsx : ∀ (x : Nat), x < nOf m0 → (y : BitVec 64) → y.toNat = x →
      BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 y (BitVec.ofNat 64 8)) = g 25 + BitVec.ofNat 64 (8 * x) :=
    fun x hx y hy => BitVec.eq_of_toNat_eq (by rw [srcAt_toNat hs hx hy, toNat_add_ofNat _ _ (by omega)])
  have a45 : g 45 = g 25 + BitVec.ofNat 64 (8 * (g 43).toNat) := by
    have := hA.m.aliases srcI 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm.trans (hsx _ hin _ rfl)
  have a46 : g 46 = g 25 + BitVec.ofNat 64 (8 * (g 44).toNat) := by
    have := hA.m.aliases srcJ 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm.trans (hsx _ hjn _ rfl)
  have hv1 := hval 1 _ _ hb1 a45 hin
  have hv2 := hval 2 _ _ hb2 a46 hjn
  have ha := hlt _ hin
  have hb := hlt _ hjn
  have hab := hne _ _ hin hjn (by omega)
  have hlit : ∀ x, x < nOf m0 → (BitVec.ofNat 64 x).toNat = x := fun x hx => lit_toNat (by omega)
  refine hA.walk hp w101 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · have h1 := cnd_nult (x := E.load 1 0 8) (y := g Reg64.rdx.idx) hc.1
    rw [hv1, hlit _ ha, hN] at h1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have h1 := cnd_nult (x := E.load 2 0 8) (y := g Reg64.rdx.idx) hc.1
    rw [hv2, hlit _ hb, hN] at h1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' σ101 c101 c122 w101.S2 E j = g j :=
      g'_keeps (by unfold σ101 claS; rw [i101]; decide)
    obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim101 fit101 (fun q hq => by cases hq) hpb
      (fun j h1 h2 => he j h1 (by omega))
    obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
    have hca : (claS 1).eval E = BinOp.apply .add .W64 (clOf m0) (BinOp.apply .shl .W64
        (BitVec.ofNat 64 (ord.getD (g 43).toNat 0)) (BitVec.ofNat 64 6)) := by
      show BinOp.apply .add .W64 (g Reg64.rsi.idx) (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 6)) = _
      rw [hcl, hv1]
    have hcb : (claS 2).eval E = BinOp.apply .add .W64 (clOf m0) (BinOp.apply .shl .W64
        (BitVec.ofNat 64 (ord.getD (g 44).toNat 0)) (BitVec.ofNat 64 6)) := by
      show BinOp.apply .add .W64 (g Reg64.rsi.idx) (BinOp.apply .shl .W64 (E.load 2 0 8) (BitVec.ofNat 64 6)) = _
      rw [hcl, hv2]
    have t47 : (At2H.g' σ101 c101 c122 w101.S2 E 47).toNat = (clOf m0).toNat + 64 * ord.getD (g 43).toNat 0 := by
      rw [show At2H.g' σ101 c101 c122 w101.S2 E 47 = Sym.eval E (.bin .add .W64 (claS 1) (.lit 0)) from g'_lit i101 rfl,
        ev_bin, ev_lit, add0_eq, hca, cla_toNat hnc ha]
    have t48 : (At2H.g' σ101 c101 c122 w101.S2 E 48).toNat = (clOf m0).toNat + 64 * ord.getD (g 44).toNat 0 := by
      rw [show At2H.g' σ101 c101 c122 w101.S2 E 48 = Sym.eval E (.bin .add .W64 (claS 2) (.lit 0)) from g'_lit i101 rfl,
        ev_bin, ev_lit, add0_eq, hcb, cla_toNat hnc hb]
    have t50 : (At2H.g' σ101 c101 c122 w101.S2 E 50).toNat = (clOf m0).toNat + 64 * ord.getD (g 43).toNat 0 := by
      rw [show At2H.g' σ101 c101 c122 w101.S2 E 50 = Sym.eval E (claS 1) from g'_lit i101 rfl, hca, cla_toNat hnc ha]
    have t51 : (At2H.g' σ101 c101 c122 w101.S2 E 51).toNat = (clOf m0).toNat + 64 * ord.getD (g 44).toNat 0 := by
      rw [show At2H.g' σ101 c101 c122 w101.S2 E 51 = Sym.eval E (claS 2) from g'_lit i101 rfl, hcb, cla_toNat hnc hb]
    have t52 : (At2H.g' σ101 c101 c122 w101.S2 E 52).toNat = 0 := by
      rw [show At2H.g' σ101 c101 c122 w101.S2 E 52 = Sym.eval E (.lit 0) from g'_lit i101 rfl]; rfl
    have t53 : (At2H.g' σ101 c101 c122 w101.S2 E 53).toNat = 1 := by
      rw [show At2H.g' σ101 c101 c122 w101.S2 E 53 = Sym.eval E (.lit 1) from g'_lit i101 rfl]; rfl
    refine .done _ ⟨_, hA.next (B := c122) (P' := P122 m0) (σ0 := σ101) (p := 1) hm hpc ok101
      (hel_two (B := c122) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t47]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t48]; omega⟩)
      (pw_two (B := c122) rfl rfl rfl (by unfold Apart; rw [t47, t48]; omega)) (At2H.aliases_of al101)
      ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, he⟩
    · rw [he 43 (by decide) (by decide), he 41 (by decide) (by decide)]; exact hil
    · rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide)]; exact hjh
    · exact .inl t53
    · rw [t52]; decide
    · rw [t50, t53, he 43 (by decide) (by decide)]
      omega
    · rw [t51, t53, he 44 (by decide) (by decide)]
      omega
    · rw [t52, t53]
      intro s hs'
      exact absurd hs' (by omega)

end

end

end X86.Pilot.CovPass
