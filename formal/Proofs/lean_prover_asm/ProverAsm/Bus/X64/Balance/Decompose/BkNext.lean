module

public import ProverAsm.Bus.X64.Balance.Decompose.BkSkip
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Commit.X64.Absorb.Div

/-!
# `prove_balance`'s blocks loop: the next block

The leaf of `cH s`'s walk that steps to the next block reaches `cBk0 s` under `σN` (`cBk_next`): ghost 85 the block
40 bytes on, 81 its index one more, 90 its owner entry. Its conditions, the index not `owners[s]`' length and the
block not the blocks' end, give `b + 1` a block with an owner entry; the new regions 8 (the block) and 9 (the owner
entry's tag) are inputs (`input_region`), the entry 8-aligned as `owners[s]`' buffer is. `PH s b` becomes
`PBk s (b + 1)`: the passes done stay `b + 1`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier
open ProverAsm.Bus.X64.LayoutTables (and15_toNat)

@[expose] public section

/-- `x + 40 (n + 1)` as `40` past `x + 40 n`. -/
theorem off_succ40 (x : BitVec 64) (n : Nat) : BitVec.ofNat 64 40 + off x (40 * n) = off x (40 * (n + 1)) := by
  rw [off, off, BitVec.add_comm (BitVec.ofNat 64 40), BitVec.add_assoc, ← BitVec.ofNat_add, show 40 * n + 40 = 40 * (n + 1) by omega]

/-- `x + (y + 4 y) 8`, `y` holding `n`: `40 n` bytes on. -/
theorem off40 {x y : BitVec 64} {n : Nat} (hy : y.toNat = n) :
    x + (y + y * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 = off x (40 * n) := by
  obtain rfl : y = BitVec.ofNat 64 n := by rw [← hy, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [off, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (n + n * 4) * 8 = 40 * n by omega]

/-- `x + (y + 2 y) 8`, `y` holding `n`: `24 n` bytes on. -/
theorem off24 {x y : BitVec 64} {n : Nat} (hy : y.toNat = n) :
    x + (y + y * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = off x (24 * n) := by
  obtain rfl : y = BitVec.ofNat 64 n := by rw [← hy, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [off, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (n + n * 2) * 8 = 24 * n by omega]

/-- An address `8 n` bytes on from an 8-aligned one: its 8 bytes do not wrap. -/
theorem nowrap_off8 {x : BitVec 64} (h : x.toNat % 8 = 0) (n : Nat) : NoWrap (off x (8 * n)) 8 := by
  have ha : (off x (8 * n)).toNat % 8 = 0 := by
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, h,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.mul_mod_right]
  have := (off x (8 * n)).isLt
  unfold NoWrap
  omega

section
variable [Kraken.Labels] {env : Env}

/-- A ghost `σN` leaves is the cut's. -/
theorem gN_of {j : Nat} (h81 : j ≠ 81) (h85 : j ≠ 85) (h90 : j ≠ 90) : gOf σN env j = env.vars j :=
  sv_eval_of (fun q hq he => by
    simp only [σN, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h85 he.symm
    · exact h81 he.symm
    · exact h90 he.symm) env

end

theorem cH_rs0 (s : Nat) : (cH s).rs[0]? = some (17, fsz + 72) := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- `.LCPI332_6` at `cH s`'s ghost 140. -/
theorem cH_nib {s : Nat} {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cH s) P g st) : g 140 = nibAt := by
  have hal := hA.m.aliases (.label ".LCPI332_6") 7 0 rfl
  have : ((cH s).envAt k g st.data).regions[7]? = some (g 140, 16) := by
    show ((cH s).regions g)[7]? = _
    rw [Cut.regions_get, cH_rs]
    rfl
  rw [Env.base_eq this, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
  exact hal.symm

/-- **The next block**: from `cH s` to `cBk0 s` under `σN`, the next index (ghost 81 plus one) not `owners[s]`'
length (89) and the next block not the blocks' end; `PH s b` to `PBk s (b + 1)`. -/
theorem cBk_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cH s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cBk0 s).i))
    (hok : edgeOk2 σN (cH s) (cBk0 s) 8 Sy limO = true)
    (hcv : ((cH s).dirty ++ limO).all (covered σN [] (cH s) (cBk0 s)) = true)
    (h89 : (SBool.cmp .eq .W64 (addS (.var 81) (.lit 1)) (.var 89)).eval ((cH s).envAt k g st.data) = false)
    (hend : (SBool.cmp .eq .W64 (addS (.lit 40) (.var 85))
      (addS (Balance.sv s 57) (mulS (addS (Balance.sv s 58) (mulS (Balance.sv s 58) (.lit 4))) (.lit 8)))).eval
        ((cH s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk0 s) (PBk rt S σ0 m0 a s (b + 1))
      (gOf σN ((cH s).envAt k g st.data)) st' := by
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  set g' := gOf σN ((cH s).envAt k g st.data) with hg'
  have hlt : ∀ j < 81, g' j = g j := fun j hj => gN_of (by omega) (by omega) (by omega)
  have g81 : g' 81 = g 81 + BitVec.ofNat 64 1 := by
    show BinOp.apply .add .W64 (g 81) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  have g85 : g' 85 = BitVec.ofNat 64 40 + g 85 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (g 85) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  have g90 : g' 90 = g 88 + (g' 81 + g' 81 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 := by
    rw [g81]
    show BinOp.apply .add .W64 (g 88) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (BinOp.apply .add .W64 (g 81) (BitVec.ofNat 64 1))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 81) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  have e88 : g' 88 = g 88 := gN_of (by decide) (by decide) (by decide)
  have e89 : g' 89 = g 89 := gN_of (by decide) (by decide) (by decide)
  have e140 : g' 140 = g 140 := gN_of (by decide) (by decide) (by decide)
  have n89 : g' 81 ≠ g 89 := cond_ne h89
  have nend : BitVec.ofNat 64 40 + g 85 ≠
      g (57 + 7 * s) + (g (58 + 7 * s) + g (58 + 7 * s) * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 := by
    have := cond_ne hend
    have hv : ((cH s).envAt k g st.data).vars = g := rfl
    simpa only [Sym.eval, BinOp.apply, low_W64, ext_W64, Balance.sv, hv] using this
  have hP := hA.p
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -,
    hbf⟩ := hP
  obtain ⟨hb, h81, h85, -, h89', hbo, hown, -, -, h88⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨hX, hX2, -⟩ := hsd s hs
  have hlen89 : (sideOwners a s).length < 2 ^ 64 := h89' ▸ (g 89).isLt
  have t81 : (g' 81).toNat = b + 1 := by
    rw [g81, ← off, toNat_off (a := g 81) (k := 1) (by omega), h81]
  have hb1o : b + 1 < (sideOwners a s).length :=
    Nat.lt_of_le_of_ne hbo fun he => n89 (BitVec.eq_of_toNat_eq (by rw [t81, h89', he]))
  have hb1 : b + 1 < (sideBlks a s).length := by
    refine Nat.lt_of_le_of_ne hb fun he => nend ?_
    rw [off40 (hX2.trans (sideBlocks_len h hs)), h85, off_succ40, he]
  have h85' : g' 85 = off (sideBlocks m0 s).1 (40 * (b + 1)) := by rw [g85, h85, off_succ40, hX]
  have h90' : g' 90 = off (g 88) (24 * (b + 1)) := by rw [g90, off24 t81]
  have hP' : PBk rt S σ0 m0 a s (b + 1) g' st'.data :=
    psideO_leaf h hS (by omega) hA (region0 (cH_rs0 s) (base17 hA)) hA.p hm hw hlt
      (jobsW_ghosts (gN_of (by decide) (by decide) (by decide)) (gN_of (by decide) (by decide) (by decide)))
      fun σ r cs L hDS hB hLk hq => by
        obtain ⟨-, -, -, hmu, -, -, -, hF, hJ, -⟩ := hq
        have hnw := hB.nw
        have hJ' := hJ.keep hnw hLk fun x hx => List.mem_append_left _ hx
        refine ⟨hb1, t81, ?_, hmu, by rw [e89]; exact h89', hb1o, fun d' hd' i hi => by rw [e88]; exact hown d' hd' i hi,
          by rw [hlt _ (by omega)]
             exact hF.keep (fun x hx => hnw x (List.mem_append_right _ hx)) fun q hq => hLk q hq.right, ?_,
          by rw [e88]; exact h88⟩
        · rw [h85', hlt _ (by omega), hX]
        · unfold JobsAt at hJ' ⊢
          rw [show g' 82 = g 82 from gN_of (by decide) (by decide) (by decide),
            show g' 83 = g 83 from gN_of (by decide) (by decide) (by decide),
            show g' 84 = g 84 from gN_of (by decide) (by decide) (by decide)]
          exact hJ'
  have hin' : InputsKept a m0 st'.data.dmem := hP'.2.1
  have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h140 : g' 140 = nibAt := e140.trans (cH_nib hA)
  have hF := fresh_bk (B := cBk0 s) (d := st'.data) (g := g') (σ0 := σ0) (S := S) (pool := pool) (wp := wp) (T := T)
    (sc := sc) (a := a) rfl (cBk0_ro s) (cBk0_born s) (by rw [cBk0_regions]; rfl) (by rw [cBk0_regions]; rfl)
    ((hlt 17 (by decide)).trans (base17 hA)) ((hlt 5 (by decide)).trans (hA.fixed.regs .rdi))
    fun r hr b' n hb' => by
      rw [cBk0_regions] at hb'
      have hr10 : r < 10 := Classical.byContradiction fun hc => by
        rw [List.getElem?_eq_none (by simp; omega)] at hb'
        cases hb'
      obtain rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 := by omega
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [h140]
        obtain ⟨-, hmap, hnw, -, hfr, hres, hout⟩ := nib_facts h hS
        exact ⟨fun i hi => hk' _ (hmap i hi), hnw, hfr, hres, hout⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [h85']
        exact input_region h hS (by decide) (block_nowrap h hs hb1) (fun i hi => block_inputs h hs hb1 hi) hin'
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [h90']
        refine input_region h hS (by decide)
          (by rw [show 24 * (b + 1) = 8 * (3 * (b + 1)) by omega]; exact nowrap_off8 h88 _)
          (fun i hi => inputs_words (m0 := m0) (n := 1) (fun j hj d hd => ?_) (by omega)) hin'
        obtain rfl : j = 0 := by omega
        obtain ⟨v, hv⟩ := OptPairAt.tag (hown d hd (b + 1) hb1o)
        exact ⟨v, by simpa using hv⟩
  refine hA.next (σ := σN) (p := 8) (lim := limO) hm hpc hok (fun r hr => hF r (by omega))
    (bk_aliases h140 g90) (fun q hq => ?_) (fun x hx => ?_) hP'
  · rcases List.mem_append.mp hq with hq | hq
    · exact alignD_ok h hS (region0 (c := cBk0 s) rfl ((hlt 17 (by decide)).trans (base17 hA))) q hq
    · rw [List.mem_singleton] at hq
      subst hq
      have : ((cBk0 s).envAt k g' st'.data).regions[7]? = some (g' 140, 16) := by
        show ((cBk0 s).regions g')[7]? = _
        rw [cBk0_regions]
        rfl
      show (BinOp.apply .and .W64 (((cBk0 s).envAt k g' st'.data).base 7 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [Env.base_eq this, and15_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, h140, (nib_facts h hS).2.2.2.1]
      decide
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

end

end

end ProverAsm.Bus.X64.Balance.Decompose
