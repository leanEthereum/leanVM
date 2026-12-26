module

public import ProverAsm.Whir.X64.FoldRows.Rows
public import ProverAsm.Field.F192Lanes
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `fold_rows`: an output's product

`r·s` (`s = lo + hi`) as the code computes it: the six carry-less products of the challenge's
Karatsuba operands and `s`'s limbs, XORed into the three 128-bit coefficients (`ib_step`, by
`mul_c0`, `mul_c1`, `mul_c2`); the first two coefficients' reduction but for `z`, their nibbles
looked up in the table (`l1_step`, by `red_asm` and `shuf_spill`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wIb := run code (jumpTable code) cuts ib.i ib.S

sym_walk wL1 := run code (jumpTable code) cuts l1.i l1.S

/-- `s = lo + hi`, the product's second operand. -/
abbrev sOf (rows : List E) (w c t : Nat) : E := loOf rows w c t + hiOf rows w c t

/-- `z = 2h ^ h` of a high word. -/
def zv (h : BitVec 64) : BitVec 64 := (h + h) ^^^ h

/-- **The product's coefficients**: the reductions of `c0, c1` (low words 64, 65, high words 62,
63) and `c2` (60, 61) are `r·s`'s limbs. -/
def PL1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => ∃ c t, Bs rt σ0 m0 rows w r g d c t ∧ (g 41).toNat = t + 1 ∧
    g 56 = g 43 + BitVec.ofNat 64 (24 * t) ∧ LoAt rows w c t g ∧
    red (g 64) (g 62) = lw0 (r * sOf rows w c t) ∧ red (g 65) (g 63) = lw1 (r * sOf rows w c t) ∧
    red (g 60) (g 61) = lw2 (r * sOf rows w c t)

/-- **`c0, c1` reduced but for `z`** (ghosts 66, 67). -/
def PL2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (rows : List E) (w : Nat) (r : E) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => ∃ c t, Bs rt σ0 m0 rows w r g d c t ∧ (g 41).toNat = t + 1 ∧
    g 56 = g 43 + BitVec.ofNat 64 (24 * t) ∧ LoAt rows w c t g ∧
    g 66 ^^^ zv (g 62) = lw0 (r * sOf rows w c t) ∧ g 67 ^^^ zv (g 63) = lw1 (r * sOf rows w c t) ∧
    red (g 60) (g 61) = lw2 (r * sOf rows w c t)

/-! ## The code's terms -/

def cl (a b : Sym) : Sym := .bin .clmul .W64 a b
def ch (a b : Sym) : Sym := .bin .clmulhi .W64 a b
def xo (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `c0`'s XOR network: `p2 + p1 + p12 + p0`, of the low (`cl`) or high (`ch`) words. -/
def net0 (f : Sym → Sym → Sym) : Sym :=
  xo (f (.var 34) (.var 55)) (xo (f (.var 31) (.var 53))
    (xo (f (xo (.var 34) (.var 31)) (xo (.var 55) (.var 53))) (f (.var 30) (.var 52))))

/-- `c1`'s: `p01 + p12 + p0`. -/
def net1 (f : Sym → Sym → Sym) : Sym :=
  xo (f (xo (.var 31) (.var 30)) (xo (.var 53) (.var 52)))
    (xo (f (xo (.var 34) (.var 31)) (xo (.var 55) (.var 53))) (f (.var 30) (.var 52)))

/-- `c2`'s: `p0 + p1 + p02`. -/
def net2 (f : Sym → Sym → Sym) : Sym :=
  xo (xo (f (.var 30) (.var 52)) (f (.var 31) (.var 53))) (f (xo (.var 34) (.var 30)) (xo (.var 55) (.var 52)))

/-- The edge from `ib` to `l1`: the coefficients, the row index past the output. -/
def σB1 : List (Nat × Sym) :=
  [(64, net0 cl), (65, net1 cl), (62, net0 ch), (63, net1 ch), (60, net2 cl), (61, net2 ch),
    (41, .bin .add .W64 (.var 41) (.lit 1))]

/-- The first lookup's mask: the high words' nibbles. -/
def mask1 : List Sym := [shr60 (.var 62), shr60 (.var 63)]

/-- The edge from `l1` to `l2`: `c0, c1` reduced but for `z`. -/
def σL2 : List (Nat × Sym) :=
  [(66, xo (xo (.var 64) (shufLaneSym tabV mask1 0)) (.bin .shl .W64 (zS (.var 62)) (.lit 3))),
    (67, xo (xo (.var 65) (shufLaneSym tabV mask1 1)) (.bin .shl .W64 (zS (.var 63)) (.lit 3)))]

/-! ## Evaluation -/

theorem clmul64 (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = pl x y := by
  simp [BinOp.apply, ext, pl]

theorem clmulhi64 (x y : BitVec 64) : BinOp.apply .clmulhi .W64 x y = ph x y := by
  simp [BinOp.apply, ext, ph]

theorem shr64 (x : BitVec 64) {n : Nat} (hn : n < 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = x >>> n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]

theorem shl64 (x : BitVec 64) {n : Nat} (hn : n < 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 n) = x <<< n := by
  simp [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]

theorem nib_lt (x : BitVec 64) : (x >>> 60).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- A 512-bit register's lanes are its low 128 bits'. -/
theorem vecOk_setWidth [Kraken.Labels] {env : Env} {ls : List Sym} {x : BitVec 512} (h : VecOk env ls x) :
    VecOk env ls (x.setWidth 128) := fun j hj => by
  rw [← h j (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_lane64, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · simp [h64, show 64 * j + i < 128 by omega]
  · simp [h64]

section
variable [Kraken.Labels] {env : Env} {r s : E}

theorem net_c0 (h30 : env.vars 30 = lw0 r) (h31 : env.vars 31 = lw1 r) (h34 : env.vars 34 = lw2 r)
    (h52 : env.vars 52 = lw0 s) (h53 : env.vars 53 = lw1 s) (h55 : env.vars 55 = lw2 s) :
    red ((net0 cl).eval env) ((net0 ch).eval env) = lw0 (r * s) := by
  simp only [net0, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h30, h31, h34, h52, h53, h55]
  rw [mul_c0]
  congr 1 <;> ac_rfl

theorem net_c1 (h30 : env.vars 30 = lw0 r) (h31 : env.vars 31 = lw1 r) (h34 : env.vars 34 = lw2 r)
    (h52 : env.vars 52 = lw0 s) (h53 : env.vars 53 = lw1 s) (h55 : env.vars 55 = lw2 s) :
    red ((net1 cl).eval env) ((net1 ch).eval env) = lw1 (r * s) := by
  simp only [net1, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h30, h31, h34, h52, h53, h55]
  rw [mul_c1]
  congr 1 <;> ac_rfl

theorem net_c2 (h30 : env.vars 30 = lw0 r) (h31 : env.vars 31 = lw1 r) (h34 : env.vars 34 = lw2 r)
    (h52 : env.vars 52 = lw0 s) (h53 : env.vars 53 = lw1 s) (h55 : env.vars 55 = lw2 s) :
    red ((net2 cl).eval env) ((net2 ch).eval env) = lw2 (r * s) := by
  simp only [net2, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h30, h31, h34, h52, h53, h55]
  rw [mul_c2]
  congr 1 <;> ac_rfl

/-- **A coefficient reduced but for `z`**: with `z`, the reduction (`red_asm`). -/
theorem red_but_z {lo hi : Sym} {sh : Sym} (hsh : sh.eval env = spill (hi.eval env >>> 60)) :
    (xo (xo lo sh) (.bin .shl .W64 (zS hi) (.lit 3))).eval env ^^^ zv (hi.eval env) =
      red (lo.eval env) (hi.eval env) := by
  simp only [xo, zS, zv, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsh]
  rw [red_asm]
  ac_rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

omit [Host] in
/-- The output's slot at `R8 + R9 - 16`, at a cut whose region 5 is it. -/
theorem out_alias {g : Nat → BitVec 64} {t : Nat} (h40 : g 40 = BitVec.ofNat 64 (16 + 24 * t))
    (h56 : g 56 = g 43 + BitVec.ofNat 64 (24 * t)) :
    g 43 + g 40 = g 56 + BitVec.ofInt 64 16 := by
  rw [h56, h40, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  congr 2; omega

/-- **The products**: `r·s`'s three coefficients. -/
theorem ib_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ib (PIb rt σ0 m0 rows w r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) l1 (PL1 rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧
        g' 26 = g 26 ∧ g' 41 = g 41 + 1#64) st := by
  obtain ⟨c, t, hBs, h41, h56, hlo, h52, h53, h55⟩ := hA.p
  have hBs' := hBs
  obtain ⟨-, -, -, h30, h31, h34, -, ht, -, -, -, h40, -⟩ := hBs'
  obtain ⟨-, -, -, -, -, -, -, -, -, hw2, -⟩ := pre_parts hpre
  set E0 := ib.envAt k g st.data with hE0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wIb ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine .done _ ⟨_, hA.next (B := l1) hm hpc (σ := σB1) (p := 6) (lim := [])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨c, t, hBs.frame (hm.sameOutside_within hA.wf (lim := []) rfl) hk
        (fun a ha => (not_inLim_nil ha).elim) (df_leaf hm), ?_, h56, hlo,
      net_c0 (env := E0) h30 h31 h34 h52 h53 h55, net_c1 (env := E0) h30 h31 h34 h52 h53 h55,
      net_c2 (env := E0) h30 h31 h34 h52 h53 h55⟩, rfl, add64 _ _⟩
  · simp only [l1, outAl, List.mem_singleton] at hq
    subst hq
    show g 43 + g 40 = (l1.envAt k (gOf σB1 E0) st'.data).base 5 + BitVec.ofInt 64 16
    rw [Env.base_eq (show (l1.envAt k (gOf σB1 E0) st'.data).regions[5]? = some (g 56, 24) from rfl)]
    exact out_alias h40 h56
  · show (BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1)).toNat = t + 1
    rw [add64, BitVec.toNat_add, h41, BitVec.toNat_ofNat]
    omega

/-- **The first lookup**: `c0, c1` reduced but for `z`. -/
theorem l1_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) l1 (PL1 rt σ0 m0 rows w r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) l2 (PL2 rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧ g' 26 = g 26 ∧ g' 41 = g 41) st := by
  obtain ⟨c, t, hBs, h41, h56, hlo, h0, h1, h2⟩ := hA.p
  have hBs' := hBs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h40, -⟩ := hBs'
  set E0 := l1.envAt k g st.data with hE0
  have hv3 : VecOk E0 mask1 ((st.data.zmms.get512 .mm3).setWidth 128) :=
    vecOk_setWidth (hA.m.vregs .mm3 mask1 rfl)
  have hsh : ∀ j : Nat, j < 2 → ∀ x : BitVec 64, (vlaneAt mask1 j).eval E0 = x >>> 60 →
      (shufLaneSym tabV mask1 j).eval E0 = spill (x >>> 60) := fun j hj x hx =>
    shuf_spill hv3 hj ((hv3 j (by omega)).trans hx) (nib_lt x)
  have hs0 := hsh 0 (by decide) (g 62) (shr64 _ (by decide))
  have hs1 := hsh 1 (by decide) (g 63) (shr64 _ (by decide))
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL1 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine .done _ ⟨_, hA.next (B := l2) hm hpc (σ := σL2) (p := 6) (lim := [])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨c, t, hBs.frame (hm.sameOutside_within hA.wf (lim := []) rfl) hk
        (fun a ha => (not_inLim_nil ha).elim) (df_leaf hm), h41, h56, hlo,
      (red_but_z (lo := .var 64) (hi := .var 62) hs0).trans h0,
      (red_but_z (lo := .var 65) (hi := .var 63) hs1).trans h1, h2⟩, rfl, rfl⟩
  simp only [l2, outAl, List.mem_singleton] at hq
  subst hq
  show g 43 + g 40 = (l2.envAt k (gOf σL2 E0) st'.data).base 5 + BitVec.ofInt 64 16
  rw [Env.base_eq (show (l2.envAt k (gOf σL2 E0) st'.data).regions[5]? = some (g 56, 24) from rfl)]
  exact out_alias h40 h56

end

end

end ProverAsm.Whir.X64.FoldRows
