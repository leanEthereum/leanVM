module

public import ProverX64V3Clmul.Ntt.Transpose.CopyArith
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the stream copy out's regions and first `memcpy`

`P322`: after the first `memcpy` (`c322`), the tile's first bytes (`fstOf`) copied, ghost `60` their
count and `61` the rest's (`restOf`). `P334`: in the blocks' loop (`c334`), `q` blocks copied past them,
region `14` the next block in the output and `15` its bytes in the buffer. `fresh334`: those regions
at an edge to `c334`. `c306_c322`: the first `memcpy`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The tile's bytes the first `memcpy` copies. -/
def fstOf (x : Ctx) (g : Nat → BitVec 64) : Nat :=
  firstOf (x.c.outAddr (g 30).toNat 0).toNat (8 * x.c.chunk)

/-- The tile's bytes past them. -/
def restOf (x : Ctx) (g : Nat → BitVec 64) : Nat := 8 * x.c.chunk - fstOf x g

/-- The rest's 64-byte blocks' bytes. -/
def blocksOf (x : Ctx) (g : Nat → BitVec 64) : Nat := restOf x g - restOf x g % 64

/-- **After the first `memcpy`** (`c322`). -/
def P322 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC x g d (fstOf x g) ∧ g 60 = BitVec.ofNat 64 (fstOf x g) ∧ g 61 = BitVec.ofNat 64 (restOf x g)

/-- **In the blocks' loop** (`c334`), `q` blocks copied. -/
def P334 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 60 = BitVec.ofNat 64 (fstOf x g) ∧ g 61 = BitVec.ofNat 64 (restOf x g) ∧
    g 66 = BitVec.ofNat 64 (blocksOf x g) ∧ g 62 = g 44 + BitVec.ofNat 64 (fstOf x g) ∧
    g 63 = BitVec.ofNat 64 32 + (BitVec.ofNat 64 (fstOf x g) + g 54) ∧
    g 64 = BitVec.ofNat 64 32 + (BitVec.ofNat 64 (fstOf x g) + g 44) ∧
    ∃ q, 64 * q + 64 ≤ blocksOf x g ∧ g 65 = BitVec.ofNat 64 (64 * q) ∧
      g 67 = g 44 + BitVec.ofNat 64 (fstOf x g + 64 * q) ∧ g 68 = g 54 + BitVec.ofNat 64 (fstOf x g + 64 * q) ∧
      PC x g d (fstOf x g + 64 * q)

end

public section

section
variable [Kraken.Labels] {x : Ctx}

/-- The stream copy's counts: the tile's bytes, the first count, the rest, the blocks. -/
theorem PC.counts (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} {o : Nat} (h : PC x g d o) :
    8 * x.c.chunk < 2 ^ 64 ∧ (x.c.outAddr (g 30).toNat 0).toNat % 8 = 0 ∧
      (x.c.outAddr (g 30).toNat 0).toNat + 8 * x.c.chunk ≤ 2 ^ 64 ∧
      fstOf x g ≤ 8 * x.c.chunk ∧ fstOf x g < 64 ∧ restOf x g % 8 = 0 ∧
      fstOf x g + blocksOf x g + restOf x g % 64 = 8 * x.c.chunk ∧ blocksOf x g % 64 = 0 ∧
      (0 < blocksOf x g → ((x.c.outAddr (g 30).toNat 0).toNat + fstOf x g) % 64 = 0) := by
  have hB := h.chunk8 hx
  have ha := tile_align hx h.1.2.2.1 h.1.2.2.2.1
  obtain ⟨e0, hnw⟩ := tile_toNat hx h.1.2.2.1 h.1.2.2.2.1 0
  rw [BitVec.add_zero] at e0
  have hf := firstOf_mod _ (8 * x.c.chunk) ha (by omega)
  have hle := firstOf_le (x.c.outAddr (g 30).toNat 0).toNat (8 * x.c.chunk)
  have hlt := firstOf_lt (x.c.outAddr (g 30).toNat 0).toNat (8 * x.c.chunk)
  have hal := firstOf_align (D := (x.c.outAddr (g 30).toNat 0).toNat) (B := 8 * x.c.chunk)
  unfold blocksOf restOf fstOf at *
  refine ⟨hB, ha, by rw [e0]; omega, hle, hlt, by omega, by omega, by omega, fun hpos ↦ hal (by omega)⟩

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The blocks' loop's regions**: region `14` a block of the tile in the output, `15` its bytes in
the buffer. -/
theorem fresh334 (hx : Ok x) {g : Nat → BitVec 64} (hHG : HG x g) (hVG : VG x g) (e17 : g 17 = x.fb)
    (e5 : g 5 = x.a) (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {d : MachineData}
    (hk : KeptRel (rtRel x.Rel) x.m0.dmem d.dmem) {o : Nat} (hP : PC x g d o) (ho : o + 64 ≤ 8 * x.c.chunk)
    (e67 : g 67 = g 44 + BitVec.ofNat 64 o) (e68 : g 68 = g 54 + BitVec.ofNat 64 o) :
    Fresh2 x.m0 d x.Out c334 g 14 := by
  obtain ⟨⟨-, -, hlo, hhi, -⟩, l, len, hIn, hle, e54, -⟩ := hP
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have h0 := hx.tlsT
  have hlen : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  obtain ⟨-, hnwT⟩ := tile_toNat hx hlo hhi 0
  have e44 : g 44 = x.c.outAddr (g 30).toNat 0 := hVG.2.2.2.2.2.2.2.2
  have lineRt : ∀ {q}, InRange (lineBlock l).1 (lineBlock l).2 q → RtMem x.σ0 x.T x.lines x.m0.dmem q :=
    fun h ↦ hR.2.1 0 h0 _ (by rw [lines0_zero]; exact h)
  have hsrc : ∀ i < 64, InRange (lineBlock l).1 (lineBlock l).2 (g 68 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [e68, e54, ProverAsm.Runtime.add_ofNat_add]
    exact inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)
  have hdst : ∀ i < 64, InRange x.c.out (8 * x.c.outLen) (g 67 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [e67, e44, ProverAsm.Runtime.add_ofNat_add]
    exact OutTile.out hx hlo hhi (inRange_self (by omega))
  have low : ∀ r2 b2 n2, r2 < 14 → (c334.regions g)[r2]? = some (b2, n2) →
      0 < n2 ∧ ∀ i < n2, ¬ RtMem x.σ0 x.T x.lines x.m0.dmem (b2 + BitVec.ofNat 64 i) ∧
        ¬ InRange x.c.out (8 * x.c.outLen) (b2 + BitVec.ofNat 64 i) :=
    fun r2 b2 n2 h h2 ↦ ⟨(regV_off hx rfl hHG hVG e17 e5 e18 e19 h h2).1, fun i hi ↦
      ⟨(regV_off hx rfl hHG hVG e17 e5 e18 e19 h h2).2 i hi, regV_notOut hx rfl hHG hVG e17 e5 e18 e19 h h2 i hi⟩⟩
  have hb14 : (c334.regions g)[14]? = some (g 67, 64) := rfl
  have hb15 : (c334.regions g)[15]? = some (g 68, 64) := rfl
  have hap : Apart (g 67) 64 (g 68) 64 := apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
    (outByte_off hx (hdst i hi)).2.1 (e ▸ lineRt (hsrc j hj))
  intro r hr b n hb
  have h16 := regions_lt hb
  have hlen16 : c334.rs.length = 16 := rfl
  rcases (show r = 14 ∨ r = 15 by omega) with rfl | rfl
  · rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ hk.getRt (fun h ↦ (outByte_off hx (hdst i hi)).2.2.2.2.1 (.inr h))
        (mapped_of_inRange hx.2.2.2.2.2.2.2.2.1 (hdst i hi)), ?_,
      fun r2 b2 n2 hne hb2 _ ↦ ?_, fun _ i hi ↦ (outByte_off hx (hdst i hi)).2.2.2.2.1,
      fun h ↦ absurd h (by decide)⟩
    · unfold NoWrap
      rw [e67, e44, (tile_toNat hx hlo hhi o).1]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rcases Nat.lt_or_ge r2 14 with h2 | h2
      · obtain ⟨hn2, hoff⟩ := low r2 b2 n2 h2 hb2
        exact apart_of_ne (by decide) hn2 fun i hi j hj e ↦ (hoff j hj).2 (e ▸ hdst i hi)
      · have h16' := regions_lt hb2
        rcases (show r2 = 15 by omega) with rfl
        rw [hb15, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact hap
  · rw [hb15, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ ?_, ?_, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd (by decide) h,
      fun _ i hi ↦ (hR.linesOut h0 (hsrc i hi)).imp id Option.isNone_iff_eq_none.mp⟩
    · rw [e68, e54, ProverAsm.Runtime.add_ofNat_add]
      exact hF.2.2.2.2.2.2.2.1 _ (by unfold lineBytes; omega)
    · unfold NoWrap
      rw [e68, e54, toNat_add_ofNat _ _ (by omega)]
      omega
    · rcases Nat.lt_or_ge r2 14 with h2 | h2
      · obtain ⟨hn2, hoff⟩ := low r2 b2 n2 h2 hb2
        exact apart_of_ne (by decide) hn2 fun i hi j hj e ↦ (hoff j hj).1 (e ▸ lineRt (hsrc i hi))
      · have h16' := regions_lt hb2
        rcases (show r2 = 14 by omega) with rfl
        rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        unfold Apart at hap ⊢
        omega

/-- The regions of a cut of `.L…_13`'s fourteen are none of the output's bytes. -/
theorem regs_notOut (hx : Ok x) {c : Cut2} (hc : c.rs = rsV) {g : Nat → BitVec 64}
    (hHG : HG x g) (hVG : VG x g) (e17 : g 17 = x.fb) (e5 : g 5 = x.a)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {d : MachineData} {r : Nat}
    {b : BitVec 64} {m : Nat} (hb : (c.envAt k g d).regions[r]? = some (b, m)) :
    ∀ i < m, ¬ InRange x.c.out (8 * x.c.outLen) (b + BitVec.ofNat 64 i) := by
  have hb' : (c.regions g)[r]? = some (b, m) := hb
  have hr : r < 14 := by
    have := regions_lt hb'
    rw [hc] at this
    exact this
  exact regV_notOut hx (by rw [hc]; rfl) hHG hVG e17 e5 e18 e19 hr hb'

/-- **The stream copy's first `memcpy`**: from `c306` to `c322`. -/
theorem c306_c322 (hx : Ok x) (hcpy : MemcpySpec x.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hd x) c306 (fun g d ↦ PC x g d 0) g st (rtRel x.Rel)) {st1 : MachineState}
    (hm : Match (c306.envAt k g st.data) w306.S1 st1.data)
    (hpc : Stop.Ok (c306.envAt k g st.data) k st1 (.call "memcpy" 322)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hd x) c322 (P322 x) g' st'
        (rtRel x.Rel)) st1 := by
  have hP := hA.p
  obtain ⟨⟨hHG, hVG, -⟩, -⟩ := id hP
  let env := c306.envAt k g st.data
  obtain ⟨hB, ha, -, hle, -⟩ := hP.counts hx
  have hok := w306_1
  have hwi : writesWithin w306.S1 [(0, 0, 8)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have e17 := g17_eq hA
  have e5 : g 5 = x.a := hA.fixed.regs .rdi
  have hP1 : PC x g st1.data 0 := hP.frame hx (c := c306) rfl (Nat.zero_le _) (hm.kept_ro hA.wf) (by decide)
    (hm.sameOutside_within hA.wf hwi) hm.df e17
  have hrsp : rspOf st1.data = x.fb := (hm.regs .rsp _ w306_1_regs.1).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 17) (n := 184) rfl, e17,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have h43 : (Sym.var 43).eval env = BitVec.ofNat 64 x.c.chunk := hVG.2.2.2.2.2.2.2.1
  have h44 : (Sym.var 44).eval env = x.c.outAddr (g 30).toNat 0 := hVG.2.2.2.2.2.2.2.2
  have e60 := v60_eval h43 h44 ha hB
  have e61 := v61_eval h43 h44 ha hB
  refine copy_call hx hcpy hA hm hpc hok rfl rfl rfl (fun _ ↦ rfl) (o := 0) (n := fstOf x g)
    (by omega) hrsp ?_ ?_ ?_ hP1 (fun r b m hb i hi ↦ ⟨fun h ↦ ?_, fun h ↦ absurd h List.not_mem_nil⟩)
    (fun d a h ↦ (covered_cov (gC_gok _ [] [] env d) w306_1_cov (H' := Hd x g)
      (fun a h ↦ h) a h).imp id .inl)
    (fun d hmo q hq ↦ aliasesV_eval (k := k) (c := c322) (g' := gC [(60, v60S), (61, v61S)] [] [] env d) hx rfl
      hHG hVG hmo q
      (by rw [show c322.aliases = aliasesV from rfl] at hq; exact hq))
    (fun d h ↦ ⟨by rw [Nat.zero_add] at h; exact h, e60, e61⟩)
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ w306_1_regs.2.1, BitVec.add_zero]
    exact h44
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ w306_1_regs.2.2.1, BitVec.add_zero]
    rfl
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ w306_1_regs.2.2.2, e60, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold fstOf at hle; omega)]
    rfl
  · rw [BitVec.add_zero] at h
    exact regs_notOut hx (c := c306) rfl hHG hVG e17 e5 e18 e19 hb i hi
      (OutTile.out hx hP.1.2.2.1 hP.1.2.2.2.1 (InRange.mono h (by omega)))

end

end

end ProverX64V3Clmul.Ntt.Transpose
