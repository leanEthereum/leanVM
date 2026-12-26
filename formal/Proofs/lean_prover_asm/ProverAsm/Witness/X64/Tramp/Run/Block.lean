module

public import ProverAsm.Witness.X64.Tramp.Run.Rounds
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a block task's rounds, cut by cut

- `c507_step`: the first `lanes` call, segment `0` of the inputs sliced;
- `c557_step`: to the frees when `depth = 24`, else to round `1`;
- `c586_step`: a round by its contract (`RoundSpec`), the ghosts `40` and `41` set to the round's
  quotient and remainder by `depth`;
- `c718_step`: the round's end divides the round by `depth` (`step_div`, the 32-bit `div`: the
  64-bit one and `depth = 0` are contradictions), then the next round or, at a segment's start, the
  `lanes` call;
- `c747_step`: the next round, or the frees after the last round;
- `rounds_step`: the loop of rounds, from round `1` to the frees.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes
open ProverAsm.Model.KeccakGkr.Witness (states blockInputs)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

theorem code_735 : code[735]? = some (divDir .W32 .rcx) := by decide +kernel

section
variable [Host] {k : Nat} {x : Ctx}

/-! ## Values -/

theorem eval_inc {env : Env} {j : Nat} :
    (Sym.bin .add .W64 (.var j) (.lit 1)).eval env = env.vars j + 1#64 := by
  simp [Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [Host] in
theorem rnd_inc {g : Nat → BitVec 64} (h : rnd g < 24) : (g 39 + 1#64).toNat = rnd g + 1 := by
  unfold rnd at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A condition `a == b` on 64 bits. -/
theorem cond_eq {env : Env} {a b : Sym} {c : Bool}
    (h : (SBool.cmp .eq .W64 a b).eval env = c) : a.eval env = b.eval env ↔ c = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

/-- `depth`, as ghost `35`: not `0`. -/
theorem depth_ne {g : Nat → BitVec 64} (hx : Ok x) (h35 : g 35 = BitVec.ofNat 64 x.depth) :
    g 35 ≠ 0#64 := by
  rw [h35]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  have := hx.depth_pos
  have := hx.depth_le
  omega

omit [Host] in
/-- The round's bits and `depth`'s fit in 32 bits: the 64-bit `div` is not taken. -/
theorem shr_or_zero {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    BinOp.apply .shr .W64 (BinOp.apply .or .W64 a b) (BitVec.ofNat 64 32) = 0#64 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  change (a ||| b) >>> 32 = 0#64
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, Nat.zero_mod]
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mpr (Nat.or_lt_two_pow ha hb)

/-! ## The frame -/

/-- The frame's bytes are on the claim's stack. -/
theorem Ok.frS (hx : Ok x) {i : Nat} (hi : i < 1312) :
    scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  apply hx.stackOf <;> rw [toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega)] <;>
    simp only [Ctx.rsp0] at * <;> omega

/-- The frame and the `n ≤ S' + 8` bytes below it are on the claim's stack. -/
theorem Ok.fabS (hx : Ok x) {n : Nat} (hn : n ≤ x.S' + 8) {p : BitVec 64}
    (h : InRange (x.fr - BitVec.ofNat 64 n) (n + 1312) p) : scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  have e : (x.fr - BitVec.ofNat 64 n).toNat = x.fr.toNat - n := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  have hnw : (x.fr - BitVec.ofNat 64 n).toNat + (n + 1312) ≤ 2 ^ 64 := by
    rw [e]; simp only [Ctx.rsp0] at *; omega
  rw [inRange_iff hnw, e] at h
  apply hx.stackOf <;> simp only [Ctx.rsp0] at * <;> omega

/-! ## The facts across a walk -/

/-- **A block task's facts across a walk** writing only the frame's region. -/
theorem PR.leaf (hx : Ok x) {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs9) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S [(4, 0, 1320)] = true)
    (h : PR x g st.data) : PR x g st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (fun a ↦ ¬ x.σ0.own a ∧ ¬ Unm x.m0 a ∧
        OffRt x.σ0 x.T x.tbs x.off x.lines a ∧ ¬ InRange x.col (8 * (x.slots * x.n)) a) := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf⟩, h32, h38, hrt, h42⟩ := h
  have f20 := hB.1.1
  have hW := hm.sameOutside_within hA.wf hw
  have hoff : ∀ a, InLim (A.envAt k g st.data) [(4, 0, 1320)] a →
      ¬ x.σ0.own a ∧ ¬ Unm x.m0 a ∧ OffRt x.σ0 x.T x.tbs x.off x.lines a ∧
        ¬ InRange x.col (8 * (x.slots * x.n)) a :=
    fun a h ↦ (hx.limOff hrs f20 (fun q hq ↦ by simp at hq; subst hq; simp) h).2
  have tle : (g 25).toNat ≤ x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  refine ⟨⟨⟨hB, ht, hbg, hcol.frame hx tle hW fun a h ↦ (hoff a h).2.2.2,
    hm.df.trans hdf⟩, h32, h38,
    hrt.frame (hm.kept_ro hA.wf) hW fun a h ↦ ⟨(hoff a h).1, (hoff a h).2.1, (hoff a h).2.2.1⟩,
    h42⟩, hW.mono fun a h ↦ hoff a h⟩

/-- **The rounds' facts across a walk** writing only the frame's region. -/
theorem PL.leaf (hx : Ok x) {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs9) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S [(4, 0, 1320)] = true)
    {n M : Nat} (hM : 25 * M ≤ x.slots) (h : PL x g n M st.data) : PL x g n M st'.data := by
  obtain ⟨hpr, h43, h1, h2, hstu, hseg⟩ := h
  obtain ⟨hpr', hW⟩ := PR.leaf hx hA hrs hm hw hpr
  have ht := hpr.1.2.1
  have tlt : (g 25).toNat < x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  exact ⟨hpr', h43, h1, h2, StU.frame hx hpr.2.2.2.1 hstu hW fun a h ↦ ⟨h.1, h.2.1⟩,
    hseg.frame hx tlt hM hW fun a h ↦ h.2.2.2⟩

/-- The segments of the rounds up to `r ≤ 24 − depth`. -/
theorem Ok.segs_le (hx : Ok x) {r : Nat} (hr : r ≤ 24 - x.depth) : 25 * (r / x.depth + 1) ≤ x.slots := by
  rw [hx.slots_seg, ← hx.last_div]
  have := Nat.div_le_div_right (c := x.depth) hr
  omega

/-- **An edge to the next round** from a round's end: from `PL` at round `r` with the segments up
to `r`'s, round `r + 1`'s start. -/
theorem next_round (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs9)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + c586.i)) (hw : writesWithin S [(4, 0, 1320)] = true)
    (hok : edgeOk2 σNext A c586 9 S [(4, 0, 1320)] = true)
    (hcov : (A.dirty ++ [(4, 0, 1320)]).all (covered σNext [] A c586) = true)
    (hpl : PL x g (rnd g) (rnd g / x.depth + 1) st.data) (hlt : rnd g < 24 - x.depth) :
    ∃ g', At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g' st' (rtRel x.σ0.own) ∧ LowEq g g' ∧ rnd g' = rnd g + 1 := by
  have hpl' := PL.leaf hx hA hrs hm hw (hx.segs_le (r := rnd g) (by omega)) hpl
  obtain ⟨⟨hb0, h32, h38, hrt, h42⟩, h43, h1, h2, hstu, hseg⟩ := hpl'
  have hB := hb0.1
  obtain ⟨⟨f20, f21⟩, f26, -, -, -, -⟩ := hB
  have he : LowEq g (gOf σNext (A.envAt k g st.data)) := lowEq_gOf (by decide) (A.envAt k g st.data)
  have hr' : rnd (gOf σNext (A.envAt k g st.data)) = rnd g + 1 := by
    show ((Sym.bin .add .W64 (.var 39) (.lit 1)).eval (A.envAt k g st.data)).toNat = _
    rw [eval_inc]
    exact rnd_inc (g := g) (by omega)
  refine ⟨_, hA.next hm hpc (B := c586) (σ := σNext) (p := 9) (lim := [(4, 0, 1320)]) hok
    (fresh2_none (by decide)) (baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]))
    (frameAlign_ok hx rfl rfl f20)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) hcov (H' := Hh x (gOf σNext (A.envAt k g st.data))) fun _ h ↦ h) ?_,
    he, hr'⟩
  show PL x _ (rnd (gOf σNext (A.envAt k g st.data)) - 1) ((rnd (gOf σNext (A.envAt k g st.data)) - 1) / x.depth + 1) st'.data
  rw [hr', Nat.add_sub_cancel]
  exact ⟨PR.congr he rfl ⟨hb0, h32, h38, hrt, h42⟩, h43, by omega, by omega, StU.congr he hstu,
    hseg⟩

/-! ## The first `lanes` call -/

/-- **The first `lanes` call**: segment `0`, from the inputs sliced. -/
theorem c507_step (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c507 (P507 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c557 (P557 x) g' st' (rtRel x.σ0.own) ∧ LowEq g g') st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf⟩, h32, h38, hrt, hstu⟩ := hA.p
  have hB' := hB
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hd0 := hx.depth_pos
  have hd24 := hx.depth_le
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w507 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c507.envAt k g st.data
  have hrdx : (reg st1.data .rdx).toNat = 0 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ chk_507.2.2.2.2.1]; rfl
  have hmm : 25 * (0 + 1) ≤ x.slots := by
    have := hx.segs_le (r := 0) (by omega); simpa using this
  obtain ⟨hr, hk1, hpre, hrt1, hcol1, hstu1, hseg1, hdf1⟩ := hx.lanesLeaf hA rfl rfl hB' ht hbg hm
    chk_507.1 (by decide) (by decide) chk_507.2.1 chk_507.2.2.1 chk_507.2.2.2.1
    chk_507.2.2.2.2.2.1 hrdx hmm hrt hcol hdf hstu (fun mm h ↦ absurd h (Nat.not_lt_zero _))
  refine (At2.call hA hm hpc (B := c557)
    (hls x.cp (x.fr + 136#64) x.col (g 32) x.n (g 25).toNat 0) hpre rfl (σ := σ507) (res := [])
    (resM := []) (p := 9) (lim := limL0) (clim := []) (cp := [])
    (Rc := fun a ↦ LanesDsts x.col x.n (g 25).toNat 0 a ∨ scratch st1.data x.S' a)
    chk_507.2.2.2.2.2.2 fun st2 hpost ↦ ?_).mono fun st2 h ↦ ⟨_, h, lowEq_gOf (by decide) env⟩
  have hstu0 : StU x g (x.depth * 0) st1.data.dmem := by rw [Nat.mul_zero]; exact hstu1
  obtain ⟨heff, hrt2, hcol2, hstu2, hseg2, hdf2⟩ :=
    hx.lanesRet hA rfl rfl rfl hB' ht hm hr hmm hrt1 hcol1 hstu0 hseg1 hpost
  have he : LowEq g (gOf σ507 env) := lowEq_gOf (by decide) env
  refine ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    (fun a h ↦ (covered_cov (gC_gok σ507 [] [] env st2.data) (by decide +kernel)
      (H' := Hh x (gC σ507 [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h)), ?_⟩
  have h42 : gC σ507 [] [] env st2.data 42 = BitVec.ofNat 64 (24 - x.depth) := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 24) (g 35) = _
    rw [hbg.2.2.2.1]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [show Width.W64.bits = 64 from rfl]
    omega
  refine ⟨⟨PB0.congr he ⟨hB', ht, hbg, hcol2, hdf2⟩, h32, h38, hrt2, h42⟩,
    StU.congr he (by rw [Nat.mul_zero] at hstu2; exact hstu2), hseg2⟩

/-! ## Into the round loop -/

/-- **After the first `lanes`**: the frees when `depth = 24` (the only segment committed), else
round `1`. -/
theorem c557_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c557 (P557 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g' st' (rtRel x.σ0.own) ∧ LowEq g g' ∧ rnd g' = 1) ∨
        ∃ g', At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25) st := by
  obtain ⟨⟨⟨hB, ht, hbg, hcol, hdf⟩, h32, h38, hrt, h42⟩, hstu, hseg⟩ := hA.p
  have hB' := hB
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hd0 := hx.depth_pos
  have hd24 := hx.depth_le
  have tlt : (g 25).toNat < x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  have hl0 : (g 42 = 0#64) ↔ x.depth = 24 := by
    rw [h42]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    · intro h; rw [h]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w557 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `depth = 24`: the frees
    have h24 : x.depth = 24 := hl0.mp ((cond_eq hc.1).mpr rfl)
    let env := c557.envAt k g st.data
    have hW := hm.sameOutside_within hA.wf (lim := []) chk_557.1
    have hnone : ∀ a, ¬ InLim env [] a := fun a ⟨q, hq, _⟩ ↦ by cases hq
    have hk := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c26) (σ := []) (p := 9) (lim := []) chk_557.2.1
      (fresh2_none (by decide)) (baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]))
      (frameAlign_ok hx rfl rfl f20)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (H' := Hh x (gOf [] env))
        fun _ h ↦ h) ⟨⟨hB', ht, hbg, ?_, hm.df.trans hdf, h32, h38⟩,
        hrt.frame hk hW fun a h ↦ (hnone a h).elim⟩, rfl⟩)
    refine (hcol.frame hx (by omega) hW fun a h ↦ (hnone a h).elim).succ hx ?_
    rw [h24]
    exact hseg.frame hx tlt (by have := hx.slots_seg; rw [h24] at this; omega) hW
      fun a h ↦ (hnone a h).elim
  · -- round `1`
    have hlt : x.depth < 24 :=
      Nat.lt_of_le_of_ne hd24 fun h ↦ absurd ((cond_eq hc.1).mp (hl0.mpr h)) (by decide)
    have hW := chk_557.2.2.1
    obtain ⟨hpr', hWo⟩ := PR.leaf hx hA rfl hm hW ⟨⟨hB', ht, hbg, hcol, hdf⟩, h32, h38, hrt, h42⟩
    have he : LowEq g (gOf σ586 (c557.envAt k g st.data)) := lowEq_gOf (by decide) (c557.envAt k g st.data)
    have hr1 : rnd (gOf σ586 (c557.envAt k g st.data)) = 1 := rfl
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := c586) (σ := σ586) (p := 9) (lim := [(4, 0, 1320)])
      chk_557.2.2.2 (fresh2_none (by decide))
      (baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21])) (frameAlign_ok hx rfl rfl f20)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (H' := Hh x (gOf σ586 (c557.envAt k g st.data)))
        fun _ h ↦ h) ?_, he, hr1⟩)
    show PL x _ (rnd (gOf σ586 (c557.envAt k g st.data)) - 1) ((rnd (gOf σ586 (c557.envAt k g st.data)) - 1) / x.depth + 1) st'.data
    rw [hr1, Nat.sub_self, Nat.zero_div]
    refine ⟨PR.congr he rfl hpr', ?_, by omega, by omega,
      StU.congr he (StU.frame hx hrt hstu hWo fun a h ↦ ⟨h.1, h.2.1⟩),
      hseg.frame hx tlt (by have := hx.slots_seg; have := Nat.div_pos hd24 hd0; omega) hWo
        fun a h ↦ h.2.2.2⟩
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 32) = g 32 + 32#64
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _

end

end

end ProverAsm.Witness.X64.Tramp.Run
