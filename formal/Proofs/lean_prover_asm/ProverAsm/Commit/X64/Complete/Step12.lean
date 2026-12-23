module

public import ProverAsm.Commit.X64.Complete.Step8
public import ProverAsm.Commit.X64.Complete.W12
public import ProverAsm.Commit.X64.Absorb.Div

/-!
# `MerkleBuilder::complete`: the unit's division

`c12_step`: after the climb, the width at `level + H`, the unit `u = min(1024, width)`, and the division of
`x = first >> H` by it (`divl` when `x < 2^32`, else `div`). Before the walk the cut's ghosts 40 and 41 are
set to `x / u` and `x % u` (`At2.update`), the walk goes on from the state `step_div` leaves, to `c15` with
the level's entry of the counters' outer box (region 2, born). Its panics are unreachable: the width is not zero
(the level is in the tree) and `level + H` indexes the counters (`level + H ≤ log2 N`).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderComplete
open ProverAsm.Commit.X64.Absorb (div32_apply div64_apply low32_ne ofNat_ne)
open ProverAsm.Bus.X64.Coarsen (df_leaf)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {c : Call}

/-- **After the climb**: the unit's division, to `c15` (its panics unreachable), under any step relation that
takes the steps within `complete`'s accesses. -/
theorem c12_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c12 c.P12 g st) :
    Eventually tr (fun s =>
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c15 c.P15 g' s ∧ Keep g g') st := by
  obtain ⟨hdf, h42, fuel, stc, hG, h23, h24, -, hM, hF⟩ := hA.p
  obtain ⟨h, hN, hh, -, -⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  obtain ⟨hL, -, -, -, hHle⟩ := hp.group_bounds hG
  rw [hlog] at hL hHle
  have hNlt : c.N < 2 ^ 64 := by rw [hN]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h24lt : (g 24).toNat ≤ h := by omega
  have h23lt : (g 23).toNat < 64 := by omega
  -- the unit, and the node `first >> H` arrives as
  have hu0 : 0 < min unitNodes (c.N >>> (g 24).toNat) := by
    rw [shiftRight_two_pow hN h24lt]
    exact Nat.lt_min.mpr ⟨by decide, Nat.two_pow_pos _⟩
  have hu1 : min unitNodes (c.N >>> (g 24).toNat) ≤ 1024 := Nat.min_le_left _ _
  generalize hu : min unitNodes (c.N >>> (g 24).toNat) = u at hu0 hu1
  have hx : (g 22).toNat >>> (g 23).toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (g 22).isLt
  generalize hxd : (g 22).toNat >>> (g 23).toNat = x at hx
  have hA1 := At2.update (At2.update hA (j := 40) (x := BitVec.ofNat 64 (x / u)) (by decide) (by decide)
    c12_free40 (fun _ => Iff.rfl) hA.p) (j := 41) (x := BitVec.ofNat 64 (x % u)) (by decide) (by decide)
    c12_free41 (fun _ => Iff.rfl) hA.p
  generalize hg1 : setG (setG g 40 (BitVec.ofNat 64 (x / u))) 41 (BitVec.ofNat 64 (x % u)) = g1 at hA1
  have e : ∀ j, j ≠ 40 → j ≠ 41 → g1 j = g j := fun j h40 h41 => by
    rw [← hg1, setG_ne h41, setG_ne h40]
  have e40 : g1 40 = BitVec.ofNat 64 (x / u) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e41 : g1 41 = BitVec.ofNat 64 (x % u) := by rw [← hg1, setG_eq]
  have hv : ∀ j, (c12.envAt k g1 st.data).vars j = g1 j := fun _ => rfl
  have hst := hM.1
  have hg5 : g1 5 = c.p := hA1.fixed.regs .rdi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h272, h280, hlen, hups, -⟩ := hp.b
  have l272 : (c12.envAt k g1 st.data).load 1 272 8 = c.up := by
    rw [hp.load_b rfl hg5 hN hst hF (by decide) h272]
    exact BitVec.eq_of_toNat_eq (by simp)
  have l280 : (c12.envAt k g1 st.data).load 1 280 8 = BitVec.ofNat 64 c.ups.length :=
    hp.load_b rfl hg5 hN hst hF (by decide) h280
  have h42' : (c12.envAt k g1 st.data).vars 42 = BitVec.ofNat 64 c.N := by
    rw [hv, e 42 (by decide) (by decide)]; exact h42
  have h24' : ((c12.envAt k g1 st.data).vars 24).toNat < 64 := by rw [hv, e 24 (by decide) (by decide)]; omega
  have hunit : unitSym.eval (c12.envAt k g1 st.data) = BitVec.ofNat 64 u := by
    apply BitVec.eq_of_toNat_eq
    rw [unitSym_eval h42' hNlt h24', hv, e 24 (by decide) (by decide), hu, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hxv : BinOp.apply .shr .W64 (g1 22) (g1 23) = BitVec.ofNat 64 x := by
    apply BitVec.eq_of_toNat_eq
    rw [shr_toNat _ (by rw [e 23 (by decide) (by decide)]; exact h23lt), e 22 (by decide) (by decide),
      e 23 (by decide) (by decide), hxd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  -- The edge to `c15`, from either division.
  have hnext : ∀ {Sy : SState} {s : MachineState}, Match (c12.envAt k g1 st.data) Sy s.data →
      s.pc = Host.addrOf (k + c15.i) → edgeOkF 18 σ12 c12 c15 2 Sy limF = true →
      writesWithin Sy limF = true → (g 24).toNat < c.ups.length →
      Eventually tr (fun s =>
        ∃ g', At2 k c.m0 fsz c.Out c.Hx c15 c.P15 g' s ∧ Keep g g') s := by
    intro Sy s hm hpc hok hw hlt
    have hs := hp.frame_leaf hA1 rfl hm hw
    have hst' := hst
    obtain ⟨hs1, hs2, -⟩ := hp.stackOk
    have hf : fsz = 112 := rfl
    have := hp.stack
    -- the counters' outer box: off the stack, its entry `level + H` as at the entry
    have hupr : (c.up, 16 * c.ups.length) ∈ c.rs := by rw [Call.rs_eq]; simp
    obtain ⟨unw0, uap0⟩ := hp.offRs _ hupr
    have unw : c.up.toNat + 16 * c.ups.length ≤ 2 ^ 64 := unw0
    have uap : Apart c.up (16 * c.ups.length) (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := uap0
    have hb16 : (off c.up (16 * (g 24).toNat)).toNat = c.up.toNat + 16 * (g 24).toNat :=
      toNat_add_ofNat _ _ (by omega)
    have hbyte : ∀ i < 16, s.data.dmem.get? (off c.up (16 * (g 24).toNat) + BitVec.ofNat 64 i) =
        c.m0.dmem.get? (off c.up (16 * (g 24).toNat) + BitVec.ofNat 64 i) := fun i hi => by
      have hin : InRange c.up (16 * c.ups.length) (off c.up (16 * (g 24).toNat) + BitVec.ofNat 64 i) :=
        inRange_off c.up (by omega)
      rw [hs _ fun hsc => hp.offStack hupr |>.2 _ hin hsc]
      exact hp.ro_kept hN hst hF (.inr (.inl hin))
    have hmap : Mapped s.data.dmem (off c.up (16 * (g 24).toNat)) 16 := fun i hi => by
      rw [hbyte i hi]
      obtain ⟨hu1, hu2, -⟩ := hups _ hlt
      by_cases h8 : i < 8
      · rw [hu1.2 i (by rw [NativeRustc.length_wordBytes]; exact h8)]; rfl
      · have := hu2.2 (i - 8) (by rw [NativeRustc.length_wordBytes]; omega)
        rw [show off c.up (16 * (g 24).toNat + 8) + BitVec.ofNat 64 (i - 8) =
          off c.up (16 * (g 24).toNat) + BitVec.ofNat 64 i by
            simp only [off]; rw [addr_add, addr_add]; congr 2; omega] at this
        rw [this]; rfl
    have g31 : (gOf σ12 (c12.envAt k g1 st.data) 31).toNat = min unitNodes (c.N >>> (g 24).toNat) := by
      show (unitSym.eval _).toNat = _
      rw [hunit, hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g32 : (gOf σ12 (c12.envAt k g1 st.data) 32).toNat = (g 24).toNat := by
      show (r10Sym.eval _).toNat = _
      rw [r10Sym_eval h24', hv, e 24 (by decide) (by decide)]
    have g33 : (gOf σ12 (c12.envAt k g1 st.data) 33).toNat = (g 22).toNat >>> (g 23).toNat := by
      show (BinOp.apply .shr .W64 (g1 22) (g1 23)).toNat = _
      rw [hxv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, hxd]
    have g34 : gOf σ12 (c12.envAt k g1 st.data) 34 = c.up := l272
    have hsh : BinOp.apply .shl .W64 (g1 24) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * (g 24).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [shl4_toNat (by rw [e 24 (by decide) (by decide)]; omega), e 24 (by decide) (by decide),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g35 : (gOf σ12 (c12.envAt k g1 st.data) 35).toNat = 16 * (g 24).toNat := by
      show (BinOp.apply .shl .W64 (g1 24) (BitVec.ofNat 64 4)).toNat = _
      rw [hsh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have g36 : gOf σ12 (c12.envAt k g1 st.data) 36 = off c.up (16 * (g 24).toNat) := by
      show BinOp.apply .add .W64 ((c12.envAt k g1 st.data).load 1 272 8) (BinOp.apply .shl .W64 (g1 24)
        (BitVec.ofNat 64 4)) = _
      rw [l272, hsh]
      simp [BinOp.apply]
    have g40 : (gOf σ12 (c12.envAt k g1 st.data) 40).toNat = x / u := by
      show (g1 40).toNat = _
      rw [e40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
    have g41 : (gOf σ12 (c12.envAt k g1 st.data) 41).toNat = x % u := by
      show (g1 41).toNat = _
      rw [e41, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx)]
    have hal : ∀ q ∈ c15.aliases, q.1.eval (c15.envAt k (gOf σ12 (c12.envAt k g1 st.data)) s.data) =
        (c15.envAt k (gOf σ12 (c12.envAt k g1 st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
      intro q hq
      have hb2 : (c15.envAt k (gOf σ12 (c12.envAt k g1 st.data)) s.data).base 2 =
          gOf σ12 (c12.envAt k g1 st.data) 36 := Env.base_eq rfl
      simp only [c15, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (gOf σ12 (c12.envAt k g1 st.data) 34) (gOf σ12 (c12.envAt k g1 st.data) 35) = _
        rw [hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · show BinOp.apply .add .W64 (gOf σ12 (c12.envAt k g1 st.data) 35) (gOf σ12 (c12.envAt k g1 st.data) 34) = _
        rw [hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        show _ = BinOp.apply .add .W64 (gOf σ12 (c12.envAt k g1 st.data) 34) (gOf σ12 (c12.envAt k g1 st.data) 35)
        simp only [BinOp.apply, low_W64, ext_W64]
        exact BitVec.add_comm _ _
    have hfr : Fresh2 c.m0 s.data c.Out c15 (gOf σ12 (c12.envAt k g1 st.data)) 2 := by
      refine fresh2_new (p := 2) rfl (by decide) (b := gOf σ12 (c12.envAt k g1 st.data) 36) (n := 16)
        (by rw [Cut.regions_get]; rfl) (by rw [g36]; exact hmap) (by unfold NoWrap; rw [g36]; omega)
        (fun r2 b2 n2 hne hr2 hro => ?_) (fun i hi => .inl (Or.inr ⟨(c.up, 16 * c.ups.length), by
          simp [builderRegions], by rw [g36]; exact inRange_off c.up (by omega)⟩))
      rw [Cut.regions_get] at hr2
      rcases r2 with _ | _ | r2
      · simp only [c15, rs2, List.cons_append, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hr2
        obtain ⟨rfl, rfl⟩ := hr2
        have h17 : gOf σ12 (c12.envAt k g1 st.data) 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
          rw [show gOf σ12 (c12.envAt k g1 st.data) 17 = g 17 from e 17 (by decide) (by decide)]
          exact hA.fixed.base_eq
        rw [g36, h17]
        unfold Apart at uap ⊢
        rw [toNat_sub_ofNat hs1] at uap
        rw [toNat_sub_ofNat (by omega), hb16]
        omega
      · exact absurd hro (by decide)
      · rcases r2 with _ | r2
        · exact absurd rfl hne
        · simp [c15, rs2] at hr2
    refine .done _ ⟨_, hA1.nextF (B := c15) hm hpc (k0 := 18) (σ := σ12) (p := 2) (lim := limF) hok hfr
      hal (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eD32_cov h)) .inr) ?_,
      ⟨e 20 (by decide) (by decide), e 21 (by decide) (by decide), e 42 (by decide) (by decide),
        e 22 (by decide) (by decide)⟩⟩
    have e20 : gOf σ12 (c12.envAt k g1 st.data) 20 = g 20 := e 20 (by decide) (by decide)
    have e21 : gOf σ12 (c12.envAt k g1 st.data) 21 = g 21 := e 21 (by decide) (by decide)
    have e22 : gOf σ12 (c12.envAt k g1 st.data) 22 = g 22 := e 22 (by decide) (by decide)
    have e23 : gOf σ12 (c12.envAt k g1 st.data) 23 = g 23 := e 23 (by decide) (by decide)
    have e24 : gOf σ12 (c12.envAt k g1 st.data) 24 = g 24 := e 24 (by decide) (by decide)
    have e42 : gOf σ12 (c12.envAt k g1 st.data) 42 = g 42 := e 42 (by decide) (by decide)
    generalize gOf σ12 (c12.envAt k g1 st.data) = g' at e20 e21 e22 e23 e24 e42 g31 g32 g33 g34 g35 g36 g40 g41
    rw [← hu, ← hxd] at *
    refine ⟨⟨(df_leaf hm).trans hdf, by rw [e42]; exact h42, fuel, stc, by rw [e21, e22, e20]; exact hG,
      by rw [e23, e20]; exact h23, by rw [e24, e21, e23]; exact h24, Nat.le_refl _,
      by rw [e21, e22, e20, e23]; exact hp.mem_tr hN hM hs, by rw [e21, e22, e20, e23]; exact PreC.fr_tr hF hs⟩,
      by rw [g31, e24], by rw [g32, e24], by rw [g33, e22, e23], by rw [g40, g33, g31],
      by rw [g41, g33, g31], g34, by rw [g35, e24], by rw [g36, e24]⟩
  -- the panics: the width is not zero, and `level + H` indexes the counters
  have hw0 : (wSym.eval (c12.envAt k g1 st.data)).toNat ≠ 0 := by
    rw [wSym_eval h42' hNlt h24', hv, e 24 (by decide) (by decide), shiftRight_two_pow hN h24lt]
    exact (Nat.two_pow_pos _).ne'
  have hL24 : (g 24).toNat < c.ups.length := by rw [hlen, hlog]; omega
  have hb280 : ¬ (!(CmpOp.apply .ult .W64 (g1 24) ((c12.envAt k g1 st.data).load 1 280 8))) = true := fun hb ↦ by
    rw [l280, ult_toNat, e 24 (by decide) (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show c.ups.length < 2 ^ 64 by rw [hlen, hlog]; omega)] at hb
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
    omega
  have hb280' : ¬ CmpOp.apply .ult .W64 (g1 24) ((c12.envAt k g1 st.data).load 1 280 8) = false := fun hb ↦
    hb280 (by rw [hb]; rfl)
  have hin := hp.cut_in2 hA1 rfl (by decide)
  refine At2.walkR hlift hk hA1 hin (cuts := cuts) (jt := jumpTable code) w12 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (wSym.eval (c12.envAt k g1 st.data)) (wSym.eval (c12.envAt k g1 st.data))) (BitVec.ofNat 64 0) = true
        from hc.1) (by simpa [eq_toNat, BinOp.apply, low_W64, ext_W64] using hw0),
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `divl`: `x < 2^32`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 107) at hpc
    subst hpc
    have hc32 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .shr .W64 (g1 22) (g1 23))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc.1
    rw [hxv, eq_toNat, shr_toNat _ (by decide)] at hc32
    have h32 : x < 2 ^ 32 := by
      simp [Nat.shiftRight_eq_div_pow] at hc32
      omega
    obtain ⟨r1, r2, r3⟩ := w12_regs32
    have hrax : d.regs.get64 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) := by
      rw [hm.regs .rax _ r1]; simp only [Sym.eval]; rw [← hxv]; rfl
    have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ r2
    have hrsi : d.regs.get64 .rsi = BitVec.ofNat 64 u := (hm.regs .rsi _ r3).trans hunit
    obtain ⟨hq, hr⟩ := div32_apply x u h32 (by omega)
    refine Eventually.thenR hlift (step_divAcc (Or.inl rfl) (r := .rsi) (i := 40) (j := 41)
      (placed_infix hk code107) hm
      (by rw [hrdx]; rfl) (by rw [hrsi]; exact low32_ne (by omega) hu0)
      (by show g1 40 = _; rw [hrax, hrsi, hq]; exact e40) (by show g1 41 = _; rw [hrax, hrsi, hr]; exact e41))
      fun s' ⟨hps, hms⟩ => ?_
    refine walk_thenR hlift hk wD32 hA1.wf ⟨trivial, trivial, trivial⟩ (hin.rd _ _) (hin.wr _ _) (by rw [hps]) hms
      ⟨fun s'' ⟨_, hc'', _⟩ => absurd hc''.1 hb280,
        fun s'' ⟨hm', hc', hpc'⟩ => hnext hm' hpc' eD32_ok eD32_ww ?_, trivial⟩
    have hb : (!(CmpOp.apply .ult .W64 (g1 24) ((c12.envAt k g1 st.data).load 1 280 8))) = false := hc'.1
    rw [l280, ult_toNat, e 24 (by decide) (by decide), BitVec.toNat_ofNat] at hb
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hb
    omega
  · -- `div`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 98) at hpc
    subst hpc
    obtain ⟨r1, r2, r3⟩ := w12_regs64
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 x := (hm.regs .rax _ r1).trans hxv
    have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ r2
    have hrsi : d.regs.get64 .rsi = BitVec.ofNat 64 u := (hm.regs .rsi _ r3).trans hunit
    obtain ⟨hq, hr⟩ := div64_apply x u hx (by omega)
    refine Eventually.thenR hlift (step_divAcc (Or.inr rfl) (r := .rsi) (i := 40) (j := 41)
      (placed_infix hk code98) hm
      (by rw [hrdx]; rfl) (by rw [hrsi]; exact ofNat_ne (by omega) hu0)
      (by show g1 40 = _; rw [hrax, hrsi, hq]; exact e40) (by show g1 41 = _; rw [hrax, hrsi, hr]; exact e41))
      fun s' ⟨hps, hms⟩ => ?_
    refine walk_thenR hlift hk wD64 hA1.wf ⟨trivial, trivial, trivial⟩ (hin.rd _ _) (hin.wr _ _) (by rw [hps]) hms
      ⟨fun s'' ⟨hm', hc', hpc'⟩ => hnext hm' hpc' eD64_ok eD64_ww ?_,
        fun s'' ⟨_, hc'', _⟩ => absurd hc''.1 hb280',
        trivial⟩
    have hb : CmpOp.apply .ult .W64 (g1 24) ((c12.envAt k g1 st.data).load 1 280 8) = true := hc'.1
    rw [l280, ult_toNat, e 24 (by decide) (by decide), BitVec.toNat_ofNat] at hb
    simp only [decide_eq_true_eq] at hb
    omega

/-- **After the climb** (`c12_stepR`). -/
theorem c12_step (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx c12 c.P12 g st) :
    Eventually (step1 Host.exe) (fun s =>
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c15 c.P15 g' s ∧ Keep g g') st :=
  c12_stepR lift_step1 hk hp hA

end

end

end ProverAsm.Commit.X64.Complete
