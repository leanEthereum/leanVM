module

public import ProverAsm.Commit.X64.Complete.Step8
public import ProverAsm.Commit.X64.Complete.W15
public import ProverAsm.Commit.X64.Absorb.Div

/-!
# `MerkleBuilder::complete`: the unit's counter

`c15_step`: after the division, the unit's index against the level's counters' count (its panic past it
unreachable: `first >> H` lies in level `level + H`), then the level's counters' box and `n >> H`, to the
`lock xadd` (`cX`) with the unit's counter (region 3, born). A counter's facts (`ctr_facts`): its address,
apart from the stack, the builder and the counters' outer box.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderComplete
open ProverAsm.Commit.X64.Absorb (mul_apply_toNat)
open ProverAsm.Bus.X64.Coarsen (load_usize df_leaf)
open ProverAsm.Bus.X64 (bytes_of_usizeAt)

set_option Elab.async false

@[expose] public section

/-- A counter's byte is a byte of the builder's buffers. -/
theorem Call.ctr_X {c : Call} {a : BitVec 64} (h : c.Ctr a) : c.X a := by
  obtain ⟨j, hj, hin⟩ := h
  have hm : (c.ups.getD j 0, 8 * unitCount c.st j) ∈ (builderRegions c.p c.np c.up c.ups none c.st).tail := by
    simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  exact ⟨_, hm, hin⟩

section
variable [Kraken.Labels] {c : Call}

namespace PreC

variable (hp : PreC c)
include hp

/-- **Unit `u`'s counter at level `L`**: its address, not wrapping, apart from the stack, the builder and
the counters' outer box. -/
theorem ctr_facts {L u : Nat} (hL : L < c.ups.length) (hu : u < unitCount c.st L) :
    (off (c.ups.getD L 0) (8 * u)).toNat = (c.ups.getD L 0).toNat + 8 * u ∧
      NoWrap (off (c.ups.getD L 0) (8 * u)) 8 ∧
      Apart (off (c.ups.getD L 0) (8 * u)) 8 (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) ∧
      Apart (off (c.ups.getD L 0) (8 * u)) 8 c.p builderBytes ∧
      Apart (off (c.ups.getD L 0) (8 * u)) 8 c.up (16 * c.ups.length) ∧
      (c.ups.getD L 0).toNat + 8 * unitCount c.st L ≤ 2 ^ 64 := by
  have hr : (c.ups.getD L 0, 8 * unitCount c.st L) ∈ c.rest :=
    List.mem_append_left _ (List.mem_map.mpr ⟨L, List.mem_range.mpr hL, rfl⟩)
  have hrs : (c.ups.getD L 0, 8 * unitCount c.st L) ∈ c.rs := by
    rw [Call.rs_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  obtain ⟨hnw, hap⟩ := hp.offRs _ hrs
  obtain ⟨hpb, -, hupb, -⟩ := hp.pw'
  have hp1 := Apart.symm (hpb _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  have hu1 := Apart.symm (hupb _ hr)
  dsimp only at hap hp1 hu1
  have hnw' : (c.ups.getD L 0).toNat + 8 * unitCount c.st L ≤ 2 ^ 64 := hnw
  have ht : (off (c.ups.getD L 0) (8 * u)).toNat = (c.ups.getD L 0).toNat + 8 * u :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨ht, by unfold NoWrap; omega, ?_, ?_, ?_, hnw'⟩
  · exact Apart.sub hap (by rw [ht]; omega) (by rw [ht]; omega)
  · exact Apart.sub hp1 (by rw [ht]; omega) (by rw [ht]; omega)
  · exact Apart.sub hu1 (by rw [ht]; omega) (by rw [ht]; omega)

/-- A byte of unit `u`'s counter at level `L` is a counter's byte. -/
theorem ctr_in {L u : Nat} (hL : L < c.ups.length) (hu : u < unitCount c.st L) {a : BitVec 64}
    (ha : InRange (off (c.ups.getD L 0) (8 * u)) 8 a) : c.Ctr a := by
  obtain ⟨ht, hnw, -, -, -, hbox⟩ := hp.ctr_facts hL hu
  refine ⟨L, hL, ?_⟩
  rw [inRange_iff hnw, ht] at ha
  rw [inRange_iff hbox]
  omega

end PreC

end

section
variable [Host] {k : Nat} {c : Call}

/-- **After the division**: the unit's index in bounds, to the `lock xadd` (the panic past it unreachable);
under any step relation that takes the steps within `complete`'s accesses. -/
theorem c15_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c15 c.P15 g st) :
    Eventually tr (fun s =>
      ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧ Keep g g') st := by
  obtain ⟨⟨hdf, h42, fuel, stc, hG, h23, h24, -, hM, hF⟩, h31, h32, h33, h40, h41, h34, h35, h36⟩ := hA.p
  obtain ⟨h, hN, hh, -, -⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  obtain ⟨hL, -, -, -, hHle⟩ := hp.group_bounds hG
  rw [hlog] at hL hHle
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, hups, -⟩ := hp.b
  have hL' : (g 24).toNat < c.ups.length := by rw [hlen, hlog]; omega
  have h23lt : (g 23).toNat < 64 := by omega
  have hst := hM.1
  have hr2 : (c15.envAt k g st.data).regions[2]? = some (g 36, 16) := by
    show (c15.regions g)[2]? = _
    rw [Cut.regions_get]; rfl
  have hupr : (c.up, 16 * c.ups.length) ∈ c.rs := by rw [Call.rs_eq]; simp
  have unw : c.up.toNat + 16 * c.ups.length ≤ 2 ^ 64 := (hp.offRs _ hupr).1
  -- the level's entry of the counters' outer box: its counters' box and count, as at the entry
  have hkeep : ∀ o i, o + i < 16 → st.data.dmem.get? (g 36 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (g 36 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i hoi => by
    rw [h36, addr_add, addr_add]
    exact hp.ro_kept hN hst hF (.inr (.inl (by
      rw [← addr_add]; exact inRange_off c.up (by omega))))
  have hget : (c.ups.getD (g 24).toNat 0) = c.ups[(g 24).toNat] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL', Option.getD_some]
  obtain ⟨hu0, hu8, -⟩ := hups _ hL'
  have l28 : (c15.envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 (unitCount c.st (g 24).toNat) :=
    load_usize hr2 (ProverAsm.Bus.X64.UsizeAt.of_eq (d := c.m0.dmem)
      (by rw [h36, addr_add]; exact hu8) fun i hi => hkeep 8 i (by omega))
  have l20 : (c15.envAt k g st.data).load 2 0 8 = c.ups.getD (g 24).toNat 0 := by
    have hu0' : UsizeAt c.m0.dmem (g 36 + BitVec.ofNat 64 0) (c.ups.getD (g 24).toNat 0).toNat := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h36, hget]; exact hu0
    rw [load_usize hr2 (ProverAsm.Bus.X64.UsizeAt.of_eq hu0' fun i hi => hkeep 0 i (by omega))]
    exact BitVec.eq_of_toNat_eq (by simp)
  -- the cut's regions: the frame, the builder and the level's entry of the counters' outer box (read only)
  have hin : c15.In (completeRd c) (completeWr c) g := hp.cut_in hA (ex := [(36, 16)]) rfl (by decide)
    fun r b n hb i hi => by
      match r, hb with
      | 0, hb =>
        simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨.inr (.inr (.inl ?_)), fun h => (h (by decide)).elim⟩
        rw [h36]
        exact inRange_off c.up (by omega)
      | _ + 1, hb => simp at hb
  -- the unit's index is in bounds: `first >> H` lies in level `level + H`
  have hidx0 : (g 40).toNat < unitCount c.st (g 24).toNat := by
    obtain ⟨-, -, hn0, -, -⟩ := hp.group_bounds hG
    obtain ⟨-, -, -, -, -, -, hin, -⟩ := id hG
    have hL24 : (g 24).toNat ≤ h := by omega
    have hF : (g 22).toNat < 2 ^ (h - (g 21).toNat) := by
      rw [shiftRight_two_pow hN hL] at hin; omega
    have hx : (g 22).toNat >>> (g 23).toNat < 2 ^ (h - (g 24).toNat) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show h - (g 24).toNat + (g 23).toNat = h - (g 21).toNat by omega]
      exact hF
    show (g 40).toNat < (c.N >>> (g 24).toNat + unitNodes - 1) / unitNodes
    rw [h40, h33, h31, shiftRight_two_pow hN hL24]
    generalize (g 22).toNat >>> (g 23).toNat = x at hx
    have hw := Nat.two_pow_pos (h - (g 24).toNat)
    generalize 2 ^ (h - (g 24).toNat) = w at hx hw
    simp only [unitNodes]
    rcases Nat.le_total w (2 ^ 10) with hle | hle
    · rw [Nat.min_eq_right hle, Nat.div_eq_of_lt hx]; omega
    · rw [Nat.min_eq_left hle]; omega
  refine At2.walkR hlift hk hA hin (cuts := cuts) (jt := jumpTable code) w15 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => absurd (show (!(CmpOp.apply .ult .W64 (g 40) ((c15.envAt k g st.data).load 2 8 8))) = true
        from hc.1) (by rw [l28, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu8.1]; simpa using hidx0),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hb : (!(CmpOp.apply .ult .W64 (g 40) ((c15.envAt k g st.data).load 2 8 8))) = false := hc.1
  rw [l28, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu8.1] at hb
  have hidx : (g 40).toNat < unitCount c.st (g 24).toNat := by simpa using hb
  obtain ⟨ht3, hnw3, hapS, hapP, hapU, -⟩ := hp.ctr_facts hL' hidx
  have h8 : 8 * (g 40).toNat < 2 ^ 64 := by unfold NoWrap at hnw3; omega
  have hs := hp.frame_leaf hA rfl hm e15_ww
  have hM' := hp.mem_tr hN hM hs
  have g39 : gOf σ15 (c15.envAt k g st.data) 39 = off (c.ups.getD (g 24).toNat 0) (8 * (g 40).toNat) := by
    show BinOp.apply .add .W64 ((c15.envAt k g st.data).load 2 0 8)
      (BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 8)) = _
    have hmul : BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * (g 40).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [mul_apply_toNat (by simp only [BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [l20, hmul]
    simp [BinOp.apply]
  have hfr : Fresh2 c.m0 s.data c.Out cX (gOf σ15 (c15.envAt k g st.data)) 3 := by
    refine fresh2_new (p := 3) rfl (by decide) (b := gOf σ15 (c15.envAt k g st.data) 39) (n := 8)
      (by rw [Cut.regions_get]; rfl) (fun i hi => ?_) (by rw [g39]; exact hnw3)
      (fun r2 b2 n2 hne hr2' _ => ?_) (fun i hi => .inl (.inr ?_))
    · rw [g39, bytes_of_usizeAt (hM'.2.2 _ hL' _ hidx) i hi]; rfl
    · rw [Cut.regions_get] at hr2'
      rw [g39]
      rcases r2 with _ | _ | _ | r2
      · simp only [cX, rs2, List.cons_append, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hr2'
        obtain ⟨rfl, rfl⟩ := hr2'
        have h17 : gOf σ15 (c15.envAt k g st.data) 17 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
          hA.fixed.base_eq
        obtain ⟨hs1, hs2, -⟩ := hp.stackOk
        have := hp.stack
        have hf : fsz = 112 := rfl
        have e1 := toNat_sub_ofNat (x := rspOf c.m0) hs1
        have e2 := toNat_sub_ofNat (x := rspOf c.m0) (n := fsz) (by omega)
        rw [h17]
        exact (Apart.sub hapS.symm (by omega) (by omega)).symm
      · simp only [cX, rs2, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr2'
        obtain ⟨rfl, rfl⟩ := hr2'
        rw [show gOf σ15 (c15.envAt k g st.data) 5 = c.p from hA.fixed.regs .rdi]
        exact hapP
      · simp only [cX, rs2, List.cons_append, List.getElem?_cons_succ] at hr2'
        obtain ⟨rfl, rfl⟩ := hr2'
        rw [show gOf σ15 (c15.envAt k g st.data) 36 = g 36 from rfl, h36]
        have : (off c.up (16 * (g 24).toNat)).toNat = c.up.toNat + 16 * (g 24).toNat :=
          toNat_add_ofNat _ _ (by omega)
        exact (Apart.sub hapU.symm (by omega) (by omega)).symm
      · rcases r2 with _ | r2
        · exact absurd rfl hne
        · simp [cX, rs2] at hr2'
    · rw [g39]; exact Call.ctr_X (Call.ctr_byte hL' hidx hi)
  refine .done _ ⟨_, hA.nextF (B := cX) hm hpc (k0 := 18) (σ := σ15) (p := 3) (lim := limF) e15_ok hfr
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e15_cov h)) .inr) ?_,
    rfl, rfl, rfl, rfl⟩
  · have hb3 : (cX.envAt k (gOf σ15 (c15.envAt k g st.data)) s.data).base 3 =
        gOf σ15 (c15.envAt k g st.data) 39 := Env.base_eq rfl
    simp only [cX, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · refine ⟨⟨⟨(df_leaf hm).trans hdf, h42, fuel, stc, hG, h23, h24, Nat.le_refl _, hM', PreC.fr_tr hF hs⟩,
      h31, h32, h33, h40, h41, h34, h35, h36⟩, l20, ?_, hidx, g39⟩
    show (BinOp.apply .shr .W64 (g 20) (g 23)).toNat = _
    exact shr_toNat _ h23lt

/-- **After the division** (`c15_stepR`). -/
theorem c15_step (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx c15 c.P15 g st) :
    Eventually (step1 Host.exe) (fun s =>
      ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s ∧ Keep g g') st :=
  c15_stepR lift_step1 hk hp hA

end

end

end ProverAsm.Commit.X64.Complete
