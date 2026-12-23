module

public import ProverAsm.Commit.X64.Complete.Step15
public import ProverAsm.Commit.X64.Complete.Step10
public import ProverAsm.Commit.X64.Complete.WX

/-!
# `MerkleBuilder::complete`: the unit's arrival

`cX_xadd`: the `lock xadd`, one machine step to `cXa`, adds `n >> H` to the unit's counter (`xadd_mem`: memory
holds the model's state with the counter updated, `PA`). `cXa_step`: then, not the unit's last arrival, the
return (`Done`, the contract's return);
else the unit's own climb, with one fuel less (`c8`, `rnd` down), or, the unit the whole level, the whole
level's climb (`c2`). The model's step is `complete_succ_ne` and `completeOk_succ_ne`; the unit's group is
aligned and inside its level (`unit_facts`).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderComplete
open ProverAsm.Bus.X64.Coarsen (load_usize df_leaf)
open ProverAsm.Bus.X64 (usizeAt_of_bytes word_at)

set_option Elab.async false

@[expose] public section

/-! ## The arithmetic -/

/-- A group of no height has fewer than eight nodes. -/
theorem lt8_of_climbHeight {n : Nat} (h : climbHeight 4 n = 0) : n < 8 := by
  unfold climbHeight at h
  have := Nat.lt_log2_self (n := max (n / 4) 1)
  rw [h] at this
  omega

/-- **The unit's group**: the unit `min(1024, 2^w)` is a power of two, and the unit's group of a node
`x < 2^w` is aligned and inside the level. -/
theorem unit_facts {x w : Nat} (hx : x < 2 ^ w) :
    (∃ k, min unitNodes (2 ^ w) = 2 ^ k) ∧ (x - x % min unitNodes (2 ^ w)) % min unitNodes (2 ^ w) = 0 ∧
      x - x % min unitNodes (2 ^ w) + min unitNodes (2 ^ w) ≤ 2 ^ w := by
  have hu : min unitNodes (2 ^ w) = 2 ^ min 10 w := by
    rcases Nat.le_total 10 w with h | h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h)]
  rw [hu]
  have hd : 2 ^ min 10 w ∣ 2 ^ w := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  have hp : 0 < 2 ^ min 10 w := Nat.two_pow_pos _
  have e : x - x % 2 ^ min 10 w = 2 ^ min 10 w * (x / 2 ^ min 10 w) := by
    have := Nat.div_add_mod x (2 ^ min 10 w); omega
  refine ⟨⟨_, rfl⟩, by rw [e]; exact Nat.mul_mod_right _ _, ?_⟩
  have hq := Nat.div_lt_div_of_lt_of_dvd hd hx
  have hw := Nat.mul_div_cancel' hd
  rw [e, ← Nat.mul_succ]
  calc 2 ^ min 10 w * (x / 2 ^ min 10 w).succ ≤ 2 ^ min 10 w * (2 ^ w / 2 ^ min 10 w) :=
        Nat.mul_le_mul_left _ hq
    _ = 2 ^ w := hw

namespace Call

variable (c : Call)

/-- `complete`'s return: the contract's post. -/
def Done (s : MachineState) : Prop :=
  s.pc = retOf c.m0 ∧ rspOf s.data = rspOf c.m0 + 8#64 ∧
    CompletePost c.S 4 c.st c.np c.up c.ups c.fp c.level c.first c.n c.m0 s.data ∧
    c.Mem c.target s.data ∧ c.Fr c.target s.data

/-- The builders after the arrival at `cX` with ghosts `g`, from a builder the call pins. -/
def arrivePin (g : Nat → BitVec 64) (s : Builder) : Prop :=
  ∃ s0, c.pin s0 ∧ s = arriveSt s0 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat (g 24).toNat (g 40).toNat
    (g 38).toNat

/-- The rounds left: two per level to the root, one more for a group under eight nodes. -/
def rnd (g : Nat → BitVec 64) : Nat :=
  2 * (Nat.log2 c.N - (g 21).toNat) + if (g 20).toNat < 8 then 1 else 0

end Call

section
variable [Host] {k : Nat} {c : Call}

namespace PreC

variable (hp : PreC c)
include hp

/-- Two levels' counters' boxes are apart. -/
theorem boxes_apart {j L : Nat} (hj : j < c.ups.length) (hL : L < c.ups.length) (hne : j ≠ L) :
    Apart (c.ups.getD j 0) (8 * unitCount c.st j) (c.ups.getD L 0) (8 * unitCount c.st L) := by
  have hpa := (List.pairwise_append.mp hp.pw'.2.2.2).1
  rw [List.pairwise_map, List.pairwise_iff_getElem] at hpa
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hpa j L (by simpa using hj) (by simpa using hL) hlt
    simp only [List.getElem_range] at this
    exact this
  · have := Apart.symm (hpa L j (by simpa using hL) (by simpa using hj) hlt)
    simp only [List.getElem_range] at this
    exact this

/-- **The `lock xadd` in memory**: unit `u`'s counter at level `L` now `v`, memory changed only there and
on the stack, holds the model's state with that counter `v`. -/
theorem xadd_mem {h : Nat} (hN : c.N = 2 ^ h) {stc : Builder} {d d' : MachineData} (hM : c.Mem stc d)
    (hF : c.Fr stc d) {L u v : Nat} (hL : L < c.ups.length) (hu : u < unitCount c.st L) (hv : v < 2 ^ 64)
    (hb : ∀ t < 8, d'.dmem.get? (off (c.ups.getD L 0) (8 * u) + BitVec.ofNat 64 t) =
      some (byteOf (BitVec.ofNat 64 v) t))
    (hs : ∀ a, ¬scratch c.m0 c.S a → ¬InRange (off (c.ups.getD L 0) (8 * u)) 8 a →
      d'.dmem.get? a = d.dmem.get? a) :
    c.Mem { stc with units := fun l w => if l = L ∧ w = u then v else stc.units l w } d' ∧
      c.Fr { stc with units := fun l w => if l = L ∧ w = u then v else stc.units l w } d' := by
  obtain ⟨⟨nd, us, rfl⟩, hNA, hUA⟩ := hM
  obtain ⟨ht, hnw, -, -, -, -⟩ := hp.ctr_facts hL hu
  have hnw' : (off (c.ups.getD L 0) (8 * u)).toNat + 8 ≤ 2 ^ 64 := hnw
  have hR : ∀ a, (¬scratch c.m0 c.S a ∧ ¬InRange (off (c.ups.getD L 0) (8 * u)) 8 a) →
      d'.dmem.get? a = d.dmem.get? a := fun a h => hs a h.1 h.2
  refine ⟨⟨⟨nd, _, rfl⟩, fun j i w hc hj hi hw => ?_, fun j hj w hw => ?_⟩, fun a ha => ?_⟩
  · refine bytes_tr hR (hNA j i w hc hj hi hw) fun t ht' => ?_
    have hnp := hp.slot_in hN ⟨nd, us, rfl⟩ (x := c.nodeAddr j i + BitVec.ofNat 64 t)
      ⟨j, i, hc, hj, hi, by rw [hw]; rfl,
        inRange_add _ (by rwa [ProverAsm.Commit.X64.Finish.length_digestBytes] at ht')⟩
    exact ⟨hp.nps _ hnp, fun h' => (hp.ctr _ (hp.ctr_in hL hu h')).2 hnp⟩
  · by_cases hq : j = L ∧ w = u
    · obtain ⟨rfl, rfl⟩ := hq
      show UsizeAt _ _ (if j = j ∧ w = w then v else us j w)
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h]
      have := usizeAt_of_bytes hb
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    · show UsizeAt _ _ (if j = L ∧ w = u then v else us j w)
      rw [ite_eq_right_iff.mpr fun h => absurd h hq]
      refine usize_tr hR (hUA j hj w hw) fun t ht' => ⟨hp.ctr_off (Call.ctr_byte hj hw ht'), fun h' => ?_⟩
      obtain ⟨ht2, hnw2, -, -, -, hbox2⟩ := hp.ctr_facts hj hw
      unfold NoWrap at hnw2
      have e := toNat_add_ofNat (off (c.ups.getD j 0) (8 * w)) t (by omega)
      rw [inRange_iff hnw', e, ht2, ht] at h'
      by_cases hjL : j = L
      · subst hjL
        have : w ≠ u := fun e => hq ⟨rfl, e⟩
        omega
      · have hap := hp.boxes_apart hj hL hjL
        unfold Apart at hap
        omega
  · by_cases hc : InRange (off (c.ups.getD L 0) (8 * u)) 8 a
    · exact absurd (.inr (.inr (hp.ctr_in hL hu hc))) ha
    · rw [hs a (fun h => ha (.inl h)) hc]
      exact hF a fun h => ha h

/-- **The contract's return**, from memory holding the model's result. -/
theorem done {stc : Builder} {s : MachineState} (hM : c.Mem stc s.data) (hF : c.Fr stc s.data)
    (ht : stc = c.target) (hpc : s.pc = retOf c.m0) (hrsp : rspOf s.data = rspOf c.m0 + 8#64)
    (hsv : Saved c.m0 s.data) (hdf : s.data.df = false) : c.Done s := by
  obtain ⟨h, hN, -, -, -⟩ := hp.shape
  subst ht
  exact ⟨hpc, hrsp, ⟨hp.builderAt_of hN hM hF hsv.2, hdf, PreC.frame_of hM.1 hF, hsv⟩, hM, hF⟩

end PreC

/-- **A leaf of the arrival's walk** changes memory only on the stack and in the unit's counter. -/
theorem PreC.frame_leafX (hp : PreC c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx cX P g st) {Sy : SState} {d' : MachineData}
    (hm : Match (cX.envAt k g st.data) Sy d') (hw : writesWithin Sy limX = true) (a : BitVec 64)
    (ha : ¬scratch c.m0 c.S a) (hc : ¬InRange (g 39) 8 a) : d'.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  simp only [limX, limF, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  have hb' : (cX.regions g)[q.1]? = some (b, sz) := hb
  rw [Cut.regions_get] at hb'
  rcases hq with rfl | rfl
  · simp only [cX, rs2, List.cons_append, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
      rw [← hA.fixed.base, BitVec.add_sub_cancel]
    obtain ⟨hS0, hS1⟩ := hp.stack_facts
    have := hp.stack
    rw [h17, toNat_sub_ofNat (by omega)] at h1 h2
    apply ha
    unfold scratch
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    simp only at h1 h2
    omega
  · simp [cX, rs2] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hnw := hA.wf.noWrap 3 (g 39) 8 hb
    apply hc
    rw [inRange_iff hnw]
    simp only at h1 h2
    omega

omit [Host] in
/-- A call's precondition does not read its pin. -/
theorem PreC.repin [Kraken.Labels] (hp : PreC c) (q : Builder → Prop) : PreC { c with pin := q } :=
  ⟨hp.stackOk, hp.df, hp.b, hp.pmap, hp.nodesBound, hp.offRs, hp.pw, hp.tables, hp.apartTables, hp.got,
    hp.stack⟩

/-- **A round lowers the rounds left**: at the `lock xadd`, two per level from `level + h` to the root are fewer
than the group's rounds (`rnd`). -/
theorem PreC.rnd_xadd (hp : PreC c) {g : Nat → BitVec 64} {d : MachineData} (h : c.PX g d) :
    2 * (Nat.log2 c.N - (g 24).toNat) < c.rnd g := by
  obtain ⟨⟨⟨-, -, fuel, stc, hG, h23, h24, -⟩, -⟩, -⟩ := h
  obtain ⟨-, -, -, -, hHle⟩ := hp.group_bounds hG
  show _ < 2 * (Nat.log2 c.N - (g 21).toNat) + if (g 20).toNat < 8 then 1 else 0
  rcases Nat.eq_zero_or_pos (g 23).toNat with h0 | h0
  · rw [ite_eq_left (lt8_of_climbHeight (h23 ▸ h0))]; omega
  · split <;> omega

/-- **The `lock xadd`, one machine step**: it adds `n >> H` to the unit's counter (`xadd_mem`: memory holds the
model's state with the arrival), R9 the counter's old value (ghost 44), the other ghosts kept; the model's step
(`complete_succ_ne`, `completeOk_succ_ne`) gives `PA`, the call pinned to the builders the arrival leaves
(`Call.arrivePin`). -/
theorem cX_xadd (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx cX c.PX g st) :
    step1 Host.exe st (fun s => ∃ g', At2 k c.m0 fsz c.Out c.Hx cXa ({ c with pin := c.arrivePin g } : Call).PA g' s ∧
      ∀ j, j ≠ 44 → g' j = g j) := by
  obtain ⟨⟨⟨hdf, h42, fuel, stc, hG, h23, h24, -, hM, hF⟩, h31, h32, h33, h40, h41, h34, h35, h36⟩, h37, h38,
    hidx, h39⟩ := hA.p
  obtain ⟨h, hN, hh, -, hl4⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  obtain ⟨hL, -, hn0, -, hHle⟩ := hp.group_bounds hG
  rw [hlog] at hL hHle
  obtain ⟨hres, hok, hfuel, hcut, -, -, hin, hne, hpin⟩ := hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := hp.b
  have hL' : (g 24).toNat < c.ups.length := by rw [hlen, hlog]; omega
  have hst1 := hM.1
  -- the climbed state's leaf count, `stc`'s
  have hN1 : (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat).numLeaves = c.N := by
    obtain ⟨nd, us, he⟩ := hst1; rw [he]
  have hshape : stc.numLeaves = c.N ∧ stc.lanes = 4 := by
    obtain ⟨nd, us, he⟩ := hst1
    rw [climb_with] at he
    have e1 := congrArg Builder.numLeaves he
    have e2 := congrArg Builder.lanes he
    simp only at e1 e2
    exact ⟨e1, e2.trans hl4⟩
  -- the model's step
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by unfold Fuel at hfuel; omega⟩
  have hw : (g 20).toNat ≠ stc.width (g 21).toNat := by
    show _ ≠ stc.numLeaves >>> _
    rw [hshape.1]; exact hne
  have hwid : ∀ j, (stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat).width j =
      c.N >>> j := fun j => by show _ >>> j = _; rw [hN1]
  rw [complete_succ_ne hw] at hres
  rw [completeOk_succ_ne hw] at hok
  simp only [hshape.2] at hres hok
  rw [← h23, ← h24, hwid, ← h31, ← h33, ← h40, ← h38, ← h41] at hres hok
  obtain ⟨-, hok⟩ := hok
  have hpin' : ∀ st1 cnt, stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat = st1 →
      st1.units (g 24).toNat (g 40).toNat + (g 38).toNat = cnt →
      c.arrivePin g { st1 with
        units := fun l w => if l = (g 24).toNat ∧ w = (g 40).toNat then cnt else st1.units l w } := by
    intro st1 cnt h1 h2
    subst h1 h2
    exact ⟨stc, hpin, rfl⟩
  generalize hst1e : stc.climb keccakF1600 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat = st1 at hres hok hM hF hN1 hst1 hpin'
  have hpin1 := hpin' st1 _ rfl rfl
  -- the counter in memory
  have hr3 : (cX.envAt k g st.data).regions[3]? = some (g 39, 8) := by
    show (cX.regions g)[3]? = _
    rw [Cut.regions_get]; rfl
  have hU := hM.2.2 _ hL' _ hidx
  have hU64 : st1.units (g 24).toNat (g 40).toNat < 2 ^ 64 := hU.1
  have l3 : (cX.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 (st1.units (g 24).toNat (g 40).toNat) := by
    refine load_usize hr3 ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h39]
    exact hU
  obtain ⟨hok1, hok⟩ := hok
  generalize hcd : st1.units (g 24).toNat (g 40).toNat + (g 38).toNat = cnt at hres hok hok1 hpin1
  have hxv : xaddV.eval (cX.envAt k g st.data) = BitVec.ofNat 64 cnt := by
    show BinOp.apply .add .W64 ((cX.envAt k g st.data).load 3 0 8) (g 38) = _
    apply BitVec.eq_of_toNat_eq
    rw [l3, add_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hU64]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hU64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok1, ← hcd]
  have h44 : ((cX.envAt k g st.data).load 3 0 8).toNat + (g 38).toNat = cnt := by
    rw [l3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hU64, hcd]
  -- the group's numbers
  have hF0 : (g 22).toNat < 2 ^ (h - (g 21).toNat) := by
    rw [shiftRight_two_pow hN hL] at hin; omega
  have hx : (g 33).toNat < 2 ^ (h - (g 24).toNat) := by
    rw [h33, Nat.shiftRight_eq_div_pow, show h - (g 24).toNat = h - (g 21).toNat - (g 23).toNat by omega,
      ← Nat.pow_div (by omega) (by decide)]
    exact Nat.div_lt_div_of_lt_of_dvd (Nat.pow_dvd_pow 2 (by omega)) hF0
  have hW : c.N >>> (g 24).toNat = 2 ^ (h - (g 24).toNat) := shiftRight_two_pow hN (by omega)
  have h31' := h31
  rw [hW] at h31'
  obtain ⟨hpow, haln, hins⟩ := unit_facts hx
  rw [← h31'] at hpow haln hins
  rw [← h41] at haln hins
  -- the step
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp sXa_some
  have hstep := sXa_ok
  rw [hS'] at hstep
  simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hstep
  obtain ⟨⟨hedge, hww⟩, hfw⟩ := hstep
  refine step1_mono (hA.step1_at hk hS') fun s ⟨hm, hpc⟩ => ⟨_, hA.nextF (B := cXa) hm (by rw [hpc]; rfl)
    (k0 := 18) (σ := σXa) (p := 2) (lim := limX) hedge (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (fun a ha => ?_) ?_, fun j hj => ?_⟩
  · -- the step's writes: the frame, or the counter, the builder's
    rcases ha with ha | ha
    · rcases inLim_append.mp ha with ha | ha
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) eXa_cov (inLim_append.mpr (.inl ha)))
      · rcases inLim_append.mp ha with ha | ha
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) eXa_cov (inLim_append.mpr (.inr ha)))
        · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
          rw [List.mem_singleton] at hq
          subst hq
          rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have hnw := hA.wf.noWrap 3 (g 39) 8 hr3
          refine .inr (Call.ctr_X (hp.ctr_in hL' hidx ?_))
          rw [← h39, inRange_iff hnw]
          simp only at h1 h2
          omega
    · exact .inr ha
  · -- `PA`: memory holds the model's state with the arrival
    obtain ⟨hM2, hF2⟩ := hp.xadd_mem hN hM hF hL' hidx hok1 (fun t ht => by
        have := word_at hm hr3 (by decide) hfw t ht
        rwa [hxv, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h39] at this)
      fun a ha hc => hp.frame_leafX hA hm hww a ha (by rwa [h39])
    refine ⟨(df_leaf hm).trans hdf, h42, show c.cut ≤ (g 24).toNat by omega,
      show (g 24).toNat ≤ Nat.log2 c.N by rw [hlog]; omega, h31, h32,
      show (g 33).toNat < c.N >>> (g 24).toNat by rw [hW]; exact hx, h41,
      show ((cX.envAt k g st.data).load 3 0 8).toNat + (g 38).toNat < 2 ^ 64 by rw [h44]; exact hok1,
      _, hpin1, ?_, hM2, hF2, fun hne' => ?_, fun hcu hnw => ?_, fun hcu hwe => ?_⟩
    · -- the unit's count: the counter's old value plus `n >> h`
      show (if (g 24).toNat = (g 24).toNat ∧ (g 33).toNat / (g 31).toNat = (g 40).toNat then cnt
        else st1.units (g 24).toNat ((g 33).toNat / (g 31).toNat)) =
          ((cX.envAt k g st.data).load 3 0 8).toNat + (g 38).toNat
      rw [ite_eq_left ⟨rfl, h40.symm⟩, h44]
    · -- not the unit's last arrival: the call's result
      change ((cX.envAt k g st.data).load 3 0 8).toNat + (g 38).toNat ≠ (g 31).toNat at hne'
      rw [h44] at hne'
      rw [ite_eq_right hne'] at hres
      exact hres
    · -- the unit's climb
      change ((cX.envAt k g st.data).load 3 0 8).toNat + (g 38).toNat = (g 31).toNat at hcu
      change (g 31).toNat ≠ c.N >>> (g 24).toNat at hnw
      rw [h44] at hcu
      rw [ite_eq_left hcu] at hres
      have hu : (g 31).toNat = 1024 := by
        rw [hW] at hnw
        rw [h31'] at hnw ⊢
        simp only [unitNodes] at hnw ⊢
        omega
      refine ⟨f, hres, hok hcu, ?_, show c.cut ≤ (g 24).toNat by omega, hpow, haln,
        show (g 33).toNat - (g 41).toNat + (g 31).toNat ≤ c.N >>> (g 24).toNat by rw [hW]; exact hins, hnw,
        hpin1⟩
      show Fuel (Nat.log2 c.N) (g 24).toNat (g 31).toNat f
      unfold Fuel at hfuel ⊢
      rw [hlog, hu]
      rw [hlog] at hfuel
      rcases Nat.eq_zero_or_pos (g 23).toNat with h0 | h0
      · have := lt8_of_climbHeight (h23 ▸ h0)
        rw [ite_eq_left this] at hfuel
        simp only [show ¬(1024 < 8) by decide, ite_false]
        omega
      · simp only [show ¬(1024 < 8) by decide, ite_false]
        split at hfuel <;> omega
    · -- the whole level
      change ((cX.envAt k g st.data).load 3 0 8).toNat + (g 38).toNat = (g 31).toNat at hcu
      change (g 31).toNat = c.N >>> (g 24).toNat at hwe
      rw [h44] at hcu
      rw [ite_eq_left hcu] at hres
      have hok' := hok hcu
      -- fuel for the whole level's climb: the group was not at the root, or under eight nodes
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := by
        refine ⟨f - 1, ?_⟩
        unfold Fuel at hfuel
        rw [hlog] at hfuel
        by_cases hLh : (g 21).toNat = h
        · have : (g 20).toNat ≤ 1 := by
            rw [shiftRight_two_pow hN hL, hLh, Nat.sub_self, Nat.pow_zero] at hin; omega
          rw [ite_eq_left (by omega)] at hfuel
          omega
        · split at hfuel <;> omega
      have hwe' : (g 31).toNat = 2 ^ (h - (g 24).toNat) := hwe.trans hW
      have hF0' : (g 33).toNat - (g 41).toNat = 0 := by rw [hwe'] at hins; omega
      rw [hF0'] at hres hok'
      have hw2 : (g 31).toNat = Builder.width { st1 with units := fun l w =>
          if l = (g 24).toNat ∧ w = (g 40).toNat then cnt else st1.units l w } (g 24).toNat := by
        show _ = st1.numLeaves >>> _
        rw [hN1]; exact hwe
      rw [complete, ite_eq_left hw2] at hres
      refine ⟨hres, hwe, show c.cut ≤ (g 24).toNat by omega, show (g 24).toNat ≤ Nat.log2 c.N by rw [hlog]; omega,
        fun i hi => ?_, hpin1⟩
      change i < (g 31).toNat at hi
      rw [CompleteOk] at hok'
      exact hok'.1 i (Nat.zero_le _) (by omega)
  · -- the other ghosts kept
    show (sv σXa j).eval (cX.envAt k g st.data) = g j
    simp only [sv, σXa, List.lookup, beq_false_of_ne hj, Option.getD_none]
    rfl

/-- **The unit's arrival, after its `lock xadd`**: not the unit's last arrival, the return; else the unit's own
climb (`c8`, a group of `1024` nodes from `level + h`), or, the unit the whole level, the whole level's climb
(`c2`); under any step relation that takes the steps within `complete`'s accesses. -/
theorem cXa_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx cXa c.PA g st) :
    Eventually tr (fun s => (c.Done s ∧ (g 44).toNat + (g 38).toNat ≠ (g 31).toNat) ∨
      (∃ g', At2 k c.m0 fsz c.Out c.Hx c8 c.P8 g' s ∧ g' 21 = g 24 ∧
        g' 22 = BinOp.apply .sub .W64 (g 33) (g 41) ∧ g' 20 = g 31 ∧ (g 31).toNat = 1024 ∧
        (g 44).toNat + (g 38).toNat = (g 31).toNat) ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c2 c.P2 g' s ∧ g' 21 = g 24 ∧ g' 20 = g 31 ∧
        (g 44).toNat + (g 38).toNat = (g 31).toNat ∧ (g 31).toNat = c.N >>> (g 24).toNat) st := by
  obtain ⟨hdf, h42, hcut, hLle, h31, h32, h33, h41, hcnt64, stc, -, -, hM, hF, hnl, hl, hwl⟩ := hA.p
  obtain ⟨h, hN, hh, -, -⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  rw [hlog] at hLle
  have l256 : (cXa.envAt k g st.data).load 1 256 8 = BitVec.ofNat 64 c.N :=
    hp.load_b rfl (hA.fixed.regs .rdi) hN hM.1 hF (by decide) hp.b.2.2.2.2.2.2.1
  have hcond : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31) =
      decide ((g 44).toNat + (g 38).toNat = (g 31).toNat) := by
    rw [eq_toNat, add_toNat (by omega), Nat.add_comm]
  have hwcond : CmpOp.apply .eq .W64 (g 31) (BinOp.apply .shr .W64 ((cXa.envAt k g st.data).load 1 256 8) (g 32)) =
      decide ((g 31).toNat = c.N >>> (g 24).toNat) := by
    have hNlt : c.N < 2 ^ 64 := by rw [hN]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [eq_toNat, l256, shr_toNat _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt, h32]
  have hW : c.N >>> (g 24).toNat = 2 ^ (h - (g 24).toNat) := shiftRight_two_pow hN hLle
  have hx : (g 33).toNat < 2 ^ (h - (g 24).toNat) := hW ▸ h33
  have h31' := h31
  rw [hW] at h31'
  obtain ⟨hpow, haln, hins⟩ := unit_facts hx
  rw [← h31'] at hpow haln hins
  rw [← h41] at haln hins
  have h41le : (g 41).toNat ≤ (g 33).toNat := by rw [h41]; exact Nat.mod_le _ _
  have hsub : (BinOp.apply .sub .W64 (g 33) (g 41)).toNat = (g 33).toNat - (g 41).toNat := sub_toNat h41le
  refine At2.walkR hlift hk hA (hp.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) wXa
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- not the unit's last arrival: the return
    have hc1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = true := hc.1
    rw [hcond] at hc1
    have hne : (g 44).toNat + (g 38).toNat ≠ (g 31).toNat := by simpa using hc1
    have hres := hnl hne
    have hs := hp.frame_leaf hA rfl hm wXa_ww.1
    obtain ⟨hpc', hrsp, hsv, -⟩ := At2.exit hA hm hpc eXa_exit
    exact .done _ (.inl ⟨hp.done (hp.mem_tr hN hM hs) (PreC.fr_tr hF hs) hres hpc' hrsp hsv
      ((df_leaf hm).trans hdf), hne⟩)
  · -- the unit's own climb
    have hc1 : (!(CmpOp.apply .eq .W64 (g 31) (BinOp.apply .shr .W64 ((cXa.envAt k g st.data).load 1 256 8)
        (g 32)))) = true := hc.1
    have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hwcond] at hc1
    rw [hcond] at hc2
    have hnw' : (g 31).toNat ≠ c.N >>> (g 24).toNat := by simpa using hc1
    have hcu : (g 44).toNat + (g 38).toNat = (g 31).toNat := by simpa using hc2
    obtain ⟨fuel, hG⟩ := hl hcu hnw'
    have hu : (g 31).toNat = 1024 := by
      rw [hW] at hnw'
      rw [h31'] at hnw' ⊢
      simp only [unitNodes] at hnw' ⊢
      omega
    have hs := hp.frame_leaf hA rfl hm wXa_ww.2
    refine .done _ (.inr (.inl ⟨_, hA.nextF (B := c8) hm hpc (k0 := 18) (σ := σX8) (p := 2) (lim := limF)
      eX8_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a ha => ha.imp (covered_all (ex := []) (fun _ _ => rfl) eX8_cov) id) ?_, rfl, rfl, rfl, hu, hcu⟩))
    refine ⟨(df_leaf hm).trans hdf, l256, fuel, stc, hp.mem_tr hN hM hs, PreC.fr_tr hF hs, ?_⟩
    show c.Group fuel stc (g 24).toNat (BinOp.apply .sub .W64 (g 33) (g 41)).toNat (g 31).toNat
    rw [hsub]
    exact hG
  · -- the whole level's climb
    have hc1 : (!(CmpOp.apply .eq .W64 (g 31) (BinOp.apply .shr .W64 ((cXa.envAt k g st.data).load 1 256 8)
        (g 32)))) = false := hc.1
    have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hwcond] at hc1
    rw [hcond] at hc2
    have hwe : (g 31).toNat = c.N >>> (g 24).toNat := by simpa using hc1
    have hcu : (g 44).toNat + (g 38).toNat = (g 31).toNat := by simpa using hc2
    have hs := hp.frame_leaf hA rfl hm wXa_ww.2
    refine .done _ (.inr (.inr ⟨_, hA.nextF (B := c2) hm hpc (k0 := 18) (σ := σX2) (p := 2) (lim := limF)
      eX2_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a ha => ha.imp (covered_all (ex := []) (fun _ _ => rfl) eX2_cov) id)
      ⟨(df_leaf hm).trans hdf, l256, stc, hp.mem_tr hN hM hs, PreC.fr_tr hF hs, hwl hcu hwe⟩, rfl, rfl, hcu,
      hwe⟩))

/-- **The unit's arrival, after its `lock xadd`** (`cXa_stepR`). -/
theorem cXa_step (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx cXa c.PA g st) :
    Eventually (step1 Host.exe) (fun s => (c.Done s ∧ (g 44).toNat + (g 38).toNat ≠ (g 31).toNat) ∨
      (∃ g', At2 k c.m0 fsz c.Out c.Hx c8 c.P8 g' s ∧ g' 21 = g 24 ∧
        g' 22 = BinOp.apply .sub .W64 (g 33) (g 41) ∧ g' 20 = g 31 ∧ (g 31).toNat = 1024 ∧
        (g 44).toNat + (g 38).toNat = (g 31).toNat) ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c2 c.P2 g' s ∧ g' 21 = g 24 ∧ g' 20 = g 31 ∧
        (g 44).toNat + (g 38).toNat = (g 31).toNat ∧ (g 31).toNat = c.N >>> (g 24).toNat) st :=
  cXa_stepR lift_step1 hk hp hA

end

end

end ProverAsm.Commit.X64.Complete
