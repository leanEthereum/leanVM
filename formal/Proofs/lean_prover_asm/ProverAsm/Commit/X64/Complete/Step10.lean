module

public import ProverAsm.Commit.X64.Complete.CallPre
public import ProverAsm.Commit.X64.Complete.Step8
public import ProverAsm.Commit.X64.Complete.Climb
public import ProverAsm.Commit.X64.Complete.W10

/-!
# `MerkleBuilder::complete`: a level of the climb

`c10_step`: from the climb's loop head `t` levels up, `hash_many_from_state_uninit` on the `n >> t` nodes
of level `level + t` from `first >> t` (`call_pre`), which leaves the climb one level further in memory
(`climb_mem`, `climb_succ`), at `c10r`. The walks compute a node's slot from `(2N) >> cut` and `2N`
(`slot_eval`); `group_level` is the group's arithmetic at a level of its climb.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderComplete
open ProverAsm.Commit.X64.Finish (shift_pow)
open ProverAsm.Bus.X64.Coarsen (df_leaf)

set_option Elab.async false

@[expose] public section

/-- **A group at a level of its climb**: `2^kk` aligned nodes inside a level of `2^w`, `t < kk` levels up,
are `2^(kk - t)` (even) aligned nodes inside a level of `2^(w - t)`. -/
theorem group_level {F n kk t w : Nat} (hk : n = 2 ^ kk) (haln : F % n = 0) (hin : F + n ≤ 2 ^ w)
    (ht : t < kk) :
    n >>> t = 2 ^ (kk - t) ∧ (n >>> t) % 2 = 0 ∧ (F >>> t) % 2 = 0 ∧ F >>> t + n >>> t ≤ 2 ^ (w - t) ∧
      2 ^ t ∣ F ∧ 2 ^ t ∣ n ∧ (F + n) >>> t = F >>> t + n >>> t := by
  obtain ⟨q, rfl⟩ : n ∣ F := Nat.dvd_of_mod_eq_zero haln
  subst hk
  have e : 2 ^ kk = 2 ^ (kk - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
  have e1 : 2 ^ (kk - t) = 2 * 2 ^ (kk - t - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hkw : kk ≤ w := by
    have : 2 ^ kk ≤ 2 ^ w := by
      calc 2 ^ kk ≤ 2 ^ kk * q + 2 ^ kk := Nat.le_add_left _ _
        _ ≤ 2 ^ w := hin
    exact (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp this
  have ew : 2 ^ w = 2 ^ (w - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
  have hp : 0 < 2 ^ t := Nat.two_pow_pos t
  have hn : 2 ^ kk >>> t = 2 ^ (kk - t) := shift_pow (by omega)
  have hF : (2 ^ kk * q) >>> t = 2 ^ (kk - t) * q := by
    rw [Nat.shiftRight_eq_div_pow, e, Nat.mul_assoc, Nat.mul_comm (2 ^ t), ← Nat.mul_assoc,
      Nat.mul_div_cancel _ hp]
  have hFn : (2 ^ kk * q + 2 ^ kk) >>> t = 2 ^ (kk - t) * q + 2 ^ (kk - t) := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ kk * q + 2 ^ kk = (2 ^ (kk - t) * q + 2 ^ (kk - t)) * 2 ^ t by
      rw [e, Nat.add_mul, Nat.mul_right_comm (2 ^ (kk - t)) (2 ^ t) q], Nat.mul_div_cancel _ hp]
  refine ⟨hn, by rw [hn, e1]; omega, by rw [hF, e1, Nat.mul_assoc]; omega, ?_, ?_, ?_, by rw [hFn, hF, hn]⟩
  · rw [hF, hn]
    refine Nat.le_of_mul_le_mul_right (c := 2 ^ t) ?_ hp
    rw [← ew, Nat.add_mul, Nat.mul_right_comm (2 ^ (kk - t)) q (2 ^ t), ← e]
    exact hin
  · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 ht.le) (Nat.dvd_mul_right _ _)
  · exact Nat.pow_dvd_pow 2 ht.le

section
variable [Kraken.Labels] {c : Call}

/-- **The first slot of level `j`**, as the walks compute it: `np + 32 ((2N >> cut) - (2N >> j))`. -/
theorem base_eval {env : Env} {h : Nat} (hN : c.N = 2 ^ h) (hh : h ≤ 62) (hnb : 32 * c.len < 2 ^ 63)
    (hnw : NoWrap c.np (32 * c.len)) (h43 : env.vars 43 = c.np)
    (h25 : (env.vars 25).toNat = (2 * c.N) >>> c.cut) (h30 : env.vars 30 = BitVec.ofNat 64 (2 * c.N))
    {J : Sym} {j : Nat} (hJ : (J.eval env).toNat = j) (hc : c.cut ≤ j) (hj : j ≤ h) :
    (Sym.bin .add .W64 (.var 43) (.bin .shl .W64 (.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 30) J))
      (.lit 5))).eval env = c.nodeAddr j 0 := by
  have e2 : 2 * c.N = 2 ^ (h + 1) := by rw [hN, Nat.pow_succ]; omega
  have hl := idx_lt_len hN hc hj (i := 0) (Nat.two_pow_pos _)
  have hie := idx_eq (cut := c.cut) hN hc (show j ≤ h + 1 by omega) (i := 0)
  have hD := Call.nodeAddr_toNat (c := c) hN hnw hc hj (i := 0) (Nat.two_pow_pos _)
  have hle : 2 ^ (h + 1 - j) ≤ 2 ^ (h + 1 - c.cut) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2 ^ (h + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs : (BinOp.apply .shr .W64 (env.vars 30) (J.eval env)).toNat = 2 ^ (h + 1 - j) := by
    rw [shr_toNat _ (by omega), h30, hJ, BitVec.toNat_ofNat, e2, Nat.mod_eq_of_lt hlt, shift_pow (by omega)]
  have h25' : (env.vars 25).toNat = 2 ^ (h + 1 - c.cut) := by rw [h25, e2, shift_pow (by omega)]
  have hsub : (BinOp.apply .sub .W64 (env.vars 25) (BinOp.apply .shr .W64 (env.vars 30) (J.eval env))).toNat =
      2 ^ (h + 1 - c.cut) - 2 ^ (h + 1 - j) := by
    rw [sub_toNat (by rw [hs, h25']; exact hle), hs, h25']
  have hl' : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  unfold NoWrap at hnw
  rw [hie] at hl hD
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval]
  rw [h43, add_toNat (by rw [shl5_toNat (by rw [hsub]; omega), hsub]; omega), shl5_toNat (by rw [hsub]; omega),
    hsub, hD]
  rfl

/-- **Node `i` of level `j`'s slot**, as the walks compute it. -/
theorem slot_eval {env : Env} {h : Nat} (hN : c.N = 2 ^ h) (hh : h ≤ 62) (hnb : 32 * c.len < 2 ^ 63)
    (hnw : NoWrap c.np (32 * c.len)) (h43 : env.vars 43 = c.np)
    (h25 : (env.vars 25).toNat = (2 * c.N) >>> c.cut) (h30 : env.vars 30 = BitVec.ofNat 64 (2 * c.N))
    {J I : Sym} {j i : Nat} (hJ : (J.eval env).toNat = j) (hI : (I.eval env).toNat = i) (hc : c.cut ≤ j)
    (hj : j ≤ h) (hi : i < 2 ^ (h - j)) :
    (Sym.bin .add .W64 (.bin .add .W64 (.var 43) (.bin .shl .W64 (.bin .sub .W64 (.var 25)
      (.bin .shr .W64 (.var 30) J)) (.lit 5))) (.bin .shl .W64 I (.lit 5))).eval env = c.nodeAddr j i := by
  have hb := base_eval hN hh hnb hnw h43 h25 h30 hJ hc hj
  have hl := idx_lt_len hN hc hj hi
  have h0 := Call.nodeAddr_toNat (c := c) hN hnw hc hj (i := 0) (Nat.two_pow_pos _)
  have hi' := Call.nodeAddr_toNat (c := c) hN hnw hc hj hi
  have hl' : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  have hidx : ∀ x, idx c.N c.cut j x = flatStart c.N j - flatStart c.N c.cut + x := fun _ => rfl
  rw [hidx] at hl h0 hi'
  unfold NoWrap at hnw
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W64 (Sym.eval env (.bin .add .W64 (.var 43) (.bin .shl .W64 (.bin .sub .W64 (.var 25)
      (.bin .shr .W64 (.var 30) J)) (.lit 5)))) (BinOp.apply .shl .W64 (I.eval env) (BitVec.ofNat 64 5))).toNat = _
  rw [hb, add_toNat (by rw [shl5_toNat (by rw [hI]; omega), hI, h0]; omega), shl5_toNat (by rw [hI]; omega), hI,
    h0, hi']
  omega

end

section
variable [Host] {k : Nat} {c : Call}

namespace PreC

variable (hp : PreC c)
include hp

/-- The nodes' buffer is off the stack. -/
theorem nps : ∀ a, InRange c.np (32 * c.len) a → ¬scratch c.m0 c.S a :=
  (hp.offStack (r := (c.np, 32 * c.len)) (by rw [Call.rs_eq]; simp)).2

/-- A counter is off the stack and off the nodes' buffer. -/
theorem ctr : ∀ a, c.Ctr a → ¬scratch c.m0 c.S a ∧ ¬InRange c.np (32 * c.len) a := fun a ha => by
  refine ⟨hp.ctr_off ha, fun hin => ?_⟩
  obtain ⟨j, hj, hc⟩ := ha
  have hr : (c.ups.getD j 0, 8 * unitCount c.st j) ∈ (c.up, 16 * c.ups.length) :: c.rest :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hr' : (c.ups.getD j 0, 8 * unitCount c.st j) ∈ c.rs := by
    rw [Call.rs_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  exact not_inRange_of_apart' (hp.pw'.2.1 _ hr) (hp.np_facts.1) (hp.offStack hr').1 hin hc

end PreC

/-- **A level of the climb**: from the loop head `t` levels up, `hash_many_from_state_uninit` climbs level
`level + t`, to `c10r`. -/
theorem c10_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} (hHM : HashManyR c (g 21).toNat (g 22).toNat (g 20).toNat tr)
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c10 c.P10 g st) :
    Eventually tr (fun s => ∃ g', At2 k c.m0 fsz c.Out c.Hx c10r c.P10r g' s ∧ Keep g g' ∧
      g' 29 = g 29) st := by
  obtain ⟨t, ⟨hdf, h42, fuel, stc, hG, h23, h24, htH, hM, hF⟩, ⟨h43, h25, h30, h26, h28⟩, h27, h29, h29p⟩ := hA.p
  obtain ⟨h, hN, hh, hcut, -⟩ := hp.shape
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  obtain ⟨hL, -, hn0, -, hHle⟩ := hp.group_bounds hG
  have hG' := hG
  obtain ⟨-, hok, hfuel, hcL, ⟨kk, hkk⟩, haln, hin, hne, -⟩ := hG'
  generalize hLd : (g 21).toNat = L at *
  generalize hFd : (g 22).toNat = F at *
  generalize hnd : (g 20).toNat = n at *
  rw [hlog] at hL hHle
  rw [shiftRight_two_pow hN hL] at hin
  have hHk : climbHeight 4 n ≤ kk := by
    rcases climbHeight_le n with h' | h'
    · rw [hkk, Nat.log2_two_pow] at h'; rw [hkk]; exact h'
    · omega
  have ht : t < climbHeight 4 n := by omega
  obtain ⟨hm2, hmev, hfev, hfm, hdF, hdn, hFn⟩ := group_level hkk haln hin (show t < kk by omega)
  have hj1 : L + t + 1 ≤ h := by omega
  have hfm' : F >>> t + n >>> t ≤ 2 ^ (h - (L + t)) := by rw [show h - (L + t) = h - L - t by omega]; exact hfm
  have hm0 : 0 < n >>> t := by rw [hm2]; exact Nat.two_pow_pos _
  -- The group's nodes are written, so is its climb's level `L + t`.
  have hw : ∀ i, F ≤ i → i < F + n → stc.Written L i := by
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by unfold Fuel at hfuel; omega⟩
    rw [CompleteOk] at hok
    exact hok.1
  have hwt := (climb_written (π := keccakF1600) t L F n stc hdF hdn hw).2 t (Nat.le_refl _)
  have hwc : ∀ i, F >>> t ≤ i → i < F >>> t + n >>> t →
      ((stc.climb keccakF1600 L F n t).nodes (L + t) i).isSome := fun i h1 h2 =>
    hwt i (by rw [← Nat.shiftRight_eq_div_pow]; exact h1) (by rw [← Nat.shiftRight_eq_div_pow, hFn]; exact h2)
  have hst : ∃ nodes units, stc.climb keccakF1600 L F n t = { c.st with nodes, units } := hM.1
  obtain ⟨hnw, -, -, -, -⟩ := hp.np_facts
  have hnb : 32 * c.len < 2 ^ 63 := hp.nodesBound
  refine At2.walkR hlift hk hA (hp.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) w10
    (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  -- The call's state.
  have hs := hp.frame_leaf hA rfl hm e10_ww
  have hM1 := hp.mem_tr hN hM hs
  have hF1 := PreC.fr_tr hF hs
  have hk1 : Kept c.m0.dmem s.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdf1 : s.data.df = false := (df_leaf hm).trans hdf
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := w10_regs
  have hrsp : rspOf s.data = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s.data = _ from hm.regs .rsp (.ptr 0 0) r7]
    show (c10.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := c10.envAt k g st.data) (b := g 17) (n := fsz + 8) rfl, hA.fixed.base_eq,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h26' : (g 26).toNat < 2 ^ 32 := by omega
  have hv : ∀ i, (c10.envAt k g st.data).vars i = g i := fun _ => rfl
  have hp2 : 2 ^ (h - (L + t)) = 2 * 2 ^ (h - (L + t + 1)) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hnle : n >>> t ≤ 2 ^ 62 := Nat.le_trans (Nat.shiftRight_le _ _)
    (Nat.le_trans (show n ≤ 2 ^ (h - L) by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hlen : F >>> t + n >>> t ≤ c.len := by
    have := idx_lt_len (cut := c.cut) hN (show c.cut ≤ L + t by omega) (show L + t ≤ h by omega)
      (show F >>> t + n >>> t - 1 < 2 ^ (h - (L + t)) by omega)
    unfold idx at this
    have hl' : c.len = (2 * c.N) >>> c.cut - 1 := rfl
    omega
  have hm2' : 2 ≤ n >>> t := by rw [hm2]; exact Nat.le_of_lt_succ (by
    have := Nat.one_lt_two_pow (n := kk - t) (by omega); omega)
  have hrdi : reg s.data .rdi = c.nodeAddr (L + t) (F >>> t) := (hm.regs .rdi _ r1).trans
    (slot_eval hN hh hnb hnw h43 h25 h30 (by simp only [Sym.eval, hv]; rw [trunc32 h26']; exact h26)
      (by simp only [Sym.eval, hv]; exact h27) (by omega) (by omega) (by omega))
  have hr8 : reg s.data .r8 = c.nodeAddr (L + t + 1) ((F >>> t) / 2) := (hm.regs .r8 _ r5).trans
    (slot_eval hN hh hnb hnw h43 h25 h30
      (by simp only [Sym.eval, hv]; rw [add_toNat (by simp; omega), h26]; rfl)
      (by simp only [Sym.eval, hv]; rw [shr_toNat _ (by decide), h27]; rfl) (by omega) (by omega) (by omega))
  have hrsi : (reg s.data .rsi).toNat = 32 * (n >>> t) := by
    rw [show reg s.data .rsi = _ from hm.regs .rsi _ r2]
    simp only [Sym.eval, hv]
    rw [shl5_toNat (by rw [h28]; omega), h28]
  have hrdx : (reg s.data .rdx).toNat = 64 := by rw [show reg s.data .rdx = _ from hm.regs .rdx _ r3]; rfl
  have hrcx : reg s.data .rcx = (Kraken.label! zeroStateTable.1).toBitVec := hm.regs .rcx _ r4
  have hr9 : (reg s.data .r9).toNat = 32 * ((n >>> t) / 2) := by
    rw [show reg s.data .r9 = _ from hm.regs .r9 _ r6]
    simp only [Sym.eval, hv]
    rw [shl5_toNat (by rw [shr_toNat _ (by decide), h28]; simp; omega), shr_toNat _ (by decide), h28]
    rfl
  have hpre := hp.call_pre hN hst hF1 hk1 hdf1 hrsp (j := L + t) (by omega) hj1 hmev hm0 hfm' hrdi hrsi hrdx
    hrcx hr8 hr9
  have hcl : c.climbOf L F n = (F, climbHeight 4 n) := by simp [Call.climbOf, hne]
  have hacc := hp.call_acc hrsp (L := L) (F := F) (n := n) (t := t) rfl (by rw [hcl]) rfl
    (by rw [hcl]; exact ht) hrdi hrsi hrcx hr8 hr9
  have hstk : ∀ a, InRange (stackOf s.data (hashManyStack c.S0)) (hashManyStack c.S0) a →
      InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S - fsz) a := fun a h => callee_in hp.stackOk hp.stack hrsp h
  -- The parents' slots, in the buffer.
  have hOin : ∀ a, InRange (c.nodeAddr (L + t + 1) ((F >>> t) / 2)) (32 * ((n >>> t) / 2)) a →
      InRange c.np (32 * c.len) a := fun a ha =>
    hp.slots_in hN (by omega) (by omega) (by omega) (by omega) ha
  refine Eventually.monoR (At2.callR (B := c10r) (H' := c.Hx) (P' := c.P10r) hA hm hpc hHM ⟨hpre, hacc⟩ rfl
    (σ := σ10) (res := []) (resM := []) (p := 2) (lim := limF) (clim := []) (cp := [])
    (Rc := fun a => InRange (c.nodeAddr (L + t + 1) ((F >>> t) / 2)) (32 * ((n >>> t) / 2)) a ∨
      InRange (stackOf s.data (hashManyStack c.S0)) (hashManyStack c.S0) a) e10_ok ?_)
    fun s2 h => ⟨_, h, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  intro s2 ⟨hbytes, ⟨hso, hsv⟩, hdf2⟩
  have hso' : SameOutside s.data.dmem s2.data.dmem fun a =>
      InRange (c.nodeAddr (L + t + 1) ((F >>> t) / 2)) (32 * ((n >>> t) / 2)) a ∨
        InRange (stackOf s.data (hashManyStack c.S0)) (hashManyStack c.S0) a := by
    have h' := hso
    simp only [hr8, hr9] at h'
    exact h'
  have hX : ∀ a, InRange c.np (32 * c.len) a → c.X a := fun a ha =>
    ⟨(c.np, 32 * c.len), by simp [builderRegions], ha⟩
  refine ⟨⟨hso'.mono fun a h => .inr (.inl h), fun a h => .inl (h.elim (fun h => Or.inr (hX a (hOin a h)))
      fun h => Or.inl (hstk a h)), ?_, hsv.2, hsv.1⟩, (fun cc hc => by cases hc), fresh2_none (by decide),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) e10_cov h))
      fun h => .inr (.inl h)), ?_⟩
  · -- the callee wrote neither the frame nor the builder
    intro r b nn hr i hi hrc
    obtain ⟨hs1, hs2, -⟩ := hp.stackOk
    have hstn : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap; rw [toNat_sub_ofNat hs1]; omega
    have hnpS := hp.np_facts.2.1
    have hreg : (c10.envAt k g st.data).regions = [(g 17, fsz + 8), (g 5, 328)] := rfl
    rw [hreg] at hr
    have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := hA.fixed.base_eq
    have hf : fsz = 112 := rfl
    have := hp.stack
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hx : (g 17 + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat - fsz + i := by
        rw [h17, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
      rcases hrc with h | h
      · refine not_inRange_of_apart' hnpS hnw hstn (hOin _ h) ?_
        rw [inRange_iff hstn, toNat_sub_ofNat hs1, hx]
        omega
      · have h' := hstk _ h
        rw [inRange_iff (by rw [toNat_sub_ofNat hs1]; omega), toNat_sub_ofNat hs1, hx] at h'
        omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hg5 : g 5 = c.p := hA.fixed.regs .rdi
      rw [hg5] at hrc
      have hpr : (c.p, builderBytes) ∈ c.rs := by rw [Call.rs_eq]; simp
      obtain ⟨hpnw, hpS⟩ := hp.offRs _ hpr
      rcases hrc with h | h
      · exact not_inRange_of_apart' (hp.pw'.1 _ List.mem_cons_self) hpnw hnw (inRange_add c.p (n := builderBytes) hi) (hOin _ h)
      · have h' := hstk _ h
        refine not_inRange_of_apart' hpS hpnw hstn (inRange_add c.p (n := builderBytes) hi) ?_
        unfold InRange at h' ⊢
        omega
    · simp at hr
  · -- the climb one level further
    have hz : NativeRustcX64.bytesOf s.data.dmem (Kraken.label! zeroStateTable.1).toBitVec 200 =
        List.replicate 200 0 := by
      have hb : BytesAt s.data.dmem (Kraken.label! zeroStateTable.1).toBitVec (List.replicate 200 0) :=
        fun i hi => (hp.table_keep hst hN hF1 (t := zeroStateTable) List.mem_cons_self hi).trans
          ((hp.tables _ List.mem_cons_self).1.1 i hi)
      have := bytesOf_of_bytesAt hb
      rwa [List.length_replicate] at this
    have hout : BytesAt s2.data.dmem (c.nodeAddr (L + t + 1) ((F >>> t) / 2))
        (hashMany (NativeRustcX64.bytesOf s.data.dmem (c.nodeAddr (L + t) (F >>> t)) (32 * (n >>> t))) 64
          (Vector.replicate 25 0) ((n >>> t) / 2)) := by
      have h' := hbytes
      simp only [hr8, hrdi, hrsi, hrdx, hrcx, hr9] at h'
      rw [hz, lanesOf_zero, show 32 * ((n >>> t) / 2) / 32 = (n >>> t) / 2 by omega] at h'
      exact h'
    have hsame : SameOutside s.data.dmem s2.data.dmem fun a =>
        InRange (c.nodeAddr (L + t + 1) ((F >>> t) / 2)) (32 * ((n >>> t) / 2)) a ∨ scratch c.m0 c.S a :=
      hso'.mono fun a h => h.imp id fun h => by
        have h' := hstk a h
        unfold scratch
        unfold InRange at h' ⊢
        omega
    obtain ⟨hMn, hFn', -⟩ := Call.climb_mem (c := c) hN hnw hp.ctr hp.nps hM1 hF1 (j := L + t) (f := F >>> t)
      (m := n >>> t) (by omega) hj1 hmev hm0 hfev hfm' hwc hout hsame
    rw [← climb_succ] at hMn hFn'
    have e20 : (gC σ10 [] [] (c10.envAt k g st.data) s2.data 20).toNat = n := hnd
    have e21 : (gC σ10 [] [] (c10.envAt k g st.data) s2.data 21).toNat = L := hLd
    have e22 : (gC σ10 [] [] (c10.envAt k g st.data) s2.data 22).toNat = F := hFd
    have e23 : gC σ10 [] [] (c10.envAt k g st.data) s2.data 23 = g 23 := rfl
    have e24 : gC σ10 [] [] (c10.envAt k g st.data) s2.data 24 = g 24 := rfl
    have e25 : gC σ10 [] [] (c10.envAt k g st.data) s2.data 25 = g 25 := rfl
    have e29 : gC σ10 [] [] (c10.envAt k g st.data) s2.data 29 = g 29 := rfl
    have e30 : gC σ10 [] [] (c10.envAt k g st.data) s2.data 30 = g 30 := rfl
    have e42 : gC σ10 [] [] (c10.envAt k g st.data) s2.data 42 = g 42 := rfl
    have e43 : gC σ10 [] [] (c10.envAt k g st.data) s2.data 43 = g 43 := rfl
    have e26 : (gC σ10 [] [] (c10.envAt k g st.data) s2.data 26).toNat = L + (t + 1) := by
      show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
      rw [add_toNat (by simp; omega), h26]
      rfl
    have e27 : (gC σ10 [] [] (c10.envAt k g st.data) s2.data 27).toNat = F >>> (t + 1) := by
      show (BinOp.apply .shr .W64 (g 27) (BitVec.ofNat 64 1)).toNat = _
      rw [shr_toNat _ (by decide), h27, Nat.shiftRight_add]
      rfl
    have e28 : (gC σ10 [] [] (c10.envAt k g st.data) s2.data 28).toNat = n >>> (t + 1) := by
      show (BinOp.apply .shr .W64 (g 28) (BitVec.ofNat 64 1)).toNat = _
      rw [shr_toNat _ (by decide), h28, Nat.shiftRight_add]
      rfl
    generalize gC σ10 [] [] (c10.envAt k g st.data) s2.data = g2 at e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e42 e43
    refine ⟨t, ⟨hdf2, by rw [e42]; exact h42, fuel, stc, by rw [e21, e22, e20]; exact hG,
      by rw [e23, e20]; exact h23, by rw [e24, e21, e23]; exact h24, by rw [e23]; omega,
      by rw [e21, e22, e20]; exact hMn, by rw [e21, e22, e20]; exact hFn'⟩,
      ⟨by rw [e43]; exact h43, by rw [e25]; exact h25, by rw [e30]; exact h30, by rw [e26, e21],
        by rw [e28, e20]⟩, by rw [e27, e22], by rw [e29, e23]; exact h29, by rw [e29]; exact h29p⟩

/-- **A level of the climb** (`c10_stepR`). -/
theorem c10_step (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.S0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c10 c.P10 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out c.Hx c10r c.P10r g' s ∧ Keep g g' ∧
      g' 29 = g 29) st :=
  c10_stepR lift_step1 hk hp hHM.toR hA

end

end

end ProverAsm.Commit.X64.Complete
