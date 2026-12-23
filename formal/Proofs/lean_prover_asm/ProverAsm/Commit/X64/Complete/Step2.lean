module

public import ProverAsm.Commit.X64.Complete.StepX
public import ProverAsm.Commit.X64.Complete.W2

/-!
# `MerkleBuilder::complete`: the whole level's climb

The whole level `L` of `n = N >> L` nodes climbs `log2 n` levels to the root:

- `c2_step`: from `c2`, no level to climb (the return, `Done`), or the loop (`c5`, no level climbed yet);
  the panic on a zero `n` is unreachable: the level is in the tree;
- `c5_step`: `hash_many_from_state_uninit` on the `n >> t` nodes of level `L + t` from the first, which
  leaves the climb one level further in memory (`climb_mem`, `climb_succ`), at `c5r`;
- `c5r_step`: one level fewer left: another level (`c5`) or the return.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderComplete
open ProverAsm.Bus.X64.Coarsen (df_leaf)

set_option Elab.async false

@[expose] public section

/-- An exit's check bounds its writes. -/
theorem writesWithin_of_exit {fsz : Nat} {A : Cut} {S : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A S a lim = true) : writesWithin S lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

section
variable [Host] {k : Nat} {c : Call}

omit [Host] in
/-- The whole level's facts: `n = 2^(h - L)`, `L ≤ h`, every node written. -/
theorem Call.whole_shape {stc : Builder} {L n h : Nat} (hN : c.N = 2 ^ h)
    (hW : c.Whole stc L n) : L ≤ h ∧ n = 2 ^ (h - L) := by
  obtain ⟨-, hn, -, hL, -⟩ := hW
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  rw [hlog] at hL
  exact ⟨hL, hn.trans (shiftRight_two_pow hN hL)⟩

/-- **The whole level's climb**: no level, the return; else the loop (the panic on a zero `n` unreachable);
under any step relation that takes the steps within `complete`'s accesses. -/
theorem c2_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c2 c.P2 g st) :
    Eventually tr (fun s => c.Done s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c5 c.P5 g' s ∧ Keep g g') st := by
  obtain ⟨hdf, h42, stc, hM, hF, hW⟩ := hA.p
  obtain ⟨h, hN, hh, hcut, -⟩ := hp.shape
  have hcut' : c.st.cut < 64 := Nat.lt_of_le_of_lt hcut (by omega)
  obtain ⟨hL, hn⟩ := Call.whole_shape hN hW
  have hlogn : Nat.log2 (g 20).toNat = h - (g 21).toNat := by rw [hn, Nat.log2_two_pow]
  have hn0 : g 20 ≠ 0 := fun h0 => by
    have := Nat.two_pow_pos (h - (g 21).toNat)
    rw [← hn, h0] at this
    exact absurd this (by decide)
  have hNlt : 2 * c.N < 2 ^ 64 := by
    rw [hN]
    calc 2 * 2 ^ h ≤ 2 * 2 ^ 62 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh)
      _ < 2 ^ 64 := by decide
  have hv : ∀ j, (c2.envAt k g st.data).vars j = g j := fun _ => rfl
  have hlog : (logSym.eval (c2.envAt k g st.data)).toNat = h - (g 21).toNat := by
    rw [logSym_eval (by rw [hv]; exact hn0), hv, hlogn]
  have hcond : CmpOp.apply .ult .W64 (g 21) (BinOp.apply .add .W64 (logSym.eval (c2.envAt k g st.data)) (g 21)) =
      decide (0 < h - (g 21).toNat) := by
    rw [ult_toNat, add_toNat (by rw [hlog]; omega), hlog]
    simp only [decide_eq_decide]
    omega
  have hg5 : g 5 = c.p := hA.fixed.regs .rdi
  have hst := hM.1
  obtain ⟨-, -, -, -, -, h248, -, h264, -⟩ := hp.b
  have hin := hp.cut_in2 hA rfl (by decide)
  refine At2.walkR hlift hk hA hin (cuts := cuts) (jt := jumpTable code) w2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => absurd (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 20) (g 20))
        (BitVec.ofNat 64 0) = true from hc.1) (by
        simpa [eq_toNat, BinOp.apply, low_W64, ext_W64] using fun h => hn0 (BitVec.eq_of_toNat_eq h)),
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no level to climb: the return
    have hc1 : (!(CmpOp.apply .ult .W64 (g 21) (BinOp.apply .add .W64 (logSym.eval (c2.envAt k g st.data))
        (g 21)))) = true := hc.1
    rw [hcond] at hc1
    have h0 : h - (g 21).toNat = 0 := by
      have : h ≤ (g 21).toNat := by simpa using hc1
      omega
    have hs := hp.frame_leaf hA rfl hm (writesWithin_of_exit e2_exit)
    obtain ⟨hpc', hrsp, hsv, -⟩ := At2.exit hA hm hpc e2_exit
    obtain ⟨hres, -⟩ := hW
    rw [hlogn, h0] at hres
    exact .done _ (.inl (hp.done (hp.mem_tr hN hM hs) (PreC.fr_tr hF hs) hres hpc' hrsp hsv
      ((df_leaf hm).trans hdf)))
  · -- the loop
    have hc1 : (!(CmpOp.apply .ult .W64 (g 21) (BinOp.apply .add .W64 (logSym.eval (c2.envAt k g st.data))
        (g 21)))) = false := hc.1
    rw [hcond] at hc1
    have hpos : 0 < h - (g 21).toNat := by
      have : (g 21).toNat < h := by simpa using hc1
      omega
    have hs := hp.frame_leaf hA rfl hm e2_5_ww
    have hnp : (c2.envAt k g st.data).load 1 248 8 = c.np := by
      rw [hp.load_b rfl hg5 hN hst hF (by decide) h248]
      exact BitVec.eq_of_toNat_eq (by simp)
    have hc264 : (c2.envAt k g st.data).load 1 264 1 = BitVec.ofNat 64 c.cut := by
      rw [hp.load_b1 rfl hg5 hN hst hF (by decide) h264, Nat.mod_eq_of_lt (by omega)]
    refine .done _ (.inr ⟨_, hA.nextF (B := c5) hm hpc (k0 := 18) (σ := σ2_5) (p := 2) (lim := limF)
      e2_5_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e2_5_cov h)) .inr) ?_,
      rfl, rfl, rfl, rfl⟩)
    refine ⟨0, ⟨(df_leaf hm).trans hdf, h42, stc, hW, Nat.zero_le _, hp.mem_tr hN hM hs, PreC.fr_tr hF hs⟩,
      ⟨hnp, aSym_eval h42 hNlt hc264 (by omega), twoNSym_eval h42 hNlt, (Nat.add_zero _).symm,
        Nat.shiftRight_zero.symm⟩, ?_, ?_⟩
    · show 0 + (logSym.eval _).toNat = Nat.log2 (g 20).toNat
      rw [hlog, hlogn, Nat.zero_add]
    · show 0 < (logSym.eval _).toNat
      rw [hlog]; exact hpos

/-- **The whole level's climb** (`c2_stepR`). -/
theorem c2_step (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx c2 c.P2 g st) :
    Eventually (step1 Host.exe) (fun s => c.Done s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c5 c.P5 g' s ∧ Keep g g') st :=
  c2_stepR lift_step1 hk hp hA

/-- **A level of the whole level's climb**: `hash_many_from_state_uninit` climbs level `L + t`, to `c5r`, under
any step relation that takes the steps within `complete`'s accesses. -/
theorem c5_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} (hHM : HashManyR c (g 21).toNat (g 22).toNat (g 20).toNat tr)
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c5 c.P5 g st) :
    Eventually tr (fun s => ∃ g', At2 k c.m0 fsz c.Out c.Hx c5r c.P5r g' s ∧ Keep g g' ∧
      g' 29 = g 29) st := by
  obtain ⟨t, ⟨hdf, h42, stc, hW, htl, hM, hF⟩, ⟨h43, h25, h30, h26, h28⟩, h29, h29p⟩ := hA.p
  obtain ⟨h, hN, hh, hcut, -⟩ := hp.shape
  obtain ⟨hL, hn⟩ := Call.whole_shape hN hW
  have hW' := hW
  obtain ⟨-, hnN, hcL, -, hwr, -⟩ := hW'
  generalize hLd : (g 21).toNat = L at *
  generalize hnd : (g 20).toNat = n at *
  have hlogn : Nat.log2 n = h - L := by rw [hn, Nat.log2_two_pow]
  have ht : t < h - L := by omega
  obtain ⟨hm2, hmev, -, hfm, -, hdn, -⟩ := group_level (F := 0) hn (Nat.zero_mod _)
    (show 0 + n ≤ 2 ^ (h - L) by omega) ht
  have hj1 : L + t + 1 ≤ h := by omega
  have hfm' : 0 + n >>> t ≤ 2 ^ (h - (L + t)) := by
    rw [show h - (L + t) = h - L - t by omega]; simpa using hfm
  have hm0 : 0 < n >>> t := by rw [hm2]; exact Nat.two_pow_pos _
  -- the level `L + t` of the climb is written
  have hwt := (climb_written (π := keccakF1600) t L 0 n stc (Nat.dvd_zero _) hdn
    fun i _ hi => hwr i (by omega)).2 t (Nat.le_refl _)
  have hwc : ∀ i, 0 ≤ i → i < 0 + n >>> t → ((stc.climb keccakF1600 L 0 n t).nodes (L + t) i).isSome :=
    fun i _ h2 => hwt i (by rw [Nat.zero_div]; exact Nat.zero_le _) (by rw [Nat.zero_add, ← Nat.shiftRight_eq_div_pow]; omega)
  have hst : ∃ nodes units, stc.climb keccakF1600 L 0 n t = { c.st with nodes, units } := hM.1
  obtain ⟨hnw, -, -, -, -⟩ := hp.np_facts
  have hnb : 32 * c.len < 2 ^ 63 := hp.nodesBound
  refine At2.walkR hlift hk hA (hp.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) w5
    (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hs := hp.frame_leaf hA rfl hm e5_ww
  have hM1 := hp.mem_tr hN hM hs
  have hF1 := PreC.fr_tr hF hs
  have hk1 : Kept c.m0.dmem s.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hdf1 : s.data.df = false := (df_leaf hm).trans hdf
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := w5_regs
  have hrsp : rspOf s.data = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s.data = _ from hm.regs .rsp (.ptr 0 0) r7]
    show (c5.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := c5.envAt k g st.data) (b := g 17) (n := fsz + 8) rfl, hA.fixed.base_eq,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h26' : (g 26).toNat < 2 ^ 32 := by omega
  have hv : ∀ i, (c5.envAt k g st.data).vars i = g i := fun _ => rfl
  have hnle : n >>> t ≤ 2 ^ 62 := Nat.le_trans (Nat.shiftRight_le _ _)
    (Nat.le_trans (show n ≤ 2 ^ (h - L) by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hp2 : 2 ^ (h - (L + t)) = 2 * 2 ^ (h - (L + t + 1)) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlen : n >>> t ≤ c.len := by
    have := idx_lt_len (cut := c.cut) hN (show c.cut ≤ L + t by omega) (show L + t ≤ h by omega)
      (show n >>> t - 1 < 2 ^ (h - (L + t)) by omega)
    unfold idx at this
    have hl' : c.len = (2 * c.N) >>> c.cut - 1 := rfl
    omega
  have hm2' : 2 ≤ n >>> t := by
    rw [hm2]; exact Nat.le_of_lt_succ (by have := Nat.one_lt_two_pow (n := h - L - t) (by omega); omega)
  have hrdi : reg s.data .rdi = c.nodeAddr (L + t) 0 := (hm.regs .rdi _ r1).trans
    (base_eval hN hh hnb hnw h43 h25 h30 (by simp only [Sym.eval, hv]; rw [trunc32 h26']; exact h26)
      (by omega) (by omega))
  have hr8 : reg s.data .r8 = c.nodeAddr (L + t + 1) (0 / 2) := (hm.regs .r8 _ r5).trans
    (base_eval hN hh hnb hnw h43 h25 h30
      (by simp only [Sym.eval, hv]; rw [add_toNat (by simp; omega), h26]; rfl) (by omega) (by omega))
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
  have hpre := hp.call_pre hN hst hF1 hk1 hdf1 hrsp (j := L + t) (f := 0) (by omega) hj1 hmev hm0 hfm'
    hrdi hrsi hrdx hrcx hr8 hr9
  have hcl : c.climbOf L (g 22).toNat n = (0, Nat.log2 n) := by simp [Call.climbOf, hnN]
  have hacc := hp.call_acc hrsp (L := L) (F := (g 22).toNat) (n := n) (t := t) rfl
    (by rw [hcl, Nat.zero_shiftRight]) rfl (by rw [hcl]; omega) hrdi hrsi hrcx hr8 hr9
  have hstk : ∀ a, InRange (stackOf s.data (hashManyStack c.S0)) (hashManyStack c.S0) a →
      InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S - fsz) a := fun a h => callee_in hp.stackOk hp.stack hrsp h
  have hOin : ∀ a, InRange (c.nodeAddr (L + t + 1) (0 / 2)) (32 * ((n >>> t) / 2)) a →
      InRange c.np (32 * c.len) a := fun a ha =>
    hp.slots_in hN (by omega) (by omega) (by omega) (by omega) ha
  refine Eventually.monoR (At2.callR (B := c5r) (H' := c.Hx) (P' := c.P5r) hA hm hpc hHM ⟨hpre, hacc⟩ rfl
    (σ := σ5) (res := []) (resM := []) (p := 2) (lim := limF) (clim := []) (cp := [])
    (Rc := fun a => InRange (c.nodeAddr (L + t + 1) (0 / 2)) (32 * ((n >>> t) / 2)) a ∨
      InRange (stackOf s.data (hashManyStack c.S0)) (hashManyStack c.S0) a) e5_ok ?_)
    fun s2 h => ⟨_, h, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  intro s2 ⟨hbytes, ⟨hso, hsv⟩, hdf2⟩
  have hso' : SameOutside s.data.dmem s2.data.dmem fun a =>
      InRange (c.nodeAddr (L + t + 1) (0 / 2)) (32 * ((n >>> t) / 2)) a ∨
        InRange (stackOf s.data (hashManyStack c.S0)) (hashManyStack c.S0) a := by
    have h' := hso
    simp only [hr8, hr9] at h'
    exact h'
  have hX : ∀ a, InRange c.np (32 * c.len) a → c.X a := fun a ha =>
    ⟨(c.np, 32 * c.len), by simp [builderRegions], ha⟩
  refine ⟨⟨hso'.mono fun a h => .inr (.inl h), fun a h => .inl (h.elim (fun h => Or.inr (hX a (hOin a h)))
      fun h => Or.inl (hstk a h)), ?_, hsv.2, hsv.1⟩, (fun cc hc => by cases hc), fresh2_none (by decide),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    (fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) e5_cov h))
      fun h => .inr (.inl h)), ?_⟩
  · -- the callee wrote neither the frame nor the builder
    intro r b nn hr i hi hrc
    obtain ⟨hs1, hs2, -⟩ := hp.stackOk
    have hstn : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap; rw [toNat_sub_ofNat hs1]; omega
    have hnpS := hp.np_facts.2.1
    have hreg : (c5.envAt k g st.data).regions = [(g 17, fsz + 8), (g 5, 328)] := rfl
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
    have hout : BytesAt s2.data.dmem (c.nodeAddr (L + t + 1) (0 / 2))
        (hashMany (NativeRustcX64.bytesOf s.data.dmem (c.nodeAddr (L + t) 0) (32 * (n >>> t))) 64
          (Vector.replicate 25 0) ((n >>> t) / 2)) := by
      have h' := hbytes
      simp only [hr8, hrdi, hrsi, hrdx, hrcx, hr9] at h'
      rw [hz, lanesOf_zero, show 32 * ((n >>> t) / 2) / 32 = (n >>> t) / 2 by omega] at h'
      exact h'
    have hsame : SameOutside s.data.dmem s2.data.dmem fun a =>
        InRange (c.nodeAddr (L + t + 1) (0 / 2)) (32 * ((n >>> t) / 2)) a ∨ scratch c.m0 c.S a :=
      hso'.mono fun a h => h.imp id fun h => by
        have h' := hstk a h
        unfold scratch
        unfold InRange at h' ⊢
        omega
    obtain ⟨hMn, hFn', -⟩ := Call.climb_mem (c := c) hN hnw hp.ctr hp.nps hM1 hF1 (j := L + t) (f := 0)
      (m := n >>> t) (by omega) hj1 hmev hm0 (Nat.zero_mod _) hfm' hwc hout hsame
    have hcs := climb_succ (π := keccakF1600) t stc L 0 n
    rw [Nat.zero_shiftRight] at hcs
    rw [← hcs] at hMn hFn'
    have e20 : (gC σ5 [] [] (c5.envAt k g st.data) s2.data 20).toNat = n := hnd
    have e21 : (gC σ5 [] [] (c5.envAt k g st.data) s2.data 21).toNat = L := hLd
    have e25 : gC σ5 [] [] (c5.envAt k g st.data) s2.data 25 = g 25 := rfl
    have e29 : gC σ5 [] [] (c5.envAt k g st.data) s2.data 29 = g 29 := rfl
    have e30 : gC σ5 [] [] (c5.envAt k g st.data) s2.data 30 = g 30 := rfl
    have e42 : gC σ5 [] [] (c5.envAt k g st.data) s2.data 42 = g 42 := rfl
    have e43 : gC σ5 [] [] (c5.envAt k g st.data) s2.data 43 = g 43 := rfl
    have e26 : (gC σ5 [] [] (c5.envAt k g st.data) s2.data 26).toNat = L + (t + 1) := by
      show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
      rw [add_toNat (by simp; omega), h26]
      rfl
    have e28 : (gC σ5 [] [] (c5.envAt k g st.data) s2.data 28).toNat = n >>> (t + 1) := by
      show (BinOp.apply .shr .W64 (g 28) (BitVec.ofNat 64 1)).toNat = _
      rw [shr_toNat _ (by decide), h28, Nat.shiftRight_add]
      rfl
    generalize gC σ5 [] [] (c5.envAt k g st.data) s2.data = g2 at e20 e21 e25 e26 e28 e29 e30 e42 e43
    refine ⟨t, ⟨hdf2, by rw [e42]; exact h42, stc, by rw [e21, e20]; exact hW, by rw [e20]; omega,
      by rw [e21, e20]; exact hMn, by rw [e21, e20]; exact hFn'⟩,
      ⟨by rw [e43]; exact h43, by rw [e25]; exact h25, by rw [e30]; exact h30, by rw [e26, e21],
        by rw [e28, e20]⟩, by rw [e29, e20]; exact h29, by rw [e29]; exact h29p⟩

/-- **A level of the whole level's climb** (`c5_stepR`). -/
theorem c5_step (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.S0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c5 c.P5 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out c.Hx c5r c.P5r g' s ∧ Keep g g' ∧
      g' 29 = g 29) st :=
  c5_stepR lift_step1 hk hp hHM.toR hA

/-- **After a level of the whole level's climb**: the next level, one fewer left, or the return, under any
step relation that takes the steps within `complete`'s accesses. -/
theorem c5r_stepR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : Lift c tr) (hk : Placed code k)
    (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx c5r c.P5r g st) :
    Eventually tr (fun s => c.Done s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c5 c.P5 g' s ∧ Keep g g' ∧ (g' 29).toNat < (g 29).toNat) st := by
  obtain ⟨t, ⟨hdf, h42, stc, hW, htl, hM, hF⟩, hL, h29, h29p⟩ := hA.p
  obtain ⟨h, hN, -, -, -⟩ := hp.shape
  have h29' : (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat = (g 29).toNat - 1 :=
    sub_toNat (by simp; omega)
  have hcond : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0))).eval
      (c5r.envAt k g st.data) = !decide ((g 29).toNat = 1) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = _
    rw [eq_toNat, sub_toNat (by simp; omega)]
    simp only [BitVec.toNat_ofNat]
    congr 1
    simp only [Nat.zero_mod, decide_eq_decide]
    omega
  refine At2.walkR hlift hk hA (hp.cut_in2 hA rfl (by decide)) (cuts := cuts) (jt := jumpTable code) w5r
    ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another level
    have hc1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0))).eval
        (c5r.envAt k g st.data) = true := hc.1
    rw [hcond] at hc1
    have hne : (g 29).toNat ≠ 1 := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm e5r_ww
    refine .done _ (.inr ⟨_, hA.nextF (B := c5) hm hpc (k0 := 18) (σ := σ5r) (p := 2) (lim := limF)
      e5r_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e5r_cov h)) .inr) ?_,
      ⟨rfl, rfl, rfl, rfl⟩, by show (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat < _; omega⟩)
    refine ⟨t + 1, ⟨(df_leaf hm).trans hdf, h42, stc, hW, htl, hp.mem_tr hN hM hs, PreC.fr_tr hF hs⟩, hL, ?_, ?_⟩
    · show t + 1 + (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat = Nat.log2 (g 20).toNat
      omega
    · show 0 < (BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1)).toNat
      omega
  · -- the return
    have hc1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0))).eval
        (c5r.envAt k g st.data) = false := hc.1
    rw [hcond] at hc1
    have he : (g 29).toNat = 1 := by simpa using hc1
    have hs := hp.frame_leaf hA rfl hm (writesWithin_of_exit e5r_exit)
    obtain ⟨hpc', hrsp, hsv, -⟩ := At2.exit hA hm hpc e5r_exit
    obtain ⟨hres, -⟩ := hW
    rw [show Nat.log2 (g 20).toNat = t + 1 by omega] at hres
    exact .done _ (.inl (hp.done (hp.mem_tr hN hM hs) (PreC.fr_tr hF hs) hres hpc' hrsp hsv
      ((df_leaf hm).trans hdf)))

/-- **After a level of the whole level's climb** (`c5r_stepR`). -/
theorem c5r_step (hk : Placed code k) (hp : PreC c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out c.Hx c5r c.P5r g st) :
    Eventually (step1 Host.exe) (fun s => c.Done s ∨
      ∃ g', At2 k c.m0 fsz c.Out c.Hx c5 c.P5 g' s ∧ Keep g g' ∧ (g' 29).toNat < (g 29).toNat) st :=
  c5r_stepR lift_step1 hk hp hA

end

end

end ProverAsm.Commit.X64.Complete
