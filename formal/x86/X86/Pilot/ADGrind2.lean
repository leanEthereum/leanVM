module

public import X86.Pilot.ADGrind1
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the clone's lanes

From the cells observed (158): `vars` (`tzcnt` of the table's length) stored at 160, the transcript's lanes copied to
744 (`memcpy`, `step158`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `tzcnt` of the table's length is `vars`. -/
theorem tz_vars (hpre : Pre K Kc m) : UnOp.apply .tzcnt .W64 (reg m .rdx) = BitVec.ofNat 64 (vars m) := by
  have hv := hpre.v40
  have hp : 2 ^ vars m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have e : reg m .rdx = BitVec.ofNat 64 (2 ^ vars m) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, ← hpre.pow2]
    rfl
  simp only [UnOp.apply, low_W64, ext_W64]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [CovPass.ctz_pow (by omega), BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (show vars m < 2 ^ 64 by omega)).symm

/-- After `memcpy` (168): the transcript's lanes copied to 744. -/
structure A168 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 168)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  rbx : st.data.regs.get64 .rbx = fa m 512
  r13 : st.data.regs.get64 .r13 = fa m 744
  cp : ∀ o, o + 8 ≤ 200 →
    word st.data.dmem (fa m 744 + BitVec.ofNat 64 o) = word st.data.dmem (fa m 512 + BitVec.ofNat 64 o)

/-- **`vars` stored, the lanes copied** (158 to 168). -/
theorem step158 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {st : MachineState}
    (hA : C2 k K m st) : Eventually stepX (A168 k K m) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 168)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S158 st.data := by match_with using [S158] [hrsp] []
  ok_split w158_ok with k158 hax hbx hdx hsi hdi hsp h13 r0 w168 hww hrg
  walk_open hp w158 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8), (0, 168, 176)]) :=
    frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 744 := (reg_of hm1 hdi).trans ((eval_ptr rfl 752).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = fa m 512 := (reg_of hm1 hsi).trans ((eval_ptr rfl 520).trans (r0_fa m rfl))
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 200 := reg_of hm1 hdx
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have hv1 : word st1.data.dmem (R0 m + BitVec.ofNat 64 168) = BitVec.ofNat 64 (vars m) := by
    rw [hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl (by decide), w168]
    show UnOp.apply .tzcnt .W64 (E.load 0 40 8) = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 32) rfl]
    exact (congrArg (UnOp.apply .tzcnt .W64) (hA.ws (32, reg m .rdx) (by simp [wsT]))).trans (tz_vars hpre)
  have hP := mc_pre hpre hE1 hsp1 (od := 744) (os := 512) (n := 200) (by decide) (by decide) (by decide) hdi1 hsi1
    hdx1
  refine call_leaf hpc1 hc.mc hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hb2, -, hf2, hsv2⟩ := hq
  have hD : Memcpy.dst st1.data = fa m 744 := hdi1
  have hS : Memcpy.src st1.data = fa m 512 := hsi1
  have hN : Memcpy.len st1.data = 200 := by
    unfold Memcpy.len; rw [hdx1]; rfl
  have hZ : (Memcpy.zone st1.data).toNat = (R0 m).toNat - 40 := (below_r0 hpre hsp1 (by decide)).1
  obtain ⟨f0', -, -⟩ := fa_win hpre (o := 744) (n := 200) (by decide)
  have hfr2 : ∀ q, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q) →
      ((R0 m).toNat + 752 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 952) ∨
        ((R0 m).toNat - 40 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
    intro q h
    rcases h with h | h
    · rw [hD, hN, inRange_iff (by omega), f0'] at h; exact .inl ⟨by omega, by omega⟩
    · rw [inRange_iff (by omega), hZ] at h; exact .inr ⟨by omega, by omega⟩
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  rw [hD, hS, hN] at hb2
  have hM1 : Mapped st1.data.dmem (fa m 512) 200 := by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := 512) (n := 200) (by decide)
    exact (win_part hpre hE1.win a1 a2).1
  have hM2 : Mapped st2.data.dmem (fa m 744) 200 := by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := 744) (n := 200) (by decide)
    exact (win_part hpre (hE1.win.of_kept hsv2.2.1) a1 a2).1
  have hX : ∀ q, InLim m [(0, 0, 8), (0, 168, 176)] q ∨
      (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q) →
      Lo K m q ∧ (q.toNat < (R0 m).toNat + 8 ∨ ((R0 m).toNat + 168 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 176) ∨
        (R0 m).toNat + 752 ≤ q.toNat) := fun q h => by
    rcases h with ⟨p, hp, a, b⟩ | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (dsimp only at a b; exact ⟨lo_nat hpre (by omega) (by omega), by omega⟩)
    · rcases hfr2 q h with h | h <;> exact ⟨lo_nat hpre (by omega) (by omega), by omega⟩
  have hf12 := hf1.trans hf2
  have hk12 := hk1.trans hsv2.2.1
  have hX3 : ∀ q, (InLim m [(0, 0, 8), (0, 168, 176)] q ∨
      (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q)) →
      (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := (hX q h).1; obtain ⟨-, -, -, -, -, hs, -⟩ := geo hpre; exact ⟨this.1, by have := this.2; omega⟩
  -- A word of region 0 at offset `o` the two frames miss.
  have hkw : ∀ o, (8 ≤ o ∧ o + 8 ≤ 168 ∨ 176 ≤ o ∧ o + 8 ≤ 752) →
      word st2.data.dmem (R0 m + BitVec.ofNat 64 o) = word st.data.dmem (R0 m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf12 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q h => by
      rw [toNat_add_ofNat _ _ (by omega)]; have := (hX q h).2; omega
  refine ⟨⟨body_lo hpre hA.bd hf12 (fun q h => (hX q h).1) hk12 (hsv2.2.2.trans hm1.df) hsp2', ?_,
    heap_lo hpre hA.hp hf12 hX3 (fun v hv i hi hx => by
      rw [List.mem_singleton] at hv; subst hv; exact sv_win hpre (hX3 _ hx) i hi rfl) hk12,
    sums_lo hpre hA.sm hf12 fun q h => (hX q h).1⟩,
    hpc2, fsAt_keep hA.fs hf12 fun i hi hx => by have := (hX _ hx).2; rw [fs_nat hpre hi] at this; omega,
    ?_, ?_, fun o ho => ?_⟩
  · have hws : ∀ o, (o + 16 ≤ 168 ∨ 168 ≤ o ∧ o + 16 ≤ 752) →
        word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => by
      rw [show G m + BitVec.ofNat 64 o = R0 m + BitVec.ofNat 64 (o + 8) from (r0_add m o).symm]
      exact hkw (o + 8) (by omega)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [show G m + BitVec.ofNat 64 160 = R0 m + BitVec.ofNat 64 168 from (r0_add m 160).symm,
        keepW hf2 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q h => by
          rw [toNat_add_ofNat _ _ (by omega)]; rcases hfr2 q h with h | h <;> omega]
      exact hv1
    · simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show word _ (G m + BitVec.ofNat 64 32) = reg m .rdx
        rw [hws 32 (by decide)]; exact hA.ws (32, reg m .rdx) (by simp [wsT])
      · show word _ (G m + BitVec.ofNat 64 40) = clP m
        rw [hws 40 (by decide)]; exact hA.ws (40, clP m) (by simp [wsT])
      · show word _ (G m + BitVec.ofNat 64 152) = outOf m
        rw [hws 152 (by decide)]; exact hA.ws (152, outOf m) (by simp [wsT])
      · show word _ (G m + BitVec.ofNat 64 168) = tbP m
        rw [hws 168 (by decide)]; exact hA.ws (168, tbP m) (by simp [wsT])
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]; exact (eval_ptr rfl 520).trans (r0_fa m rfl)
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 752).trans (r0_fa m rfl)
  · obtain ⟨b0, -, -⟩ := fa_win hpre (o := 512) (n := 200) (by decide)
    refine (word_of_bytesOf hb2 hM1 hM2 ho).trans (keepW hf2 ?_ fun q h => ?_).symm
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [toNat_add_ofNat _ _ (by omega)]; rcases hfr2 q h with h | h <;> omega

end

end

end X86.Pilot.ADGrind
