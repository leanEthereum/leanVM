module

public import X86.Pilot.ADGrind4
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the nonce absorbed and permuted

The batches' loop (`searchLoop`); the nonce found absorbed into the transcript with tag four (`step196`); its state
permuted (`keccak_f`, `step207`): the lanes are `permN (f1 I) n`.
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The batches' loop**: from batch `b` to the nonce found. -/
theorem searchLoop {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat}
    (hn : IsNonce (f1 (inOf m)) lamBits n) (hn1 : n + 1 < 2 ^ 64) {b : Nat} {st : MachineState}
    (h : L187 k K m n b st) : Eventually stepX (F196 k K m n) st :=
  Sym.loop (Q := F196 k K m n) (fun r st => ∃ b, r = n / 64 - b ∧ L187 k K m n b st)
    (fun _ st ⟨b, hr, hb⟩ => Eventually.mono (turn187 hp hc hpre hn hn1 hb) fun st' h' =>
      h'.elim .inl fun ⟨h', hlt⟩ => .inr ⟨_, by omega, b + 1, rfl, h'⟩)
    ⟨b, rfl, h⟩

/-- After the nonce absorbed (207). -/
structure A207 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 207)
  fs : FsAt m st.data.dmem (ADModel.fsAbsorb (f1 (inOf m)) (BitVec.ofNat 64 n) 0 4)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 n
  r15 : st.data.regs.get64 .r15 = 0
  r12 : st.data.regs.get64 .r12 = fa m 488
  r13 : st.data.regs.get64 .r13 = fa m 744

/-- **The nonce absorbed** (196 to 207). -/
theorem step196 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : F196 k K m n st) : Eventually stepX (A207 k K m n) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 207)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 752 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S196 st.data := by match_with using [S196] [hrsp, hr13] []
  ok_split w196_ok with k0 sp0 r130 r140 mem0 rg0 k1 cx1 dx1 si1 di1 bp1 sp1 r121 r131 r141 r151 ra1 ww1 rg1
  have hax : st.data.regs.get64 .rax = BitVec.ofNat 64 1 := hA.rax
  walk_open hp w196 hwf hA.pc hm [hax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hax' : E.regs .rax = BitVec.ofNat 64 1 := hA.rax
    have h := hc1.1
    simp only [SBool.eval, CmpOp.apply, low, Sym.eval, Width.bits, hax'] at h
    exact absurd h (by decide)
  · have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 di1).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
    have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 n := (reg_of hm1 si1).trans hA.rdx
    have hdx1 : reg st1.data .rdx = 0 := reg_of hm1 dx1
    have hcx1 : reg st1.data .rcx = 4 := reg_of hm1 cx1
    have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
    have hfs1 : FsAt m st1.data.dmem (f1 (inOf m)) := fs_low hpre hA.fs hf1 fun q ⟨p, hp, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at b; omega
    have hP := ab_pre hpre hE1 hsp1 hdi1 hfs1 (f1_pend m)
    refine call_leaf hpc1 hc.ab hP fun st2 hpc2 hsp2 hq => .done _ ?_
    have hfs2 := ab_fs hpre hsp1 hdi1 hP hq hfs1
    rw [hsi1, hdx1, hcx1] at hfs2
    obtain ⟨-, -, hf2, hsv2⟩ := hq
    have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
    refine ⟨gb_call hpre hA.toGB hf1 hf2 (fun q h => ?_) hk1 hsv2 hm1.df hsp2', hpc2, hfs2, ?_, ?_, ?_, ?_⟩
    · rcases h with h | h
      · exact lim_off hpre h (by decide)
      · rcases ab_fr hpre hsp1 hdi1 h with h | h <;> exact off_nat hpre (by omega) (by omega) (by omega)
    · rw [hsv2.1 .rbp rfl, reg_of hm1 bp1]; exact hA.rdx
    · rw [hsv2.1 .r15 rfl, reg_of hm1 r151]; rfl
    · rw [hsv2.1 .r12 rfl, reg_of hm1 r121]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
    · rw [hsv2.1 .r13 rfl, reg_of hm1 r131]; exact (eval_ptr rfl 752).trans (r0_fa m rfl)

/-- After `keccak_f` (210): the nonce's permutation at 512. -/
structure A210 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 210)
  ln : ∀ j < 25, word st.data.dmem (fa m 512 + BitVec.ofNat 64 (8 * j)) = (lane (permN (f1 (inOf m)) n) j).toBitVec
  g0 : word st.data.dmem (fa m 488) = 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 n
  r15 : st.data.regs.get64 .r15 = 0
  r12 : st.data.regs.get64 .r12 = fa m 488
  r13 : st.data.regs.get64 .r13 = fa m 744
  r14 : st.data.regs.get64 .r14 = fa m 512

/-- **The nonce's permutation** (207 to 210). -/
theorem step207 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : A207 k K m n st) : Eventually stepX (A210 k K m n) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 210)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr12 : st.data.regs.get64 .r12 = R0 m + BitVec.ofNat 64 496 := hA.r12.trans (r0_fa m rfl).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 752 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S207 st.data := by match_with using [S207] [hrsp, hr12, hr13] []
  ok_split w207_ok with k207 hdi hsp h12 h13 h14 r0 hww hrg
  walk_open hp w207 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 512 := (reg_of hm1 hdi).trans ((eval_ptr rfl 520).trans (r0_fa m rfl))
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have hfs1 : FsAt m st1.data.dmem (ADModel.fsAbsorb (f1 (inOf m)) (BitVec.ofNat 64 n) 0 4) :=
    fs_low hpre hA.fs hf1 fun q ⟨p, hp, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at b; omega
  refine call_leaf hpc1 hc.kf (kf_pre hpre hE1 hsp1 (by decide) hdi1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hl2, hf2, hsv2⟩ := hq
  have hA1 : KeccakF.a st1.data = fa m 512 := hdi1
  have hG : (Permute.G st1.data).toNat = (R0 m).toNat - 288 := (below_r0 hpre hsp1 (by decide)).1
  obtain ⟨f0, -, -⟩ := fa_win hpre (o := 512) (n := 200) (by decide)
  have hfr2 : ∀ q, (InRange (KeccakF.a st1.data) 200 q ∨ InRange (Permute.G st1.data) 288 q) →
      ((R0 m).toNat + 520 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 720) ∨
        ((R0 m).toNat - 288 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
    intro q h
    rcases h with h | h
    · rw [hA1, inRange_iff (by omega), f0] at h; exact .inl ⟨by omega, by omega⟩
    · rw [inRange_iff (by omega), hG] at h; exact .inr ⟨by omega, by omega⟩
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  refine ⟨gb_call hpre hA.toGB hf1 hf2 (fun q h => ?_) hk1 hsv2 hm1.df hsp2', hpc2, fun j hj => ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rcases h with h | h
    · exact lim_off hpre h (by decide)
    · rcases hfr2 q h with h | h <;> exact off_nat hpre (by omega) (by omega) (by omega)
  · rw [← hA1, hl2 j hj]
    unfold KeccakF.A permN
    rw [hA1, ← fa_off m 488 24, ← hfs1.1]
    rfl
  · rw [keepW hf2 (by rw [fa_nat hpre (by decide)]; omega) fun q h => by
      rw [fa_nat hpre (by decide)]; rcases hfr2 q h with h | h <;> omega]
    exact hfs1.2
  · rw [hsv2.1 .rbp rfl, reg_all hm1 k207 (by simp)]; exact hA.rbp
  · rw [hsv2.1 .r15 rfl, reg_all hm1 k207 (by simp)]; exact hA.r15
  · rw [hsv2.1 .r12 rfl, reg_of hm1 h12]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 752).trans (r0_fa m rfl)
  · rw [hsv2.1 .r14 rfl, reg_of hm1 h14]; exact (eval_ptr rfl 520).trans (r0_fa m rfl)

end

end

end X86.Pilot.ADGrind
