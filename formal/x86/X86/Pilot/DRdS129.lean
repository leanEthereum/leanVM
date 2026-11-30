module

public import X86.Pilot.DRdS124
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: the sample's permutation (129 to 139)

No challenge is held (the tag word zero), so `sample` takes the held word (zero) and runs `keccak_f` on the state's
lanes (`s129`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round

@[expose] public section

theorem tst_even : ∀ n < 256, n % 2 = 0 →
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) 1#64) 0#64 = true := by decide +kernel

theorem byteLoad [Labels] (E : Env) (r off : Nat) :
    E.load r off 1 = BitVec.ofNat 64 ((E.mem0.get? (E.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  show BitVec.ofInt 64 (Int.ofBytes [(E.mem0.get? (E.base r + BitVec.ofNat 64 (off + 0))).getD 0]) = _
  rw [ofBytes_natCast, BitVec.ofInt_natCast, Nat.add_zero]
  show BitVec.ofNat 64 (Nat.ofBytes [] * 256 + _) = _
  rw [show Nat.ofBytes [] = 0 from rfl, Nat.zero_mul, Nat.zero_add]

theorem fsOf_state (d : DataMem) (p : BitVec 64) :
    (fsOf d p).state = KeccakF.lanesAt d (p + BitVec.ofNat 64 24) := by
  unfold fsOf; rfl

section
variable [XHost] [AllocModel] {K : Nat} {m : MachineData}

/-- **`keccak_f`** on the lanes from the call leaf, to 139. -/
theorem kf_step {k : Nat} {env : Env} {st' : MachineState} (hpre : Pre K m) (hcl : Calls)
    (hpc' : Stop.Ok env k st' (.call X86.Code.F.Keccak256_keccak_f.sym 139))
    (hsp' : rspOf st'.data = B m + BitVec.ofNat 64 8) (hdi' : reg st'.data .rdi = selfOf m + BitVec.ofNat 64 24)
    (hP' : P1 K m st'.data.dmem) (hcf' : CallFrame m (B m) (ws m) st'.data)
    (hg' : word st'.data.dmem (selfOf m) = 0)
    (hst : KeccakF.lanesAt st'.data.dmem (selfOf m + BitVec.ofNat 64 24) = (fs2 m).state)
    (hrbp : reg st'.data .rbp = selfOf m) (hmr : MsgR m st'.data) : Eventually stepX (A139 k K m) st' := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  have hk' := hcf'.kept
  have hsp'' : (rspOf st'.data).toNat = (B m).toNat + 8 := by rw [hsp', toNat_add_ofNat _ _ (by omega)]
  have ha : KeccakF.a st'.data = selfOf m + BitVec.ofNat 64 24 := hdi'
  have haN : (selfOf m + BitVec.ofNat 64 24).toNat = (selfOf m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hG : (Permute.G st'.data).toNat = (B m).toNat + 8 - 288 := by
    unfold Permute.G; rw [toNat_below (by omega), hsp'']
  obtain ⟨hGm, hGn⟩ := part_ok hpre.rd.stk.wMap hpre.rd.stk.wNw hk' (b := Permute.G st'.data) (n := 296)
    (by omega) (by omega)
  have hPk : Permute.Pre st'.data := by
    refine ⟨by rw [ha]; exact (hpre.rd.sMap.shift (o := 24) (n' := 200) (by decide)).of_kept hk',
      by rw [ha]; unfold NoWrap; omega, by omega, hGm, hGn, by rw [ha]; unfold Apart; omega, p1_rc hpre hP',
      hpre.rcNw, by rw [ha]; unfold Apart; omega, by unfold Apart; omega⟩
  refine call_leaf hpc' hcl.kf hPk fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hl2, hfr, hsv⟩ := hq
  have hXk : ∀ q, (InRange (KeccakF.a st'.data) 200 q ∨ InRange (Permute.G st'.data) 288 q) →
      InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32) := by
    rintro q (h | h)
    · left; rw [ha, inRange_iff (by omega), haN] at h; rw [inRange_iff (by omega)]; omega
    · right; rw [inRange_iff (by omega), hG] at h; omega
  refine ⟨hpc2, by rw [hsp2, hsp', ← add_ofNat_add], hcf'.call hsv hfr (p1_words hpre hXk),
    p1_step hpre hP' hfr hXk, ?_, ⟨?_, ?_, ?_, ?_⟩, fun j hj => ?_, ?_⟩
  · exact (hsv.1 .rbp rfl).trans hrbp
  · exact (hsv.1 .r15 rfl).trans hmr.r15
  · exact (hsv.1 .rbx rfl).trans hmr.rbx
  · exact (hsv.1 .r14 rfl).trans hmr.r14
  · exact (hsv.1 .r12 rfl).trans hmr.r12
  · have hAst : KeccakF.A st'.data = (fs2 m).state := by
      show KeccakF.lanesAt st'.data.dmem (KeccakF.a st'.data) = _
      rw [ha]
      exact hst
    rw [add_ofNat_add, ← ha, hl2 j hj, hAst]
  · rw [keepW hfr (by omega) fun q h => by
      rcases h with h | h
      · rw [ha, inRange_iff (by omega), haN] at h; omega
      · rw [inRange_iff (by omega), hG] at h; omega]
    exact hg'

/-- **129 to 139**: the tag word cleared, `keccak_f` on the lanes. -/
theorem s129 {k : Nat} (hp : Placed code k) (hcl : Calls) : S129 k K := by
  intro m st hpre hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  obtain ⟨hBm, hBn⟩ := frameB hpre
  have hk := hA.cf.kept
  have hBm' := hBm.of_kept hk
  have hSm : Mapped st.data.dmem (selfOf m) 232 := hpre.rd.sMap.of_kept hk
  have hSm24 : Mapped st.data.dmem (selfOf m) 24 := hSm.mono (by decide)
  unfold NoWrap at hBn
  let E := Env.ofMachine st.data [(B m, 160), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 139)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E DRdWalks.S129 st.data := by
    have h0 : Match E (init [160, 24] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show reg st.data .r13 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := selfOf m) (n := 24) rfl, hA.r13]; simp
  have hl0 : E.load 1 0 8 = 0 := (load_eq rfl hSm24 (by decide)).trans (by rw [BitVec.add_zero]; exact hA.g0)
  ok_split w129_ok with k1 ax1 cx1 di1 bp1 sp1 r13b ra1 w0b w24b ww1 rg1
  have hev := SpongeModel.byte_even_of_word (hSm.mono (by decide)) hA.g0
  have hb1 : E.load 1 0 1 = BitVec.ofNat 64 ((st.data.dmem.get? (selfOf m)).getD 0).toNat := by
    rw [byteLoad, Env.base_eq (b := selfOf m) (n := 24) rfl, BitVec.add_zero]; rfl
  have htst := tst_even _ (UInt8.toNat_lt _) hev
  walk_leaves hp w129 hwf hA.pc hm [hl0]
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hb1, htst] at hc
    exact absurd hc (by decide)
  · -- `keccak_f` on the lanes.
    have hfw := hm'.sameOutside_within hwf ww1
    have hX : ∀ q, (∃ p ∈ [(0, 8, 16), (0, 24, 32), (1, 0, 8)], ∃ b sz, E.regions[p.1]? = some (b, sz) ∧
        b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
        InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32) := by
      rintro q ⟨p, hp, b, sz, hb, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      all_goals obtain ⟨rfl, rfl⟩ := hb
      all_goals dsimp only at h1 h2
      · right; omega
      · right; omega
      · left; rw [inRange_iff (by omega)]; omega
    have hP' := p1_step hpre hA.p1 hfw hX
    have hcf' := hA.cf.keep hfw (p1_words hpre hX) hm'.df (hm'.kept hwf)
    have hk' := hk.trans (hm'.kept hwf)
    have hg' : word st'.data.dmem (selfOf m) = 0 := by
      have := hm'.word hwf (r := 1) (o := 0) (by rw [rg1]; rfl) rfl (by decide)
      rw [BitVec.add_zero, w0b] at this
      exact this
    have hlan : ∀ j < 25, word st'.data.dmem (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j)) =
        word st.data.dmem (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j)) := fun j hj => by
      refine keepW hfw (by rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      all_goals obtain ⟨rfl, rfl⟩ := hb
      all_goals dsimp only at h1 h2
      all_goals omega
    have hsp' : rspOf st'.data = B m + BitVec.ofNat 64 8 := (reg_of hm' sp1).trans (eval_ptr rfl 8)
    have hdi' : reg st'.data .rdi = selfOf m + BitVec.ofNat 64 24 := by
      rw [show reg st'.data .rdi = _ from reg_of hm' di1]
      show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 24) = _
      rw [hA.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hst : KeccakF.lanesAt st'.data.dmem (selfOf m + BitVec.ofNat 64 24) = (fs2 m).state :=
      (lanesAt_congr hlan).trans ((fsOf_state _ _).symm.trans (congrArg Fs.state hA.fs))
    exact kf_step (env := E) hpre hcl hpc' hsp' hdi' hP' hcf' hg' hst ((reg_of hm' bp1).trans hA.r13)
      ⟨(reg_all hm' k1 (by simp)).trans hA.msgr.r15, (reg_all hm' k1 (by simp)).trans hA.msgr.rbx,
        (reg_all hm' k1 (by simp)).trans hA.msgr.r14, (reg_all hm' k1 (by simp)).trans hA.msgr.r12⟩

end

end

end X86.Pilot.DRd
