module

public import X86.Pilot.WhirCommitPDMDefs
public import X86.Pilot.WhirCommitPDMWalks
public import X86.Pilot.WhirCommitPDSA
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the return

`pdMExitL` (`MExitOkL`; `pdMExit`, `MExitOk`, without the registry): at the loop head with `log_domain + 1` levels, the
last level's one node ends the loop (`y538`'s leaf 0; the `from_elem` leaf refuted): `ProverData` written to `out` (the
codeword's capacity `items << 12`, pointer and length, the levels' `Vec`, `row_words`, `leaf_words`), the pushes popped,
the return with the postcondition. `LevelAt.keep`: a level through a change off its header and block; `freshOut`: a
block of this run misses `out`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDMWalks

@[expose] public section

section
variable [AllocModel]

/-- **A level through a change** off its header and its block. -/
theorem LevelAt.keep {a : Args} {d0 d d' : DataMem} {lp : BitVec 64} {k : Nat} (h : LevelAt a d0 d lp k)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d') (hlv : ∀ q, live d' q = live d q)
    (h1 : ∀ i < 24, ¬X (lp + BitVec.ofNat 64 (24 * k + i)))
    (h2 : ∀ i < 32 * 2 ^ (a.ld - k), ¬X (word d (lp + BitVec.ofNat 64 (24 * k + 8)) + BitVec.ofNat 64 i)) :
    LevelAt a d0 d' lp k := by
  have hw : ∀ o, o + 8 ≤ 24 →
      word d' (lp + BitVec.ofNat 64 (24 * k + o)) = word d (lp + BitVec.ofNat 64 (24 * k + o)) :=
    fun o ho => hf.word fun j hj hx => h1 (o + j) (by omega) (by rwa [← add_ofNat_add, Nat.add_assoc] at hx)
  have hp : word d' (lp + BitVec.ofNat 64 (24 * k + 8)) = word d (lp + BitVec.ofNat 64 (24 * k + 8)) :=
    hw 8 (by omega)
  have hb := h.blk
  refine ⟨?_, ?_, ?_, fun t ht j hj => ?_⟩
  · rw [show 24 * k = 24 * k + 0 from rfl, hw 0 (by omega)]; exact h.cap
  · rw [hw 16 (by omega)]; exact h.len
  · rw [hp]; exact ⟨hb.ne, hb.nw, hb.map.of_kept hk, hb.rg, hb.fresh, (hlv _).trans hb.lv⟩
  · rw [hp, ← h.nodes t ht j hj]
    refine hf.word fun i hi hx => h2 (32 * t + 8 * j + i) ?_ (by rwa [← add_ofNat_add] at hx)
    have : 32 * t + 32 ≤ 32 * 2 ^ (a.ld - k) := by omega
    omega

end

section
variable [XHost] [AllocModel]

/-- A block of this run misses `out`. -/
theorem freshOut {SX : Nat} {m : MachineData} (hpre : Pre SX m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hb : Blk m.dmem d p n) (hn : 0 < n) :
    ∀ i < n, ¬((outOf m).toNat ≤ (p + BitVec.ofNat 64 i).toNat ∧
      (p + BitVec.ofNat 64 i).toNat < (outOf m).toNat + 64) := by
  intro i hi hx
  have h := fresh_apart hpre.oMap hpre.oNw hb.fresh (by decide) hn
  have hnw := hb.nw
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)] at hx
  omega

omit [XHost] [AllocModel] in
/-- The caller's words in the frame. -/
theorem cfPush {m d : MachineData} (h : CallFrame m (G m) (ws m) d) :
    fw m d.dmem 1080 = reg m .rbx ∧ fw m d.dmem 1088 = reg m .r12 ∧ fw m d.dmem 1096 = reg m .r13 ∧
      fw m d.dmem 1104 = reg m .r14 ∧ fw m d.dmem 1112 = reg m .r15 ∧ fw m d.dmem 1120 = reg m .rbp ∧
      fw m d.dmem 1128 = word m.dmem (rspOf m) := by
  have w := h.words
  exact ⟨w (1080, reg m .rbx) (by simp [ws]), w (1088, reg m .r12) (by simp [ws]),
    w (1096, reg m .r13) (by simp [ws]), w (1104, reg m .r14) (by simp [ws]), w (1112, reg m .r15) (by simp [ws]),
    w (1120, reg m .rbp) (by simp [ws]), w (1128, word m.dmem (rspOf m)) (by simp [ws])⟩

/-- **The return**: `y538`'s leaf 0 with `log_domain + 1` levels, the registry's entries and `RegInv` kept. -/
theorem pdMExitRg {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {st : MachineState} (hM : M538 SX k m ((argsOf m).ld + 1) st) : Eventually stepX (RetRg SX m) st := by
  have g := geo hpre (by omega)
  have hfx := hM.fx
  have hk := hfx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hM.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have hld := cn.ld
  have hlb := hM.lb
  have hcap := hM.cap
  have hcb := hM.cb
  have lnw := hlb.nw
  unfold NoWrap at lnw
  have hlo := blk_out hpre hlb (by omega)
  have hfo := fresh_apart hpre.oMap hpre.oNw hlb.fresh (by decide) (by omega)
  have e1 : (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * (argsOf m).ld + 16)).toNat =
      (fw m st.data.dmem 24).toNat + (24 * (argsOf m).ld + 16) := toNat_add_ofNat _ _ (by omega)
  have map1 := frame_part hlb.map hlb.nw (Kept.refl _) (o := 24 * (argsOf m).ld + 16) (n := 8) (by omega) (by omega)
  have oMap : Mapped st.data.dmem (outOf m) 64 := hpre.oMap.of_kept hk
  have oNw := hpre.oNw
  have oNw' := oNw
  unfold NoWrap at oNw'
  let E := Env.ofMachine st.data [(B0 m, 1168), (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * (argsOf m).ld + 16), 8),
    (outOf m, 64)] (fun _ => 0) (Host.addrOf (k + 549)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hBm, hBn⟩, map1, ⟨oMap, oNw⟩] [hBn', e1, lnw, hlo, hfo, oNw', hcap, hSX, g.hB, g.hW, g.sp, g.w0, g.oW]
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 128 := by rw [hM.r12, G_off]
  have hr13 : st.data.regs.get64 .r13 = B0 m + BitVec.ofNat 64 352 := by rw [hM.r13, G_off]
  have hout : E.load 0 296 8 = outOf m := by
    rw [load_eq rfl hBm (by omega), show (296 : Nat) = 280 + 16 from rfl, ← fwB]; exact hfx.w280
  have hm : Match E Y538 st.data := by
    match_with using [Y538] [hr12, hr13, hrsp] [hz0]
    · show st.data.regs.get64 .rax = E.base 1 + BitVec.ofInt 64 8
      rw [hM.rax, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
  have fwE : ∀ o, o + 8 ≤ 1152 → E.load 0 (o + 16) 8 = fw m st.data.dmem o := fun o ho =>
    (load_eq rfl hBm (by omega)).trans (fwB m _ o).symm
  ok_split y538_ok with pops0 rsp0 m56 m48 m16 m8 m0 m32 m24 m40 ww0 rg0
  wc_open hp y538 hwf hM.pc hm [] as st1 hm1 hc1 hpc1
  · -- the return
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 := frR hm1 hwf ww0 (r := 2) rfl rfl
    have hfX : SameOutside st.data.dmem st1.data.dmem
        (fun q => (outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 64) :=
      hf1.mono fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩
    have hW2 : ∀ o, o + 8 ≤ 64 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym y538.S0.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 64) (by rw [rg0]; rfl) rfl ho
    have hlvq : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hfX fun i hi hx => by
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
      rw [e] at hx
      omega_only [hx, hi, g.oG]
    have w0 : word st1.data.dmem (outOf m) = BitVec.ofNat 64 (argsOf m).cwCap := by
      have h := hW2 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, m0] at h
      rw [h]
      show BinOp.apply .shl .W64 (E.load 0 (96 + 16) 8) (BitVec.ofNat 64 12) = _
      have hi := cn.ib
      rw [fwE 96 (by omega), hM.ci, shl_eval _ _ (by decide) (by rw [tnl (by decide)]; omega), tnl (by decide)]
      unfold Args.cwCap
      rw [Nat.mul_comm]
      rfl
    have w8 : word st1.data.dmem (outOf m + BitVec.ofNat 64 8) = fw m st.data.dmem 40 := by
      rw [hW2 8 (by omega), m8]; exact fwE 40 (by omega)
    have w16 : word st1.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (argsOf m).cwLen := by
      rw [hW2 16 (by omega), m16]; exact (fwE 88 (by omega)).trans hM.cl
    have w24 : word st1.data.dmem (outOf m + BitVec.ofNat 64 24) = fw m st.data.dmem 16 := by
      rw [hW2 24 (by omega), m24]; exact fwE 16 (by omega)
    have w32 : word st1.data.dmem (outOf m + BitVec.ofNat 64 32) = fw m st.data.dmem 24 := by
      rw [hW2 32 (by omega), m32]; exact fwE 24 (by omega)
    have w40 : word st1.data.dmem (outOf m + BitVec.ofNat 64 40) = BitVec.ofNat 64 ((argsOf m).ld + 1) := by
      rw [hW2 40 (by omega), m40]; exact (fwE 32 (by omega)).trans hM.len
    have w48 : word st1.data.dmem (outOf m + BitVec.ofNat 64 48) = reg m .rcx := by
      rw [hW2 48 (by omega), m48]; exact (fwE 192 (by omega)).trans hfx.w192
    have w56 : word st1.data.dmem (outOf m + BitVec.ofNat 64 56) = reg m .r8 := by
      rw [hW2 56 (by omega), m56]; exact (fwE 272 (by omega)).trans hM.lw
    have bK : ∀ (p : BitVec 64) (n : Nat), Blk m.dmem st.data.dmem p n → Blk m.dmem st1.data.dmem p n :=
      fun p n hb => ⟨hb.ne, hb.nw, hb.map.of_kept hk1, hb.rg, hb.fresh, (hlvq _).trans hb.lv⟩
    have cBp : 0 < 8 * (argsOf m).cwCap := by
      have := cn.c0; have := cn.it; unfold Args.cwCap; unfold Args.items at *; omega
    have hres : Res m st1.data.dmem := by
      refine ⟨w0, w16, w40, w48, w56, by rw [w8]; exact bK _ _ hM.cB, fun i hi => ?_, by rw [w24]; exact hM.cap,
        by rw [w32, w24]; exact bK _ _ hlb, fun kk hkk => ?_⟩
      · rw [w8, ← hM.cw i hi]
        have := cn.it
        exact word_congr fun j hj => hfX _ (by
          rw [← add_ofNat_add]
          exact freshOut hpre hM.cB cBp (8 * i + j) (by unfold Args.cwCap; unfold Args.items at *; omega))
      · rw [w32]
        have hl := hM.lv kk (by omega)
        refine hl.keep hfX hk1 hlvq (fun i hi => freshOut hpre hlb (by omega) (24 * kk + i) (by omega))
          fun i hi => freshOut hpre hl.blk (by omega) i hi
    refine .done _ ⟨exit_ret (r := 0) (o := 1144) rfl hBm (by decide) ?_ hpc1, exit_rsp hm1 rfl rsp0 ?_, ⟨⟨hres, ?_,
      ?_, hk.trans hk1, hm1.df.trans hfx.cf.df⟩, fun q hq => (hlvq q).trans (hfx.lv q hq)⟩,
      rgOf hlvq hk1 ∘ hfx.rg⟩
    · rw [show (1144 : Nat) = 1128 + 16 from rfl, ← G_off]
      exact (cfPush hfx.cf).2.2.2.2.2.2
    · unfold B0; bv_omega
    · intro q hq
      refine (hfX q fun hx => hq (.inl ?_)).trans (hfx.fr q fun hx => hq (.inr hx))
      rw [inRange_iff oNw']; exact hx
    · refine exit_saved hm1 rfl hBm pops0 (fun p hp => ?_) fun q hq hn => ?_
      · simp only [popsW, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩
        · rw [show (1096 : Nat) = 1080 + 16 from rfl, ← G_off]; exact (cfPush hfx.cf).1
        · rw [show (1104 : Nat) = 1088 + 16 from rfl, ← G_off]; exact (cfPush hfx.cf).2.1
        · rw [show (1112 : Nat) = 1096 + 16 from rfl, ← G_off]; exact (cfPush hfx.cf).2.2.1
        · rw [show (1120 : Nat) = 1104 + 16 from rfl, ← G_off]; exact (cfPush hfx.cf).2.2.2.1
        · rw [show (1128 : Nat) = 1112 + 16 from rfl, ← G_off]; exact (cfPush hfx.cf).2.2.2.2.1
        · rw [show (1136 : Nat) = 1120 + 16 from rfl, ← G_off]; exact (cfPush hfx.cf).2.2.2.2.2.1
      · exfalso
        apply hn
        have h := calleeSaved_mem hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [popsW]
  · -- `from_elem`: refuted, the last level has one node
    exfalso
    have h : (SBool.cmp .ult .W64 (.load 1 0 8) (.lit 2)).eval E = false := hc1.1
    have hl1 : E.load 1 0 8 = BitVec.ofNat 64 1 := by
      rw [load_eq (r := 1) rfl map1.1 (by omega), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have := (hM.lv (argsOf m).ld (by omega)).len
      rw [Nat.sub_self, Nat.pow_zero] at this
      exact this
    simp only [SBool.eval, Sym.eval, hl1, CmpOp.apply, low_W64, BitVec.ult] at h
    exact absurd h (by decide)

/-- **The return**: `y538`'s leaf 0 with `log_domain + 1` levels, the registry's entries kept. -/
theorem pdMExitL {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {st : MachineState} (hM : M538 SX k m ((argsOf m).ld + 1) st) : Eventually stepX (RetL SX m) st :=
  (pdMExitRg hp hSX hpre hM).mono fun _ h => h.retL

/-- **The return**: `y538`'s leaf 0 with `log_domain + 1` levels. -/
theorem pdMExit {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {st : MachineState} (hM : M538 SX k m ((argsOf m).ld + 1) st) : Eventually stepX (Ret SX m) st :=
  (pdMExitL hp hSX hpre hM).mono fun _ h => h.ret

end

end

end X86.Pilot.WhirCommit
