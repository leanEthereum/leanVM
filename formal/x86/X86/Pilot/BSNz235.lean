module

public import X86.Pilot.BSNzWalkKit

/-!
# `deferred::bytecode_sums`: `out` written, `free` of the weights

The walk `w235` (`out` at region 1 set to `Vec { cap: 1024, ptr: r, len: 1024 }`; the weights' capacity `13 ps` is
nonzero, so the return without `free` is refuted), `free(w)` by `free_step`: to `A244` (`nz235`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem ws_av235 (m : MachineData) : wordsAvoid (ws m) 0 240 [(0, 8, 16), (1, 0, 24)] = true := rfl

/-- **`out` written, `free` of the weights**: to `A244`. -/
theorem nz235 {k D : Nat} : Nz235 k D := fun ⟨hp, hc⟩ m hpre w r st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz h.nz
  have hps := ps_lt hpre
  have hps0 := hz.ps0
  have hnw : 0 < 16 * nW m := by unfold nW; omega_only [hps0]
  have hn64 : nW m < 2 ^ 64 := by unfold nW; omega_only [hps]
  have oa := hpre.oW
  have og := hpre.oG
  have on := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  have hwk := h.wts.bk
  have hrk := h.rb
  have pO := fresh_apart hwk.fresh hnw hpre.oMap (by decide) hpre.oNw
  have rO := fresh_apart hrk.fresh (by decide) hpre.oMap (by decide) hpre.oNw
  have rB := fresh_apart hrk.fresh (by decide) hBm (by decide) hBn
  have hapw := hwk.apW hpre hnw
  have hrw := hrk.apW hpre (by decide)
  have hwn := hwk.fresh.1
  have hrn := hrk.fresh.1
  have hrg := hrk.fresh.2.2.2
  have hrwa := h.apW
  have hOB : Apart (outOf m) 24 (B m) 240 := by
    unfold Apart; rw [hB]; unfold Apart at oa; omega_only [oa, hW, h0, h1, hk0]
  unfold NoWrap at on b0 hwn hrn
  unfold Apart at oa og pO rO rB hapw hrw hrg hrwa hBg
  let E := Env.ofMachine st.data [(B m, 240), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, trivial⟩
    (List.pairwise_pair.mpr hOB.symm)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S235 st.data := by
    match_with using [S235] [hrsp] [hal]
    all_goals (show st.data.regs.get64 .rbx = _
               rw [h.rbx, Env.base_eq (b := outOf m) (n := 24) rfl, show BitVec.ofInt 64 0 = 0 from rfl]
               exact (BitVec.add_zero _).symm)
  have hl : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (hBm.of_kept hk) ho
  ok_split w235_ok with a0kp a0ax a0bx a0bp a0sp a0r12 a0r13 a0r14 a0r15 a0o16 a0o8 a0o0 a0ww a0rg c1cs c1kp c1ax
    c1di c1sp c1ra c1o16 c1o8 c1o0 c1ww c1rg
  walk_open hp w235 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' : CmpOp.apply .eq .W64 (E.load 0 152 8) (BitVec.ofNat 64 0) = true := hc1.1
    rw [hl 152 (by decide), h.wts.hd.1, eqN, lt64 hn64, lt64 (n := 0) (by decide)] at hc'
    unfold nW at hc'
    simp only [decide_eq_true_eq] at hc'
    omega_only [hc', hps0]
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun q => ((B m).toNat + 8 ≤ q.toNat ∧
      q.toNat < (B m).toNat + 16) ∨ ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 24)) :=
    (hm1.sameOutside_within hwf c1ww).mono fun q ⟨x, hx, b, sz, hb, hq1, hq2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · have hb' : some (B m, 240) = some (b, sz) := hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact .inl ⟨hq1, hq2⟩
      · have hb' : some (outOf m, 24) = some (b, sz) := hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact .inr ⟨hq1, hq2⟩
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    CallFrame.walk h.nf.cf hm1 hwf c1ww (r := 0) (sz := 240) rfl (ws_av235 m) fun q hq hne b sz' hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · have hb' : some (outOf m, 24) = some (b, sz') := hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact hOB
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 c1sp).trans (eval_ptr rfl 8)
  have hdi1 : reg st1.data .rdi = w := (reg_of hm1 c1di).trans ((hl 72 (by decide)).trans h.w72)
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => by
    have e := toNat_add_ofNat base i (by omega_only [b0, hi])
    rw [e] at hx
    rcases hx with hx | hx
    · omega_only [hx, hBg, hi]
    · omega_only [hx, og, hi]
  have hb1 : NBlk m w (16 * nW m) st1.data.dmem := hwk.keep hk1 (hl1 w)
  have hw1 : ∀ x : BitVec 64, x.toNat + 8 ≤ 2 ^ 64 → (x.toNat + 8 ≤ (B m).toNat + 8 ∨ (B m).toNat + 16 ≤ x.toNat) →
      (x.toNat + 8 ≤ (outOf m).toNat ∨ (outOf m).toNat + 24 ≤ x.toNat) → word st1.data.dmem x = word st.data.dmem x :=
    fun x hx h1' h2' => keepW hf1 hx fun q hq => by omega_only [hq, h1', h2']
  have hwo : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym w235.S1.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [c1rg]; rfl) rfl ho
  refine free_step hpre hc.fr hcf1 hpc1 hsp1 hdi1 hb1 hnw
    fun st2 hpc2 hsp2 hcf2 hcs2 hfr2 hlv2 hko2 => .done _ ?_
  have hw2 : ∀ x : BitVec 64, x.toNat + 8 ≤ 2 ^ 64 → (x.toNat + 8 ≤ w.toNat ∨ w.toNat + 16 * nW m ≤ x.toNat) →
      (x.toNat + 8 ≤ base.toNat ∨ base.toNat + size ≤ x.toNat) →
      (x.toNat + 8 ≤ (rspOf m).toNat - 224 - stack ∨ (rspOf m).toNat - 224 ≤ x.toNat) →
      word st2.data.dmem x = word st1.data.dmem x := fun x hx h1' h2' h3' =>
    free_keepW hpre hsp1 hwk.fresh.1 hfr2 hx h1' h2' h3'
  have hwO : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (outOf m + BitVec.ofNat 64 o) =
      word st1.data.dmem (outOf m + BitVec.ofNat 64 o) := fun o ho => by
    have e := toNat_add_ofNat (outOf m) o (by omega_only [on, ho])
    refine hw2 _ (by omega_only [e, on, ho]) ?_ ?_ ?_ <;> rw [e]
    · omega_only [pO, ho]
    · omega_only [og, ho]
    · omega_only [oa, hW, h0, hk0, ho]
  have hne : ∀ q, (m.dmem.get? q).isSome → q ≠ w := fun q hq he => by
    have := hwk.fresh.2.1 0 hnw
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hq
    exact absurd hq (by decide)
  have hrne : r ≠ w := fun he => by rw [he] at hrwa; omega_only [hrwa, hnw]
  refine ⟨hpc2, hsp2, hcf2, ?_, ?_, h.nz, ⟨hrk.ne, ⟨hrk.fresh.1, hrk.fresh.2.1, fun j hj => hko2 _ (fun hx => ?_)
    (hrk.fresh.2.2.1.of_kept hk1 j hj), hrk.fresh.2.2.2⟩, (hlv2 r hrne).trans ((hl1 r).trans hrk.lv)⟩, ?_, ?_, ?_, ?_⟩
  · refine ((h.nf.fr.trans hf1).trans hfr2).mono fun q hq => ?_
    rcases hq with ((hq | hq | hq) | hq | hq) | hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · refine .inr (.inl (frame_in hpre ?_))
      rw [inRange_iff (by omega_only [hB, h0, h1, hk0])]
      omega_only [hq]
    · exact .inl (by rw [inRange_iff on]; exact hq)
    · exact .inr (.inr (.inr (fresh_in hwk.fresh hq)))
    · exact .inr (.inr (.inl hq))
    · obtain ⟨hwn', -, -, -⟩ := win_ok hpre (hk.trans hk1) hsp1
      refine .inr (.inl ?_)
      rw [inRange_iff (by omega_only [hwn', h0, h1, hk0]), hwn'] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · intro q hq
    rw [hlv2 q (hne q hq), hl1 q]
    exact h.nf.lv q hq
  · rw [inRange_iff hwn, toNat_add_ofNat _ _ (by omega_only [hrn, hj])] at hx
    omega_only [hx, hrwa, hj]
  · intro t ht j hj
    have ea : (r + BitVec.ofNat 64 (16 * t + 8 * j)).toNat = r.toNat + (16 * t + 8 * j) :=
      toNat_add_ofNat _ _ (by omega_only [hrn, ht, hj])
    rw [hw2 _ (by omega_only [ea, hrn, ht, hj]) (by rw [ea]; omega_only [hrwa, ht, hj])
      (by rw [ea]; omega_only [hrg, ht, hj]) (by rw [ea]; omega_only [hrw, hW, h0, hk0, ht, hj]),
      hw1 _ (by omega_only [ea, hrn, ht, hj]) (by rw [ea]; omega_only [rB, ht, hj])
        (by rw [ea]; omega_only [rO, ht, hj])]
    exact h.res t ht j hj
  · have := hwO 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    have e0 := hwo 0 (by decide)
    rw [BitVec.add_zero, c1o0] at e0
    rw [e0]
    exact (hl 16 (by decide)).trans h.c16
  · rw [hwO 8 (by decide), hwo 8 (by decide), c1o8]
    exact h.r14
  · rw [hwO 16 (by decide), hwo 16 (by decide), c1o16]
    exact h.rbp

end

end X86.Pilot.BS
