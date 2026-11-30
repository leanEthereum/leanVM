module

public import X86.Pilot.NewCall0XSteps17

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's window entry

`vat_push`: a vector `VAt` with one more element written past its length. `env174`: the environment of the walks
from 174 (region 1 the windows vector's first `s + 1` entries, aliased to its header's pointer). `from174g`: one walk
of `w174a..c` (`s < 3`): the power and the length `s + 1` stored, back at 153 at shift `s + 1`.
-/

namespace X86.Pilot.NewCall0XSteps20

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XKit11 X86.Pilot.NewCall0XKit21 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XSteps17
  X86.Pilot.NewCall0XW153

@[expose] public section

variable [AllocModel] {d0 : DataMem}

/-- **A vector with one more element**: the header's capacity and pointer kept, the length one more, the block's
bytes outside the new element kept, the new element's bytes data memory. -/
theorem vat_push {d d' : DataMem} {v : BitVec 64} {es : List V} {x : V} (h : VAt d0 d v es)
    (hc : word d' v = word d v) (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v + 1)
    (hroom : lenAt d v < capAt d v)
    (hb : ∀ j < capAt d v * 16, (j < 16 * lenAt d v ∨ 16 * lenAt d v + 16 ≤ j) →
      d'.get? (ptrAt d v + BitVec.ofNat 64 j) = d.get? (ptrAt d v + BitVec.ofNat 64 j))
    (hm : ∀ j, 16 * lenAt d v ≤ j → j < 16 * lenAt d v + 16 → (d'.get? (ptrAt d v + BitVec.ofNat 64 j)).isSome)
    (hx : word128 d' (ptrAt d v + BitVec.ofNat 64 (16 * lenAt d v)) = x)
    (hlv : live d' (ptrAt d v) = live d (ptrAt d v)) : VAt d0 d' v (es ++ [x]) := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  obtain ⟨hV, hes, hF⟩ := h
  have h0 : capAt d v ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hV.own h0
  have hmap : Mapped d' (ptrAt d v) (capAt d v * 16) := fun j hj => by
    by_cases hj' : j < 16 * lenAt d v ∨ 16 * lenAt d v + 16 ≤ j
    · rw [hb j hj hj']; exact o3 j hj
    · exact hm j (by omega) (by omega)
  refine ⟨⟨by rw [hl, hc']; omega, by rw [hc']; exact hV.capOk, fun _ => ?_⟩, ?_, fun _ => ?_⟩
  · rw [hc', hp, hlv]
    exact ⟨o1, o2, hmap, o4, o5, o6⟩
  · have hk : elV d' (ptrAt d v) (lenAt d v) = vecV d v :=
      DRd.F2.elV_keep fun j hj => hb j (by omega) (.inl hj)
    unfold vecV
    rw [hp, hl, DRd.F2.elV_snoc, hx, hk, hes]
  · have fb := hF h0
    rw [hc', hp]
    exact ⟨fb.pos, fb.nw, hmap, fb.rg, fb.fresh, by rw [hlv]; exact fb.lv⟩

variable [XHost]

/-- The walks from 174: region 1 the windows vector's block's first `s + 1` entries. -/
abbrev env174 (st : MachineState) (m : MachineData) (s : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine st.data [(R m, 3392), (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824), 16 * (s + 1))] (fun _ => 0)
    ret

/-- **The walks' start from 174**: the environment well formed, the state matched. -/
theorem env174_ok {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {s : Nat} {st : MachineState}
    (hX : X174 k m i d0 s st) (ret : BitVec 64) :
    (env174 st m s ret).WF ∧ Match (env174 st m s ret) (I174 s) st.data ∧
      Apart (R m) 3392 (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824)) (16 * (s + 1)) := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hB := hX.xb
  have hlen : lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) = s := by
    have := congrArg List.length hX.vw.2.1
    rwa [vecV_len, lxWin_len (by have := hX.lt; omega)] at this
  have hr := hX.room
  have fb := hX.vw.2.2 (by omega)
  have hsc : 16 * (s + 1) ≤ capAt st.data.dmem (SP m + BitVec.ofNat 64 824) * 16 := by omega
  obtain ⟨hmR, hnR⟩ := mapR hpre hB.cf.kept
  have aRQ : Apart (R m) 3392 (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824)) (16 * (s + 1)) :=
    ((apart_fresh fb.pos (by decide) fb.nw fb.fresh (mapR hpre hB.k0).1).symm).mono (Nat.le_refl _) hsc
  have hwf : (env174 st m s ret).WF :=
    Env.wf_of ⟨⟨hmR, hnR⟩, ⟨fb.map.mono hsc, fb.nw.mono hsc⟩, trivial⟩ (List.pairwise_pair.mpr aRQ)
  refine ⟨hwf, ?_, aRQ⟩
  have h0' : Match (env174 st m s ret) (init [3392, 16 * (s + 1)] [(.rbp, .lit s), (.r15, .lit (s + 1)),
      (.r12, .lit (8 * s)), (.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.rbp, hX.r15, hX.r12, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
      trivial trivial trivial
  have hal : (Sym.load 0 848 8).eval (env174 st m s ret) =
      (env174 st m s ret).base 1 + BitVec.ofInt 64 (0 : Int) := by
    show (env174 st m s ret).load 0 848 8 = _
    rw [load_eq (r := 0) rfl hmR (by decide), Env.base_eq (b := ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824))
      (n := 16 * (s + 1)) rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, ptrAt, sp_r,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (h0'.withAlias hal).withAlign (r := 0) (k := 4)
    (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])

/-- **From 174 to 153**, one walk of `w174a..c`. -/
theorem from174g {k : Nat} (hp : Placed code k) {s : Nat} {S : SState}
    (hw : run code jumps cuts 174 (I174 s) = some [⟨[], S, .at 153⟩]) (hok : ok174 S s = true) (hs3 : s < 3)
    {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hX : X174 k m i d0 s st) :
    Eventually (stepX) (X153 k m i d0 (s + 1)) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.xb
  have hlen : lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) = s := by
    have := congrArg List.length hX.vw.2.1
    rwa [vecV_len, lxWin_len (by omega)] at this
  obtain ⟨hwf, hm, aRQ⟩ := env174_ok hpre hX 0
  obtain ⟨Q, hQ⟩ : ∃ Q, ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) = Q := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, capAt st.data.dmem (SP m + BitVec.ofNat 64 824) = c := ⟨_, rfl⟩
  simp only [env174] at hwf hm
  rw [hQ] at hwf hm aRQ
  have hr := hX.room
  rw [hc] at hr
  have fbw := hX.vw.2.2 (by rw [hc]; omega)
  rw [hQ, hc] at fbw
  have hsc : 16 * (s + 1) ≤ c * 16 := by omega
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have aZ : Apart Q (c * 16) (Z m) (stack + KS + 8) :=
    apart_fresh fbw.pos (by omega_only []) fbw.nw fbw.fresh (z_d0 hpre hB)
  have fnw := fbw.nw
  unfold NoWrap at fnw
  unfold Apart at aZ
  have aRQ' := aRQ
  unfold Apart at aRQ'
  have rgQ := fbw.rg
  unfold Apart at rgQ
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  let E := Env.ofMachine st.data [(R m, 3392), (Q, 16 * (s + 1))] (fun _ => 0) 0
  unfold ok174 at hok
  ok_split hok with kp bp r12 r15 sp l856 le0 le8 ww rg
  walk_open hp hw hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hrq : ∀ {o : Nat}, o < 3392 → (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := fun h => r_off hpre h
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((R m).toNat + 856 ≤ q.toNat ∧ q.toNat < (R m).toNat + 864) ∨
      (Q.toNat + 16 * s ≤ q.toNat ∧ q.toNat < Q.toNat + (16 * s + 16)) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr ⟨h1, h2⟩
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hy => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [hbnw, hj])
    dsimp only at hy
    rw [e] at hy
    rcases hy with hy | hy
    · omega_only [hy, kG, g0, g2, g3, hK, hj]
    · omega_only [hy, rgQ, hj, hsc]
  have hinQ : ∀ q, Q.toNat + 16 * s ≤ q.toNat → q.toNat < Q.toNat + (16 * s + 16) → InRange Q (c * 16) q :=
    fun q h1 h2 => by rw [inRange_iff fbw.nw]; omega_only [h1, h2, hsc]
  have hB1 : XB m i d0 st1 := by
    refine xb_move hpre hB hf1 (fun q hq => ?_) (fun q hq o ho => ?_) (hB.kp.trans (hm1.kept hwf)) hm1.df
      ((reg_of hm1 sp).trans (eval_ptr rfl 16)) fun q _ => by rw [hlv1]
    · rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inr (.inr (fresh_at fbw.fresh (hinQ q h1 h2)))
    · have h832 : (o = 832 ∨ 1072 ≤ o) ∧ o + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega_only [h1, h2, h832]
      · exact fresh_xbO hpre hB fbw.pos fbw.nw fbw.fresh (hinQ q h1 h2) o ho
  have hkf : ∀ o, 16 ≤ o → o < 3392 → (o < 856 ∨ 864 ≤ o) →
      st1.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 => hf1 _ fun h => by
    dsimp only at h
    rw [hrq h2] at h
    rcases h with h | h
    · omega_only [h, h3]
    · omega_only [h, aRQ', h2]
  have hwk : ∀ o, o + 8 ≤ 840 ∨ 848 ≤ o → o + 8 ≤ 3376 →
      word st1.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o h2 h3 => word_congr fun j hj => by
      rw [sp_add]
      exact hkf _ (by omega) (by omega) (by omega)
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  -- The index vector, kept.
  obtain ⟨hVi1, hpi1, hci1⟩ := vat_keepY hpre hB hf1 hX.vi (X := (Q, 16 * (s + 1))) (fun j hj h => by
      rw [sp_add, hrq (by omega)] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega_only [h1, h2, hj]
      · omega_only [h1, h2, aRQ', hj]) (fbw.nw.mono hsc) (fun q hq => by
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inr (by rw [inRange_iff (fbw.nw.mono hsc)]; omega_only [h1, h2])) (fun h1 _ => by
      have := hX.vsep h1 (by rw [hc]; omega)
      rw [hQ, hc] at this
      exact this.mono (Nat.le_refl _) hsc) fun _ => by rw [hlv1]
  -- The windows vector, one more entry.
  have hpw : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) := by
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwk 832 (by decide) (by decide)
  have hlw : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = s + 1 := by
    unfold lenAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, sp_r,
      hm1.word hwf (r := 0) (o := 16 + (824 + 16)) (sz := 3392) (by rw [rg]; rfl) rfl (by omega), l856]
    show (BitVec.ofNat 64 (s + 1)).toNat = _
    rw [BitVec.toNat_ofNat]
    omega
  have hcw : word st1.data.dmem (SP m + BitVec.ofNat 64 824) = word st.data.dmem (SP m + BitVec.ofNat 64 824) :=
    hwk 824 (by decide) (by decide)
  have hcap1 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = capAt st.data.dmem (SP m + BitVec.ofNat 64 824) := by
    unfold capAt; rw [hcw]
  have aQR : Apart Q (c * 16) (R m) 3392 := apart_fresh fbw.pos (by decide) fbw.nw fbw.fresh (mapR hpre hB.k0).1
  unfold Apart at aQR
  have hbk : ∀ j < capAt st.data.dmem (SP m + BitVec.ofNat 64 824) * 16,
      (j < 16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) ∨
        16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) + 16 ≤ j) →
      st1.data.dmem.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) + BitVec.ofNat 64 j) =
        st.data.dmem.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) + BitVec.ofNat 64 j) := fun j hj hj' => by
    rw [hQ]
    rw [hc] at hj
    rw [hlen] at hj'
    have e : (Q + BitVec.ofNat 64 j).toNat = Q.toNat + j := toNat_add_ofNat _ _ (by omega_only [fnw, hj])
    refine hf1 _ fun h => ?_
    dsimp only at h
    rw [e] at h
    rcases h with h | h
    · omega_only [h, aQR, hj]
    · omega_only [h, hj']
  have hbm : ∀ j, 16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) ≤ j →
      j < 16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) + 16 →
      (st1.data.dmem.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) + BitVec.ofNat 64 j)).isSome :=
      fun j h1 h2 => by
    rw [hQ]
    rw [hlen] at h1 h2
    exact hm1.kept hwf _ (fbw.map j (by omega))
  have hbx : word128 st1.data.dmem (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) +
      BitVec.ofNat 64 (16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824))) =
      cnt m.dmem (idxN m.dmem (xT m i) >>> (8 * s) % 256) := by
    rw [hQ, hlen]
    unfold word128
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      hm1.word hwf (r := 1) (o := 16 * s + 8) (sz := 16 * (s + 1)) (by rw [rg]; rfl) rfl (by omega), le8,
      hm1.word hwf (r := 1) (o := 16 * s) (sz := 16 * (s + 1)) (by rw [rg]; rfl) rfl (by omega), le0]
    exact hX.rbx
  have hVw1 := vat_push hX.vw hcw hpw (by rw [hlw, hlen]) (by rw [hlen, hc]; exact hr) hbk hbm hbx
    (by rw [hlv1])
  rw [← lxWin_take _ _ (by omega)] at hVw1
  refine .done _ ⟨hpc1, hB1, by omega, ws_keep hX.ws fun p hp j hj => ?_, reg_of hm1 r12,
    (reg_all hm1 kp (q := .r13) (by simp)).trans (hX.r13.trans (hwk 848 (by decide) (by decide)).symm),
    (reg_all hm1 kp (q := .r14) (by simp)).trans (hX.r14.trans (hwk 856 (by decide) (by decide)).symm),
    reg_of hm1 r15, (reg_of hm1 bp).trans ((hld 24 (by decide)).trans
      (hX.ws (24, _) (List.mem_cons_of_mem _ List.mem_cons_self))),
    hVi1, hVw1, ⟨by rw [hci1]; exact hX.vfit.1, by rw [hcap1]; exact hX.vfit.2⟩, fun h1 h2 => ?_⟩
  · have hp1 : p.1 = 16 ∨ p.1 = 24 := by
      simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    exact hkf _ (by omega) (by omega) (by omega)
  · rw [hci1] at h1
    rw [hcap1] at h2
    rw [hci1, hpi1, hcap1, hpw]
    exact hX.vsep h1 h2
end

end X86.Pilot.NewCall0XSteps20
