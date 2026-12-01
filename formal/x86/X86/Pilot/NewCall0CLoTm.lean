module

public import X86.Pilot.NewCall0CRs
public import X86.Pilot.NewCall0CSk
public import X86.Pilot.Tab17ImgProgram
public import X86.Pilot.LayoutOfDefs
public import X86.Pilot.NewCall0XChHmLab
public import X86.Pilot.TmDefs
public import X86.Pilot.TryMapLvDefs
public import X86.Code.F.Try_map_cffc5a46

/-!
# `New_call`: the `try_map` call on the layout's blocks

`TmPostS`: `[&[Block]; 3]::map(layout)`'s postcondition with the registry kept (`TryMapLv.PostLv`: `TryMap.Post`,
every registry entry at a data byte of the entry kept, the layouts' blocks live), which a caller holding live blocks
across the call needs. `tm_call`: from a
walk's call `try_map(&frame 2256, &frame 1184)` (the walk writing the frame off `xbO`), the slices' blocks data
memory, not wrapping, off the registry and new since the head: back with `CB`, the callee-saved registers, every byte
outside `TmY` as at the call, data memory and live blocks kept, and the three layouts at frame 2256, their blocks live.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit

@[expose] public section

variable [AllocModel]

/-- `try_map`'s postcondition with the registry kept. -/
def TmPostS [XHostV] (m m' : MachineData) : Prop := TryMapLv.PostLv m m'

/-- What `try_map` may change, seen from the frame: the stack below 16, the result at frame 2256, the registry,
bytes not data memory at the call. -/
def TmY (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
    ((R m).toNat + 2256 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2352) ∨ InRange base size q ∨ d.get? q = none

variable [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `try_map(&frame 2256, &frame 1184)` call** from a walk's leaf. -/
theorem tm_call {k ret : Nat} {env : Env}
    (htm : Spec (Labels.label X86.Code.F.Try_map_cffc5a46.sym) TryMap.Pre TmPostS)
    (hpre : Pre m) {st st1 : MachineState} (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = vA m 2256)
    (hrsi : reg st1.data .rsi = vA m 1184)
    (hn8 : ∀ t < 3, 8 * TryMap.nT st1.data t ≤ TmWalks.K)
    (hbM : ∀ t < 3, Mapped st1.data.dmem (TryMap.bpT st1.data t) (80 * TryMap.nT st1.data t))
    (hbN : ∀ t < 3, NoWrap (TryMap.bpT st1.data t) (80 * TryMap.nT st1.data t))
    (hbG : ∀ t < 3, TryMap.nT st1.data t ≠ 0 →
      Apart (TryMap.bpT st1.data t) (80 * TryMap.nT st1.data t) base size)
    (hbF : ∀ t < 3, TryMap.nT st1.data t ≠ 0 → ∀ j < 80 * TryMap.nT st1.data t,
      d0.get? (TryMap.bpT st1.data t + BitVec.ofNat 64 j) = none)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Try_map_cffc5a46.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st1.data.dmem st2.data.dmem (TmY m st1.data.dmem) → Kept st1.data.dmem st2.data.dmem →
      (∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) →
      (∀ t < 3, TryMap.LayAt st1.data st2.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) →
      (∀ t < 3, TryMapLv.LvL st1.data st2.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) →
      TryMapLv.LAp st1.data st2.data.dmem (vA m 2256) 0 →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hO : (TryMap.outOf st1.data).toNat = (R m).toNat + 2256 := by
    unfold TryMap.outOf
    rw [hrdi]
    exact r_off hpre (by decide)
  have hA : (TryMap.arrOf st1.data).toNat = (R m).toNat + 1184 := by
    unfold TryMap.arrOf
    rw [hrsi]
    exact r_off hpre (by decide)
  have hst : stack + 376 < 2 ^ 64 := by omega
  have hW : (TryMap.W st1.data).toNat = (R m).toNat + 8 - (stack + 376) := by
    unfold TryMap.W
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
    omega
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hwalk : ∀ q : BitVec 64, (∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
      (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat := fun q ⟨p, hp, h1, h2⟩ => by
    obtain ⟨-, a2, a3⟩ := hl' p hp
    exact ⟨by omega, by omega, fun o ho => by have := a3 o ho; omega⟩
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have sub : ∀ {b : BitVec 64} {n : Nat}, (Z m).toNat ≤ b.toNat → b.toNat + n ≤ (Z m).toNat + (stack + KS + 8) →
      Mapped st1.data.dmem b n ∧ NoWrap b n := fun h1 h2 => part_ok hpre.kMap hpre.kNw hkm1 h1 h2
  have hWd0 := part_ok hpre.kMap hpre.kNw hB.k0 (b := TryMap.W st1.data) (n := stack + 384)
    (by rw [hW]; omega_only [g0, g2, g3, hK]) (by rw [hW]; omega_only [g0, g2, g3, hK])
  have hpre1 : TryMap.Pre st1.data :=
    { sp := by rw [hsp1, hR8]; omega_only [g0, g3, hK]
      al := by rw [hsp1, hR8]; omega_only [g5]
      wMap := (sub (by rw [hW]; omega_only [g0, g2, g3, hK]) (by rw [hW]; omega_only [g0, g2, g3, hK])).1
      wNw := hWd0.2
      wG := by unfold Apart; rw [hW]; omega_only [kG, g0, g2, g3, hK]
      df := hdf1.trans (hB.cf.df.trans hpre.df)
      oMap := (sub (by rw [hO]; omega) (by rw [hO]; omega)).1
      oNw := (sub (by rw [hO]; omega) (by rw [hO]; omega)).2
      oW := by unfold Apart; rw [hO, hW]; omega_only [g0, g3, hK]
      oG := by unfold Apart; rw [hO]; omega_only [kG, g0, g2, g3, hK]
      aMap := (sub (by rw [hA]; omega) (by rw [hA]; omega)).1
      aNw := (sub (by rw [hA]; omega) (by rw [hA]; omega)).2
      aW := by unfold Apart; rw [hA, hW]; omega_only [g0, g3, hK]
      aG := by unfold Apart; rw [hA]; omega_only [kG, g0, g2, g3, hK]
      n8 := hn8
      bMap := hbM
      bNw := hbN
      bW := fun t ht h0 => apart_fresh (by omega) (by omega) (hbN t ht) (hbF t ht h0) hWd0.1
      bG := hbG }
  refine call_leaf hpc htm hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨⟨hlay, hfr, hsv⟩, hlv, hlo, hap⟩ := hQ
  have hWnw : NoWrap (TryMap.W st1.data) (stack + 376) := hWd0.2.mono (by omega)
  have hfr' : SameOutside st1.data.dmem st2.data.dmem (TmY m st1.data.dmem) := hfr.mono fun q hq => by
    rcases hq with h | h | h | h
    · rw [inRange_iff (by rw [hO]; omega), hO] at h
      exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [inRange_iff hWnw, hW] at h
      exact .inl ⟨by omega_only [h, g0, g2, g3, hK], by omega⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre hkm1).1
  have hlv01 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
    have := hwalk _ hw
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) this.1 this.2.1 j hj rfl
  have hB2 : CB m i d0 st2 := cb_move hpre hB (hf1.trans hfr') (fun q hq => by
      rcases hq with h | h
      · have := hwalk q h
        exact .inl (r_in_Z hpre this.1 this.2.1)
      · rcases h with h | h | h | h
        · exact .inl (by rw [inRange_iff g4]; omega_only [h, g0, g2, g3, g4, hK])
        · exact .inl (by rw [inRange_iff g4]; omega_only [h, g0, g2, g3, g4, hK])
        · exact .inr (.inl h)
        · exact .inr (.inr (TryMap.noneOfKept hk01 h)))
    (fun q hq o ho => by
      have hxo : 832 ≤ o ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 2256 ∨ 2352 ≤ o) := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho
        omega
      rcases hq with h | h
      · exact (hwalk q h).2.2 o ho
      · rcases h with h | h | h | h
        · omega
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
        · have := nin_fr hpre hmR1 (.inr h)
          omega)
    (hk01.trans hsv.2.1) (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
    (fun q hq => (hlv q (hk01 q hq)).trans (congrFun hlv01 q))
  have e : TryMap.outOf st1.data = vA m 2256 := hrdi
  refine cont st2 hpc2 hB2 hsv.1 hfr' hsv.2.1 hlv (fun t ht => ?_) (fun t ht => ?_)
    fun t ht t' ht' _ hn hn' => ?_
  · rw [← e]
    exact hlay t ht
  · rw [← e]
    exact hlo t ht
  · rw [← e]
    exact hap t ht t' ht' hn hn'

end

end X86.Pilot.NewCall0CCuts
