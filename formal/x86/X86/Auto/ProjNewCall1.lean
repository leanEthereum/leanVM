module

public import X86.Auto.ProjNewEntry
public import X86.Auto.Leaf
public import X86.Auto.Outer
public import X86.Auto.EvArith
public import X86.Pilot.FromElemRgProgram
public meta import X86.Auto.ProjNewEntry
public meta import X86.Sym

/-!
# `Projection::new`: the call to `from_elem`
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `from_elem` (cut 1): `q` is `n` zero items in a buffer of capacity `qc` (fresh and registered when
nonempty), every other registry entry at a byte of data memory kept. -/
def Inv1 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (qp : BitVec 64) (qc : Nat), nOf m ≤ qc ∧ qc * 16 < 2 ^ 63 ∧
    (word d.dmem (outP m + BitVec.ofNat 64 520)).toNat = qc ∧
    word d.dmem (outP m + BitVec.ofNat 64 528) = qp ∧
    (word d.dmem (outP m + BitVec.ofNat 64 536)).toNat = nOf m ∧
    (qc ≠ 0 → qp ≠ 0 ∧ Fresh m.dmem d.dmem qp (qc * 16) ∧ live d.dmem qp = some (qc * 16)) ∧
    (∀ t < nOf m, word d.dmem (qp + BitVec.ofNat 64 (16 * t)) = 0 ∧ word d.dmem (qp + BitVec.ofNat 64 (16 * t + 8))
        = 0) ∧
    (∀ q, (qc ≠ 0 → q ≠ qp) → (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q) ∧
    (∀ a, In (termsP m, 72) a → d.dmem.get? a = m.dmem.get? a) ∧
    Eff m.dmem d.dmem [(W m, stack + 400), (outP m + BitVec.ofNat 64 520, 24)] ∧
    g 20 = startW m ∧ g 21 = endW m

omit [XHostV] in
theorem Inv1.congr {m : MachineData} {g g' : Nat → BitVec 64} {d : MachineData} (h20 : g' 20 = g 20)
    (h21 : g' 21 = g 21) (h : Inv1 m g d) : Inv1 m g' d := by
  obtain ⟨qp, qc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨qp, qc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by rw [h20]; exact h11, by rw [h21]; exact h12⟩

omit [XHostV] in
theorem allocWinE (hp : PreV m) : AllocWin m 96 cW := by
  have hc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
  refine ⟨by show stack + 296 + 96 ≤ _; have := hp.sp; omega, ?_, ?_, ?_, hp.df⟩
  · rw [winBase_eq]; exact hc.1.mono (by show stack + 296 ≤ stack + 400; omega)
  · rw [winBase_eq]; exact hc.2.1
  · rw [winBase_eq]; exact hc.2.2

omit [AllocModel] in
theorem region1 : (cE.envAt k (entryG m 96 []) m).regions[1]? = some (outP m, 592) := by
  show ((Cut2.entry 96 [(5, 592), (4, 72)] [] [] _).envAt k (entryG m 96 []) m).regions[1]? = _
  rw [entry_regions, entryCells_eq]
  rfl

omit [AllocModel] in
/-- RDI at the call: the result's `q` header, `520` bytes into it. -/
theorem rdi1 {st1 : MachineState} {S : SState}
    (hm : Match (cE.envAt k (entryG m 96 []) m) S st1.data) (h : S.reg .rdi = some (.ptr 1 520)) :
    reg st1.data .rdi = outP m + BitVec.ofNat 64 520 := by
  rw [reg, hm.regs .rdi _ h]
  show (cE.envAt k (entryG m 96 []) m).base 1 + BitVec.ofInt 64 520 = _
  rw [show BitVec.ofInt 64 520 = BitVec.ofNat 64 520 by decide +kernel]
  have hb : (cE.envAt k (entryG m 96 []) m).regions[1]? = some (outP m, 592) := by
    show ((Cut2.entry 96 [(5, 592), (4, 72)] [] [] _).envAt k (entryG m 96 []) m).regions[1]? = _
    rw [entry_regions, entryCells_eq]
    rfl
  rw [Env.base_eq hb]

/-- RSI at the call: `q`'s length, `terms.patterns.len()` times the range's length. -/
theorem nOf1 {st1 : MachineState} (hp : PreV m)
    (hm : Match (cE.envAt k (entryG m 96 []) m) wE.S0 st1.data) : (reg st1.data .rsi).toNat = nOf m := by
  reg_of hm .rsi as h
  have ld : (cE.envAt k (entryG m 96 []) m).load 2 40 8 = nq m := by
    rw [← ev_ldS]
    exact ev_load (b := m.regs.get64 .rsi) rfl (hp.sep.map (termsP m, 72) (by simp [ro])) (by decide)
  rw [ld] at h
  have e2 : entryG m 96 [] 2 = endW m := rfl
  have e3 : entryG m 96 [] 3 = startW m := rfl
  rw [e2, e3] at h
  unfold nOf nb
  rw [reg, h]
  by_cases c : (endW m).toNat < (startW m).toNat
  · have c' : ¬ (startW m).toNat ≤ (endW m).toNat := by omega
    simp only [c, c', ite_true, ite_false]
    simp
  · have c' : (startW m).toNat ≤ (endW m).toNat := by omega
    simp only [c, c', ite_true, ite_false]

omit [XHostV] in
/-- A byte of `terms` is in none of the owned cells nor the registry. -/
theorem terms_out (hp : PreV m) {a : BitVec 64} (ha : In (termsP m, 72) a) :
    ¬ In (W m, stack + 400) a ∧ ¬ In (outP m, 592) a ∧ ¬ InRange base size a := by
  have hw := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
  have ho := hp.sep.cell (c := (outP m, 592)) (by simp [own])
  have ht := hp.sep.cell (c := (termsP m, 72)) (by simp [ro])
  exact ⟨fun h => not_in_ap (hp.sep.ro _ (by simp [own]) _ (by simp [ro])) hw.2.1 ht.2.1 h ha,
    fun h => not_in_ap (hp.sep.ro _ (by simp [own]) _ (by simp [ro])) ho.2.1 ht.2.1 h ha,
    fun h => not_in_apart ht.2.1 base_nw ht.2.2 ha h⟩

omit [XHostV] in
theorem fb_wi' (hp : PreV m) : Wi (fb m 96, 96) (W m, stack + 400) := by
  have hsp := hp.sp
  have e1 : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hsp])
  have e2 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hsp
  show (W m).toNat ≤ (fb m 96).toNat ∧ (fb m 96).toNat + 96 ≤ (W m).toNat + (stack + 400)
  omega_only [e1, e2, hsp]

theorem step1 (hpl : Placed code k) (hp : PreV m)
    (hfe : Spec (Labels.label X86.Code.F.From_elem_7ea7f35c.sym) FromElemF128.Pre FeRg) :
    Eventually (stepX) (fun st => ∃ J g, J1 m J ∧ At2H k m 96 (allocO m 96 cW ++ J) c1 (Inv1 m) g st)
      ⟨m, Host.addrOf k⟩ := by
  have hE := entryA (k := k) hp
  have hJ0 : J1 m [] := by
    constructor <;> intro o ho <;> simp at ho
  have hE' : At2H k m 96 (allocO m 96 cW ++ []) cE (fun _ _ => True) (entryG m 96 []) ⟨m, Host.addrOf k⟩ := by
    rw [List.append_nil]; exact hE
  refine hE'.walk hpl wE (by walk_ret) ?_
  auto_leaves call
    (refine fun st1 hl => (At2H.callO hE' hJ0 (allocWinE hp) hfe
      (σ0 := []) (res := []) (resM := []) (clim := [(1, 520, 544)]) okFE rfl (K := stack
          + 296) (by unfold cW; omega) ?_ ?_
      st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', _, hJ', h⟩
     · intro st1' hm hk hfoot hdf hrsp hK hWm hWn hWg
       have hrdi := rdi1 (k := k) hm (by decide +kernel)
       have hn := nOf1 hp hm
       have hr1 : (rspOf st1'.data).toNat = (rspOf m).toNat - 96 := by
         have := hp.sp
         rw [hrsp, show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, toNat_below (by omega_only [this])]
       have hW1 : (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)).toNat = (rspOf m).toNat - (stack + 392) := by
         have := hp.sp
         rw [toNat_below hK, hr1]
         omega_only [this]
       have hoc := hp.sep.cell (c := (outP m, 592)) (by simp [own])
       have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
       have hap := hp.sep.ap_own (i := 1) (j := 0) rfl rfl (by decide)
       have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hp.sp
       have hoN : (outP m).toNat + 592 ≤ 2 ^ 64 := hoc.2.1
       have hwN : (W m).toNat + (stack + 400) ≤ 2 ^ 64 := hwc.2.1
       have hapA : Apart (outP m) 592 (W m) (stack + 400) := hap.apart (by omega) (by omega)
       unfold Apart at hapA
       have ho5 : (outP m + BitVec.ofNat 64 520).toNat = (outP m).toNat + 520 := toNat_add_ofNat _ _ (by omega)
       have hsp := hp.sp
       refine ⟨hK, by omega_only [hr1, hp.al, hsp], hWm, hWn, hWg, ?_, ?_, ?_, ?_, ?_, ?_⟩
       · show Mapped st1'.data.dmem (reg st1'.data .rdi) 24
         rw [hrdi]
         intro i hi
         rw [BitVec.add_assoc, ← BitVec.ofNat_add]
         exact hk _ (hoc.1 (520 + i) (by omega))
       · show NoWrap (reg st1'.data .rdi) 24
         rw [hrdi]
         unfold NoWrap
         rw [ho5]
         omega_only [hoN]
       · show Apart (reg st1'.data .rdi) 24 (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)) (stack + 304)
         rw [hrdi]
         unfold Apart
         rw [ho5, hW1]
         omega_only [hapA, hW0, hoN, hwN]
       · show Apart (reg st1'.data .rdi) 24 base size
         rw [hrdi]
         have hg : Apart (outP m) 592 base size := hoc.2.2
         unfold Apart at hg ⊢
         rw [ho5]
         omega_only [hg]
       · show 16 * (reg st1'.data .rsi).toNat ≤ 9223372036854775800
         rw [hn]
         exact hp.n16
       · exact hdf.trans hp.df
     · intro st1' st2 hm hfoot hq
       obtain ⟨⟨⟨hlen, hcap, hc63, hfresh, hzero, -, hsame, hsav⟩, hlv⟩, -⟩ := hq
       have hrdi := rdi1 (k := k) hm (by decide +kernel)
       have hn := nOf1 hp hm
       have hk1 := hE'.kept.trans (hm.kept hE'.wf)
       have hfr := At2H.leafFr hE' rfl hm (by decide +kernel)
       have hlive : live st1'.data.dmem = live m.dmem := by
         have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
         have hg : Apart (W m) (stack + 400) base size := hwc.2.2
         have hwN : (W m).toNat + (stack + 400) ≤ 2 ^ 64 := hwc.2.1
         have hsp := hp.sp
         have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hsp
         have hfb : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hsp])
         have hbN : NoWrap base size := base_nw
         refine live_congr fun i hi => hfr _ fun ⟨c, hc, hin⟩ => ?_
         rw [List.mem_singleton] at hc
         subst hc
         have h1 := (inRange_iff (by unfold NoWrap; omega_only [hsp, hwN, hW0, hfb] : NoWrap (fb m 96) 96)).mp hin
         have hbi : (base + BitVec.ofNat 64 i).toNat = base.toNat + i
             := toNat_add_ofNat _ _ (by unfold NoWrap at hbN; omega)
         unfold Apart at hg
         rw [hbi] at h1
         omega_only [hg, h1, hfb, hW0, hsp, hi]
       have hlen' : word st2.data.dmem (reg st1'.data .rdi + BitVec.ofNat 64 16) = reg st1'.data .rsi := hlen
       rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add] at hlen'
       have hnN : (reg st1'.data .rsi).toNat = nOf m := hn
       have hout := hp.sep.cell (c := (outP m, 592)) (by simp [own])
       have hoN : (outP m).toNat + 592 ≤ 2 ^ 64 := hout.2.1
       have ho5 : (outP m + BitVec.ofNat 64 520).toNat = (outP m).toNat + 520 := toNat_add_ofNat _ _ (by omega)
       refine ⟨?_, hsav, ?_⟩
       · refine hsame.mono fun a h => ?_
         rcases h with h | h | h | h
         · have h' : InRange (outP m + BitVec.ofNat 64 520) 24 a := by rw [← hrdi]; exact h
           have h2 := (inRange_iff (show NoWrap (outP m + BitVec.ofNat 64 520) 24 by
             unfold NoWrap; omega_only [ho5, hoN])).mp h'
           exact .inl ⟨(1, 520, 544), by simp, outP m, 592, region1, by dsimp only; omega_only [ho5, h2, hoN],
             by dsimp only; omega_only [ho5, h2, hoN]⟩
         · exact .inr (.inr (.inl h))
         · exact .inr (.inl h)
         · exact .inr (.inr (.inr (.inl h)))
       · refine ⟨FromElemF128.ptrO st1'.data st2.data, FromElemF128.capO st1'.data st2.data, ?_, hc63, ?_, ?_, ?_,
           ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
         · have hcap' : (reg st1'.data .rsi).toNat ≤ FromElemF128.capO st1'.data st2.data := hcap
           rw [hnN] at hcap'
           exact hcap'
         · show (word st2.data.dmem (outP m + BitVec.ofNat 64 520)).toNat
             = (word st2.data.dmem (reg st1'.data .rdi)).toNat
           rw [hrdi]
         · show word st2.data.dmem (outP m + BitVec.ofNat 64 528) = word st2.data.dmem (reg st1'.data .rdi
             + BitVec.ofNat 64 8)
           rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
         · have : word st2.data.dmem (outP m + BitVec.ofNat 64 536) = reg st1'.data .rsi := hlen'
           rw [this, hnN]
         · intro hc0
           obtain ⟨hne, ⟨hnw, hnone, hmap, hap⟩, hlq⟩ := hfresh hc0
           exact ⟨hne, ⟨hnw, fun i hi => none_kept hk1 (hnone i hi), hmap, hap⟩, hlq⟩
         · intro t ht
           exact hzero t (by show t < (reg st1'.data .rsi).toNat; rw [hnN]; exact ht)
         · intro q hq hdata
           have hcap' : (reg st1'.data .rsi).toNat ≤ FromElemF128.capO st1'.data st2.data := hcap
           rw [hnN] at hcap'
           rw [hlv q (fun hn0 => hq (by omega)) (hk1 q hdata), congrFun hlive q]
         · intro a ha
           obtain ⟨hw, ho, hrg⟩ := terms_out hp ha
           have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
           have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hp.sp
           have htn : NoWrap (termsP m) 72 := (hp.sep.cell (c := (termsP m, 72)) (by simp [ro])).2.1
           have hr1 : (rspOf st1'.data).toNat = (rspOf m).toNat - 96 := by
             have := hp.sp
             have hr : rspOf st1'.data = rspOf m - BitVec.ofNat 64 96 := hE'.rsp_call hm (by decide +kernel)
             rw [hr, toNat_below (by omega_only [this])]
           have hW1 : (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)).toNat = (rspOf m).toNat - (stack + 392) := by
             have := hp.sp
             rw [toNat_below (by omega_only [hr1, this]), hr1]
             omega_only [this]
           have hdata : (m.dmem.get? a).isSome = true := by
             have ha' : (termsP m).toNat ≤ a.toNat ∧ a.toNat < (termsP m).toNat + 72 := (inRange_iff htn).mp ha
             have := hp.sep.map (termsP m, 72) (by simp [ro]) (a.toNat - (termsP m).toNat) (by omega)
             rwa [show termsP m + BitVec.ofNat 64 (a.toNat - (termsP m).toNat) = a from by
               apply BitVec.eq_of_toNat_eq
               rw [toNat_add_ofNat _ _ (by omega)]
               omega] at this
           have h1 : st2.data.dmem.get? a = st1'.data.dmem.get? a := by
             refine hsame a ?_
             rintro (h | h | h | h)
             · refine ho (in_wi (c' := (outP m + BitVec.ofNat 64 520, 24)) ⟨?_, ?_⟩ hout.2.1
                 (by rw [← hrdi]; exact h))
               · show (outP m).toNat ≤ (outP m + BitVec.ofNat 64 520).toNat; omega_only [ho5]
               · show (outP m + BitVec.ofNat 64 520).toNat + 24 ≤ (outP m).toNat + 592; omega_only [ho5]
             · exact hrg h
             · refine hw (in_wi (c' := (rspOf st1'.data - BitVec.ofNat 64 (stack + 296), stack + 296)) ⟨?_,
                 ?_⟩ hwc.2.1 h)
               · show (W m).toNat ≤ (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)).toNat; omega_only [hW1, hW0]
               · show (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)).toNat + (stack + 296) ≤ (W m).toNat + (stack
                   + 400)
                 omega_only [hW1, hW0, hp.sp]
             · have := hk1 a hdata
               rw [h] at this
               cases this
           have h2 : st1'.data.dmem.get? a = m.dmem.get? a := by
             refine hfr a fun ⟨c, hc, hin⟩ => ?_
             rw [List.mem_singleton] at hc
             subst hc
             refine hw (in_wi (c' := (fb m 96, 96)) ⟨?_, ?_⟩ hwc.2.1 hin)
             · show (W m).toNat ≤ (fb m 96).toNat
               have : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hp.sp])
               omega_only [this, hW0, hp.sp]
             · show (fb m 96).toNat + 96 ≤ (W m).toNat + (stack + 400)
               have : (fb m 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega_only [hp.sp])
               omega_only [this, hW0, hp.sp]
           rw [h1, h2]
         · refine ⟨?_, hk1.trans hsav.2.1⟩
           intro a ha
           have hwc := hp.sep.cell (c := (W m, stack + 400)) (by simp [own])
           have hr : rspOf st1'.data = rspOf m - BitVec.ofNat 64 96 := hE'.rsp_call hm (by decide +kernel)
           have hr1 : (rspOf st1'.data).toNat = (rspOf m).toNat - 96 := by
             rw [hr, toNat_below (by omega_only [hp.sp])]
           have hW1 : (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)).toNat = (rspOf m).toNat - (stack + 392) := by
             rw [toNat_below (by omega_only [hr1, hp.sp]), hr1]; omega_only [hp.sp]
           have hW0 : (W m).toNat = (rspOf m).toNat - (stack + 392) := toNat_below hp.sp
           have hdata : (m.dmem.get? a).isSome = true := by
             cases hh : m.dmem.get? a with
             | none => exact absurd (Or.inr (Or.inr hh)) ha
             | some _ => rfl
           have h1 : st2.data.dmem.get? a = st1'.data.dmem.get? a := by
             refine hsame a ?_
             rintro (h | h | h | h)
             · exact ha (Or.inl ⟨(outP m + BitVec.ofNat 64 520, 24), by simp, by rw [← hrdi]; exact h⟩)
             · exact ha (Or.inr (Or.inl h))
             · refine ha (Or.inl ⟨(W m, stack + 400), by simp, in_wi (c' := (rspOf st1'.data - BitVec.ofNat 64 (stack
                 + 296), stack + 296)) ⟨?_, ?_⟩ hwc.2.1 h⟩)
               · show (W m).toNat ≤ (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)).toNat; omega_only [hW1, hW0]
               · show (rspOf st1'.data - BitVec.ofNat 64 (stack + 296)).toNat + (stack + 296) ≤ (W m).toNat + (stack
                   + 400)
                 omega_only [hW1, hW0, hp.sp]
             · have := hk1 a hdata
               rw [h] at this
               cases this
           have h2 : st1'.data.dmem.get? a = m.dmem.get? a := by
             refine hfr a fun ⟨c, hc, hin⟩ => ?_
             rw [List.mem_singleton] at hc
             subst hc
             exact ha (Or.inl ⟨(W m, stack + 400), by simp, in_wi (fb_wi' hp) hwc.2.1 hin⟩)
           rw [h1, h2]
         · refine (gCH_lin (t := .var 3) ?_ ?_ ?_).trans ?_
           all_goals first | decide +kernel | (rw [ev_var]; rfl)
         · refine (gCH_lin (t := .var 2) ?_ ?_ ?_).trans ?_
           all_goals first | decide +kernel | (rw [ev_var]; rfl))

end

end

end X86.Auto.ProjNew
