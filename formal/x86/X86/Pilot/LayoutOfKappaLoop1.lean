module

public import X86.Pilot.LayoutOfKappaS318
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: the kappas' map, its entry and its facts

From back at `__rust_alloc` (327) to the map's head at column 0 (`stepK327`). A source entry's two cases
(`ent_cases`), every source below 8 (`src_lt`), the model's kappa of a column (`ks_get`), `KFix` through writes to
bytes fresh at `d0` (`KFix.fresh`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- A source entry's two cases, as words. -/
theorem ent_cases {d : DataMem} {b lb : BitVec 64} {j : Nat} (h : ColKappa.entOk d b lb j) :
    (∃ s a, ColKappa.colKappaSources[j]? = some (some (s, a)) ∧ word d (b + BitVec.ofNat 64 (24 * j)) = 1 ∧
      word d (b + BitVec.ofNat 64 (24 * j + 8)) = BitVec.ofNat 64 s ∧
      word d (b + BitVec.ofNat 64 (24 * j + 16)) = ColKappa.adjV lb a) ∨
    ((∀ s a, ColKappa.colKappaSources[j]? ≠ some (some (s, a))) ∧ word d (b + BitVec.ofNat 64 (24 * j)) = 0) := by
  unfold ColKappa.entOk at h
  generalize ColKappa.colKappaSources[j]? = e at h ⊢
  rcases e with _ | _ | ⟨s, a⟩
  · exact .inr ⟨fun _ _ => nofun, h⟩
  · exact .inr ⟨fun _ _ => nofun, h⟩
  · exact .inl ⟨s, a, rfl, h⟩

theorem src_ok : ((List.range 158).all fun j => match ColKappa.colKappaSources[j]? with
    | some (some (s, _)) => decide (s < 8)
    | _ => true) = true := by decide +kernel

theorem src_lt {j s : Nat} {a : ColKappa.Adj} (hj : j < 158) (h : ColKappa.colKappaSources[j]? = some (some (s, a))) :
    s < 8 := by
  have := List.all_eq_true.mp src_ok j (List.mem_range.mpr hj)
  rw [h] at this
  simpa using this

theorem cks_len : ColKappa.colKappaSources.length = 158 := by decide +kernel

theorem ks_len (m : MachineData) : (ksOf m).length = nCols := by
  unfold ksOf kappas
  rw [List.length_map, cks_len]; rfl

theorem ks_get? (m : MachineData) {j : Nat} {e : Option (Nat × ColKappa.Adj)}
    (he : ColKappa.colKappaSources[j]? = some e) :
    (ksOf m)[j]? = some (e.map fun sa => srcVal (lmOf m) (tauOf m) sa.1 + ColKappa.adjV (lbOf m) sa.2) := by
  unfold ksOf kappas
  rw [List.getElem?_map, he]
  rfl

/-- The model's kappa of column `j`. -/
theorem ks_get (m : MachineData) {j : Nat} (hj : j < (ksOf m).length) {e : Option (Nat × ColKappa.Adj)}
    (he : ColKappa.colKappaSources[j]? = some e) :
    (ksOf m)[j] = e.map fun sa => srcVal (lmOf m) (tauOf m) sa.1 + ColKappa.adjV (lbOf m) sa.2 := by
  have := ks_get? m he
  rw [List.getElem?_eq_getElem hj] at this
  exact Option.some.inj this

theorem ws_off' (m : MachineData) : ∀ p ∈ ws m, 888 ≤ p.1 ∧ p.1 + 8 ≤ 944 := ws_off m

theorem fws_off' (m : MachineData) : ∀ p ∈ fws m, 72 ≤ p.1 ∧ p.1 + 8 ≤ 504 := fun p hp =>
  ⟨(fws_off m p hp).1, (fws_off m p hp).2.1⟩

variable [XHost] [AllocModel]

/-- **`KFix` through writes to bytes fresh at `d0`.** -/
theorem KFix.fresh {m : MachineData} (hpre : Pre m) {d0 : DataMem} {st st' : MachineState} (h : KFix m d0 st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ a, X a → d0.get? a = none)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df)
    (hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q) : KFix m d0 st' := by
  have hw : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj hx => by
    have := frame_some hpre h.k0 (o := o) (j := j) (by omega)
    rw [hX _ hx] at this; exact absurd this (by decide)
  exact KFix.step hpre h (h.cf.keep hf (fun p hp => hw p.1 (ws_off m p hp).2) hdf hk)
    (h.fw.keep hf fun p hp => hw p.1 (by have := fws_off m p hp; omega)) hf
    (fun a ha => .inl (.inr (.inr (.inr (hX a ha))))) (fun q _ => hlv q) (h.kd.trans hk)

/-- **To the map's head.** -/
theorem stepK327 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {blk : BitVec 64}
    (st : MachineState) (h : A327 k m d0 blk st) :
    Eventually (stepX) (KL k m d0 blk (reg st.data .rax) 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.fx.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) 0
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hra : st.data.regs.get64 .rax ≠ 0 := h.kb.ne
  walk_open hp k327 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [andZ, eqN] at hc
    exact hra (BitVec.eq_of_toNat_eq (by simpa using hc))
  · ok_split k327_ok with a1kp a1ax a1cx a1dx a1bp a1sp a1mem a1rg
    have hww : writesWithin k327.S1 [] = true := by rw [writesWithin, a1mem]; rfl
    have hf0 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (frR hm1 hwf hww (r := 0) rfl (by decide)).mono fun _ ⟨_, hp, _⟩ => absurd hp (List.not_mem_nil)
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf0 fun _ _ h => h
    have hkp := a1kp
    refine .done _ ⟨hpc1, by decide, ((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m),
      KFix.walk hpre h.fx hm1 hwf hww (by decide) (avoid_of (ws_off' m) (by omega) rfl)
        (avoid_of (fws_off' m) (by omega) rfl),
      of_wsh (WordsAt.walk1 (wsh_of h.vw) hm1 hwf hww (r := 0) rfl (avoid_of (valW_off m) (by omega) rfl) rfl),
      ?_, ?_, ?_,
      (reg_all hm1 hkp (by simp)).trans h.rbx, (reg_of hm1 a1bp), (reg_all hm1 hkp (by simp)).trans h.r14,
      (reg_all hm1 hkp (by simp)).trans h.r15, h.src.keep hf0 (fun _ _ _ _ _ h => h) (fun _ _ h => h) (hlv _),
      h.kb.keep hf0 (fun _ _ h => h) (hlv _), h.ap, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
    · refine (reg_of hm1 a1ax).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rax) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
    · refine (reg_of hm1 a1cx).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 16) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .r15 = blk from h.r15]
    · exact (reg_of hm1 a1dx).trans h.rbx

end

end X86.Pilot.LayoutOf
