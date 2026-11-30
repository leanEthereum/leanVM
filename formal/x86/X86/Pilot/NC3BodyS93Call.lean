module

public import X86.Pilot.NC3BodyS93Defs
public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.LayerState

/-!
# `product::polynomial`'s pool task (`New_call_3`): the call to `Layer::state`

From the call leaf after either `DIV` (`NC3BodyWalks1.vOk`): `Layer::state`'s contract, back at 127 (`vcall`).
-/

namespace X86.Pilot.NC3BodyS93Call

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyS93Defs

@[expose] public section

/-- The regions from 93: the frame, the saves, the closure, the layer, the witness, the maps' vector. -/
abbrev RV (m : MachineData) : List (BitVec 64 × Nat) :=
  [(F m, 35584), (SA m, 56), (fcP m, 32), (lyP m, 16), (wtP m, 56), (mvP m, 24)]

variable [AllocModel] [XHost]

/-- **The call to `Layer::state`**, from the call leaf with the task's quotient `q` and remainder `r`. -/
theorem vcall {k : Nat} (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post) {c : Cf} {m : MachineData}
    (hpre : Pre m) (hb : B93 m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} {st : MachineState}
    (hM : M93 k c m i j d0 sp bp st) {E : Env}
    (hE : E = Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec)
    (hwf : E.WF) {S : SState} {q r : Sym} (hok : NC3BodyWalks1.vOk S q r = true) {st3 : MachineState}
    (hm3 : Match E S st3.data) (hpc3 : Stop.Ok E k st3 (.call lsL 127)) (hq : q.eval E = sg m j)
    (hr : r.eval E = gb m j) : Eventually stepX (R127 k c m i j d0 sp bp) st3 := by
  subst hE
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hM.bk
  have hI := hB.it
  have hk := hI.fx.cf.kept
  have ht := hb.tp i j hI.ge hI.lt hB.ge hB.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hmL := hb.l.map.of_kept hk
  have hmV := hb.v.map.of_kept hk
  have rd0 : ∀ {a : BitVec 64} {n : Nat}, Rd m a n → ∀ {o : Nat}, o + 8 ≤ n →
      word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun {_ _} hr {_} ho =>
    rdW hpre hI hr (SameOutside.refl _ fun _ => False) (fun _ h => h.elim) ho
  unfold NC3BodyWalks1.vOk at hok
  ok_split hok with hc hdi hsi hdx hcx h12 hkp h152 h184 h176 hww hrg
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  unfold kp at hkp
  have hf3 := frW hm3 hwf hww (m := m) (sz := 35584) rfl (by decide)
  have hk3 := hm3.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 152, 160), (0, 176, 192)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32), (0, 152, 160), (0, 176, 192)]) (by decide) (by decide)
    (by decide)
  have hrbp3 : st3.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm3 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r13, .r14, .r15], st3.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm3 hkp hq
  have hF3 := fx_keep hpre hI.fx hI.k0 hf3 (fun p hp => .inl (hX1 p hp)) hrbp3 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm3.df hk3
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := (reg_of hm3 hsp).trans (eval_ptr rfl 24)
  have hdi3 : st3.data.regs.get64 .rdi = wtP m := by
    rw [reg_of hm3 hdi, show (Sym.load 3 0 8).eval _ = Env.load _ 3 0 8 from rfl, load_eq rfl hmL (by decide),
      rd0 hb.l (by decide), BitVec.add_zero]; rfl
  have hsi3 : st3.data.regs.get64 .rsi = stp m := by
    rw [reg_of hm3 hsi, show (Sym.load 3 8 8).eval _ = Env.load _ 3 8 8 from rfl, load_eq rfl hmL (by decide),
      rd0 hb.l (by decide)]; rfl
  obtain ⟨hP, hblk⟩ := ls_pre hpre hb ht hI hf3 (fun p hp => (hX1 p hp).1) (hk.trans hk3) hdi3 hsi3
    ((reg_of hm3 hdx).trans hq) ((reg_of hm3 hcx).trans hr) hsp3
  refine CallFrame.step hF3.cf hpc3 hls hP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st4 hpc4 hsp4 hq hcf4 hcs4 => .done _ ?_
  obtain ⟨hax, -, hd4, -⟩ := hq
  have hf4 : SameOutside st.data.dmem st4.data.dmem (limF m [(0, 24, 32), (0, 152, 160), (0, 176, 192)]) :=
    fun p hp => by rw [hd4]; exact hf3 p hp
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st4.data.dmem o = (loadSym S.mem 0 o 8).eval
      (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec) := fun o ho => by
    unfold fw
    rw [hd4]
    exact hm3.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have h96 : (Sym.load 0 96 8).eval (Env.ofMachine st.data (RV m) (fun _ => 0) (Host.addrOf (k + 127)).toBitVec) =
      BitVec.ofNat 64 j := by
    rw [show (Sym.load 0 96 8).eval _ = Env.load _ 0 96 8 from rfl, load_eq rfl hmF (by decide)]
    exact hB.w96
  refine ⟨hpc4, bk_keep hpre hB hf4 (fun q h => .inl (hX1 q h)) (fun q h _ => hA1 q h)
      (by rw [rsp_back hsp3 hsp4]) (by rw [hcs4 .rbp rfl]; exact hrbp3)
      (by rw [hcs4 .rbx rfl]; exact hkp' .rbx (by simp)) (by rw [hcs4 .r13 rfl]; exact hkp' .r13 (by simp))
      (by rw [hcs4 .r14 rfl]; exact hkp' .r14 (by simp)) (hcf4.df.trans hI.fx.cf.df.symm) (by rw [hd4]; exact hk3),
    by rw [hcs4 .r15 rfl, hkp' .r15 (by simp)]; exact hM.r15,
    acc_keep hM.acc hB.snb.nw hf4 fun q h hs => ?_, by rw [hax, hblk],
    by rw [hcs4 .r12 rfl, reg_of hm3 h12]; exact eval_ptr rfl 736, ?_, ?_, ?_⟩
  · obtain ⟨b, hb', rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hB.snb.fresh b hb')
  · rw [hW 152 (by decide), h152]
    show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval _) (BitVec.ofNat 64 1) = _
    rw [h96, add1]
  · rw [hW 176 (by decide), h176, show (Sym.load 5 16 8).eval _ = Env.load _ 5 16 8 from rfl,
      load_eq rfl hmV (by decide), rd0 hb.v (by decide)]; rfl
  · rw [hW 184 (by decide), h184, show (Sym.load 5 8 8).eval _ = Env.load _ 5 8 8 from rfl,
      load_eq rfl hmV (by decide), rd0 hb.v (by decide)]; rfl

end

end X86.Pilot.NC3BodyS93Call
