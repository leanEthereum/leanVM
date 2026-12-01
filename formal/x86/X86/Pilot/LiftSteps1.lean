module

public import X86.Pilot.LiftGeo
public import X86.Pilot.LiftLemmas
import all X86.Pilot.LiftWalks
public meta import X86.Code.F.New_call_95ffed1d
public meta import X86.Sym

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the entry, `memset`, the patterns' start

The prologue to the first block's head or the exit (`entry`: `wE`, `wP`), `out` zeroed by `memset` (`memsetStep`:
`wM`, `memset`'s contract through `CallFrame.step`), and past it the first pattern or the rings (`zStep`: `wA`). Also
the step lemmas the later modules share: a register a walk keeps (`kp_reg`), `Base` and `Blk` when memory is
unchanged, a zero test (`eqz`).
-/

namespace X86.Pilot.LiftSteps1

open X86.Sym X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo X86.Pilot.LiftLemmas

@[expose] public section

/-! ## Shared step lemmas -/

theorem kp_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : kp S qs = true) (q : Reg64) (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- An equality test with zero of a number below `2 ^ 64`. -/
theorem eqz {c : Nat} (hc : c < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 0) =
      decide (c = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc]

theorem fwd_dmem {m : MachineData} {d d' : DataMem} (h : d' = d) (o : Nat) : fwd m d' o = fwd m d o := by rw [h]

section
variable [XHostV]

omit [XHostV] in
theorem cst_dmem {m : MachineData} {d d' : DataMem} (h : d' = d) (hC : Cst m d) : Cst m d' := by rw [h]; exact hC

omit [XHostV] in
theorem base_dmem {m : MachineData} {st st' : MachineState} (hB : Base m st) (hd : st'.data.dmem = st.data.dmem)
    (hrsp : rspOf st'.data = G m + BitVec.ofNat 64 32) (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hdf : st'.data.df = st.data.df) : Base m st' :=
  ⟨hrsp, hrbp.trans hB.rbp, hB.cf.keep (X := fun _ => False) (fun p _ => by rw [hd]) (fun _ _ _ _ h => h) hdf
    (by rw [hd]; exact Kept.refl _), cst_dmem hd hB.cst⟩

theorem blk_dmem {m : MachineData} {h : Nat} {st st' : MachineState} (hb : Blk m h st)
    (hd : st'.data.dmem = st.data.dmem) : Blk m h st' :=
  ⟨hb.ge, hb.lt, by rw [hd]; exact hb.frame, by rw [hd]; exact hb.done⟩

omit [XHostV] in
theorem outw_dmem {m : MachineData} {d d' : DataMem} (h : d' = d) {f : Nat → Nat → BitVec 64} (hO : OutW m d f) :
    OutW m d' f := by rw [h]; exact hO

/-- The saves and the return address lie above the frame. -/
theorem svWs_G {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    ¬((G m).toNat ≤ (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat ∧
      (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat < (G m).toNat + 2816) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj hL
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hL
  omega

/-! ## The entry -/

omit [XHostV] in
/-- RSP after the prologue's alignment: the frame's base plus 32. -/
theorem rsp_al {m : MachineData} (x : BitVec 64) (hx : x = LiftModel.SA m) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 2784) =
      G m + BitVec.ofNat 64 32 := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (LiftModel.SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

/-! ## `memset` -/

/-- `memset`'s frame: `out` and its red zone below the call's return address. -/
theorem ms_lw {m : MachineData} (hpre : Pre m) {d : MachineData} (hdi : Memset.dst d = G m + BitVec.ofNat 64 736)
    (hdx : Memset.len d = 1024) (hsp : rspOf d = G m + BitVec.ofNat 64 24) {p : BitVec 64}
    (h : InRange (Memset.dst d) (Memset.len d) p ∨ InRange (Memset.zone d) 40 p) : LW m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have e736 := g_add hpre (o := 736) (by decide)
  have hz : (Memset.zone d).toNat = (G m).toNat - 16 := by
    unfold Memset.zone
    rw [hsp, BitVec.toNat_sub, g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  unfold LW
  rcases h with h | h
  · rw [hdi, hdx, inRange_iff (by rw [e736]; omega), e736] at h
    omega
  · rw [inRange_iff (by rw [hz]; omega), hz] at h
    omega

/-! ## The patterns' start -/

/-- The environment of the walk past `memset`: the frame, `Terms`. -/
theorem envA {m : MachineData} (hpre : Pre m) {h : Nat} {st : MachineState} (hb : Blk m h st) (hB : Base m st)
    (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret) LiftWalks.SA st.data ∧
      ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret)
        = tw m o := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := sep hpre
  have hk := hB.cf.kept
  have hR := fxR hpre
  have a1 := g_apart hpre hs.kR.symm
  refine ⟨Env.wf_of ⟨mapG0 hpre hk, ⟨hR.1.of_kept hk, hR.2⟩, trivial⟩ (by simp [a1]), ?_,
    fun o ho => loadIn hpre (Nat.le_of_lt hb.lt) hb.frame hk (r := 1) rfl hR.1 hR.2 hs.kR.symm hs.oR.symm ho⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret)
      (init [2816, 72] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  rw [show (Sym.load 0 48 8).eval (Env.ofMachine st.data [(G m, 2816), (termsP m, 72)] (fun _ => 0) ret) =
    fwd m st.data.dmem 48 from ldG rfl (mapG0 hpre hk).1 (by decide), hB.cst.c48,
    Env.base_eq (b := termsP m) (n := 72) rfl]
  exact (BitVec.add_zero _).symm

end

end

end X86.Pilot.LiftSteps1
