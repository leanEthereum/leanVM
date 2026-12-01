module

public import X86.Pilot.GPowExtShort
public meta import X86.Code.F.Extend_3632611c
public meta import X86.Sym

/-!
# `GPow::extend`: the entry walk

`w0`: the pushes, the trap at `upto ≥ 2^30` (excluded), then `spec_extend_with`'s call when `upto ≥ len`, else the
return (`len = upto + 1` stored when it shrinks): `shortRet`.
-/

namespace X86.Pilot.GPowX

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Cfg X86.Code.F.Extend_3632611c
  X86.Pilot.GPowExtWalks

@[expose] public section

def sewL : Label :=
  "_RNvXs_NtNtCsaWpKMZoDXGk_5alloc3vec16spec_extend_withINtB6_3VecNtNtNtCsfbRHrTo4UN0_17stable_primitives5field6gf2_\
643F64EINtB4_14SpecExtendWithBY_E16spec_extend_withCs7AEUeLLfiuW_10stable_pcs"
def goiL : Label := "_RNvMNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap13get_or_insert"

section
variable [AllocModel]

/-- The places as numbers. -/
structure Geo (m : MachineData) : Prop where
  f : (F m).toNat = (rspOf m).toNat - 48
  w : (WE m).toNat = (rspOf m).toNat - (stack + 280)
  lo : stack + 280 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  al : (rspOf m).toNat % 16 = 8

theorem Pre.geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have h0 := hpre.sp
  have h1 := hpre.wNw
  unfold NoWrap at h1
  have e1 : (WE m).toNat = (rspOf m).toNat - (stack + 280) := toNat_below h0
  exact ⟨toNat_below (by omega), e1, h0, by omega, hpre.al⟩

/-- A range of the window, apart from what the window is apart from. -/
theorem win_apart {m : MachineData} {b x : BitVec 64} {k n : Nat}
    (h : Apart b k (WE m) (stack + 288)) (h1 : (WE m).toNat ≤ x.toNat)
    (h2 : x.toNat + n ≤ (WE m).toNat + (stack + 288)) : Apart b k x n := by
  unfold Apart at h ⊢
  omega_only [h, h1, h2]

/-- A part of the window: data memory (through `Kept`), not wrapping. -/
theorem win_part {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : ∀ q, ¬Fr m.dmem (selfOf m) q →
    (m.dmem.get? q).isSome → (d.get? q).isSome) {x : BitVec 64} {n : Nat} (h1 : (WE m).toNat ≤ x.toNat)
    (h2 : x.toNat + n ≤ (WE m).toNat + (stack + 288)) : Mapped d x n ∧ NoWrap x n := by
  have wn := hpre.wNw
  unfold NoWrap at wn
  have e : x = WE m + BitVec.ofNat 64 (x.toNat - (WE m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega_only [h1, h2, wn])]
    omega_only [h1]
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega_only [h2, wn]⟩
  have hF := fWE hpre (x.toNat - (WE m).toNat + i) (by omega_only [h1, h2, hi])
  have hM := hpre.wMap (x.toNat - (WE m).toNat + i) (by omega_only [h1, h2, hi])
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← e] at hF hM
  exact hk _ hF hM

variable [XHostV]

/-- The entry walk's environment: the frame, the powers' header. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(F m, 56), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 22)).toBitVec

omit [AllocModel] [XHostV] in
theorem hsi_of (m : MachineData) : m.regs.get64 .rsi = BitVec.ofNat 64 (upOf m) := by
  unfold upOf reg
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem EA_load {k : Nat} {m : MachineData} (hpre : Pre m) : (EA k m).load 1 16 8 = BitVec.ofNat 64 (a0 m) := by
  rw [load_eq (r := 1) rfl hpre.gp.sMap (by decide)]
  unfold a0 lenW
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [XHostV] in
/-- The frame within the window. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hk : ∀ q, ¬Fr m.dmem (selfOf m) q → (m.dmem.get? q).isSome → (d.get? q).isSome) :
    Mapped d (F m) 56 ∧ NoWrap (F m) 56 := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  exact win_part hpre hk (by omega_only [gf, gw, glo]) (by omega_only [gf, gw, glo, gtop])

/-- **A short return**: `len = upto + 1` and the pushes written, the registers popped, the return. -/
theorem shortRet {k : Nat} {m : MachineData} (hpre : Pre m) {S : SState} {st : MachineState}
    (hm : Match (EA k m) S st.data) (hwf : (EA k m).WF) (hcs : csOk S = true)
    (hsp : S.reg .rsp = some (.ptr 0 56)) (hww : writesWithin S [(0, 8, 48), (1, 16, 24)] = true)
    (hlen : lenW st.data.dmem (selfOf m) = upOf m + 1) (hu : upOf m < a0 m)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval (EA k m))) : Ret m st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have sn := hpre.gp.sNw
  unfold NoWrap at sn
  obtain ⟨fM, fN⟩ := frame_ok hpre (d := m.dmem) fun _ _ h => h
  have s16 : (selfOf m + BitVec.ofNat 64 16).toNat = (selfOf m).toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have hf : SameOutside m.dmem st.data.dmem (XS m) :=
    (hm.sameOutside_within hwf hww).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      · left
        rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack))]
        dsimp only at h1 h2
        omega_only [h1, h2, gf, gw, glo]
      · right
        rw [inRange_iff (hpre.gp.sNw.shift (by omega) (by omega)), s16]
        dsimp only at h1 h2
        omega_only [h1, h2]
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -⟩ := post_of_inv hpre (Inv.short hpre hf (hm.kept hwf) hlen hu)
  refine ⟨exit_ret (r := 0) rfl fM (o := 48) (by decide) (by unfold F; rw [below_add]) hpc,
    exit_rsp hm rfl hsp (k := 56) ?_, p1, p2, p3, p4, p5, p6, p7, fun r hr => hm.calleeSaved hcs r hr, hm.df⟩
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega_only [glo, (rspOf m).isLt]

/-- **The entry**: the trap excluded, the short returns; the call leaf to `hcall`. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {R : MachineState → Prop}
    (hret : ∀ st, Ret m st → R st)
    (hcall : ∀ st1, Match (EA k m) w0.S1 st1.data → Stop.Ok (EA k m) k st1 (.call sewL 22) →
      a0 m ≤ upOf m → Eventually (stepX) R st1) :
    Eventually (stepX) R ⟨m, Host.addrOf k⟩ := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gp := hpre.gp
  have sW := hpre.aw.hs
  unfold Apart at sW
  have sn := gp.sNw
  unfold NoWrap at sn
  obtain ⟨fM, fN⟩ := win_part hpre (d := m.dmem) (fun _ _ h => h) (x := F m) (n := 56)
    (by omega_only [gf, gw, glo]) (by omega_only [gf, gw, glo, gtop])
  have fS : (F m).toNat + 56 ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 24 ≤ (F m).toNat := by
    omega_only [sW, gf, gw, glo, gtop]
  have hwf : (EA k m).WF := by
    env_with [⟨fM, fN⟩, ⟨gp.sMap, gp.sNw.mono (by omega)⟩] [fS]
  have hrsp : rspOf m = F m + BitVec.ofNat 64 48 := (below_add _ _).symm
  have hm : Match (EA k m) S0 m := by
    match_with using [S0] [hrsp] [gf, glo]
    show m.regs.get64 .rdi = (EA k m).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (EA k m).regions[1]? = some (selfOf m, 24) from rfl),
      show BitVec.ofInt 64 0 = 0 from rfl]
    exact (BitVec.add_zero _).symm
  have hsi := hsi_of m
  have hl := EA_load (k := k) hpre
  have hup := hpre.up
  have hal : a0 m < 2 ^ 64 := (word m.dmem (selfOf m + BitVec.ofNat 64 16)).isLt
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  walk_open hp w0 hwf rfl hm [hsi, hl] [hup, hal] as st1 hm1 hc1 hpc1
  · exact hcall st1 hm1 hpc1 (by leaf_only hc1 [hsi, hl] [hup, hal])
  · have hu : upOf m < a0 m := by leaf_only hc1 [hsi, hl] [hup, hal]
    have hu' : a0 m ≤ upOf m + 1 := by leaf_only hc1 [hsi, hl] [hup, hal]
    have hf := frR hm1 hwf c9 (r := 0) rfl rfl
    have e : word st1.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) :=
      hf.word fun i hi ⟨pr, hpr, h1, h2⟩ => by
        simp only [List.mem_singleton] at hpr
        subst hpr
        dsimp only at h1 h2
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at h1 h2
        omega_only [h1, h2, fS, hi]
    refine .done _ (hret _ (shortRet hpre hm1 hwf c1 c3 w0S2_lim ?_ hu hpc1))
    unfold lenW
    rw [e]
    have : lenW m.dmem (selfOf m) = a0 m := rfl
    unfold lenW at this
    omega
  · have hu : upOf m < a0 m := by leaf_only hc1 [hsi, hl] [hup, hal]
    have e : word st1.data.dmem (selfOf m + BitVec.ofNat 64 16) =
        (loadSym w0.S3.mem 1 16 8).eval (EA k m) := hm1.word hwf (r := 1) (sz := 24) (by rw [d11]; rfl) rfl
      (by decide)
    rw [d4] at e
    refine .done _ (hret _ (shortRet hpre hm1 hwf d1 d3 d10 ?_ hu hpc1))
    unfold lenW
    rw [e]
    show (BinOp.apply .add .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 1)).toNat = _
    rw [hsi]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end

end

end X86.Pilot.GPowX
