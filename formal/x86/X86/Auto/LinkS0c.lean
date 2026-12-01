module

public import X86.Auto.LinkS0b
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: `get_or_insert`

From the join, `get_or_insert(x, chains.len())` on the links: back with the chain `i` (23) and the chains' length
before (24, born at the call).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- Back from `get_or_insert`: the chain, the chains' length. -/
def IG (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d (mB m t) ∧ (g (gv t 23)).toNat = iOf m t ∧ (g (gv t 24)).toNat = (mOf m t).nch

/-- Turn `t`'s guards. -/
theorem okT {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t ≤ 1) : (mOf m t).link1Ok (xOf m t) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · exact hpre.2.1
  · exact hpre.2.2

variable [XHostV] {k : Nat} {m : MachineData}

omit [XHostV] in
/-- A header word at an effect from the entry. -/
theorem hdrMapped (hpre : Pre m) {d : MachineData} {mw : MemW} (he : Ef m (MOf m) d mw) {o n : Nat}
    (hon : o + n ≤ 144) (h0 : 0 < n) : Mapped d.dmem (MOf m + BitVec.ofNat 64 o) n := by
  have hM := hpre.1.memAt
  have hmap := hM.hdrMap he.kept
  have hn : (reg m .rdi).toNat + 144 ≤ 2 ^ 64 := hM.hNw
  show Mapped d.dmem (reg m .rdi + BitVec.ofNat 64 o) n
  exact X86.mapped_sub hmap hM.hNw (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega)

omit [XHostV] in
/-- The chains' length, a `u32`, read as four bytes of its word. -/
theorem nch32 (hpre : Pre m) {d : MachineData} {mw : MemW} (he : Ef m (MOf m) d mw) (h32 : mw.nch < 2 ^ 32) :
    (wordN d.dmem (MOf m + BitVec.ofNat 64 72) 4).toNat = mw.nch := by
  have hw : (word d.dmem (MOf m + BitVec.ofNat 64 72)).toNat = mw.nch := by
    rw [← he.dec]
    show _ = (word d.dmem (at' (at' (MOf m) 56) 16)).toNat
    rw [at_add]
    rfl
  have hv : word d.dmem (MOf m + BitVec.ofNat 64 72) = BitVec.ofNat 64 mw.nch :=
    BitVec.eq_of_toNat_eq (by rw [hw, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  rw [wordN4_ofW (hdrMapped hpre he (by decide) (by decide)) h32 hv, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

attribute [local irreducible] mOf

per_turn [0, 1] shift 20 with [xg := [4, 3], xr := [.rsi, .rdx]] in
omit [AllocModel] [XHostV] in
/-- The key: the cell as a 64-bit value. -/
theorem keyₜ {g : Nat → BitVec 64} (hf : Fixed (E0 m) 96 g) :
    UnOp.apply .trunc .W32 (g xg) = BitVec.ofNat 64 (xOf m tₜ) := by
  apply BitVec.eq_of_toNat_eq
  rw [trunc_toNat, show g xg = reg m xr from hf.regs xr, BitVec.toNat_ofNat]
  show _ = (reg m xr).toNat % 2 ^ 32 % 2 ^ 64
  omega

per_turn [0, 1] shift 20 with [xg := [4, 3]] in
/-- At the call of `get_or_insert`: the `Mem` so far, RDI the links, RSI the cell, RDX the chains' length. -/
theorem preDₜ {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState} (hpre : Pre m)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cDₜ (IJ tₜ m) g st) (hm : Match (cDₜ.envAt k g st.data) wDₜ.S0 st1.data) :
    Ef m (MOf m) st1.data (mA m tₜ) ∧ reg st1.data .rdi = at' (MOf m) 24 ∧
      reg st1.data .rsi = BitVec.ofNat 64 (xOf m tₜ) ∧ (reg st1.data .rdx).toNat = (mA m tₜ).nch := by
  have hdi := regM hA rfl hm (r := .rdi) (o := 24) (by decide +kernel)
  have hok := okT hpre (t := tₜ) (by decide)
  refine ⟨Ef.walk hpre.1.memAt hA.p (hm.sameOutside_within hA.wf (writesWithin_limOf _))
    (fun q h => inLimWin hpre hA rfl (by decide +kernel) h) (hm.kept hA.wf), hdi, ?_, ?_⟩
  · unfold reg
    rw [hm.regs .rsi (.un .trunc .W32 (.var xg)) (by decide +kernel), ev_un, ev_var, vars_envAt]
    exact keyₜ hA.fixed
  · unfold reg
    have hb : (cDₜ.regions g)[1]? = some (MOf m, 144) := by
      rw [Cut.regions_get]
      show some (g 5, 144) = _
      rw [show g 5 = MOf m from hA.fixed.regs .rdi]
    rw [hm.regs .rdx (.load 1 72 4) (by decide +kernel), ev_loadN hb (hpre.1.memAt.hdrMap hA.p.kept)
      (by decide), nch32 hpre hA.p (by rw [mA_nch]; exact Nat.lt_of_succ_lt (ok_nch hok))]

per_turn [0, 1] shift 20 in
/-- **`get_or_insert(x, chains.len())`**: back with the chain. -/
theorem stepDₜ (hp : Placed code k) (hpre : Pre m) (hgoi : GoiSpec) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 (E0 m) J)
    (hA : At2H k (E0 m) 96 (OA m ++ J) cDₜ (IJ tₜ m) g st) :
    Eventually (stepX) (fun st => ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 96 (OA m ++ J) cGₜ (IG tₜ m) g st) st := by
  have hM := hpre.1.memAt
  have hok := okT hpre (t := tₜ) (by decide)
  refine hA.walk hp wDₜ (by walk_ret) ?_
  auto_leaves (fail "no return") (fail "no cut")
    (refine fun st1 hl => (At2H.callOJ hA hJ (allocWin hpre) hgoi (σ0 := [(gₜ(24), .load 1 72 4)])
       (res := [(.rax, gₜ(23))]) (resM := []) (clim := [(0, 0, 8), (1, 0, 144)]) goiOkₜ rfl (K := stack + cW)
       (Nat.le_refl _) ?_ ?_ st1 hl).mono fun st2 ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩
     · intro st1 hm _ _ hdf hr _ _ _ _
       obtain ⟨he1, hdi, hsi, hdx⟩ := preDₜ hpre hA hm
       have hdec := he1.dec
       refine ⟨MOf m, hdi, Ef.callAt hM he1 hdf hr, ?_, ?_, ?_, ?_⟩
       · rw [hsi, BitVec.toNat_ofNat]
         exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by unfold xOf aOf bOf; split <;> omega)
       · rw [hdx, mA_nch]
         exact Nat.lt_of_succ_lt (ok_nch hok)
       · rw [hdec, mA_links]
         exact ok_len hok
       · rw [hdec, mA_links]
         exact ok_l0 hok
     · intro st1 st2 hm hfoot hq
       have hr := At2H.rsp_call hA hm (by decide +kernel : frameCall cDₜ.toCut wDₜ.S0 96 = true)
       obtain ⟨he1, hdi, hsi, hdx⟩ := preDₜ hpre hA hm
       obtain ⟨hrax, he2, hregs⟩ := hq (MOf m) hdi (Ef.callAt hM he1 (hm.df.trans hA.df) hr)
       rw [he1.dec, hsi, hdx] at hrax he2
       obtain ⟨c1, c2, c3, c4⟩ := callFrame hpre hA rfl rfl rfl (by decide +kernel) hfoot he1 hr he2 hregs
       refine ⟨c1, c2, c3, c4, Ef.call hM he1 hr he2, ?_, ?_⟩
       · show (gCH _ [(.rax, gₜ(23))] [] cDₜ cGₜ _ _ st2.data gₜ(23)).toNat = _
         rw [gCH_res]
         exact hrax
       · have hb : (cDₜ.regions g)[1]? = some (MOf m, 144) := by
           rw [Cut.regions_get]
           show some (g 5, 144) = _
           rw [show g 5 = MOf m from hA.fixed.regs .rdi]
         have hl := ev_loadN (k := k) (d := st.data) (o := 72) (w := 4) hb (hM.hdrMap hA.p.kept) (by decide)
         have hn := nch32 hpre hA.p (by rw [mA_nch]; exact Nat.lt_of_succ_lt (ok_nch hok))
         rw [mA_nch, ← hl] at hn
         show (gCH _ [(.rax, gₜ(23))] [] cDₜ cGₜ _ _ st2.data gₜ(24)).toNat = _
         auto_ghosts
         exact hn)

end

end X86.Auto.Link
