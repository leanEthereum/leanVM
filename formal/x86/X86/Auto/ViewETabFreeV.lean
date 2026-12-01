module

public import X86.Auto.ViewETabKit
public import X86.Auto.StdVec
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`'s two frees over view-native invariants

Each block, a block of the views, becomes the cut's heap range (`toHeap`, its pointer and size read from its header),
is freed by `At2H.freeJ`, and leaves the views (`Views.free`); the other cells' contents are kept.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHost] [AllocModel] {k D : Nat} {m : MachineData}

open Classical in
/-- **`high` dropped**, `IC` to `IS`. -/
theorem frHE (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : Pre D m) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J) (hA : At2H k m 96 (Ow D m ++ J) cC (IC D m) g st) :
    Eventually (stepX) (Nx k D m cS (IS D m)) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hh, o, hV, hL, hH, hO⟩ := id hA.p
  have hn58 := hpre.old.n58
  have hhl : hn m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hhp : 0 < hn m := Nat.two_pow_pos _
  have hb0 : (cC.envAt k g st.data).regions[0]? = some (g 17, 104) := by
    show (cC.regions g)[0]? = _; rw [Cut.regions_get]; rfl
  have hfm : Mapped st.data.dmem (g 17) 104 := hA.wf.mapped 0 _ _ hb0
  have hw40 : word st.data.dmem (g 17 + BitVec.ofNat 64 40) = hh := by
    rw [Fixed.frame hA.fixed]; have := hH.2.1.2.1; rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hw32 : word st.data.dmem (g 17 + BitVec.ofNat 64 32) = BitVec.ofNat 64 (hn m) := by
    rw [Fixed.frame hA.fixed]; exact hH.2.1.1
  have he : (eH.1.eval (cC.envAt k g st.data), (eH.2.eval (cC.envAt k g st.data)).toNat) = (hh, 16 * hn m) := by
    unfold eH
    rw [ev_load hb0 hfm (by omega), hw40, ev_bin, ev_load hb0 hfm (by omega), hw32, ev_lit, ap_mul]
    congr 1
    have : 16 * hn m ≤ 2 ^ 62 := by unfold hn; exact EqTableSerial.pow_lt (by omega)
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhl,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have hmB : (hh, 16 * hn m) ∈ [(q, 16384), (hh, 16 * hn m), (o, szOf m)] := by simp
  have hA' := toHeap hpre hJ hA (by decide +kernel) (by decide +kernel) (by decide +kernel) he (hV.freshB hmB)
    (by omega)
  refine At2H.walk hp hA' wC (by walk_ret) ⟨fun st' hl => leafNo (fun hc => ?_) st' hl, fun st1 hl => ?_, trivial⟩
  · have h1 : _ = _ := hc.1
    simp only [sev_cmp, ev_load hb0 hfm (by omega : 32 + 8 ≤ 104), ev_lit, cmp_eq, hw32, beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhl] at this
    omega
  obtain ⟨hV1, hk1⟩ := leafR hpre hA' (by decide +kernel) hl.1 (by decide +kernel) hV
  have hdi : reg st1.data .rdi = hh :=
    (hl.1.regs .rdi (.load 0 40 8) (by decide +kernel)).trans (by rw [ev_load hb0 hfm (by omega), hw40])
  have hrs := rspF hA' (by decide +kernel) hl.1 (by decide +kernel)
  have hH0 : ({ cC with heap := cC.heap ++ [eH], hregs := [] } : Cut2H).H k g st.data = [(hh, 16 * hn m)] := by
    show heapOf (cC.heap ++ [eH]) (cC.envAt k g st.data) = _
    rw [show cC.heap = [] by decide +kernel]
    simp only [heapOf, List.nil_append, List.map_cons, List.map_nil]
    rw [he]
  refine (At2H.freeJ hA' (win hpre) hl.1 hl.2.2 hlibc.free rfl frH2 fcH (by decide +kernel) (by rw [hH0]; rfl)
    (by omega) hdi (hV1.lv hmB) hH.1
    (fun i hi => hV.fresh _ hmB _ (DispatchKit.inRange_self (hV.nw (List.mem_append_right _ hmB)) hi))
    fun st2 hq => ⟨aliases_var (by decide +kernel) _ _ _, ?_⟩).mono fun st2 h' => ⟨_, _, J1.filter hJ _, h'⟩
  obtain ⟨-, hq2⟩ := hq
  rw [hdi] at hq2
  obtain ⟨-, hlive, hkeep, hfr, hsv⟩ := hq2 _ (hV1.lv hmB) hH.1
  obtain ⟨hV2, hk2⟩ := hV1.free (B1 := [(q, 16384)]) (B2 := [(o, szOf m)]) (I := [0])
    (.cons ⟨_, rfl, winW0 hpre hrs (K' := stack) (by unfold cw; omega)⟩ .nil)
    (hfr.mono fun a h => h.imp_right (Or.imp_right fun h => ⟨_, List.mem_singleton_self _, h⟩)) hsv.2.1 hlive hkeep
  exact ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, q, o, hV2,
    LowC.keep hV (by simp) ((hk1 1 _ rfl (by decide)).trans (hk2 1 _ rfl (by simp [ownE])))
      ((hk1 5 _ rfl (by decide)).trans (hk2 5 _ rfl (by simp [ownE]))) hL,
    OutC.keep hV (by simp) ((hk1 4 _ rfl (by decide)).trans (hk2 4 _ rfl (by simp [ownE])))
      ((hk1 7 _ rfl (by decide)).trans (hk2 7 _ rfl (by simp [ownE]))) hO⟩

open Classical in
/-- **`low` dropped**, `IS` to `IF`. -/
theorem frLE (hp : Placed code k) (hlibc : Alloc.Libc) (hpre : Pre D m) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J) (hA : At2H k m 96 (Ow D m ++ J) cS (IS D m) g st) :
    Eventually (stepX) (Nx k D m cF (IF D m)) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, o, hV, hL, hO⟩ := id hA.p
  have hb0 : (cS.envAt k g st.data).regions[0]? = some (g 17, 104) := by
    show (cS.regions g)[0]? = _; rw [Cut.regions_get]; rfl
  have hfm : Mapped st.data.dmem (g 17) 104 := hA.wf.mapped 0 _ _ hb0
  have hw16 : word st.data.dmem (g 17 + BitVec.ofNat 64 16) = q := by
    rw [Fixed.frame hA.fixed]; have := hL.2.1.2.1; rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hw8 : word st.data.dmem (g 17 + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024 := by
    rw [Fixed.frame hA.fixed]; exact hL.2.1.1
  have he : (eL.1.eval (cS.envAt k g st.data), (eL.2.eval (cS.envAt k g st.data)).toNat) = (q, 16384) := by
    unfold eL; rw [ev_load hb0 hfm (by omega), hw16, ev_lit]; rfl
  have hmB : (q, 16384) ∈ [(q, 16384), (o, szOf m)] := by simp
  have hA' := toHeap hpre hJ hA (by decide +kernel) (by decide +kernel) (by decide +kernel) he (hV.freshB hmB)
    (by omega)
  refine At2H.walk hp hA' wS (by walk_ret) ⟨fun st' hl => leafNo (fun hc => ?_) st' hl, fun st1 hl => ?_, trivial⟩
  · have h1 : _ = _ := hc.1
    simp only [sev_cmp, ev_load hb0 hfm (by omega : 8 + 8 ≤ 104), ev_lit, cmp_eq, hw8, beq_iff_eq] at h1
    have := congrArg BitVec.toNat h1
    simp at this
  obtain ⟨hV1, hk1⟩ := leafR hpre hA' (by decide +kernel) hl.1 (by decide +kernel) hV
  have hdi : reg st1.data .rdi = q :=
    (hl.1.regs .rdi (.load 0 16 8) (by decide +kernel)).trans (by rw [ev_load hb0 hfm (by omega), hw16])
  have hrs := rspF hA' (by decide +kernel) hl.1 (by decide +kernel)
  have hH0 : ({ cS with heap := cS.heap ++ [eL], hregs := [] } : Cut2H).H k g st.data = [(q, 16384)] := by
    show heapOf (cS.heap ++ [eL]) (cS.envAt k g st.data) = _
    rw [show cS.heap = [] by decide +kernel]
    simp only [heapOf, List.nil_append, List.map_cons, List.map_nil]
    rw [he]
  refine (At2H.freeJ hA' (win hpre) hl.1 hl.2.2 hlibc.free rfl frL2 fcL (by decide +kernel) (by rw [hH0]; rfl)
    (by omega) hdi (hV1.lv hmB) hL.1
    (fun i hi => hV.fresh _ hmB _ (DispatchKit.inRange_self (hV.nw (List.mem_append_right _ hmB)) hi))
    fun st2 hq => ⟨aliases_var (by decide +kernel) _ _ _, ?_⟩).mono fun st2 h' => ⟨_, _, J1.filter hJ _, h'⟩
  obtain ⟨-, hq2⟩ := hq
  rw [hdi] at hq2
  obtain ⟨-, hlive, hkeep, hfr, hsv⟩ := hq2 _ (hV1.lv hmB) hL.1
  obtain ⟨hV2, hk2⟩ := hV1.free (B1 := []) (B2 := [(o, szOf m)]) (I := [0])
    (.cons ⟨_, rfl, winW0 hpre hrs (K' := stack) (by unfold cw; omega)⟩ .nil)
    (hfr.mono fun a h => h.imp_right (Or.imp_right fun h => ⟨_, List.mem_singleton_self _, h⟩)) hsv.2.1 hlive hkeep
  exact ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, o, hV2,
    OutC.keep hV (by simp) ((hk1 4 _ rfl (by decide)).trans (hk2 4 _ rfl (by simp [ownE])))
      ((hk1 6 _ rfl (by decide)).trans (hk2 6 _ rfl (by simp [ownE]))) hO⟩

end

end

end X86.Auto.ETab
