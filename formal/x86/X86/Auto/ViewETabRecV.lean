module

public import X86.Auto.ViewETabKit
public import X86.Auto.ViewMatch
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`'s recursive call over view-native invariants

From `IA` to `IB`: the leaf (`leafR`), the arguments (`At2H.reg0`, `At2H.argA`), the callee's cells matched
(`Sep.sub`), its precondition (`preE`, `ambV`), the call (`At2H.callV`), its effect framed with `high` fresh
(`Views.call`), `low` kept (`VecV.keepV`).
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)
open X86.End (numThreadsAddr inTaskAddr stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {k D : Nat} {m : MachineData}

/-- **The recursive call**, `IA` to `IB`. -/
theorem recE (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) (ih : IHV D m)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J)
    (hA : At2H k m 96 (Ow D m ++ J) cA (IA D m) g st) (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (Nx k D m cB (IB D m)) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hV, hc⟩ := id hA.p
  refine At2H.walkFs hx hp hA wA (by walk_ret) ⟨fun st1 hl hfs1 => ?_, trivial⟩
  obtain ⟨hV1, hk1⟩ := leafR hpre hA rfl hl.1 (by decide +kernel) hV
  have h := hpre.old
  leaf_regs hA hl.1 [hdi := .rdi, hsi := .rsi, hdx := .rdx, hrs := .rsp] [h18, h19, BitVec.add_zero]
  have hn1 : nOf st1.data = nOf m - 10 := by
    unfold nOf; rw [hdx, toNat_addNeg (c := 10) (by decide) (by unfold nOf at h16; omega)]
  have hia : inTaskAddr st1.data = inTaskAddr m := by unfold inTaskAddr; rw [hfs1, hfs]
  have hzr := EqTab.z_rec D (n := nOf m) (by omega)
  have hF := hFb hpre
  have hsp := h.sp
  have hal := h.al
  have hn58 := h.n58
  have hr : rspOf st1.data = Fb m := hrs
  have hK : Z D (nOf st1.data) ≤ stack + cw D m := by rw [hn1]; unfold cw; unfold Z at *; omega
  have hS : Sep st1.data.dmem (ownT D st1.data) (roS st1.data) := by
    sep_sub hV1.sep [EqTableSerial.outOf, rP, K, hdi, hsi, hn1, hia]
      using [winW (d := st1.data) hpre hrs hK, wi_off (o := 160) (l := 16 * (nOf m - 10)) h.rNw (by omega)
        (by omega)]
  refine At2H.callV hA hJ (win hpre) ih recOk rfl (K := Z D (nOf st1.data)) (by omega) hl
    (fun hdf => ⟨⟨by pre_v hS [hr, hF, hn1, hia] using [twV hpre hV1, hdf.trans h.df, h.z32, hpre.ti],
      ambV ha (hfs1.trans hfs) hV1 hS⟩, by omega⟩)
    (fun _ hq => ⟨hq.1.eff, hq.1.saved⟩)
    (fun c hc a ha => by
      rw [List.mem_singleton.mp hc, show EqTableSerial.outOf st1.data = _ from hdi] at ha
      exact At2H.inLim0 hA rfl (lo := 32) (hi := 56) (List.mem_singleton_self _) (by decide) ha) fun st2 hq => ?_
  obtain ⟨hV2, hk2⟩ := hV1.callB hq.1 (I := [0, 2])
    (by match_cells [EqTableSerial.outOf, K, hdi, hn1] using [winW0 (d := st1.data) hpre hrs hK])
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  rw [show szOf st1.data = 16 * hn m by unfold szOf lenOf hn; rw [hn1]] at hV2
  exact ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, q, _, hV2,
    (hc.keepV hV.sep hk1 1 5).keepV hV1.sep hk2 1 5, High.ofPostV hpre hq hdi hn1 hsi h16 hV1.ro⟩

end

end

end X86.Auto.ETab
