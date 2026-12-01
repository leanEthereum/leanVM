module

public import X86.Auto.ViewETabKit
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`'s recursive call over view-native invariants

From `IA` to `IB`: the leaf (`leafR`), the arguments (`At2H.reg0`, `At2H.argA`), the callee's cells matched
(`Sep.sub`), its precondition (`preE`, `ambV`), the call (`At2H.callV`), its effect framed with `high` fresh
(`Views.call`), `low` kept (`LowC.keep`).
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

omit [XHost] [AllocModel] in
theorem n10 {d : MachineData} (h : reg d .rdx = reg m .rdx + BitVec.ofNat 64 18446744073709551606)
    (h16 : 15 < nOf m) : nOf d = nOf m - 10 := by
  unfold EqTableSerial.nOf at *
  rw [h, BitVec.toNat_add]
  unfold reg at *
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The recursive call**, `IA` to `IB`. -/
theorem recE (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) (ih : IH D m)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J)
    (hA : At2H k m 96 (Ow D m ++ J) cA (IA D m) g st) (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (Nx k D m cB (IB D m)) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hV, hc⟩ := id hA.p
  refine At2H.walkFs hx hp hA wA (by walk_ret) ⟨fun st1 hl hfs1 => ?_, trivial⟩
  obtain ⟨hV1, hk1⟩ := leafR hpre hA rfl hl.1 (by decide +kernel) hV
  have h := hpre.old
  have hdi : EqTableSerial.outOf st1.data = Fb m + BitVec.ofNat 64 32 :=
    At2H.reg0 hA rfl hl.1 (r := .rdi) 32 (by decide +kernel)
  have hrs := rspF hA rfl hl.1 (by decide +kernel)
  have hrP : rP st1.data = rP m + BitVec.ofNat 64 160 := (At2H.argA hl.1 .rsi 19 160 (by decide +kernel)).trans
    (by rw [h19]; rfl)
  have hn1 := n10 ((At2H.argA hl.1 .rdx 18 18446744073709551606 (by decide +kernel)).trans (by rw [h18])) h16
  have hia : inTaskAddr st1.data = inTaskAddr m := by unfold inTaskAddr; rw [hfs1, hfs]
  have hzr := EqTab.z_rec D (n := nOf m) (by omega)
  have hF := hFb hpre
  have hsp := h.sp
  have hn58 := h.n58
  have hK : Z D (nOf st1.data) ≤ stack + cw D m := by rw [hn1]; unfold cw; unfold Z at *; omega
  have hS : Sep st1.data.dmem (ownT D st1.data) (roS st1.data) := hV1.sep.sub (I := [0, 2])
    (J := [6, 7, 8, 9, 10, 11, 12]) (by decide) (.cons ⟨_, rfl, winW hpre hrs hK⟩
      (.cons ⟨_, rfl, by rw [hdi]; exact wi_refl _⟩ .nil))
    (.cons ⟨_, rfl, by rw [hrP, hn1]; exact wi_off h.rNw (by omega) (by omega)⟩ (.cons ⟨_, rfl, wi_refl _⟩
      (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩
        (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, by rw [hia]; exact wi_refl _⟩ .nil))))))) (by decide)
  refine At2H.callV hA hJ (win hpre) ih recOk rfl (K := Z D (nOf st1.data)) (by omega) hl
    (fun hdf => ⟨⟨preE hS (by rw [hrs, hF, hn1]; omega) (by rw [hrs, hF]; have := h.al; omega)
      (by omega) (by omega) (twAt hpre fun c hc => hV1.ro c (List.mem_append_left _ hc)) (hdf.trans h.df) h.z32
      (by rw [hia]; exact hpre.ti), ambV ha (hfs1.trans hfs) hV1 (List.mem_append_right _ (statics_nt m))
      (List.mem_append_right _ (statics_it m)) hS (List.mem_cons_self ..) (List.mem_append_right _ (statics_nt _))
      (List.mem_append_right _ (statics_it _))⟩, by omega⟩) (fun _ hq => postE hq)
    (fun c hc a ha => by
      rw [List.mem_singleton.mp hc, hdi] at ha
      exact At2H.inLim0 hA rfl (lo := 32) (hi := 56) (List.mem_singleton_self _) (by decide) ha) fun st2 hq => ?_
  obtain ⟨hV2, hk2⟩ := hV1.call (postE hq).1 (I := [0, 2]) (.cons ⟨_, rfl, winW0 hpre hrs hK⟩
    (.cons ⟨_, rfl, by rw [hdi]; exact wi_refl _⟩ .nil)) hq.1.2.2.2.2.1 hq.2
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have hb : EqTableSerial.blk st1.data st2.data ∉ [(q, 16384)].map Prod.fst := fun h' => by
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at h'
    have := hV1.rg.blk _ (List.mem_singleton_self _)
    dsimp only at this
    rw [← h', hq.2.was] at this
    cases this
  have hH := High.ofPost hpre hq hdi hn1 hrP h16 hV1.kept (fun c hc => hV1.ro c (List.mem_append_left _ hc))
    (hV1.rg.rest _ hb)
  rw [show szOf st1.data = 16 * hn m by unfold szOf lenOf hn; rw [hn1]] at hV2
  exact ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, q, _, hV2,
    LowC.keep hV (List.mem_singleton_self _) ((hk1 1 _ rfl (by decide)).trans (hk2 1 _ rfl (by decide)))
      ((hk1 5 _ rfl (by decide)).trans (hk2 5 _ rfl (by decide))) hc, hH.b.ne, hH.hd, hH.t⟩

end

end

end X86.Auto.ETab
