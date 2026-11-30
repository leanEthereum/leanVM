module

public import X86.Pilot.NewCall0CSteps35
public import X86.Pilot.NewCall0CRk
public import X86.Pilot.NewCall0CW1833
import all X86.Pilot.NewCall0CW1833
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: `replay_keccak` (1833)

`s1833`: the stream offset to R15, `replay_keccak(&mut transcript, KeccakShape { log_steps: h, depth: 12 }, h)` at
the KECCAK table's height `h` (frame 96, and the heights' block at frame 32, entry 5).
-/

namespace X86.Pilot.NewCall0CSteps37

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1833 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps35

@[expose] public section

variable [AllocModel] [XHost]

/-- **`replay_keccak`** (1833 to 1840). -/
theorem s1833 {k : Nat} (hp : Placed code k)
    (hrk : Spec (Labels.label X86.Code.F.Keccak_replay_keccak.sym) RVKc.PreImg RVKcLv.PostS) : S1833 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, -, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨r, v, x, hTQ, hx, hT⟩ := hX.tq
  have hH := hTQ.hs.hb
  have hnw := hH.nw
  unfold NoWrap at hnw
  have hpR := apart_fresh (by decide) (by decide) hH.nw hH.fresh (mapR hpre hX.cb.k0).1
  unfold Apart at hpR
  let E := Env.ofMachine st.data [(R m, 3392), (word st.data.dmem (R m + BitVec.ofNat 64 32), 48)] (fun _ => 0)
    (Host.addrOf (k + 1840)).toBitVec
  have hwf : E.WF := by env_with [⟨hmR, hnR⟩, ⟨hH.map, hnw⟩] [hpR]
  have hm : Match E S1833c st.data := by
    have h0' : Match E (init [3392, 48] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0'.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias (r := 1) (o := 0) ?_
    show E.load 0 32 8 = _
    rw [load_eq (r := 0) rfl hmR (by decide),
      Env.base_eq (b := word st.data.dmem (R m + BitVec.ofNat 64 32)) (n := 48) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h5 : hsM (cIn m i).z 5 ≤ 30 := hsM_le hTQ.hs.ck (k := 5) (by decide)
  have e2 : tq2 m i v = opt (RV2.lift (RVKc.replayKeccak (cIn m i).z (hsM (cIn m i).z 5) 12
      (hsM (cIn m i).z 5)) x) := by
    unfold tq2
    rw [hx]
    rfl
  have hoff : word st.data.dmem (R m + BitVec.ofNat 64 1568) = BitVec.ofNat 64 x.2.1 := by
    rw [← t336]
    exact hT.off
  ok_split w1833c_ok with kp0 ax0 cx0 dx0 si0 di0 r120 r130 r150 sp0 ra0 rg0 ww0
  walk_open hp w1833c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp0 (q := .r14) (by simp)
  have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp0 (q := .rbp) (by simp)
  have hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (hsM (cIn m i).z 5) :=
    (reg_of hm1 si0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hTQ.hs.w96)
  have hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (hsM (cIn m i).z 5) :=
    (reg_of hm1 cx0).trans ((load_eq (r := 1) rfl hH.map (by decide)).trans (hTQ.hs.hw 5 (by decide)))
  exact rk_call hrk hpre hc h0 hX.cb (lim := [(0, 8, 16)]) (by decide) (frR hm1 hwf ww0 (r := 0) rfl (by decide))
    (hm1.kept hwf) hm1.df hT ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    hsi (by omega) (dep := 12) ((reg_of hm1 dx0).trans rfl) (by decide) (by decide) hcx (by omega) hpc1
    fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 hok2 her2 => .done _ ⟨hpc2, hB2,
      (hcs .r12 rfl).trans ((reg_of hm1 r120).trans (eval_ptr rfl 1232)),
      (hcs .r13 rfl).trans ((reg_of hm1 r130).trans (eval_ptr rfl 1247)),
      ⟨r, v, x, hTQ.keep hpre hX.cb hf2 (fun q hq => hq.elim
          (fun h => .inl (tqok_lim hpre (lim := [(0, 8, 16)]) (by decide) h)) fun h => by
            rcases h with h | h | h | h
            · exact .inl (by unfold TqOk; omega)
            · exact .inl (by unfold TqOk; omega)
            · exact .inl (by unfold TqOk; omega)
            · exact .inr (.inl h))
          hk2 hlv2 ((hcs .rbx rfl).trans hbx) ((hcs .r14 rfl).trans h14) ((hcs .rbp rfl).trans hbp), hx,
        (hcs .r15 rfl).trans ((reg_of hm1 r150).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hoff)),
        fun w hw => hok2 w (e2 ▸ hw), fun hn => her2 (e2 ▸ hn)⟩⟩

end

end X86.Pilot.NewCall0CSteps37
