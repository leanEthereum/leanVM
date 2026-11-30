module

public import X86.Pilot.NewCall0SSteps6
public import X86.Pilot.NewCall0SSteps14
public import X86.Pilot.NewCall0SKit13
public import X86.Pilot.NewCall0SKit19
public import X86.Pilot.NewCall0XSteps5
import all X86.Pilot.NewCall0SW654
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): back from a chain step

`s938`: the next step (917), or after the chain's last step its end stored at its slot `1216 + 16 c` (the walk
`w938b`, the chain bounded) and the next chain (895), or after the last chain the ends' copy to 2240 (`memcpy`, 959).
`ck_lo`: the chains' common facts through a change above the frame's first 1216 bytes.
-/

namespace X86.Pilot.NewCall0SSteps33

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.NewCall0SKit13
  X86.Pilot.NewCall0SKit19 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps4 X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SW654

@[expose] public section

/-- Bytes inside two equal byte ranges. -/
theorem bytes_sub_eq {d d' : DataMem} {a a' : BitVec 64} {n j w : Nat} (h : bytesOf d a n = bytesOf d' a' n)
    (hj : j + w ≤ n) : bytesOf d (a + BitVec.ofNat 64 j) w = bytesOf d' (a' + BitVec.ofNat 64 j) w := by
  obtain ⟨r, rfl⟩ : ∃ r, n = j + (w + r) := ⟨n - j - w, by omega⟩
  rw [bytesOf_add, bytesOf_add, bytesOf_add d', bytesOf_add d'] at h
  have h1 := (List.append_inj h (by simp only [HasherModel.bytesOf_length])).2
  exact (List.append_inj h1 (by simp only [HasherModel.bytesOf_length])).1

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The chains' common facts** through a change above the frame's first 1216 bytes. -/
theorem ck_lo (hpre : Pre m) {l : Nat} {d d' : DataMem} {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hY : ∀ q, Y q → Lo m q) (h : CK m i l d) : CK m i l d' := by
  have hdg : DgAt d' (SP m + BitVec.ofNat 64 320) (enL m i l) := fun j hj => by
    refine (hf _ fun hy => ?_).trans (h.dg j hj)
    have := hY _ hy
    unfold Lo at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, sp_r, r_off hpre (by omega)] at this
    omega
  exact ⟨lf_lo hpre hf hY h.lf, kf_lo hpre hf hY h.kf, h.cw, hdg, ws_lo hpre hf hY h.ws (by simp),
    by rw [bytes_lo hpre hf hY (by decide)]; exact h.cb⟩

/-- **Back from a chain step** (938 to 917, 895 or 959). -/
theorem s938 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S938 k := by
  intro m hpre hP i d0 ⟨l, c, f⟩ st hX
  dsimp only at hX ⊢
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc := hX.cs.lt
  have hf3 := hX.cs.hi
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => BitVec.ofNat 64 c) (Host.addrOf (k + 959)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, trivial⟩ (List.pairwise_singleton _ _)
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have w56 : word st.data.dmem (R m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (16 * c) := by
    rw [show R m + BitVec.ofNat 64 56 = SP m + BitVec.ofNat 64 40 from (sp_r m 40).symm]
    exact hX.cs.ws (40, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have h40 : E.load 0 40 8 = BitVec.ofNat 64 (f + 1) := by
    rw [L 40 (by decide), show R m + BitVec.ofNat 64 40 = SP m + BitVec.ofNat 64 24 from (sp_r m 24).symm]
    exact hX.ws (24, _) List.mem_cons_self
  have h48 : E.load 0 48 8 = BitVec.ofNat 64 c := by
    rw [L 48 (by decide), show R m + BitVec.ofNat 64 48 = SP m + BitVec.ofNat 64 32 from (sp_r m 32).symm]
    exact hX.cs.ws (32, _) List.mem_cons_self
  have hm : Match E S938b st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 224), (.r14, .ptr 0 2256), (.r15, .ptr 0 192),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.cs.r12.trans (sp_r m 208)).trans (eval_ptr rfl 224).symm,
        (hX.cs.r14.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        (hX.cs.r15.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
      |>.withKnownBytes fun j hj => ?_).withBound ?_
    · rw [Env.base_eq (b := R m) (n := 3392) rfl, show R m + BitVec.ofNat 64 (56 + j) =
        R m + BitVec.ofNat 64 56 + BitVec.ofNat 64 j by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      show st.data.dmem.get? (R m + BitVec.ofNat 64 56 + BitVec.ofNat 64 j) =
        some (byteOf (BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 4)) j)
      rw [get?_of_word (mapped_shift hmR (o := 56) (k := 8) (by decide)) hj, w56, shl_nat (by omega) (by decide),
        show c * 2 ^ 4 = 16 * c by omega]
    · show (BitVec.ofNat 64 c).toNat < 64
      rw [BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc
  ok_split w938b_ok with k0 ax0 cx0 di0 sp0 r80 r120 r140 r150 ww0 rg0 k1 cx1 sp1 so1 ww1 rg1 k2 bx2 dx2 si2 di2
    sp2 r122 r142 r152 ra2 so2 ww2 rg2
  walk_open hp w938b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, h40, h48, eqN, BitVec.toNat_ofNat,
    Nat.reducePow, Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at hc1
  all_goals simp -failIfUnchanged only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat] at hc1
  · -- The next step.
    have hf2 : f + 1 < 3 := by omega_only [hc1, hf3]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf ww0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    refine .done _ (.inl ⟨hpc1, sh_dmem hX.sh he hm1.df hsp, ⟨by rw [he]; exact hX.cs.ck, hc,
      by have := hX.cs.lo; omega, hf2, by rw [he]; exact hX.cs.en, by rw [he]; exact hX.cs.ws,
      by rw [he]; exact hX.cs.cbe, (reg_all hm1 k0 (q := .rbp) (by simp)).trans hX.cs.rbp, reg_of hm1 di0,
      by rw [reg_of hm1 r80, he, sp_r]; exact L 32 (by decide),
      by rw [reg_all hm1 k0 (q := .rbx) (by simp), he]; exact hX.cs.rbx,
      by rw [reg_all hm1 k0 (q := .r13) (by simp), he]; exact hX.cs.r13,
      (reg_of hm1 r120).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm),
      (reg_of hm1 r140).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
      (reg_of hm1 r150).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)⟩, by rw [he]; exact hX.v,
      (reg_of hm1 ax0).trans h40⟩)
  · -- The chain's end stored, the next chain.
    have hf2 : f + 1 = 3 := by omega_only [hc1, hf3]
    have hc2 : c + 1 < 64 := by omega_only [hc1, hc]
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 1232, 2256)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hmR1 := (mapR hpre (hkm.trans (hm1.kept hwf))).1
    have hen : EnAt m i l st1.data.dmem (SP m + BitVec.ofNat 64 1216) (c + 1) := fun c' hc' => by
      have e : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c') = R m + BitVec.ofNat 64 (1232 + 16 * c') := by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, slot_bytes_ld hm1 hwf (by rw [rg1]; rfl) hmR hmR1 so1 (X := c) rfl hc (by decide) (by decide)
        (k := c') (by omega)]
      split
      · rename_i h
        subst h
        rw [show R m + BitVec.ofNat 64 192 = SP m + BitVec.ofNat 64 176 from (sp_r m 176).symm, hX.v, hf2]
        rfl
      · rename_i h
        rw [← e]
        exact hX.cs.en c' (by omega)
    refine .done _ (.inr (.inl ⟨hpc1, sh_walk hpre hX.sh hm1 hwf ww1 (by decide) hsp,
      ck_lo hpre hf1 (fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact .inr h1) hX.cs.ck, hc2, hen, ?_⟩))
    rw [reg_of hm1 cx1]
    show BinOp.apply .add .W64 (E.load 0 48 8) (BitVec.ofNat 64 1) = _
    rw [h48, NewCall0XSteps5.add_lit]
  · -- The last chain's end stored, the ends' copy.
    have hf2 : f + 1 = 3 := by omega_only [hc1, hf3]
    have hc63 : c = 63 := by omega_only [hc1, hc]
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 1232, 2256)]) :=
      frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hmR1 := (mapR hpre (hkm.trans hk1)).1
    have hen1 : ∀ c' < 64, bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c')) 16 =
        chainS m.dmem (sT m i) l c' (dgt (enL m i l) c') := fun c' hc' => by
      have e : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c') = R m + BitVec.ofNat 64 (1232 + 16 * c') := by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, slot_bytes_ld hm1 hwf (by rw [rg2]; rfl) hmR hmR1 so2 (X := c) rfl hc (by decide) (by decide)
        (k := c') hc']
      split
      · rename_i h
        subst h
        rw [show R m + BitVec.ofNat 64 192 = SP m + BitVec.ofNat 64 176 from (sp_r m 176).symm, hX.v, hf2]
        rfl
      · rename_i h
        rw [← e]
        exact hX.cs.en c' (by omega)
    refine cpy_call (od := 2240) (os := 1216) (n := 1024) hpre hX.sh hf1
      (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp2).trans (eval_ptr rfl 8))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ((reg_of hm1 di2).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
      ((reg_of hm1 si2).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) (by rw [reg_of hm1 dx2]; rfl) hmc hpc1
      fun st2 hpc2 _ hsh hb hcs hfn _ => .done _ (.inr (.inr ⟨hpc2, hsh, ⟨ck_lo hpre (hf1.trans hfn) (fun q hq => by
        unfold Lo
        rcases hq with ⟨p, hp, h1, h2⟩ | hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega
        · omega) hX.cs.ck,
        (hcs .r12 rfl).trans ((reg_of hm1 r122).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
        (hcs .r14 rfl).trans ((reg_of hm1 r142).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
        (hcs .r15 rfl).trans ((reg_of hm1 r152).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
        (hcs .rbx rfl).trans ((reg_of hm1 bx2).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩,
        fun c' hc' => (bytes_sub_eq hb (by omega)).trans (hen1 c' (by omega))⟩))

end

end X86.Pilot.NewCall0SSteps33
