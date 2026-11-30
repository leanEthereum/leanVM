module

public import X86.Pilot.NewCall0SKit4
public import X86.Pilot.NewCall0SKit13
public import X86.Pilot.NewCall0SKit14
import all X86.Pilot.NewCall0W2
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the secrets' loop exit

`s641`: after secret `c`'s push, the next secret (back to 635) or, after the 24th, FORS's head: the bottom key's leaf
(`lf0 << 24`, 32 bits) at 32 and its tree (`bswap(index) << 8`) at 40, both big endian.
-/

namespace X86.Pilot.NewCall0SSteps26

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SKit14
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W2

@[expose] public section

theorem idxS_lt (d : DataMem) (T : BitVec 64) : idxS d T < 2 ^ 64 := by
  have h1 := UInt8.toNat_lt ((hmsgB d T).getD 33 0)
  have h2 := Nat.mod_lt (((hmsgB d T).getD 30 0).toNat * 65536 + ((hmsgB d T).getD 31 0).toNat * 256 +
    ((hmsgB d T).getD 32 0).toNat) (show 0 < 2 ^ 18 by decide)
  simp only [idxS]
  omega

variable [AllocModel] [XHost]

/-- **The next secret or FORS's head** (641 to 635 or 654). -/
theorem s641 {k : Nat} (hp : Placed code k) : S641 k := by
  intro m hpre _ i d0 c st hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, -⟩ := mapR hpre hkm
  have hc := hX.lt
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (224 + 176 * c) := hX.rbx (by decide)
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hkm 0
  have hm : Match E S641 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 912), (.r14, .ptr 0 112), (.r15, .ptr 0 272),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.fk.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.r14.trans (sp_r m 96)).trans (eval_ptr rfl 112).symm,
        (hX.r15.trans (sp_r m 256)).trans (eval_ptr rfl 272).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w641_ok with kp0 bx0 sp0 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 dx1 sp1 r121 r131 r141 r151 m48 m56 ww rg1
  have hc' : c < 24 := hc
  walk_open hp w641 hwf hX.pc hm [hbx] [hc'] as st1 hm1 hc1 hpc1
  · -- The next secret.
    have hne : 176 + (224 + 176 * c) ≠ 4448 := by leaf_only hc1 [hbx] [hc']
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    refine .done _ (.inl ⟨hpc1, sh_dmem hX.sh he hm1.df hsp,
      ⟨by rw [he]; exact hX.fk.ws, by rw [he]; exact hX.fk.lv, (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.fk.rbp,
        (reg_of hm1 r130).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)⟩,
      by omega, by rw [he]; exact hX.w32, fun _ => ?_,
      (reg_of hm1 r120).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 r140).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm),
      (reg_of hm1 r150).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm)⟩)
    rw [reg_of hm1 bx0]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 176) (st.data.regs.get64 .rbx) = _
    rw [hbx, add_r, ← BitVec.ofNat_add]
    congr 1
    omega
  · -- FORS's head.
    have heq : 176 + (224 + 176 * c) = 4448 := by leaf_only hc1 [hbx] [hc']
    have hc23 : c + 1 = 24 := by omega
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 48, 64)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
    have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w641.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg1]; rfl) rfl ho
    have hsh : SH m i d0 (hsF m.dmem (sT m i) 0) st := by
      have e : hsF m.dmem (sT m i) 0 = hsSec m.dmem (sT m i) 24 := by
        simp only [hsF, List.range_zero, List.foldl_nil]
      rw [e, ← hc23]
      exact hX.sh
    have hix : word st.data.dmem (R m + BitVec.ofNat 64 264) = BitVec.ofNat 64 (ixS m i) := by
      rw [show R m + BitVec.ofNat 64 264 = SP m + BitVec.ofNat 64 248 from (sp_r m 248).symm]
      exact hX.fk.ws (248, BitVec.ofNat 64 (ixS m i))
        (by unfold tF; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hlf : word st.data.dmem (R m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (lf0 m.dmem (sT m i)) := by
      rw [show R m + BitVec.ofNat 64 48 = SP m + BitVec.ofNat 64 32 from (sp_r m 32).symm]
      exact hX.w32 _ List.mem_cons_self
    have htr : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 40) 8 = be64 (tr0 m.dmem (sT m i)) := by
      rw [sp_r, bytes8 (NewCall0SBytes.mapped_shift hmR1 (by decide)), W 56 (by decide), m56]
      show lo8 (BinOp.apply .shl .W64 (UnOp.apply .bswap .W64 (E.load 0 264 8)) (BitVec.ofNat 64 8)) = _
      rw [load_eq (r := 0) rfl hmR (by decide), hix, be64_bswap_shl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show ixS m i < 2 ^ 64 from idxS_lt _ _)]
      rfl
    have hlf1 : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 32) 4 = be32 (lf0 m.dmem (sT m i)) := by
      rw [sp_r, bytes4_word (NewCall0SBytes.mapped_shift hmR1 (by decide)), W 48 (by decide), m48]
      show (List.range 4).map (byteOf (BinOp.apply .shl .W32 (E.load 0 48 8) (BitVec.ofNat 64 24))) = _
      rw [load_eq (r := 0) rfl hmR (by decide), hlf]
      exact be32_shl24 (Nat.mod_lt _ (by decide))
    refine .done _ (.inr ⟨hpc1, sh_walk hpre hsh hm1 hwf ww (by decide) hsp,
      ⟨fk_walk hpre hf1 hX.fk (by decide) (by decide) (reg_all hm1 kp1 (q := .rbp) (by simp))
        ((reg_of hm1 r131).trans ((eval_ptr rfl 912).trans ((sp_r m 896).symm.trans hX.fk.r13.symm))),
        by decide, htr, hlf1, fun _ h => absurd h (Nat.not_lt_zero _),
        (reg_of hm1 bx1).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
        (reg_of hm1 r151).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm)⟩,
      (reg_of hm1 dx1), ?_⟩)
    rw [reg_of hm1 r121]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 64) = _
    rw [add_r, hX.fk.rbp]
    rfl

end

end X86.Pilot.NewCall0SSteps26
