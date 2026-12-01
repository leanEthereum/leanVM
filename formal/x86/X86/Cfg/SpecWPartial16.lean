module

public import X86.Pilot.Partial16
public import X86.Cfg.SpecWKit

/-!
# `multilinear::partial::<F128>`, every step's writes confined

`Wt m`, what `Post` frames: the output and the stack frame below the return address; every walk of the family writes
only those (`allWithin`).
-/

namespace X86.Pilot.Partial16

open X86.Sym X86.Code.F.Multilinear_partial_5e18b88d

@[expose] public section

theorem pW_w : ∀ n < 8, allWithin (pW n) [(0, 0, 128), (1, 0, 152)] = true := by decide +kernel

/-- What every step may write: the output, the stack frame below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := fun q => InRange (outOf m) 128 q ∨ InRange (zoneOf m) 152 q

theorem covP {m : MachineData} (hpre : Pre m) {env : Env} (h0 : env.regions[0]? = some (outOf m, 128))
    (h1 : env.regions[1]? = some (zoneOf m, 160)) :
    ∀ p ∈ [((0 : Nat), (0 : Nat), (128 : Nat)), (1, 0, 152)], ∀ b sz, env.regions[p.1]? = some (b, sz) →
      ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a ha1 ha2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl (inRange_of_nat hpre.oNw (by omega) ha2)
  · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr (inRange_of_nat (hpre.zNw.mono (by decide)) (by omega) ha2)

section
variable [XHostV]

/-- **`partial::<F128>`, confined** to the output and its stack frame. -/
theorem specW {k : Nat} (hp : Placed code k) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have hn8 := hpre.n8
  have hil := hpre.il
  have hsp := hpre.sp
  have o0 := hpre.oNw
  have z0 := hpre.zNw
  have aoz := hpre.oz
  unfold NoWrap at o0 z0
  unfold Apart at aoz
  have hl64 : lenOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hz : zoneOf m + BitVec.ofNat 64 152 = rspOf m := by unfold zoneOf; rw [BitVec.sub_add_cancel]
  have hzal : (zoneOf m).toNat % 2 ^ 4 = 0 := by
    have := hpre.al
    unfold zoneOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  have h := p_ok (nOf m) hn8
  unfold pOk at h
  split at h
  next lv hlv =>
    let E := Env.ofMachine m [(outOf m, 128), (zoneOf m, 160), (valOf m, 16 * nOf m)] (fun _ => 0) 0
    have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.zMap, hpre.zNw⟩, ⟨hpre.vMap, hpre.vNw⟩, trivial⟩
      (by simp [E, hpre.oz, hpre.ov, hpre.zv])
    have hm : Match E (P (nOf m)) m := by
      have h0 : Match E (init [128, 160, 16 * nOf m] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 152), (.r8, .lit (nOf m))]) m :=
        match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
          hz.symm.trans (eval_ptr rfl 152).symm,
          BitVec.eq_of_toNat_eq (by
            show (m.regs.get64 .r8).toNat = (BitVec.ofNat 64 (nOf m)).toNat
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold nOf at hn8 ⊢; omega)]
            rfl), trivial⟩ trivial trivial trivial
      refine (h0.withAlign (r := 1) (k := 4) hzal).withAlias ?_
      show BinOp.apply .add .W64 (m.regs.get64 .rsi) (BinOp.apply .shl .W64 (m.regs.get64 .rcx) (BitVec.ofNat 64 4)) =
        E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := valOf m) (n := 16 * nOf m) rfl]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      exact (BitVec.add_zero _).symm
    have hall := List.all_eq_true.mp h
    refine walk_casesW hp hlv hwf (fun lf hlf => ?_)
      (fun lf hlf => mem_of_allOf (allWithin_cov hlv (pW_w (nOf m) hn8) (covP hpre rfl rfl)) hlf) rfl hm fun lf hlf st'
        ⟨hm', hc, hpc'⟩ => ?_
    · have h1 := hall lf hlf
      simp only [retOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨⟨⟨⟨⟨h, -⟩, -⟩, -⟩, -⟩, -⟩ | ⟨h, -⟩ <;> rw [h] <;> trivial
    · have h1 := hall lf hlf
      simp only [retOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        List.any_eq_true, List.contains_iff_mem] at h1
      rcases h1 with ⟨⟨⟨⟨⟨hstop, hw⟩, hsp'⟩, hcs⟩, hww⟩, hreg⟩ | ⟨-, j, hj, hmem⟩
      · -- The return.
        rw [hstop] at hpc'
        have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
        have hf := hm'.sameOutside_within hwf hww
        have hframe : SameOutside m.dmem st'.data.dmem fun q => InRange (outOf m) 128 q ∨ InRange (zoneOf m) 152 q :=
          hf.mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
            rcases hp' with rfl | rfl
            · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
              obtain ⟨rfl, rfl⟩ := hbq
              exact .inl ((inRange_iff (by omega)).mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
            · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Prod.mk.injEq] at hbq
              obtain ⟨rfl, rfl⟩ := hbq
              exact .inr ((inRange_iff (by omega)).mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
        have hret : word st'.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
          rw [← hz, hframe.word fun j hj h => by rcases h with h | h <;> revert h <;> range_omega]
        have hpcR : st'.pc = retOf m := by
          rw [show st'.pc = _ from hpc', show (Sym.load 1 152 8).eval E = E.load 1 152 8 from rfl,
            load_eq (r := 1) rfl hpre.zMap (by decide), hz]
          rfl
        refine .done _ ⟨hpcR, ?_, fun p hp => ?_, hframe, hm'.calleeSaved hcs, hk, hm'.df⟩
        · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp',
            show (Sym.ptr 1 160).eval E = zoneOf m + BitVec.ofNat 64 160 from eval_ptr rfl 160]
          unfold zoneOf
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        · rw [hm'.word hwf (r := 0) (o := 8 * p) (sz := 128) (by rw [hreg]; rfl) rfl (by omega), hw p hp]
          split
          · rename_i hpn
            exact load_eq (r := 2) rfl hpre.vMap (by omega)
          · exact zS_eval E _
      · -- A bounds check's trap: excluded.
        have h2 := CondsOk.of_mem hc hmem
        have hjn : j < nOf m := hj
        unfold trapS at h2
        split at h2
        · simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h2
          rw [show (Sym.reg .rcx).eval E = m.regs.get64 .rcx from rfl,
            show (Sym.reg .rdx).eval E = m.regs.get64 .rdx from rfl] at h2
          unfold iOf lenOf at hil
          omega
        · simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not,
            Sym.eval, BinOp.apply, ext_W64] at h2
          rw [show E.regs .rcx = m.regs.get64 .rcx from rfl, show E.regs .rdx = m.regs.get64 .rdx from rfl,
            BitVec.toNat_add, BitVec.toNat_ofNat] at h2
          unfold iOf lenOf at hil
          simp only [Width.bits] at h2
          omega
  next => exact absurd h Bool.false_ne_true

end

end

end X86.Pilot.Partial16
