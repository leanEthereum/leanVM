module

public import X86.Pilot.RVKcPt
public import X86.Code.F.Grind_check_b736ba0a
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak`: the entry

`entry`: the shape's check (`AnnouncedTableSizes`, RAX 15), a zero depth's `ud2` excluded by the precondition, the
`DIV` past by `div_ok`, the pushes, the first `grind_check` called with `grinding_bits(segment_bits + LANE_BITS)`
(`bits_tab`), back at 43 with its result (`Back`).
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf len_pending spongeOf_congr)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093
open X86.Pilot.ReplaySc (nin0)
open X86.Sym.Gf2 (low8_replaceLow)

@[expose] public section

def grL : Label := X86.Code.F.Grind_check_b736ba0a.sym

/-- `segment_bits`. -/
def sbOf (m : MachineData) : Nat := log2Ceil (24 / depOf m)
/-- The first grind's bits. -/
def gb0 (m : MachineData) : Nat := grindingBits (sbOf m + 5)
/-- The transcript's state at the entry. -/
def x0 (m : MachineData) : TS := (spongeOf m.dmem (selfOf m), offN m)
/-- The shape passes the check. -/
abbrev ShOk (m : MachineData) : Prop := laOf m = lsOf m ∧ 4 ≤ lsOf m

/-- The segments' value in the registers. -/
abbrev segB (m : MachineData) : BitVec 64 := segV (reg m .rdx)

/-- The registers before the loop. -/
def RA (m d : MachineData) : Prop :=
  reg d .r12 = reg m .rcx ∧ reg d .r13 = r13F (segB m) ∧ reg d .r14 = segB m ∧ reg d .r15 = reg m .rdx ∧
    reg d .rbp = rbpF (segB m)

theorem segB_eq (m : MachineData) : segB m = BitVec.ofNat 64 (24 / depOf m) := segV_eq _

theorem run_ok {m : MachineData} (h : ShOk m) :
    runOf m = (grindCheck (zOf m) (gb0 m) (x0 m)).bind (hd1 (pOf m) (sbOf m) (depOf m)) := by
  unfold runOf replayKeccak
  simp only [show ¬¬(laOf m = lsOf m ∧ 4 ≤ lsOf m) from fun hn => hn h, ↓reduceIte]
  rfl

theorem run_bad {m : MachineData} (h : ¬ShOk m) : runOf m = .error 15 := by
  unfold runOf replayKeccak
  simp only [show ¬(laOf m = lsOf m ∧ 4 ≤ lsOf m) from h, not_false_eq_true, ↓reduceIte]

section
variable [Labels]

theorem shape_eval (E : Env) : (SBool.not (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx)
    (.ite (.cmp .ult .W64 (.reg .rsi) (.lit 4)) (.lit 1) (.lit 0))) (.bin .merge .W8 (.reg .rax)
    (.ite (.not (.cmp .eq .W64 (.reg .rcx) (.reg .rsi))) (.lit 1) (.lit 0)))) (.lit 0))).eval E =
    (CmpOp.apply .ult .W64 (E.regs .rsi) (BitVec.ofNat 64 4) || !(CmpOp.apply .eq .W64 (E.regs .rcx) (E.regs
        .rsi))) := by
  show (!(CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (E.regs .rcx)
    (if CmpOp.apply .ult .W64 (E.regs .rsi) (BitVec.ofNat 64 4) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (E.regs .rax)
    (if (!(CmpOp.apply .eq .W64 (E.regs .rcx) (E.regs .rsi))) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
    (BitVec.ofNat 64 0))) = _
  simp only [BinOp.apply, CmpOp.apply, low_ext, low8_replaceLow, low_W64]
  by_cases ha : (E.regs .rsi).ult (BitVec.ofNat 64 4) = true <;>
    by_cases hb : E.regs .rcx = E.regs .rsi <;> simp [ha, hb]

theorem dep_eval (E : Env) : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval E =
    decide ((E.regs .rdx).toNat = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rdx) (E.regs .rdx)) (BitVec.ofNat 64 0) = _
  rw [andZ, eqN]
  rfl

end

theorem shape_iff (m : MachineData) :
    (CmpOp.apply .ult .W64 (reg m .rsi) (BitVec.ofNat 64 4) || !(CmpOp.apply .eq .W64 (reg m .rcx) (reg m .rsi))) =
      decide (¬ShOk m) := by
  unfold ShOk laOf lsOf
  rw [eqN]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  by_cases h1 : (reg m .rsi).toNat < 4 <;> by_cases h2 : (reg m .rcx).toNat = (reg m .rsi).toNat <;>
    simp [h1, h2] <;> omega

variable [AllocModel] [XHostV]

/-- The bytes of a range of the frame below the return address, written by a walk, keep the memory. -/
theorem Mem.walk {m : MachineData} (hpre : Pre m) {s : Sponge} {o : Nat} {d d' : DataMem} (hM : Mem m s o d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (W m) (stack + 1208) q)
    (hk : Kept d d') : Mem m s o d' := by
  have hs : ∀ i < 360, d'.get? (selfOf m + BitVec.ofNat 64 i) = d.get? (selfOf m + BitVec.ofNat 64 i) :=
    fun i hi => hf _ fun h => nin0 hpre.sN (wNw hpre.stk) hpre.sW (by omega) hi (hX _ h)
  have hn : (X86.word d (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending, hM.sp]; exact hM.pend
  have hw : X86.word d' (selfOf m + BitVec.ofNat 64 336) = X86.word d (selfOf m + BitVec.ofNat 64 336) :=
    word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs (336 + i) (by omega)
  exact ⟨by rw [spongeOf_congr hn fun i hi => hs i (by omega)]; exact hM.sp, hM.pend, by rw [hw]; exact hM.off,
    hM.olt, (hM.fr.trans hf).mono fun q h => h.elim id fun h => .inr (.inr (.inl (hX q h))), hM.ko.trans hk⟩

theorem B80_W {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 80 q) :
    InRange (W m) (stack + 1208) q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [h, hB, hW, h0, w0, this]

/-- The entry's environment: the frame, the return address of the call to `grind_check`. -/
abbrev E0 (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(B m, 88)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec

/-- **The entry**: the shape's error returned, or back from `grind_check` at 43. -/
theorem entry {k : Nat} (hp : Placed code k) (hgr : Spec (Labels.label grL) GrindCheck.Pre RVGrind.Post2)
    {m : MachineData} (hpre : Pre m) :
    Eventually stepX (fun st => Ret m st ∨ (ShOk m ∧ Back k m 43 (grindCheck (zOf m) (gb0 m) (x0 m))
      (hd1 (pOf m) (sbOf m) (depOf m)) (RA m) (decide (gb0 m = 0)) st)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hBm, hBn⟩ := B_ok hpre (Kept.refl _)
  have hwf : (E0 k m).WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (E0 k m) SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (B_ret m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with sax ssp scs sww srg dax ddx d15 ddv
  refine walk_then hp wE hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨_, hc', _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- the shape's error
    have hbad : ¬ShOk m := by
      have h := hc'.1
      dsimp only at h
      rw [shape_eval, show (E0 k m).regs = m.regs.get64 from rfl] at h
      exact of_decide_eq_true ((shape_iff m).symm.trans h)
    have hf := hm'.sameOutside_range hwf sww (r := 0) (sz := 88) (lo := 32) (hi := 80) rfl (hBn.mono (by decide))
      (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact exit_ret (R := [(B m, 88)]) rfl hBm (o := 80) (by decide) (by rw [B_ret]) hpc'
    · exact exit_rsp hm' rfl ssp (k := 88) (B_ret8 m)
    · rw [run_bad hbad, show reg st'.data .rax = _ from reg_of hm' sax]; rfl
    · intro x hx
      rw [run_bad hbad] at hx
      cases hx
    · refine hf.mono fun q h => .inr (.inr (.inl (B80_W hpre ?_)))
      obtain ⟨hB, hW, h0, w0⟩ := geo hpre
      unfold InRange at h ⊢
      rw [BitVec.toNat_sub] at h ⊢
      rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hW])] at h
      have := q.isLt
      omega_only [h, hB, h0, this]
    · exact hm'.calleeSaved scs
    · exact hm'.kept hwf
    · exact hm'.df
  · -- a zero depth
    exfalso
    have h := hc'.1
    dsimp only at h
    rw [dep_eval] at h
    exact hpre.dep (of_decide_eq_true h)
  · -- the `DIV`
    have hsh : ShOk m := by
      have h := hc1.2.1
      dsimp only at h
      rw [shape_eval, show (E0 k m).regs = m.regs.get64 from rfl, shape_iff] at h
      exact Classical.byContradiction fun hn => by simp [hn] at h
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .r15 :: code.drop 22).IsInfixAt Host.prog (k + 21) :=
      List.IsInfixAt.trans (show (divD .W64 .r15 :: code.drop 22).IsInfixAt code 21 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp ddv
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR ddx]; rfl
    · rw [get_low, show d1.regs.get64 .r15 = _ from reg_of hm1 d15, low_W64]
      exact hpre.dep
    have hst : (divState .W64 .r15 (leafState (run code jumps [21] 0 SE) 2 SE)).getD SE = S' := by
      rw [lE2, hS']
      rfl
    ok_split wD_ok with tdi tsi tsp tbx tbp t12 t13 t14 t15 tret tpu tww trg
    refine walk_then hp wD hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    have hf3 : SameOutside m.dmem st3.data.dmem (InRange (B m) 80) := by
      have h := hm3.sameOutside_range hwf tww (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk3 : Kept m.dmem st3.data.dmem := hm3.kept hwf
    have hM3 := Mem.walk hpre (mem0 hpre) hf3 (fun q h => B80_W hpre h) hk3
    have hg3 : X86.word st3.data.dmem (selfOf m) = 0 := by
      rw [hf3.word fun i hi h => nin0 (n := 360) hpre.sN (wNw hpre.stk) hpre.sW (by omega) (by omega)
        (B80_W hpre h)]
      exact hpre.ground
    have hwd : ∀ o, o + 8 ≤ 88 →
        X86.word st3.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wD.S0.mem 0 o 8).eval (E0 k m) :=
      fun o ho => hm3.word hwf (r := 0) (by rw [trg]; rfl) rfl ho
    have hpw : ∀ p ∈ pushes, X86.word st3.data.dmem (B m + BitVec.ofNat 64 p.2) = reg m p.1 := fun p hp => by
      have h := List.all_eq_true.mp tpu p hp
      simp only [beq_iff_eq] at h
      have hle : p.2 + 8 ≤ 88 := by
        simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hwd _ hle, h]
      rfl
    have hBn' := hBn
    unfold NoWrap at hBn'
    have hw3 : WordsAt st3.data.dmem (B m) (ws m) := by
      intro p hp
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpw (.rbx, 32) (by simp [pushes])
      · exact hpw (.r12, 40) (by simp [pushes])
      · exact hpw (.r13, 48) (by simp [pushes])
      · exact hpw (.r14, 56) (by simp [pushes])
      · exact hpw (.r15, 64) (by simp [pushes])
      · exact hpw (.rbp, 72) (by simp [pushes])
      · show X86.word st3.data.dmem (B m + BitVec.ofNat 64 80) = X86.word m.dmem (rspOf m)
        rw [hf3.word fun j hj h => ?_, B_ret]
        rw [inRange_iff (by omega_only [hBn']), BitVec.add_assoc, ← BitVec.ofNat_add,
          toNat_add_ofNat _ _ (by omega_only [hBn', hj])] at h
        omega_only [h]
    have hdi3 : reg st3.data .rdi = selfOf m := reg_of hm3 tdi
    have hsp3 : rspOf st3.data = B m := (reg_of hm3 tsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf3 : st3.data.df = false := hm3.df.trans hpre.stk.df
    have hseg := segV_eq (reg m .rdx)
    have htab := bits_tab (24 / depOf m) (seg_le _)
    have hbits : GrindCheck.bitsOf st3.data = gb0 m := by
      unfold GrindCheck.bitsOf
      rw [show st3.data.regs.get64 .rsi = _ from reg_of hm3 tsi, bitsS_eval]
      show (bitsF (segV (reg m .rdx))).toNat % 2 ^ 32 = _
      rw [hseg]
      exact htab.1
    have hb256 : gb0 m < 256 := by unfold gb0 sbOf; rw [← htab.1]; exact htab.2
    refine call_leaf hpc3 hgr (grindPre hpre hM3 hg3 hdi3 hsp3 hdf3 (by rw [hbits]; exact hb256))
      fun st4 hpc4 hsp4 hq => .done _ (.inr ⟨hsh, ?_⟩)
    obtain ⟨hax, hok, hxc, hsv⟩ := grindStep hpre hM3 hg3 hdi3 hsp3 hdf3 hbits hb256 hq
    refine ⟨hpc4, ⟨(hsv.1 .rbx rfl).trans (reg_of hm3 tbx), by rw [hsp4, hsp3], words_call hpre hw3 hxc fun q h => h,
      hsv.2.2.trans hm3.df, (hf3.trans hxc).mono fun q h => h.elim (fun h => .inr (.inr (.inl (B80_W hpre h))))
        xc_fr, hk3.trans hsv.2.1⟩, run_ok hsh, hax, fun e he => grind_ne he, ?_, fun x hx => ⟨(hok x hx).1, fun hg =>
          (hok x hx).2 (of_decide_eq_true hg)⟩⟩
    exact ⟨(hsv.1 .r12 rfl).trans (reg_of hm3 t12), (hsv.1 .r13 rfl).trans ((reg_of hm3 t13).trans (r13S_eval _)),
      (hsv.1 .r14 rfl).trans ((reg_of hm3 t14).trans (segS_eval _)), (hsv.1 .r15 rfl).trans (reg_of hm3 t15),
      (hsv.1 .rbp rfl).trans ((reg_of hm3 tbp).trans (rbpS_eval _))⟩

end

end X86.Pilot.RVKc
