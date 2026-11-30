module

public import X86.Pilot.ExecScalarsFinCopy
public import X86.Pilot.ExecScalarsRowCopy

/-!
# `cpu::execute::execute_scalars`: the copy's step (`copyOk`)

`wC` from 1080 to `memcpy`'s call (the result's region at frame word 32), `memcpy(out + 56, Fr + 736, 176)` by its
contract, then `CpAt`'s facts: the counts by `cs_eval`, R14 by `npot_eval`, the headers by the walk's words, the
trace's bytes by `memcpy`'s copy.
-/

namespace X86.Pilot.ExecScalarsFinCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsFin X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLoop X86.Pilot.ExecScalarsFinMax
open X86.Pilot.ExecScalarsNpot X86.Pilot.ExecScalarsRowCopy X86.Pilot.ExecScalarsLiveKit
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem keep2 {S' : SState} (h : keepR S' [.rbp, .r12] = true) :
    S'.reg .rbp = some (.reg .rbp) ∧ S'.reg .r12 = some (.reg .r12) := by
  simp only [keepR, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

variable [AllocModel] [XHost]

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState}

omit [AllocModel] [XHost] in
/-- The `Mem`'s `used`: frame word 400. -/
theorem used_w {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m st.data.dmem x tr) :
    word st.data.dmem (at' (Fr m) 400) = BitVec.ofNat 64 x.1.used := by
  rw [← hd.1]
  show _ = BitVec.ofNat 64 (usedAt _ _)
  unfold usedAt
  rw [show at' (Fr m) 272 + BitVec.ofNat 64 128 = at' (Fr m) 400 from at_add _ 272 128, ofNat_toNat64]

omit [AllocModel] [XHost] in
/-- The `Mem`'s `counts`: the `u32` at frame 408. -/
theorem counts_w {x : MemW × S.G × AdvW} {tr : TrW} (hd : DecAt GR m st.data.dmem x tr) :
    wordN st.data.dmem (at' (Fr m) 408) 4 = BitVec.ofNat 64 x.1.counts := by
  rw [← hd.1]
  show _ = BitVec.ofNat 64 (u32 _ _)
  unfold u32
  rw [at_add, ofNat_toNat64]

end

/-- **The copy** (`CopyOk`). -/
theorem copyOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hmc : ExecScalarsRowDefs.MemcpySpec) :
    CopyOk GR k := by
  intro m s st ho hX
  have bd := hX.bd
  have hs := bd.stk
  have hr := bd.rep
  have hok := hX.ok
  have hF8 := f8_map hs bd
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  obtain ⟨hWn, -⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  -- the result's bytes
  have aO := agree_m bd ho.map ho.nw ho.w ho.g
  have hOm : Mapped st.data.dmem (outP m) 248 := Agree.mapped aO ho.map
  have hOw := ho.w
  have hOn := ho.nw
  unfold Apart nWn at hOw
  unfold NoWrap at hOn
  have aFO : Apart (F8 m) 1752 (outP m) 248 := by unfold Apart; omega_only [hOw, e2, e3, hsp, hcs]
  have hwf : (Env.ofMachine st.data [(F8 m, 1752), (outP m, 248)] (fun _ => 0)
      (Host.addrOf (k + 1111)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, ⟨hOm, ho.nw⟩, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, false_implies, implies_true]
      exact aFO
  let E := Env.ofMachine st.data [(F8 m, 1752), (outP m, 248)] (fun _ => 0) (Host.addrOf (k + 1111)).toBitVec
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have h32 : word st.data.dmem (F8 m + BitVec.ofNat 64 40) = outP m :=
    (congrArg (word st.data.dmem) (f8_at hs 32)).trans bd.w32
  have hm : Match E SC st.data := by
    match_with using [SC] [hrsp8] []
    rw [Env.base_eq (r := 1) rfl]
    simp only [Sym.eval]
    rw [load_eq (r := 0) rfl hF8.1 (by decide)]
    simp only [ofInt_natLit, add_ofNat_zero]
    exact h32
  -- the values the walk reads
  have hL40 : E.load 0 40 8 = outP m := by rw [load_eq (r := 0) rfl hF8.1 (by decide)]; exact h32
  have hu : word st.data.dmem (at' (Fr m) 400) = BitVec.ofNat 64 s.mem.used := used_w hX.dec
  have hulen : s.mem.used < 2 ^ 62 := by
    have h1 := hr.used
    have h2 := hr.pages.len
    unfold UsedOk at h1
    have e : usedAt st.data.dmem (at' (Fr m) 272) = s.mem.used := congrArg MemW.used hX.dec.1
    omega
  have hL408 : E.load 0 408 8 = BitVec.ofNat 64 s.mem.used := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), ← hu]
    exact congrArg (word st.data.dmem) (f8_at hs 400)
  have hc : wordN st.data.dmem (at' (Fr m) 408) 4 = BitVec.ofNat 64 s.mem.counts := counts_w hX.dec
  have hc32 : s.mem.counts < 2 ^ 32 := by
    have e : s.mem.counts = u32 st.data.dmem (at' (Fr m) 408) := by
      have h := congrArg MemW.counts hX.dec.1
      simp only [memOf, at_add] at h
      exact h.symm
    rw [e]
    exact wordN4_lt (((fr_map hs).1.of_kept bd.cf.kept).shift (o := 408) (n' := 4) (by decide))
  have hL416 : E.load 0 416 4 = BitVec.ofNat 64 s.mem.counts := by
    rw [load_eqN (r := 0) rfl hF8.1 (by decide), ← hc]
    exact congrArg (fun a => wordN st.data.dmem a 4) (f8_at hs 408)
  have hErax : E.regs .rax = BitVec.ofNat 64 (maxBc s.tr.bc (ctx m).nops) := hX.rax
  walk_open hp wC hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wC_f with g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17
  obtain ⟨g18, g19⟩ := keep2 g17
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkm : Kept m.dmem st1.data.dmem := fun q h => hk1 q (bd.cf.kept q h)
  have hfm1 : Mapped st1.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept hkm
  have hom1 : Mapped st1.data.dmem (outP m) 248 := hOm.of_kept hk1
  have hdf1 : st1.data.df = false := hm1.df.trans (bd.cf.df.trans hs.df)
  have eZ : (rspOf st1.data - BitVec.ofNat 64 40).toNat = (F8 m).toNat - 40 := by
    rw [hrsp1, toNat_below (by omega)]
  have eD : (at' (outP m) 56).toNat = (outP m).toNat + 56 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have eS : (at' (Fr m) 736).toNat = (Fr m).toNat + 736 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hdst : reg st1.data .rdi = at' (outP m) 56 := by
    rw [reg, reg_of hm1 g11]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hL40]
    rfl
  have hsrc : reg st1.data .rsi = at' (Fr m) 736 := (reg_of hm1 g12).trans ((eval_ptr rfl 744).trans (f8_at hs 736))
  have hlen : (reg st1.data .rdx).toNat = 176 := by
    rw [reg, reg_of hm1 g13]
    show (BitVec.ofNat 64 176).toNat = 176
    rfl
  have hd' : Memcpy.dst st1.data = at' (outP m) 56 := hdst
  have hs' : Memcpy.src st1.data = at' (Fr m) 736 := hsrc
  have hl' : Memcpy.len st1.data = 176 := hlen
  have hz' : Memcpy.zone st1.data = rspOf st1.data - BitVec.ofNat 64 40 := rfl
  have hal16 : (rspOf st1.data).toNat % 16 = 8 := by
    rw [hrsp1, e3]
    have := bd.al
    omega_only [this, hsp, hcs]
  have hPre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal16, hdf1⟩ <;> simp only [hd', hs', hl', hz']
    · exact hom1.shift (by omega)
    · unfold NoWrap; omega
    · exact hfm1.shift (o := 736) (n' := 176) (by decide)
    · unfold NoWrap; omega_only [eS, e1, hF]
    · unfold Apart; omega_only [eD, eS, hOw, e1, e2, hsp, hcs]
    · exact (part_ok hs.wMap hs.wNw hkm (by show (Wn m).toNat ≤ _; rw [eZ]; omega_only [e2, e3, hsp, hcs])
        (by show _ ≤ (Wn m).toNat + _; rw [eZ]; omega_only [e2, e3, hsp, hcs])).1
    · unfold NoWrap; rw [eZ]; omega_only [e3, hsp, hcs, hF, e1]
    · unfold Apart; rw [eZ]; omega_only [eD, hOw, e2, e3, hsp, hcs]
    · unfold Apart; rw [eZ]; omega_only [eS, e1, e3, hsp, hcs]
  refine call_leaf hpc1 hmc hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hby, -, hso, hsv⟩ := hq
  rw [hd', hs', hl'] at hby
  rw [hd', hl', hz', hrsp1] at hso
  have hcs2 := hsv.1
  -- the walk's words
  have hwF : ∀ o, o + 8 ≤ 1752 → word st1.data.dmem (F8 m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl ho
  have hwO : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (outP m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 248) (by rw [g2]; rfl) rfl ho
  -- memcpy changed only the destination and the red zone
  have hso2 : ∀ q, ¬InRange (at' (outP m) 56) 176 q → ¬InRange (F8 m - BitVec.ofNat 64 40) 40 q →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q h1 h2 => hso q fun h => h.elim h1 h2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have eZ' : (F8 m - BitVec.ofNat 64 40).toNat = (F8 m).toNat - 40 := toNat_below (by omega)
  have nZ : ∀ q, (F8 m).toNat ≤ q.toNat → ¬InRange (F8 m - BitVec.ofNat 64 40) 40 q := fun q h1 h => by
    rw [X86.Sym.inRange_iff (by rw [eZ']; omega), eZ'] at h
    omega
  have nZO : ∀ q, (outP m).toNat ≤ q.toNat → q.toNat < (outP m).toNat + 248 →
      ¬InRange (F8 m - BitVec.ofNat 64 40) 40 q := fun q h1 h2 h => by
    rw [X86.Sym.inRange_iff (by rw [eZ']; omega), eZ'] at h
    omega_only [h, h1, h2, hOw, e2, e3, hsp, hcs]
  have nDF : ∀ q, (F8 m).toNat ≤ q.toNat → q.toNat < (F8 m).toNat + 1752 →
      ¬InRange (at' (outP m) 56) 176 q := fun q h1 h2 h => by
    rw [X86.Sym.inRange_iff (by rw [eD]; omega), eD] at h
    omega_only [h, h1, h2, hOw, e2, e3, hsp, hcs]
  -- frame bytes and the result's first 56 bytes: as after the walk
  have hFr2 : ∀ q, (F8 m).toNat ≤ q.toNat → q.toNat < (F8 m).toNat + 1752 →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q h1 h2 =>
    hso q fun h => h.elim (nDF q h1 h2) (nZ q h1)
  have hO2 : ∀ q, (outP m).toNat ≤ q.toNat → q.toNat < (outP m).toNat + 56 →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q h1 h2 =>
    hso q fun h => h.elim (fun h' => by rw [X86.Sym.inRange_iff (by rw [eD]; omega), eD] at h'; omega)
      (nZO q h1 (by omega))
  have wF2 : ∀ o, o + 8 ≤ 1744 → word st2.data.dmem (at' (Fr m) o) = word st1.data.dmem (at' (Fr m) o) :=
    fun o ho => SameOutside.word (R := fun q => ¬((F8 m).toNat ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 1752))
      (fun q hq => hFr2 q (Classical.byContradiction fun h => hq fun h' => h h'.1)
        (Classical.byContradiction fun h => hq fun h' => h h'.2)) fun i hi h => h (by
          rw [← f8_at hs o, BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
          omega)
  have wO2 : ∀ o, o + 8 ≤ 56 → word st2.data.dmem (at' (outP m) o) = word st1.data.dmem (at' (outP m) o) :=
    fun o ho => SameOutside.word (R := fun q => ¬((outP m).toNat ≤ q.toNat ∧ q.toNat < (outP m).toNat + 56))
      (fun q hq => hO2 q (Classical.byContradiction fun h => hq fun h' => h h'.1)
        (Classical.byContradiction fun h => hq fun h' => h h'.2)) fun i hi h => h (by
          unfold at'
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
          omega)
  have hE : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega)]
    exact congrArg (word st.data.dmem) (f8_at hs o)
  -- the walk's writes
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      WinM m q ∨ InRange (at' (Fr m) 904) 8 q ∨ InRange (outP m) 248 q :=
    (hm1.sameOutside_within hwf g3).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
      simp only [Env.ofMachine_regions] at hbq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have e9 : (at' (Fr m) 904).toNat = (Fr m).toNat + 904 := X86.Sym.toNat_add_ofNat _ _ (by omega)
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hbq <;>
        obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
      · refine .inl ?_
        unfold WinM
        rw [X86.Sym.inRange_iff (by omega_only [hWn, hcs])]
        omega_only [h1, h2, e2, e3, hsp, hcs]
      · refine .inr (.inl ?_)
        rw [X86.Sym.inRange_iff (by rw [e9]; omega_only [hF]), e9]
        omega_only [h1, h2, e1, e3, hsp, hcs]
      · exact .inr (.inr (by rw [X86.Sym.inRange_iff hOn]; omega))
      · exact .inr (.inr (by rw [X86.Sym.inRange_iff hOn]; omega))
  refine ⟨hX, hpc2, fun q hq => ?_, fun q h => hk2 q (hk1 q h), hsv.2.2.trans hm1.df,
    by rw [hsp2, hrsp1, f8_add hs], ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_⟩
  · refine (hso q fun h => hq ?_).trans (hf1 q hq)
    rcases h with h | h
    · refine .inr (.inr ?_)
      rw [X86.Sym.inRange_iff (by rw [eD]; omega), eD] at h
      rw [X86.Sym.inRange_iff hOn]
      omega
    · refine .inl ?_
      rw [X86.Sym.inRange_iff (by rw [eZ']; omega), eZ'] at h
      unfold WinM
      rw [X86.Sym.inRange_iff (by omega_only [hWn, hcs])]
      omega_only [h, e2, e3, hsp, hcs]
  · rw [reg, hcs2 .rbp rfl]; exact (reg_of hm1 g18).trans hX.rbp
  · rw [reg, hcs2 .r12 rfl]; exact (reg_of hm1 g19).trans hX.r12
  · rw [reg, hcs2 .r14 rfl, reg_of hm1 g14]; exact npot_eval hulen hL408
  · rw [reg, hcs2 .rbx rfl, reg_of hm1 g15]; exact hL408
  · rw [reg, hcs2 .r15 rfl, reg_of hm1 g16]; exact hL40
  · rw [wF2 904 (by decide), ← f8_at hs 904, hwF 912 (by decide), g4]
    exact cs_eval (maxBc_lt hok _) hc32 hErax hL416
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨(wO2 0 (by decide)).trans ((hwO 0 (by decide)).trans (by rw [g5]; exact hE 272 (by decide))),
        (wO2 32 (by decide)).trans ((hwO 32 (by decide)).trans (by rw [g8]; exact hE 376 (by decide)))⟩
    · exact ⟨(wO2 8 (by decide)).trans ((hwO 8 (by decide)).trans (by rw [g6]; exact hE 280 (by decide))),
        (wO2 40 (by decide)).trans ((hwO 40 (by decide)).trans (by rw [g9]; exact hE 384 (by decide)))⟩
    · exact ⟨(wO2 16 (by decide)).trans ((hwO 16 (by decide)).trans (by rw [g7]; exact hE 288 (by decide))),
        (wO2 48 (by decide)).trans ((hwO 48 (by decide)).trans (by rw [g10]; exact hE 392 (by decide)))⟩
  · have hmS : Mapped st1.data.dmem (at' (Fr m) 736) 176 := hfm1.shift (o := 736) (n' := 176) (by decide)
    have hmD : Mapped st2.data.dmem (at' (outP m) 56) 176 :=
      (hom1.shift (o := 56) (n' := 176) (by decide)).of_kept hk2
    refine (get_of_bytesOf hby hmS hmD hj).trans (hFr2 _ ?_ ?_).symm
    · rw [X86.Sym.toNat_add_ofNat _ _ (by omega), eS]; omega_only [e1, e3, hsp]
    · rw [X86.Sym.toNat_add_ofNat _ _ (by omega), eS]; omega_only [e1, e3, hsp, hj]

end

end X86.Pilot.ExecScalarsFinCopy
