module

public import X86.Pilot.DlogAt

/-!
# `GPow::dlog`: the entry

`w0`: the pushes, `sret` saved; without a box the empty map's header at `H` and the baby steps' head (`At22`, turn 0),
with one the box's head (`At46`).
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks

@[expose] public section

/-- A nonzero test of `s` (`TEST s, s` then `JNE`). -/
theorem nz_cond [Labels] (E : Env) (s : Sym) {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0))).eval E = b) : (b = true ↔ s.eval E ≠ 0) := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  rfl

theorem F_add (m : MachineData) (o : Nat) (ho : o ≤ 96) (h : 96 ≤ (rspOf m).toNat) :
    (F m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 96 + o := by
  have hf : (F m).toNat = (rspOf m).toNat - 96 := toNat_below h
  have := (rspOf m).isLt
  rw [toNat_add_ofNat _ _ (by omega), hf]

theorem F96 (m : MachineData) : F m + BitVec.ofNat 64 96 = rspOf m := below_add _ _

theorem babyPow_zero : babyPow 0 = BitVec.ofNat 64 1 := rfl

section
variable [AllocModel] [XHostV]

/-- The entry's environment: the frame, `self`. -/
abbrev E0 (m : MachineData) : Env := Env.ofMachine m [(F m, 104), (selfOf m, 96)] (fun _ => 0) 0

theorem E0_wf {m : MachineData} (hpre : Pre m) : (E0 m).WF := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame (d := m.dmem) fun _ h => h
  have sM := hpre.sMap
  have sN := hpre.sNw
  have sW := hpre.sW
  unfold NoWrap at fN sN
  unfold Apart at sW
  env_auto

/-- The entry walk's frame: inside the window. -/
theorem fr0 {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData} (hm : Match (E0 m) S d)
    (hww : writesWithin S [(0, 8, 96)] = true) : SameOutside m.dmem d.dmem (InRange (WD m) (stack + 288)) := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame (d := m.dmem) fun _ h => h
  have h := hm.sameOutside_range (E0_wf hpre) hww (r := 0) (lo := 8) (hi := 96) rfl (fN.mono (by decide))
    (by decide)
  have e8 := F_add m 8 (by decide) (by omega)
  have hn8 : NoWrap (F m + BitVec.ofNat 64 8) (96 - 8) := by unfold NoWrap at fN ⊢; rw [e8]; omega
  have wn' : NoWrap (WD m) (stack + 288) := hpre.wNw.mono (by omega)
  refine h.mono fun q hq => ?_
  rw [inRange_iff hn8, e8] at hq
  rw [inRange_iff wn']
  omega

/-- The return address outside the window. -/
theorem ret_kept {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (WD m) (stack + 288))) :
    word d (F m + BitVec.ofNat 64 96) = word m.dmem (rspOf m) := by
  have g := hpre.geo
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have wn' : NoWrap (WD m) (stack + 288) := hpre.wNw.mono (by omega)
  rw [F96]
  refine hf.word fun i hi hx => ?_
  rw [inRange_iff wn', toNat_add_ofNat _ _ (by omega)] at hx
  omega

omit [AllocModel] in
/-- The caller's words after the entry walk. -/
theorem ws_of {m : MachineData} {d : DataMem}
    (hw : WordsAt d (F m) (entryTbl.map fun p => (p.1, p.2.eval (E0 m))))
    (hr : word d (F m + BitVec.ofNat 64 96) = word m.dmem (rspOf m)) : WordsAt d (F m) (ws m) := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw _ (.head _)
  · exact hw _ (.tail _ (.head _))
  · exact hw _ (.tail _ (.tail _ (.head _)))
  · exact hw _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact hw _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact hw _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · exact hw _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  · exact hr

/-- The empty map's header after the entry walk. -/
theorem mapOk0 {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d)
    (h0 : word d (F m + BitVec.ofNat 64 16) = 0) (h2 : word d (F m + BitVec.ofNat 64 32) = 0)
    (h3 : word d (F m + BitVec.ofNat 64 40) = 0) : MapOk d (H m) ∧ MapIs d (H m) (babyIt 0) := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have gh := g.h
  have glo := g.lo
  have gtop := g.top
  have wG := hpre.wG
  unfold Apart at wG
  have bn := base_nw (self := inferInstance)
  unfold NoWrap at bn
  obtain ⟨hM, hN⟩ := hpre.win hk (b := H m) (n := 32) (by omega) (by omega)
  have e16 : H m + BitVec.ofNat 64 16 = F m + BitVec.ofNat 64 32 := by
    unfold H; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e24 : H m + BitVec.ofNat 64 24 = F m + BitVec.ofNat 64 40 := by
    unfold H; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hn : mN d (H m) = 0 := by unfold mN; rw [e16, h2]; rfl
  have hl : mL d (H m) = 0 := by unfold mL; rw [e24, h3]; rfl
  refine ⟨⟨hM, hN, by unfold Apart; unfold NoWrap at hN; omega, ?_, fun h => absurd hn h, by rw [hn]; decide,
    by rw [hl]; decide, by rw [hn]; exact Nat.zero_le _, fun h => absurd hn h⟩, hn, hl, fun j hj => ?_⟩
  · rw [e16, h2]; unfold H; exact h0
  · exact absurd hj (Nat.not_lt_zero _)

/-- **The entry**: the baby steps' head at turn 0 without a box, else the box's head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => At22 k m 0 st ∨ At46 k m st) ⟨m, Host.addrOf k⟩ := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame (d := m.dmem) fun _ h => h
  have hwf := E0_wf hpre
  have hm : Match (E0 m) S0 m := by match_auto using [S0] [F96, selfOf]
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
  have hbx : (E0 m).load 1 88 8 = boxOf m.dmem (selfOf m) := load_eq (r := 1) rfl hpre.sMap (by decide)
  walk_leaves hp w0 hwf rfl hm []
  · -- a box
    have hB := (nz_cond _ _ hc.1).mp rfl
    rw [show (Sym.load 1 88 8).eval (E0 m) = (E0 m).load 1 88 8 from rfl, hbx] at hB
    have hf := fr0 hpre hm' a6
    have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
    obtain ⟨hok, haw, har⟩ := hpre.box hB
    have wn := hpre.wNw
    have wn' : NoWrap (WD m) (stack + 288) := wn.mono (by omega)
    have hX : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → Apart b n (WD m) (stack + 296) →
        ∀ i < n, ¬InRange (WD m) (stack + 288) (b + BitVec.ofNat 64 i) := fun hb ha i hi =>
      not_inRange_of_apart (ha.mono (Nat.le_refl _) (by omega)) hb wn' hi
    have hS88 : ∀ i < 8, ¬InRange (WD m) (stack + 288) (selfOf m + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) :=
      fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hX hpre.sNw hpre.sW _ (by omega)
    have hbx' : boxOf st'.data.dmem (selfOf m) = boxOf m.dmem (selfOf m) := hf.word hS88
    obtain ⟨hok', hP, hN⟩ := hok.keep hf (hX hok.nw haw.b) (hX hok.tnw haw.t) fun _ => by rw [hpre.live hf]
    have hcf : CallFrame m (F m) (ws m) st'.data :=
      ⟨ws_of (words_walk hm' hwf (r := 0) (sz := 104) (by rw [a7]; rfl) rfl a5) (ret_kept hpre hf), hm'.df, hk⟩
    have hr12 : reg st'.data .r12 = boxOf st'.data.dmem (selfOf m) := by
      rw [hbx']
      exact (hm'.regs .r12 _ a2).trans hbx
    refine .done _ (.inr ⟨hpc', by rauto [], hr12, by rauto [trunc32], by rauto [xOf], hcf, ?_⟩)
    rw [hbx']
    exact ⟨Gl.inWin hpre (Gl.refl m) hf hk, hbx', hB, hok', ⟨haw.b, by rw [hP, hN]; exact haw.t⟩,
      ⟨har.b, by rw [hP, hN]; exact har.t⟩, fun _ => rfl, fun h => absurd h hB⟩
  · -- no box
    have hB : boxOf m.dmem (selfOf m) = 0 := by
      have h := (nz_cond _ _ hc.1)
      simp only [Bool.false_eq_true, false_iff] at h
      rw [← hbx]
      exact Classical.not_not.mp h
    have hf := fr0 hpre hm' q13
    have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
    have hcf : CallFrame m (F m) (ws m) st'.data :=
      ⟨ws_of (words_walk hm' hwf (r := 0) (sz := 104) (by rw [q14]; rfl) rfl q8) (ret_kept hpre hf), hm'.df, hk⟩
    have hw : ∀ o, o + 8 ≤ 104 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w0.S1.mem 0 o 8).eval (E0 m) := fun o ho =>
      hm'.word hwf (r := 0) (sz := 104) (by rw [q14]; rfl) rfl ho
    obtain ⟨hok, his⟩ := mapOk0 hpre hk (by rw [hw 16 (by decide), q9]; rfl) (by rw [hw 32 (by decide), q11]; rfl)
      (by rw [hw 40 (by decide), q12]; rfl)
    refine .done _ (.inl ⟨hpc', by decide, by rauto [], by rauto [H], by rauto [], by rauto [babyPow_zero],
      by rauto [selfOf], by rauto [trunc32], by rauto [xOf], hcf,
      ⟨Gl.inWin hpre (Gl.refl m) hf hk, hok, his, fun h => absurd his.1 h, hB⟩⟩)

end

end

end X86.Pilot.Dlog
