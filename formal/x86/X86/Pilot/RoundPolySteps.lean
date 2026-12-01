module

public import X86.Pilot.RoundPolyMem
public import X86.Pilot.RoundPolyWalks
public import X86.Pilot.GrindZero
public import X86.Sym.Gf2

/-!
# `ProverState::add_round_poly`: the entry and the tail call

`entry`: the pushes, `fixed`'s offset, to the head. `outRet`: the tail call of `grind(0)` (`GrindZero`), whose return
is the function's.
-/

namespace X86.Pilot.RoundPoly

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.RoundPolyWalks X86.Code.F.Add_round_poly_7884dce4

@[expose] public section

/-- `grind`'s label. -/
def grL : Label := X86.Code.F.Grind_ce796b59.sym

theorem fix_eval [Labels] {E : Env} (h : (E.regs .rcx).toNat % 256 ≤ 1) :
    fixS.eval E = BitVec.ofNat 64 (16 * (if (E.regs .rcx).toNat % 256 = 0 then 1 else 0)) := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (E.regs .rcx)
    (BinOp.apply .xor .W8 (E.regs .rcx) (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 4) = _
  have e : (low .W8 (E.regs .rcx)).toNat = (E.regs .rcx).toNat % 256 := by simp [low]
  have hb : low .W8 (E.regs .rcx) = 0#8 ∨ low .W8 (E.regs .rcx) = 1#8 := by
    by_cases h0 : (E.regs .rcx).toNat % 256 = 0
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [e, h0]; rfl))
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [e]; show _ = 1; omega))
  simp only [BinOp.apply, UnOp.apply]
  rw [Gf2.low8_replaceLow]
  rcases hb with hb | hb
  · rw [show (E.regs .rcx).toNat % 256 = 0 by rw [← e, hb]; rfl]
    simp only [↓reduceIte]
    rw [show low .W8 (E.regs .rcx) = 0#8 from hb]
    decide
  · rw [show (E.regs .rcx).toNat % 256 = 1 by rw [← e, hb]; rfl]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [show low .W8 (E.regs .rcx) = 1#8 from hb]
    decide

section
variable [AllocModel] [XHostV]

theorem tr_zero {m : MachineData} (hpre : Pre m) : Tr m m.dmem [] := by
  refine ⟨tAt_tOf m.dmem (selfOf m), hpre.vec, rfl, by rw [List.append_nil]; rfl, fun j hj => .inl ?_,
    fun _ _ _ => rfl, SameOutside.refl _ _, KeptOut.of_kept (Kept.refl _) _⟩
  have hc : capAt m.dmem (vOf m) ≠ 0 := by intro h; rw [h] at hj; omega
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  unfold NoWrap at o4
  unfold blkM blkAt ptrM
  simp only [hc, ↓reduceIte]
  rw [inRange_iff o4, add_nat (by omega)]
  omega

omit [XHostV] in
theorem post_of {m d : MachineData} (h : Tr m d.dmem (doneL m (nOf m)))
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r) (hdf : d.df = m.df) : Post m d :=
  ⟨h.tr, h.vec, h.len, h.el, h.old, h.live, h.fr, hcs, h.ko, hdf⟩

omit [AllocModel] [XHostV] in
theorem bofs (m : MachineData) (o : Nat) : B m + BitVec.ofNat 64 o = R 48 m + BitVec.ofNat 64 (8 + o) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  unfold B R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The frame from the call's return slot. -/
theorem fMap {m : MachineData} (hpre : Pre m) {d : DataMem} {ds : List (List (BitVec 64))} (htr : Tr m d ds) :
    Mapped d (R 48 m) 56 ∧ NoWrap (R 48 m) 56 ∧ (R 48 m).toNat = (rspOf m).toNat - 48 := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := g
  have hR : (R 48 m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega_only [h0])
  refine ⟨fun j hj => ?_, by unfold NoWrap; omega_only [hR, h0, hW, wn], hR⟩
  have e : (R 48 m + BitVec.ofNat 64 j).toNat = (R 48 m).toNat + j := add_nat (by omega_only [hR, h0, hW, wn, hj])
  obtain ⟨hs, hp⟩ := inW hpre (q := R 48 m + BitVec.ofNat 64 j) (by omega_only [e, hR, h0, hW])
    (by omega_only [e, hR, h0, hW, hj])
  exact htr.ko _ hp hs

/-- **The tail call of `grind(0)`**: its return is the function's. -/
theorem outRet (hgr : Spec (Labels.label grL) GrindZero.Pre GrindZero.Post) {m : MachineData} (hpre : Pre m)
    {d : MachineData} (hsp : rspOf d = rspOf m) (hsi : reg d .rsi = 0)
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r) (hret : word d.dmem (rspOf m) = word m.dmem (rspOf m))
    (hdf : d.df = m.df) (htr : Tr m d.dmem (doneL m (nOf m))) :
    Eventually (stepX) (Ret m) ⟨d, Labels.label grL⟩ := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := g
  have hS : (GrindZero.St d).toNat = (rspOf m).toNat - 648 := by
    unfold GrindZero.St
    rw [hsp]
    exact toNat_below (by omega_only [h0])
  have hgp : GrindZero.Pre d := by
    refine ⟨by rw [hsi]; rfl, fun j hj => ?_, by unfold NoWrap; omega_only [hS, h0, hW, wn]⟩
    have e : (GrindZero.St d + BitVec.ofNat 64 j).toNat = (GrindZero.St d).toNat + j :=
      add_nat (by omega_only [hS, h0, hW, wn, hj])
    obtain ⟨hs, hp⟩ := inW hpre (q := GrindZero.St d + BitVec.ofNat 64 j) (by omega_only [e, hS, h0, hW])
      (by omega_only [e, hS, h0, hW, hj])
    exact htr.ko _ hp hs
  refine (hgr d hgp).mono fun st h => ?_
  obtain ⟨hpc, hsp2, hfr, hsv⟩ := h
  refine ⟨hpc.trans ?_, by rw [hsp2, hsp], ?_⟩
  · show Int64.ofBitVec (word d.dmem (rspOf d)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hsp, hret]
  · have htr2 := trKeep hpre htr (a := GrindZero.St d) (len := 648) (by omega_only [hS, hW, h0])
      (by omega_only [hS, h0]) hfr hsv.2.1
    exact post_of htr2 (fun r hr => (hsv.1 r hr).trans (hcs r hr)) (hsv.2.2.trans hdf)

/-- **The entry**: the pushes, the registers of the loop, to the head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (Head k m 0) ⟨m, Host.addrOf k⟩ := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  obtain ⟨hRm, hRn, hR⟩ := fMap hpre (tr_zero hpre)
  have hrsp : rspOf m = R 48 m + BitVec.ofNat 64 48 := (below_add _ _).symm
  let E := Env.ofMachine m [(R 48 m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (.cons (fun _ h => by cases h) .nil)
  have hm : Match E S0 m := by match_auto using [S0] [hrsp]
  ok_split w0_ok with hsp0 hbx0 h150 h140 h130 h120 hk0 hw8 hw16 hw24 hw32 hw40 hww0 hrg0
  walk_leaves hp w0 hwf rfl hm []
  have hf : SameOutside m.dmem st'.data.dmem (InRange (R 48 m + BitVec.ofNat 64 8) 40) := by
    have h := hm'.sameOutside_range hwf hww0 (r := 0) (sz := 56) (lo := 8) (hi := 48) rfl (hRn.mono (by decide))
      (by decide)
    exact h
  have hB8 : (R 48 m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 40 := by
    rw [add_nat (by omega_only [hR, h0, hW, wn]), hR]
    omega_only [h0]
  have hW8 : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (R 48 m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 56) (by rw [hrg0]; rfl) rfl ho
  refine .done _ ⟨hpc', hpre.n1, (reg_of hm' h130).trans rfl, (reg_of hm' h150).trans rfl,
    (reg_of hm' h140).trans rfl, ?_, ?_, reg_all hm' hk0 (by simp), ?_, fun p hp => ?_, hm'.df,
    trKeep hpre (tr_zero hpre) (a := R 48 m + BitVec.ofNat 64 8) (len := 40) (by omega_only [hB8, hW, h0])
      (by omega_only [hB8, h0]) hf (hm'.kept hwf)⟩
  · show st'.data.regs.get64 .rbx = _
    rw [reg_of hm' hbx0]
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    unfold nOf
    rw [Nat.mul_comm]
    rfl
  · show st'.data.regs.get64 .r12 = _
    rw [reg_of hm' h120, fix_eval (by have := hpre.eq1; unfold eqOf at this; exact this)]
    rfl
  · have hB48 : B m = R 48 m + BitVec.ofNat 64 8 := by
      have := bofs m 0
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact (reg_of hm' hsp0).trans ((eval_ptr rfl 8).trans (by rw [hB48]))
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [bofs]; exact (hW8 8 (by decide)).trans (by rw [hw8]; rfl)
    · rw [bofs]; exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
    · rw [bofs]; exact (hW8 24 (by decide)).trans (by rw [hw24]; rfl)
    · rw [bofs]; exact (hW8 32 (by decide)).trans (by rw [hw32]; rfl)
    · rw [bofs]; exact (hW8 40 (by decide)).trans (by rw [hw40]; rfl)
    · rw [bofs]
      refine (hf.word fun j hj h => ?_).trans (by rw [hrsp]; rfl)
      have e1 : (R 48 m + BitVec.ofNat 64 (8 + 40 + j)).toNat = (rspOf m).toNat - 48 + (8 + 40 + j) := by
        rw [add_nat (by omega_only [hR, h0, hW, wn, hj]), hR]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hB8, h0, hW, wn]), hB8, e1] at h
      omega_only [h, h0]

end

end

end X86.Pilot.RoundPoly
