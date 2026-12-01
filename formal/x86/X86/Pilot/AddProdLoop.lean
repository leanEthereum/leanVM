module

public import X86.Pilot.AddProdDefs
public import X86.Cfg.Tac
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# `constraints::Form::add_product`: the entry

The pushes, the header read, `(a.min(b))` in R15: the push's test when there are no groups, else the scan's head.
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddProdWalks
  X86.Code.F.Add_product_c8be44e2

@[expose] public section

theorem mn_eval [Labels] (E : Env) : mnS.eval E =
    if (E.regs .rsi).toNat < (E.regs .rdx).toNat then E.regs .rsi else E.regs .rdx := by
  show (if CmpOp.apply .ult .W64 (E.regs .rsi) (E.regs .rdx) = true then _ else _) = _
  rw [ultN]
  simp only [decide_eq_true_eq]
  rfl

theorem mx_eval [Labels] (E : Env) : mxS.eval E =
    if (E.regs .r14).toNat < (E.regs .r12).toNat then E.regs .r12 else E.regs .r14 := by
  show (if ((!CmpOp.apply .ult .W64 (E.regs .r12) (E.regs .r14)) &&
    !CmpOp.apply .eq .W64 (E.regs .r12) (E.regs .r14)) = true then _ else _) = _
  rw [ultN, eqN]
  have e : ((!decide ((E.regs .r12).toNat < (E.regs .r14).toNat)) &&
      !decide ((E.regs .r12).toNat = (E.regs .r14).toNat)) = decide ((E.regs .r14).toNat < (E.regs .r12).toNat) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rw [e]
  simp only [decide_eq_true_eq]
  rfl

theorem shl5 {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mul_comm]

theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} {qs : List Reg64} (hm : Match E S d)
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

theorem gv_back (x : BitVec 64) : x = x + BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide, BitVec.add_zero]

theorem len_test [Labels] {E : Env} {n : Nat} (hn : n < 2 ^ 64) (h : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (Sym.load 1 16 8) (Sym.load 1 16 8)) (.lit 0)).eval E = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 16 8).eval E) ((Sym.load 1 16 8).eval E))
    (BitVec.ofNat 64 0) = _
  rw [h, andZ, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

section
variable [AllocModel] [XHostV]

/-- The entry's environment: the frame, the groups' header. -/
abbrev EA (m : MachineData) : Env := Env.ofMachine m [(B m, 88), (gv m, 24)] (fun _ => 0) 0

/-- An entry leaf: the scan's registers and frame, no group passed. -/
theorem entryLeaf {m : MachineData} (hpre : Pre m) {S : SState} (hS : okA S = true) {st' : MachineState}
    (hm' : Match (EA m) S st'.data) : Pt m 0 st' := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm, hBn⟩ := frame_ok hpre.stk
  have vM := hpre.vM
  have vN := hpre.vN
  have vB' := vB hpre
  unfold Apart at vB'
  have hlen := len32 hpre
  have hrsp : rspOf m = B m + BitVec.ofNat 64 80 := (below_add _ _).symm
  have hwf : (EA m).WF := by env_auto
  unfold okA at hS
  ok_split hS with hk hax hbx hbp hsp h12 h13 h14 h15 hw32 hw40 hw48 hw56 hw64 hw72 hw80 hww hr
  have hL : (Sym.load 1 16 8).eval (EA m) = BitVec.ofNat 64 (lenM m) := by
    rw [show (Sym.load 1 16 8).eval (EA m) = (EA m).load 1 16 8 from rfl, load_eq (r := 1) rfl hpre.vM (by decide)]
    unfold lenM lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hP : (Sym.load 1 8 8).eval (EA m) = ptrM m := load_eq (r := 1) rfl hpre.vM (by decide)
  have hbpv : (Sym.bin .shl .W64 lenS (.lit 5)).eval (EA m) = BitVec.ofNat 64 (32 * lenM m) := by
    show BinOp.apply .shl .W64 ((Sym.load 1 16 8).eval (EA m)) (BitVec.ofNat 64 5) = _
    rw [hL, shl5 (by omega)]
  have hW8 : ∀ o, o + 8 ≤ 88 → word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EA m) :=
    fun o ho => hm'.word hwf (r := 0) (sz := 88) (by rw [hr]; rfl) rfl ho
  refine ⟨(reg_of hm' hax).trans hP, (reg_of hm' hbx).trans hL, (reg_of hm' hbp).trans hbpv,
    keepR hm' hk (by simp), keepR hm' hk (by simp), reg_of hm' h12, reg_of hm' h13,
    reg_of hm' h14, (reg_of hm' h15).trans (mn_eval _), (reg_of hm' hsp).trans (eval_ptr rfl 8),
    ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩, ?_, fun t ht => absurd ht (by omega)⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW8 32 (by decide)).trans (by rw [hw32]; rfl)
    · exact (hW8 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW8 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW8 56 (by decide)).trans (by rw [hw56]; rfl)
    · exact (hW8 64 (by decide)).trans (by rw [hw64]; rfl)
    · exact (hW8 72 (by decide)).trans (by rw [hw72]; rfl)
    · refine (hW8 80 (by decide)).trans ?_
      rw [hw80]
      show (EA m).load 0 80 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), ← hrsp]
  · exact hm'.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 32) (hi := 80) rfl (hBn.mono (by omega))
      (by decide)

/-- **The entry**: no groups (the push's test), or the scan's head with none passed. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (st.pc = Host.addrOf (k + 29) ∧ lenM m = 0 ∧ Pt m (lenM m) st) ∨
      (st.pc = Host.addrOf (k + 22) ∧ Hd m 0 st)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm, hBn⟩ := frame_ok hpre.stk
  have vM := hpre.vM
  have vN := hpre.vN
  have vB' := vB hpre
  unfold Apart at vB'
  have hlen := len32 hpre
  have hrsp : rspOf m = B m + BitVec.ofNat 64 80 := (below_add _ _).symm
  have hdi : reg m .rdi = gv m + BitVec.ofInt 64 (-24) := gv_back _
  have hwf : (EA m).WF := by env_auto
  have hm : Match (EA m) SA m := by match_auto using [SA] [hrsp, hdi]
  ok_split wA_ok with hA0 hA1 hdx1 hsi1
  have hL : (Sym.load 1 16 8).eval (EA m) = BitVec.ofNat 64 (lenM m) := by
    rw [show (Sym.load 1 16 8).eval (EA m) = (EA m).load 1 16 8 from rfl, load_eq (r := 1) rfl hpre.vM (by decide)]
    unfold lenM lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ht := len_test (E := EA m) (n := lenM m) (by omega) hL
  refine walk_then hp wA hwf (by walk_ret) rfl hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [ht] at h
    simp only [decide_eq_true_eq] at h
    have hP0 := entryLeaf hpre hA0 hm'
    refine .done _ (.inl ⟨hpc', h, ?_⟩)
    rw [h]
    exact hP0
  · have h := hc.1
    dsimp only at h
    rw [ht] at h
    simp only [decide_eq_false_iff_not] at h
    exact .done _ (.inr ⟨hpc', ⟨entryLeaf hpre hA1 hm', by omega, (reg_of hm' hsi1).trans rfl,
      (reg_of hm' hdx1).trans rfl⟩⟩)

end

end

end X86.Pilot.AddProd
