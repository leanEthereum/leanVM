module

public import X86.Pilot.BSNz54
public import X86.Pilot.BSNzAlloc

/-!
# `deferred::bytecode_sums`: the division

`DIV` at 68 (`divq %rcx`, RDX zero): `13312 ps / 13 ps = 1024`, the width; to `D69` (`div68`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

/-- The division's state: the frame, RSP at 16. -/
def S68 : SState := (init [240] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- After the division. -/
def S68' : SState := (divState .W64 .rcx S68).getD S68

theorem d68 : ((divState .W64 .rcx S68).isSome && S68'.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .rcx)) &&
    keeps S68' [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    S68'.reg .rsp == some (.ptr 0 16) && S68'.mem == [] && S68'.regions == [240]) = true := by
  decide +kernel

variable [XHost] [AllocModel]

/-- Past the division (69): the width in RAX. -/
structure D69 (k D : Nat) (m : MachineData) (w : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  nf : NFix D m st.data
  nz : ¬AllZero m
  wts : Wts m w st.data.dmem
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 1024
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (nW m)
  rdi : st.data.regs.get64 .rdi = w
  rsi : st.data.regs.get64 .rsi = rowsP m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (13312 * ps m)

/-- **The division**: to `D69`. -/
theorem div68 {k D : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {w : BitVec 64} {st : MachineState}
    (h : D68 k D m w st) : Eventually stepX (D69 k D m w) st := by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hz := hpre.nz h.nz
  have hps := ps_lt hpre
  have hps0 := hz.ps0
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S68 st.data := by match_with using [S68] [hrsp] [hal]
  ok_split d68 with hd hax hkp hsp hmem hrg
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hd
  have eS : S68' = S' := by unfold S68'; rw [hS', Option.getD_some]
  rw [eS] at hax hkp hsp hmem hrg
  have hdp : (divD .W64 .rcx :: b11.drop 11).IsInfixAt Host.prog (k + 68) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b11.drop 11).IsInfixAt b11 10 from
      ⟨[], by rfl⟩) b11_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  have hpc : st = ⟨st.data, Host.addrOf (k + 68)⟩ := by rw [← h.pc]
  rw [hpc]
  refine Eventually.bind (div_ok rfl hdp hwf hm hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => .done _ ?_
  · rw [get_low, low_W64, h.rdx]; rfl
  · rw [get_low, low_W64, h.rcx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show nW m < 2 ^ Width.W64.bits by simp only [Width.bits]; unfold nW; omega_only [hps])]
    unfold nW; omega_only [hps0]
  have hww : writesWithin S' [] = true := by rw [writesWithin, hmem]; rfl
  have hf : SameOutside st.data.dmem st2.data.dmem (fun _ => False) :=
    (hm2.sameOutside_within hwf hww).mono fun _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil
  have hk1 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hwd : ∀ a, word st2.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
  have hl1 : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_frame hpre (hf.mono fun _ h => h.elim)
  have hkr : ∀ q ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm2 hkp hq
  refine ⟨hpc2, ⟨(reg_of hm2 hsp).trans (eval_ptr rfl 16),
    X86.Cfg.CallFrame.walk1 h.nf.cf hm2 hwf hww (r := 0) (sz := 240) rfl (ws_av m) rfl,
    (h.nf.fr.trans hf).mono fun q hq => hq.elim id False.elim, fun q hq => (hl1 q).trans (h.nf.lv q hq),
    (hwd _).trans h.nf.out⟩, h.nz,
    ⟨⟨(hwd _).trans h.wts.hd.1, (hwd _).trans h.wts.hd.2.1, (hwd _).trans h.wts.hd.2.2⟩,
      h.wts.bk.keep hk1 (hl1 w), fun i hi j hj => (hwd _).trans (h.wts.val i hi j hj)⟩,
    ?_, (hkr _ (by simp)).trans h.rcx, (hkr _ (by simp)).trans h.rdi, (hkr _ (by simp)).trans h.rsi,
    (hkr _ (by simp)).trans h.r12⟩
  rw [reg_of hm2 hax]
  show BinOp.apply .udiv .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .rcx) = _
  rw [h.rax, h.rcx, udivN (by omega_only [hps]), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold nW; omega_only [hps])]
  unfold nW
  rw [show 13312 * ps m = 1024 * (13 * ps m) by omega, Nat.mul_div_cancel _ (by omega_only [hps0])]

end

end X86.Pilot.BS
