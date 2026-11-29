module

public import X86.Sym.Div
public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Stable_parallel_block
public meta import X86.Code.F.Stable_parallel_block
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# Pilot: `stable_parallel::block`, a block's range of indices

`block(b, n, blocks) = b * n / blocks .. (b + 1) * n / blocks` (`crates/stable_prover/parallel/src/lib.rs`), the
products wrapping, with a `DIV` per bound: 32-bit when both operands fit, else 64-bit. A walk stops at each `DIV`
(`div_ok` takes the machine past it); the two first divisions meet at directive 18, where the second bound's walk
starts afresh.
-/

namespace X86.Pilot.Block

open X86.Sym X86.Code.F.Stable_parallel_block

@[expose] public section

/-- At the entry, and at directive 18: the return address (region 0). -/
def SB : SState := init [8] [(.rsp, .ptr 0 0)]

-- To the first `DIV`, 64- or 32-bit, or the trap of a zero `blocks`.
sym_walk wA := run code jumps [11, 16] 0 SB

-- To directive 18, past each first `DIV`.
sym_walk wB := run code jumps [18] 12 ((divState .W64 .rcx (leafState (run code jumps [11, 16] 0 SB) 2 SB)).getD SB)
sym_walk wC := run code jumps [18] 17 ((divState .W32 .rcx (leafState (run code jumps [11, 16] 0 SB) 1 SB)).getD SB)

-- From directive 18 to the second `DIV`.
sym_walk wM := run code jumps [27, 34] 18 SB

-- To the return, past each second `DIV`.
sym_walk wD := run code jumps [] 28 ((divState .W64 .rcx (leafState (run code jumps [27, 34] 18 SB) 1 SB)).getD SB)
sym_walk wE := run code jumps [] 35 ((divState .W32 .rcx (leafState (run code jumps [27, 34] 18 SB) 0 SB)).getD SB)

/-- The callee-saved registers as at the walk's start. -/
def csOk (S : SState) : Bool := ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64).all fun q => S.reg q == some (.reg q)

/-- The products' bound test: both operands below `2 ^ 32`. -/
def fitS (x y : Sym) : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 x y) (.lit 32)) (.lit 0)

/-- `b * n` and `(b + 1) * n`. -/
def p1S : Sym := .bin .mul .W64 (.reg .rsi) (.reg .rdi)
def p2S : Sym := .bin .mul .W64 (.reg .rsi) (.bin .add .W64 (.reg .rdi) (.lit 1))

theorem wA_ok : (wA.S1.reg .rax == some p1S && wA.S1.reg .rcx == some (.reg .rdx) && wA.S1.reg .rdx == some (.lit 0) &&
    wA.S1.reg .rsp == some (.ptr 0 0) && csOk wA.S1 && wA.S1.mem == []) = true := by decide +kernel

theorem wA_d64 : (divState .W64 .rcx wA.S1).isSome = true := by decide +kernel
theorem wA_d32 : (divState .W32 .rcx wA.S1).isSome = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .r8 == some (.bin .udiv .W64 p1S (.reg .rdx)) && wB.S0.reg .rcx == some (.reg .rdx) &&
    wB.S0.reg .rdi == some (.reg .rdi) && wB.S0.reg .rsi == some (.reg .rsi) && wB.S0.reg .rsp == some (.ptr 0 0) &&
    csOk wB.S0 && wB.S0.mem == []) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .r8 == some (.bin .udiv .W32 p1S (.reg .rdx)) && wC.S0.reg .rcx == some (.reg .rdx) &&
    wC.S0.reg .rdi == some (.reg .rdi) && wC.S0.reg .rsi == some (.reg .rsi) && wC.S0.reg .rsp == some (.ptr 0 0) &&
    csOk wC.S0 && wC.S0.mem == []) = true := by decide +kernel

theorem wM_ok : (wM.S1.reg .rax == some p2S && wM.S1.reg .rdx == some (.lit 0) &&
    wM.S0.reg .rax == some (.un .trunc .W32 p2S) && wM.S0.reg .rdx == some (.lit 0) &&
    wM.S0.reg .rcx == some (.reg .rcx) && wM.S1.reg .rcx == some (.reg .rcx)) = true := by decide +kernel

theorem wM_d64 : (divState .W64 .rcx wM.S1).isSome = true := by decide +kernel
theorem wM_d32 : (divState .W32 .rcx wM.S0).isSome = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rax == some (.reg .r8) && wD.S0.reg .rdx == some (.bin .udiv .W64 p2S (.reg .rcx)) &&
    wD.S0.reg .rsp == some (.ptr 0 8) && csOk wD.S0 && wD.S0.mem == []) = true := by decide +kernel

theorem wE_ok : (wE.S0.reg .rax == some (.reg .r8) &&
    wE.S0.reg .rdx == some (.bin .udiv .W32 (.un .trunc .W32 p2S) (.reg .rcx)) &&
    wE.S0.reg .rsp == some (.ptr 0 8) && csOk wE.S0 && wE.S0.mem == []) = true := by decide +kernel

theorem lA1 : leafState (run code jumps [11, 16] 0 SB) 1 SB = wA.S1 := by rw [wA]; rfl
theorem lA2 : leafState (run code jumps [11, 16] 0 SB) 2 SB = wA.S1 := by rw [wA]; rfl
theorem lM0 : leafState (run code jumps [27, 34] 18 SB) 0 SB = wM.S0 := by rw [wM]; rfl
theorem lM1 : leafState (run code jumps [27, 34] 18 SB) 1 SB = wM.S1 := by rw [wM]; rfl

/-- The arguments: the block, the indices, the blocks. -/
def Pre (m : MachineData) : Prop :=
  m.regs.get64 .rdx ≠ 0 ∧ Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8

/-- The postcondition: RAX `b * n / blocks`, RDX `(b + 1) * n / blocks`, the products wrapping; memory and the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = m.regs.get64 .rsi * m.regs.get64 .rdi / m.regs.get64 .rdx ∧
    m'.regs.get64 .rdx = m.regs.get64 .rsi * (m.regs.get64 .rdi + 1) / m.regs.get64 .rdx ∧
    m'.dmem = m.dmem ∧ Saved m m'

section
variable [Host]

theorem cs_of {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (h : csOk S = true) :
    ∀ r, calleeSaved r = true → d.regs.get64 r = env.regs r := by
  intro r hr
  have hq : ∀ q ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64), S.reg q = some (.reg q) := by
    simpa [csOk, List.all_eq_true] using h
  have hmem : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64) := by
    cases r <;> simp [calleeSaved] at hr ⊢
  exact hm.regs r _ (hq r hmem)

omit [Host] in
/-- The bound test passed: both operands below `2 ^ 32`. -/
theorem lt32 {x y : BitVec 64}
    (h : BinOp.apply .shr .W64 (BinOp.apply .or .W64 x y) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0) :
    x.toNat < 2 ^ 32 ∧ y.toNat < 2 ^ 32 := by
  simp only [BinOp.apply, low_W64, ext_W64] at h
  rw [show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl] at h
  have h' : ((x ||| y) >>> 32).toNat = 0 := by
    rw [show (x ||| y) >>> 32 = BitVec.ushiftRight (x ||| y) 32 from rfl, h]
    rfl
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at h'
  have hx : x.toNat ≤ x.toNat ||| y.toNat := Nat.left_le_or
  have hy : y.toNat ≤ x.toNat ||| y.toNat := Nat.or_comm _ _ ▸ Nat.left_le_or
  omega

omit [Host] in
/-- The 32-bit quotient of operands below `2 ^ 32` is the 64-bit one. -/
theorem div32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ext .W32 (low .W32 x / low .W32 y) = x / y := by
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_udiv, Width.bits]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))

omit [Host] in
theorem div64 (x y : BitVec 64) : ext .W64 (low .W64 x / low .W64 y) = x / y := by
  simp only [low_W64, ext_W64]

/-- At directive 18: the first bound in R8. -/
structure At18 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 18)
  rsp : rspOf st.data = rspOf m
  rcx : st.data.regs.get64 .rcx = m.regs.get64 .rdx
  rdi : st.data.regs.get64 .rdi = m.regs.get64 .rdi
  rsi : st.data.regs.get64 .rsi = m.regs.get64 .rsi
  r8 : st.data.regs.get64 .r8 = m.regs.get64 .rsi * m.regs.get64 .rdi / m.regs.get64 .rdx
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  dmem : st.data.dmem = m.dmem
  df : st.data.df = m.df

/-- **The second bound**: from directive 18, its `DIV`, the return. -/
theorem tail {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At18 k m st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
      st := by
  obtain ⟨hk0, hmap, hnw⟩ := hpre
  have hmap' : Mapped st.data.dmem (rspOf m) 8 := by rw [hA.dmem]; exact hmap
  let E := Env.ofMachine st.data [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap', hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial
      trivial trivial
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax1, hdx1⟩, hax0⟩, hdx0⟩, hcx0⟩, hcx1⟩ := hok
  have hfin : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.reg .rax = some (.reg .r8) →
      S.reg .rsp = some (.ptr 0 8) → csOk S = true → S.mem = [] → st'.pc = Int64.ofBitVec ((Sym.load 0 0 8).eval E) →
      st'.data.regs.get64 .rdx = m.regs.get64 .rsi * (m.regs.get64 .rdi + 1) / m.regs.get64 .rdx →
      st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data := by
    intro S st' hm' hax hsp hcs hmem hpc' hdx
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    refine ⟨?_, ?_, (hm'.regs .rax _ hax).trans hA.r8, hdx, hd.trans hA.dmem,
      fun r hr => (cs_of hm' hcs r hr).trans (hA.cs r hr), hd ▸ hA.dmem ▸ Kept.refl _, hm'.df.trans hA.df⟩
    · rw [hpc', show (Sym.load 0 0 8).eval E = E.load 0 0 8 from rfl,
        load_eq (m := st.data) (R := [(rspOf m, 8)]) (r := 0) rfl hmap' (by decide), BitVec.add_zero,
        hA.dmem, ← hA.rsp]
      rw [hA.rsp]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp,
        show (Sym.ptr 0 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
  have hy0 : (m.regs.get64 .rdx).toNat ≠ 0 := fun h => hk0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hreg : ∀ x : BitVec 64, x = p2S.eval E → x = m.regs.get64 .rsi * (m.regs.get64 .rdi + 1) := by
    intro x hx
    rw [hx]
    show st.data.regs.get64 .rsi * (st.data.regs.get64 .rdi + BitVec.ofNat 64 1) = _
    rw [hA.rsi, hA.rdi]
    rfl
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- Both below `2 ^ 32`: `DIV` at 32 bits.
    have h1 : (fitS p2S (.reg .rcx)).eval E = true := hc1.1
    simp only [fitS, SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval] at h1
    obtain ⟨hx, hy⟩ := lt32 h1
    have hy' : (m.regs.get64 .rdx).toNat < 2 ^ 32 := by rw [← hA.rcx]; exact hy
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wM_d32
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W32 .rcx :: code.drop 35).IsInfixAt Host.prog (k + 34) :=
      List.IsInfixAt.trans (show (divD .W32 .rcx :: code.drop 35).IsInfixAt code 34 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = m.regs.get64 .rdx := (hm1.regs .rcx _ hcx0).trans hA.rcx
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wM.S0.getR (.low .rdx .W32) = some (.lit 0) from hdx0)]
      rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      omega
    have hst : (divState .W32 .rcx (leafState (run code jumps [27, 34] 18 SB) 0 SB)).getD SB = S' := by
      rw [lM0, hS']
      rfl
    have hok := wE_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
    refine walk_then hp wE hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _
      (hfin _ st3 hm3 hax hsp hcs hmem hpc3 ?_), trivial⟩
    rw [hm3.regs .rdx _ hdx]
    show BinOp.apply .udiv .W32 (UnOp.apply .trunc .W32 (p2S.eval E)) (E.regs .rcx) = _
    simp only [BinOp.apply, UnOp.apply, low_ext]
    rw [div32 hx hy, hreg _ rfl]
    show _ / st.data.regs.get64 .rcx = _
    rw [hA.rcx]
  · -- `DIV` at 64 bits.
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wM_d64
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .rcx :: code.drop 28).IsInfixAt Host.prog (k + 27) :=
      List.IsInfixAt.trans (show (divD .W64 .rcx :: code.drop 28).IsInfixAt code 27 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = m.regs.get64 .rdx := (hm1.regs .rcx _ hcx1).trans hA.rcx
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wM.S1.getR (.low .rdx .W64) = some (.lit 0) from hdx1)]
      rfl
    · rw [get_low, hcx, low_W64]
      exact hy0
    have hst : (divState .W64 .rcx (leafState (run code jumps [27, 34] 18 SB) 1 SB)).getD SB = S' := by
      rw [lM1, hS']
      rfl
    have hok := wD_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
    refine walk_then hp wD hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _
      (hfin _ st3 hm3 hax hsp hcs hmem hpc3 ?_), trivial⟩
    rw [hm3.regs .rdx _ hdx]
    show BinOp.apply .udiv .W64 (p2S.eval E) (E.regs .rcx) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hreg _ rfl]
    show _ / st.data.regs.get64 .rcx = _
    rw [hA.rcx]

/-- **The contract**: placed anywhere, `block` returns `b * n / blocks` and `(b + 1) * n / blocks`. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hk0, hmap, hnw⟩ := hpre
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hy0 : (m.regs.get64 .rdx).toNat ≠ 0 := fun h => hk0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hax, hcx⟩, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have h18 : ∀ (S : SState) (st2 : MachineState), Match E S st2.data → S.reg .rcx = some (.reg .rdx) →
      S.reg .rdi = some (.reg .rdi) → S.reg .rsi = some (.reg .rsi) → S.reg .rsp = some (.ptr 0 0) → csOk S = true →
      S.mem = [] → st2.pc = Host.addrOf (k + 18) →
      st2.data.regs.get64 .r8 = m.regs.get64 .rsi * m.regs.get64 .rdi / m.regs.get64 .rdx →
      Eventually (step1 Host.exe)
        (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st2 :=
    fun S st2 hm2 h2cx h2di h2si h2sp h2cs h2mem hpc2 hr8 => tail hp ⟨hk0, hmap, hnw⟩ st2
      ⟨hpc2, (hm2.regs .rsp _ h2sp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hm2.regs .rcx _ h2cx,
        hm2.regs .rdi _ h2di, hm2.regs .rsi _ h2si, hr8, cs_of hm2 h2cs, Match.dmem_eq hm2 hwf h2mem, hm2.df⟩
  have hp1 : p1S.eval E = m.regs.get64 .rsi * m.regs.get64 .rdi := rfl
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- A zero `blocks`: the trap, which the precondition excludes.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h1
    exact absurd h1 hk0
  · -- Both below `2 ^ 32`: `DIV` at 32 bits.
    have h1 : (fitS p1S (.reg .rdx)).eval E = true := hc1.1
    simp only [fitS, SBool.eval, CmpOp.apply, low_W64, beq_iff_eq, Sym.eval] at h1
    obtain ⟨hx, hy⟩ := lt32 h1
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wA_d32
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W32 .rcx :: code.drop 17).IsInfixAt Host.prog (k + 16) :=
      List.IsInfixAt.trans (show (divD .W32 .rcx :: code.drop 17).IsInfixAt code 16 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx1 : d1.regs.get64 .rcx = m.regs.get64 .rdx := hm1.regs .rcx _ hcx
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wA.S1.getR (.low .rdx .W32) = some (.lit 0) from hdx)]
      rfl
    · rw [get_low, hcx1]
      simp only [low, BitVec.toNat_setWidth, Width.bits]
      have hy' : (m.regs.get64 .rdx).toNat < 2 ^ 32 := hy
      omega
    have hst : (divState .W32 .rcx (leafState (run code jumps [11, 16] 0 SB) 1 SB)).getD SB = S' := by
      rw [lA1, hS']
      rfl
    have hok := wC_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨h8, h2cx⟩, h2di⟩, h2si⟩, h2sp⟩, h2cs⟩, h2mem⟩ := hok
    refine walk_then hp wC hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ =>
      h18 _ st3 hm3 h2cx h2di h2si h2sp h2cs h2mem hpc3 ?_, trivial⟩
    rw [hm3.regs .r8 _ h8]
    show BinOp.apply .udiv .W32 (p1S.eval E) (E.regs .rdx) = _
    simp only [BinOp.apply]
    rw [div32 hx hy, hp1]
    rfl
  · -- `DIV` at 64 bits.
    obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wA_d64
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .rcx :: code.drop 12).IsInfixAt Host.prog (k + 11) :=
      List.IsInfixAt.trans (show (divD .W64 .rcx :: code.drop 12).IsInfixAt code 11 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hcx1 : d1.regs.get64 .rcx = m.regs.get64 .rdx := hm1.regs .rcx _ hcx
    refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR (show wA.S1.getR (.low .rdx .W64) = some (.lit 0) from hdx)]
      rfl
    · rw [get_low, hcx1, low_W64]
      exact hy0
    have hst : (divState .W64 .rcx (leafState (run code jumps [11, 16] 0 SB) 2 SB)).getD SB = S' := by
      rw [lA2, hS']
      rfl
    have hok := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨h8, h2cx⟩, h2di⟩, h2si⟩, h2sp⟩, h2cs⟩, h2mem⟩ := hok
    refine walk_then hp wB hwf (by walk_ret) hpc2 (hst ▸ hm2) ⟨fun st3 ⟨hm3, _, hpc3⟩ =>
      h18 _ st3 hm3 h2cx h2di h2si h2sp h2cs h2mem hpc3 ?_, trivial⟩
    rw [hm3.regs .r8 _ h8]
    show BinOp.apply .udiv .W64 (p1S.eval E) (E.regs .rdx) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl

end

end

end X86.Pilot.Block
