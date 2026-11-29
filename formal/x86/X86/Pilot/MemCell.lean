module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Cell
public meta import X86.Code.F.Cell
public meta import X86.Sym

/-!
# Pilot: `cpu::execute::Mem::cell`, a cell of the VM's memory

`cell(&self, i)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): cell `i & 0xffff` of page `i >> 16`, or the
unwritten cell (a static) past the pages, its 24 bytes copied to the output. Three walks: to the page test, the page's
cell, the copy; each address read is a region of its own, reached by an alias.
-/

namespace X86.Pilot.MemCell

open X86.Sym X86.Code.F.Cell

@[expose] public section

def C0 : SState := init [8] [(.rsp, .ptr 0 0)]

/-- The page's descriptor's address, `RSI + 24 R8`. -/
def pageS : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r8)
  (.lit 2))) (.lit 8))

/-- The page's descriptor (region 0), the return address (region 1). -/
def C6 : SState := (init [24, 8] [(.rsp, .ptr 1 0)]).withAlias pageS 0 0

/-- The cell, at RAX. -/
def C15 : SState := (init [24, 24, 8] [(.rdi, .ptr 1 0), (.rsp, .ptr 2 0)]).withAlias (.reg .rax) 0 0

sym_walk cA := run code jumps [6, 15] 0 C0
sym_walk cB := run code jumps [15] 6 C6
sym_walk cC := run code jumps [] 15 C15

/-- The unwritten cell's label. -/
def Ld : Label := ".Lanon.980e00a3a4b03c317c9730c8da87c1da.33"
def segS : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg .rcx)) (.lit 16)
def offS : Sym := .un (.zext .W16) .W32 (.un .trunc .W32 (.reg .rcx))
def srcS : Sym := .bin .add .W64 (.load 0 8 8) (.bin .shl .W32 (.bin .add .W64 offS (.bin .mul .W64 offS (.lit 2))) (.lit 3))

theorem cA_ok : (cA.S0.reg .rax == some (.un .trunc .W32 (.label Ld)) && cA.S0.reg .r8 == some segS &&
    cA.S0.reg .rcx == some (.reg .rcx) && cA.S0.reg .rsi == some (.reg .rsi) && cA.S0.reg .rdi == some (.reg .rdi) &&
    cA.S0.reg .rsp == some (.ptr 0 0) && csOk cA.S0 && cA.S0.mem == []) = true := by decide +kernel

theorem cB_ok : (cB.S1.reg .rax == some srcS && cB.S1.reg .rdi == some (.reg .rdi) && cB.S1.reg .rsp == some (.ptr 1 0) &&
    csOk cB.S1 && cB.S1.mem == []) = true := by decide +kernel

theorem cC_ok : ((List.range 3).all (fun t => loadSym cC.S0.mem 1 (8 * t) 8 == .load 0 (8 * t) 8) &&
    cC.S0.reg .rsp == some (.ptr 2 8) && csOk cC.S0 && writesWithin cC.S0 [(1, 0, 24)] &&
    cC.S0.regions == [24, 24, 8]) = true := by decide +kernel

/-- The page and the cell of `i`. -/
def segOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat % 2 ^ 32 / 2 ^ 16
def offOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat % 2 ^ 16
def pageOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi + BitVec.ofNat 64 (24 * segOf m)

section
variable [Host]

def lab : BitVec 64 := (Labels.label Ld).toBitVec

/-- The cell's address: in its page, or the unwritten cell. -/
def srcOf (m : MachineData) : BitVec 64 :=
  if segOf m < (m.regs.get64 .rdx).toNat then word m.dmem (pageOf m + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * offOf m)
  else lab

/-- The precondition: the output, the return address, the cell and, for a page, its descriptor data memory, apart; the
unwritten cell below `2 ^ 32` (its address is a 32-bit immediate); the cell within its page. -/
structure Pre (m : MachineData) : Prop where
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  oMap : Mapped m.dmem (m.regs.get64 .rdi) 24
  oNw : NoWrap (m.regs.get64 .rdi) 24
  lab32 : lab.toNat + 24 ≤ 2 ^ 32
  page : segOf m < (m.regs.get64 .rdx).toNat → Mapped m.dmem (pageOf m) 24 ∧ NoWrap (pageOf m) 24 ∧
    Apart (pageOf m) 24 (rspOf m) 8 ∧ offOf m < (word m.dmem (pageOf m + BitVec.ofNat 64 16)).toNat
  sMap : Mapped m.dmem (srcOf m) 24
  sNw : NoWrap (srcOf m) 24
  so : Apart (srcOf m) 24 (m.regs.get64 .rdi) 24
  sk : Apart (srcOf m) 24 (rspOf m) 8
  ok : Apart (m.regs.get64 .rdi) 24 (rspOf m) 8

/-- The postcondition: the output holds the cell's 24 bytes; every other byte as it was; the callee-saved registers
kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t < 3, word m'.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 (8 * t)) = word m.dmem (srcOf m + BitVec.ofNat 64 (8 * t))) ∧
    SameOutside m.dmem m'.dmem (InRange (m.regs.get64 .rdi) 24) ∧ Saved m m'

/-- **The copy**: from the cell's address in RAX, its 24 bytes to the output, the return. -/
theorem copy_tail {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + 15)) (hax : st.data.regs.get64 .rax = srcOf m)
    (hdi : st.data.regs.get64 .rdi = m.regs.get64 .rdi) (hsp : rspOf st.data = rspOf m)
    (hcs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r) (hd : st.data.dmem = m.dmem)
    (hdf : st.data.df = m.df) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  let E := Env.ofMachine st.data [(srcOf m, 24), (m.regs.get64 .rdi, 24), (rspOf m, 8)] (fun _ => 0) 0
  have mapE : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → Mapped E.mem0 a n := fun h => by
    rw [show E.mem0 = st.data.dmem from rfl, hd]; exact h
  have hwf : E.WF := Env.wf_of ⟨⟨mapE hpre.sMap, hpre.sNw⟩, ⟨mapE hpre.oMap, hpre.oNw⟩, ⟨mapE hpre.kMap, hpre.kNw⟩,
    trivial⟩ (by simp [E, hpre.so, hpre.sk, hpre.ok])
  have hm : Match E C15 st.data := by
    have h0 : Match E (init [24, 24, 8] [(.rdi, .ptr 1 0), (.rsp, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hdi.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hsp.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (hax.trans (by rw [Env.base_eq (b := srcOf m) (n := 24) rfl]; exact (BitVec.add_zero _).symm))
  have hok := cC_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨hw, hsp'⟩, hcs'⟩, hww⟩, hreg⟩ := hok
  refine walk_then hp cC hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  refine ⟨?_, ?_, fun t ht => ?_, ?_, fun r hr => (hm'.calleeSaved hcs' r hr).trans (hcs r hr), hd ▸ hk,
    hm'.df.trans hdf⟩
  · rw [hpc', show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq (r := 2) rfl (mapE hpre.kMap) (by decide),
      BitVec.add_zero, hd]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp',
      show (Sym.ptr 2 8).eval E = rspOf m + BitVec.ofNat 64 8 from eval_ptr rfl 8]
  · rw [hm'.word hwf (r := 1) (o := 8 * t) (sz := 24) (by rw [hreg]; rfl) rfl (by omega), hw t ht]
    show E.load 0 (8 * t) 8 = _
    rw [load_eq (r := 0) rfl (mapE hpre.sMap) (by omega), hd]
  · have := hm'.sameOutside_range hwf hww (r := 1) (b := m.regs.get64 .rdi) (sz := 24) (lo := 0) (hi := 24) rfl
      hpre.oNw (by decide)
    rw [show E.mem0 = st.data.dmem from rfl, hd] at this
    simpa using this

/-- **The contract**: placed anywhere, `cell` copies cell `i`, or the unwritten cell, to the output. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have l32 := hpre.lab32
  let E := Env.ofMachine m [(rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E C0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hok := cA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hax, h8⟩, hcx⟩, hsi⟩, hdi⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  have hseg : segS.eval E = BitVec.ofNat 64 (segOf m) := by
    show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (m.regs.get64 .rcx)) (BitVec.ofNat 64 16) = _
    simp only [BinOp.apply, UnOp.apply, show shiftCount .W32 (BitVec.ofNat 64 16) = 16 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, segOf]
    rw [show ∀ x : BitVec 32, x.ushiftRight 16 = x >>> 16 from fun _ => rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_setWidth]
    omega
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 segS (.reg .rdx))).eval E = b →
      (b = true ↔ ¬segOf m < (m.regs.get64 .rdx).toNat) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hseg] at hb
    rw [← hb, show (Sym.reg .rdx).eval E = m.regs.get64 .rdx from rfl]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by unfold segOf; omega)]
  refine walk_then hp cA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- Past the pages: the unwritten cell.
    have hno := (hcond _ hc1.1).mp rfl
    refine copy_tail hp hpre st1 hpc1 ((hm1.regs .rax _ hax).trans ?_) (hm1.regs .rdi _ hdi)
      ((hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))) (hm1.calleeSaved hcs)
      (Match.dmem_eq hm1 hwf hmem) hm1.df
    show UnOp.apply .trunc .W32 lab = _
    simp only [srcOf, hno, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  · -- A page: its descriptor, the cell's bound, its address.
    have hin : segOf m < (m.regs.get64 .rdx).toNat := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Decidable.not_not] at this
      exact this
    obtain ⟨pMap, pNw, pK, poff⟩ := hpre.page hin
    have hd1 : st1.data.dmem = m.dmem := Match.dmem_eq hm1 hwf hmem
    let E6 := Env.ofMachine st1.data [(pageOf m, 24), (rspOf m, 8)] (fun _ => 0) 0
    have mapE6 : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → Mapped E6.mem0 a n := fun h => by
      rw [show E6.mem0 = st1.data.dmem from rfl, hd1]; exact h
    have hwf6 : E6.WF := Env.wf_of ⟨⟨mapE6 pMap, pNw⟩, ⟨mapE6 hpre.kMap, hpre.kNw⟩, trivial⟩ (by simp [E6, pK])
    have hr8 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 (segOf m) := (hm1.regs .r8 _ h8).trans hseg
    have hrsi : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi
    have hrcx : st1.data.regs.get64 .rcx = m.regs.get64 .rcx := hm1.regs .rcx _ hcx
    have hm6 : Match E6 C6 st1.data := by
      have h0 : Match E6 (init [24, 8] [(.rsp, .ptr 1 0)]) st1.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))).trans
          ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
      refine h0.withAlias ?_
      show BinOp.apply .add .W64 (st1.data.regs.get64 .rsi) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st1.data.regs.get64 .r8) (BinOp.apply .mul .W64 (st1.data.regs.get64 .r8) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := pageOf m) (n := 24) rfl, hrsi, hr8]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold pageOf
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      omega
    have hoff : (offS.eval E6).toNat = offOf m := by
      show (UnOp.apply (.zext .W16) .W32 (UnOp.apply .trunc .W32 (st1.data.regs.get64 .rcx))).toNat = _
      rw [hrcx]
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits, offOf]
      omega
    have hl16 : E6.load 0 16 8 = word m.dmem (pageOf m + BitVec.ofNat 64 16) := by
      rw [load_eq (r := 0) rfl (mapE6 pMap) (by decide), hd1]
    have hl8 : E6.load 0 8 8 = word m.dmem (pageOf m + BitVec.ofNat 64 8) := by
      rw [load_eq (r := 0) rfl (mapE6 pMap) (by decide), hd1]
    have hok := cB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hax6, hdi6⟩, hsp6⟩, hcs6⟩, hmem6⟩ := hok
    simp only [Stop.Ok] at hpc1
    refine walk_then hp cB hwf6 (by walk_ret) hpc1 hm6 ⟨fun st2 ⟨_, hc2, _⟩ => ?_, fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
    · -- Past the page's end: the trap, which the precondition excludes.
      have h2 : (SBool.not (SBool.cmp .ult .W64 offS (.load 0 16 8))).eval E6 = true := hc2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h2
      rw [hoff, show (Sym.load 0 16 8).eval E6 = E6.load 0 16 8 from rfl, hl16] at h2
      exact absurd poff h2
    · refine copy_tail hp hpre st2 hpc2 ((hm2.regs .rax _ hax6).trans ?_) ((hm2.regs .rdi _ hdi6).trans (hm1.regs .rdi _ hdi))
        ((hm2.regs .rsp _ hsp6).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
        (fun r hr => (hm2.calleeSaved hcs6 r hr).trans (hm1.calleeSaved hcs r hr))
        ((Match.dmem_eq hm2 hwf6 hmem6).trans hd1) (hm2.df.trans hm1.df)
      show BinOp.apply .add .W64 (E6.load 0 8 8) (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (offS.eval E6)
        (BinOp.apply .mul .W64 (offS.eval E6) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
      have hlt : offOf m < 2 ^ 16 := Nat.mod_lt _ (by decide)
      have hoffV : offS.eval E6 = BitVec.ofNat 64 (offOf m) :=
        BitVec.eq_of_toNat_eq (by rw [hoff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      simp only [srcOf, hin, ↓reduceIte]
      rw [hl8, hoffV]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W32 (BitVec.ofNat 64 3) = 3 from rfl]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
      generalize offOf m = o at hlt ⊢
      rw [show o % 2 ^ 64 = o from Nat.mod_eq_of_lt (by omega), show (2 : Nat) % 2 ^ 64 = 2 from rfl,
        show o * 2 % 2 ^ 64 = o * 2 from Nat.mod_eq_of_lt (by omega),
        show (o + o * 2) % 2 ^ 64 = o + o * 2 from Nat.mod_eq_of_lt (by omega),
        show (o + o * 2) % 2 ^ 32 = o + o * 2 from Nat.mod_eq_of_lt (by omega),
        show (o + o * 2) * 2 ^ 3 % 2 ^ 32 = (o + o * 2) * 2 ^ 3 from Nat.mod_eq_of_lt (by omega)]
      omega

end

end

end X86.Pilot.MemCell
