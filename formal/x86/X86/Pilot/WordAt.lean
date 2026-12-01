module

public import X86.Pilot.MallocKit
public import X86.Pilot.MemCell
public import X86.Pilot.ExecFault
public import X86.Code.F.Execute_word_at_435558bc
public meta import X86.Code.F.Execute_word_at_435558bc
public meta import X86.Sym

/-!
# Pilot: `cpu::execute::word_at`, a frame's word

`word_at(m, fp, offset) = Ok(m.get(cell_at(fp, offset)?))` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`):
the cell `c = fp + offset` (as `u64`) when `c < MAX_CELLS = 2^28`, else `Err(fault(Fault::OutOfMemory))`. The memory
comes split as its pages' pointer and length (RSI, RDX), the result through RDI. A walk to the bounds test, cut at
both sides; then a walk to `Mem::cell` and one to the return, or a walk to `fault` (with a nonnull `malloc`) and one
to the return.
-/

namespace X86.Pilot.WordAt

open X86.Sym X86.Code.F.Execute_word_at_435558bc X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-- The frame from the callee's return address up (region 0): that slot, the fault, the pushes, the return address. -/
def SA : SState := init [88] [(.rsp, .ptr 0 80)]
/-- At either side of the test, RSP past the call's slot. -/
def SF : SState := init [88] [(.rsp, .ptr 0 8)]
/-- Back from `fault`: the frame, the result (region 1). -/
def SB : SState := init [88, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
/-- Back from `cell`: the frame, the result, the cell at R14. -/
def SC : SState := init [88, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 0 8)]

sym_walk wA := run code jumps [10, 15] 0 SA
sym_walk wF := run code jumps [] 10 SF
sym_walk wO := run code jumps [] 15 SF
sym_walk wB := run code jumps [] 13 SB
sym_walk wC := run code jumps [] 19 SC

/-- `fp + offset` as the binary computes it. -/
def sumS : Sym := .bin .add .W64 (.un .trunc .W32 (.reg .rcx)) (.un .trunc .W32 (.reg .r8))

/-- The callees. -/
def cellL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem4cell"
def faultL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute5fault"

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

theorem wA_ok : (wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .rcx == some sumS &&
    wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .rsi == some (.reg .rsi) && wA.S0.reg .rdx == some (.reg .rdx) &&
    kept4.all (fun q => wA.S0.reg q == some (.reg q)) && loadSym wA.S0.mem 0 64 8 == .reg .rbx &&
    loadSym wA.S0.mem 0 72 8 == .reg .r14 && loadSym wA.S0.mem 0 80 8 == .load 0 80 8 &&
    writesWithin wA.S0 [(0, 64, 80)] && wA.S0.regions == [88]) = true := by decide +kernel

theorem wF_ok : (wF.S0.reg .rdi == some (.ptr 0 8) && wF.S0.reg .rsp == some (.ptr 0 0) && csOk wF.S0 &&
    loadSym wF.S0.mem 0 8 4 == .lit 6 && writesWithin wF.S0 [(0, 0, 12)] && wF.S0.regions == [88]) = true := by
  decide +kernel

theorem wO_ok : (wO.S0.reg .rdi == some (.ptr 0 8) && wO.S0.reg .rsp == some (.ptr 0 0) &&
    wO.S0.reg .r14 == some (.ptr 0 8) && wO.S0.reg .rbx == some (.reg .rbx) &&
    kept4.all (fun q => wO.S0.reg q == some (.reg q)) &&
    wO.S0.reg .rcx == some (.reg .rcx) && wO.S0.reg .rsi == some (.reg .rsi) && wO.S0.reg .rdx == some (.reg .rdx) &&
    writesWithin wO.S0 [(0, 0, 8)] && wO.S0.regions == [88]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 0 88) && popsOk wB.S0 0 [(.rbx, 64), (.r14, 72)] &&
    loadSym wB.S0.mem 1 0 8 == .lit 1 && loadSym wB.S0.mem 1 8 8 == .reg .rax && writesWithin wB.S0 [(1, 0, 16)] &&
    wB.S0.regions == [88, 24]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 88) && popsOk wC.S0 0 [(.rbx, 64), (.r14, 72)] &&
    loadSym wC.S0.mem 1 0 8 == .lit 0 && loadSym wC.S0.mem 1 8 8 == .load 0 8 8 &&
    loadSym wC.S0.mem 1 16 8 == .load 0 16 8 && writesWithin wC.S0 [(1, 0, 24)] && wC.S0.regions == [88, 24]) =
    true := by decide +kernel


theorem sum_toNat (a b : BitVec 64) :
    (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 a) (UnOp.apply .trunc .W32 b)).toNat =
      a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32 := by
  simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_add, BitVec.toNat_setWidth,
    Width.bits]
  omega

theorem ult_iff (x : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 268435456) = decide (x < 2 ^ 28) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
  omega

/-- Two narrow loads over the same bytes. -/
theorem loadInt_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (hm : Mapped d a n)
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    Mem.loadInt d' a' n = Mem.loadInt d a n := by
  have g : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hy]
    rfl
  rw [loadInt_of_get? d' a' n _ (fun i hi => (h i hi).trans (g i hi)), loadInt_of_get? d a n _ g]

section
variable [AllocModel]

/-- The result's place. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- `fp + offset` as `u64`. -/
def cOf (m : MachineData) : Nat := (reg m .rcx).toNat % 2 ^ 32 + (reg m .r8).toNat % 2 ^ 32
/-- The cell's page, its place in the page, the page's descriptor (`Mem::cell`'s, at `c`). -/
def segC (m : MachineData) : Nat := cOf m % 2 ^ 32 / 2 ^ 16
def offC (m : MachineData) : Nat := cOf m % 2 ^ 16
def pageC (m : MachineData) : BitVec 64 := reg m .rsi + BitVec.ofNat 64 (24 * segC m)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r14), (80, word m.dmem (rspOf m))]

/-- The places as numbers. -/
theorem nats {m : MachineData} (hs : Stk 96 m) :
    (R 80 m).toNat = (rspOf m).toNat - 80 ∧ (W 96 m).toNat = (rspOf m).toNat - (stack + 96) ∧
      stack + 96 ≤ (rspOf m).toNat ∧ (W 96 m).toNat + (stack + 104) ≤ 2 ^ 64 := by
  have := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  exact ⟨toNat_below (by omega), toNat_below (by omega), this, w⟩

theorem frame_ok {m : MachineData} (hs : Stk 96 m) : Mapped m.dmem (R 80 m) 88 ∧ NoWrap (R 80 m) 88 := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  exact part_ok hs.wMap hs.wNw (Kept.refl _) (by omega) (by omega)

/-- A byte of the frame is a byte of the stack below the return address. -/
theorem inW {m : MachineData} (hs : Stk 96 m) {o n : Nat} (h : o + n ≤ 80) {q : BitVec 64}
    (hq : InRange (R 80 m + BitVec.ofNat 64 o) n q) : InRange (W 96 m) (stack + 96) q := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  have e := frame_nat (frame_ok hs).2 (o := o) (by omega)
  rw [inRange_iff (by omega)] at hq
  rw [inRange_iff (by omega)]
  omega

theorem inW0 {m : MachineData} (hs : Stk 96 m) {q : BitVec 64} (hq : InRange (R 80 m) 80 q) :
    InRange (W 96 m) (stack + 96) q :=
  inW hs (o := 0) (n := 80) (by decide) (by rwa [BitVec.add_zero])

/-- Bytes apart from the stack miss the frame. -/
theorem out_frame {m : MachineData} (hs : Stk 96 m) {a : BitVec 64} {n : Nat} (hA : Apart a n (W 96 m) (stack + 104))
    (ha : NoWrap a n) : ∀ i < n, ¬InRange (R 80 m) 80 (a + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w⟩ := nats hs
  have hA' : Apart a n (R 80 m) 80 := by unfold Apart at hA ⊢; omega
  exact fun i hi => not_inRange_of_apart hA' ha ((frame_ok hs).2.mono (by omega)) hi

section
variable [XHostV]

/-- Cell `c`'s address: in its page, or the unwritten cell. -/
def srcC (m : MachineData) : BitVec 64 :=
  if segC m < (reg m .rdx).toNat then word m.dmem (pageC m + BitVec.ofNat 64 8) + BitVec.ofNat 64 (24 * offC m)
  else MemCell.lab

/-- What `Mem::cell` needs of cell `c`: as `MemCell.Pre`, apart from the stack. -/
structure CellPre (m : MachineData) : Prop where
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  page : segC m < (reg m .rdx).toNat → Mapped m.dmem (pageC m) 24 ∧ NoWrap (pageC m) 24 ∧
    Apart (pageC m) 24 (W 96 m) (stack + 104) ∧ offC m < (word m.dmem (pageC m + BitVec.ofNat 64 16)).toNat
  sMap : Mapped m.dmem (srcC m) 24
  sNw : NoWrap (srcC m) 24
  sW : Apart (srcC m) 24 (W 96 m) (stack + 104)

/-- The precondition: the stack the frame, `fault` and `malloc` use (`Stk 96`); the result's 24 bytes data memory,
apart from the stack and the registry; for a cell in range, what `Mem::cell` needs. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 96 m
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 96 m) (stack + 104)
  oG : Apart (outOf m) 24 base size
  cell : cOf m < 2 ^ 28 → CellPre m

/-- The box an `Err` holds. -/
def box (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The postcondition: for `c < 2^28`, `Ok` (tag 0) and the cell's word; else `Err` (tag 1) and a fresh 16-byte
aligned box of 56 bytes in the registry whose tag is `Fault::OutOfMemory`'s (6); every byte outside the result, the
box, the registry and the stack below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (cOf m < 2 ^ 28 → word m'.dmem (outOf m) = 0 ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) = word m.dmem (srcC m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = word m.dmem (srcC m + BitVec.ofNat 64 8) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (W 96 m) (stack + 96) q)) ∧
  (2 ^ 28 ≤ cOf m → word m'.dmem (outOf m) = 1 ∧ box m m' ≠ 0 ∧ (box m m').toNat % 16 = 0 ∧
    Fresh m.dmem m'.dmem (box m m') 56 ∧ Adds m.dmem m'.dmem (box m m') 56 ∧ wordN m'.dmem (box m m') 4 = 6 ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (box m m') 56 q ∨ InRange base size q ∨
      InRange (W 96 m) (stack + 96) q)) ∧ Saved m m'

/-- At either side of the bounds test (directive `j`). -/
structure At (k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = outOf m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (cOf m)
  rsi : reg st.data .rsi = reg m .rsi
  rdx : reg st.data .rdx = reg m .rdx
  keep : ∀ q ∈ kept4, reg st.data q = reg m q
  cf : CallFrame m (R 80 m) (ws m) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (R 80 m) 80)

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [AllocModel] [XHostV] in
/-- The exit's callee-saved registers: the popped from the frame, the others kept since the entry. -/
theorem exit_regs {m d : MachineData} {B : BitVec 64} (hcf : CallFrame m B (ws m) d)
    (hk : ∀ q ∈ kept4, reg d q = reg m q) :
    (∀ p ∈ [((.rbx : Reg64), 64), (.r14, 72)], p.2 + 8 ≤ 88 ∧
      word d.dmem (B + BitVec.ofNat 64 p.2) = reg m p.1) ∧
      ∀ q, calleeSaved q = true → q ∉ [((.rbx : Reg64), 64), (.r14, 72)].map Prod.fst → reg d q = reg m q := by
  refine ⟨fun p hp => ?_, fun q hq hn => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact hk _ (by simp [kept4])
    · exact hk _ (by simp [kept4])
    · exact hk _ (by simp [kept4])
    · exact absurd (by simp) hn
    · exact hk _ (by simp [kept4])

/-- **The cell**: from the test's taken side, `Mem::cell` into the frame, `Ok` and its word into the result. -/
theorem okPath {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} (hpre : Pre m) (hlt : cOf m < 2 ^ 28) (st : MachineState) (hA : At k m 15 st) :
    Eventually (stepX) (Ret m) st := by
  have hs := hpre.stk
  have cp := hpre.cell hlt
  obtain ⟨hB, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have b0 := hBn
  unfold NoWrap at b0
  have hBm : Mapped st.data.dmem (R 80 m) 88 := hBm0.of_kept hA.cf.kept
  let E := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wO_ok with hdi hsp h14 hbx hk hcx hsi hdx hww hr
  refine walk_then hp wO hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = R 80 m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 8)
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 (cOf m) := (hm1.regs .rcx _ hcx).trans hA.rcx
  have hsi1 : reg st1.data .rsi = reg m .rsi := (hm1.regs .rsi _ hsi).trans hA.rsi
  have hdx1 : reg st1.data .rdx = reg m .rdx := (hm1.regs .rdx _ hdx).trans hA.rdx
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 80 m) 8) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hA.cf.kept.trans (hm1.kept hwf)
  have fr1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m) 80) :=
    (hA.frame.trans hf1).mono fun q h => h.elim id fun h => h.mono (by omega)
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf hww (r := 0) (sz := 88) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have hc32 : cOf m % 2 ^ 64 = cOf m := Nat.mod_eq_of_lt (by omega)
  have hseg : MemCell.segOf st1.data = segC m := by
    unfold MemCell.segOf segC
    rw [show st1.data.regs.get64 .rcx = _ from hcx1, BitVec.toNat_ofNat, hc32]
  have hoff : MemCell.offOf st1.data = offC m := by
    unfold MemCell.offOf offC
    rw [show st1.data.regs.get64 .rcx = _ from hcx1, BitVec.toNat_ofNat, hc32]
  have hpage : MemCell.pageOf st1.data = pageC m := by
    unfold MemCell.pageOf pageC
    rw [hseg, show st1.data.regs.get64 .rsi = _ from hsi1]
  have hpw : ∀ o, o + 8 ≤ 24 → segC m < (reg m .rdx).toNat →
      word st1.data.dmem (pageC m + BitVec.ofNat 64 o) = word m.dmem (pageC m + BitVec.ofNat 64 o) := by
    intro o ho hlt'
    obtain ⟨-, pn, pW, -⟩ := cp.page hlt'
    refine fr1.word fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact out_frame hs pW pn (o + i) (by omega)
  have hsrc : MemCell.srcOf st1.data = srcC m := by
    unfold MemCell.srcOf srcC
    rw [hseg, hpage, hoff, show st1.data.regs.get64 .rdx = _ from hdx1]
    by_cases hl : segC m < (reg m .rdx).toNat
    · simp only [hl, ↓reduceIte]
      rw [hpw 8 (by decide) hl]
    · simp only [hl, ↓reduceIte]
  have sW := cp.sW
  have s0 := cp.sNw
  unfold Apart at sW
  unfold NoWrap at s0
  have e8 := frame_nat hBn (o := 8) (by decide)
  have hP : MemCell.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, cp.lab32, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp1]; exact (hBm0.of_kept hk1).mono (by decide)
    · rw [hsp1]; exact hBn.mono (by decide)
    · rw [show st1.data.regs.get64 .rdi = _ from hdi1]
      exact (frame_part (hBm0.of_kept hk1) hBn (Kept.refl _) (o := 8) (n := 24) (by decide) (by decide)).1
    · rw [show st1.data.regs.get64 .rdi = _ from hdi1]
      exact (frame_part (hBm0.of_kept hk1) hBn (Kept.refl _) (o := 8) (n := 24) (by decide) (by decide)).2
    · rw [hseg, show st1.data.regs.get64 .rdx = _ from hdx1] at h
      obtain ⟨pm, pn, pW, po⟩ := cp.page h
      rw [hpage, hoff, hsp1, hpw 16 (by decide) h]
      refine ⟨pm.of_kept hk1, pn, ?_, po⟩
      unfold Apart at pW ⊢
      omega
    · rw [hsrc]; exact cp.sMap.of_kept hk1
    · rw [hsrc]; exact cp.sNw
    · rw [hsrc, show st1.data.regs.get64 .rdi = _ from hdi1]; unfold Apart; omega
    · rw [hsrc, hsp1]; unfold Apart; omega
    · rw [show st1.data.regs.get64 .rdi = _ from hdi1, hsp1]; unfold Apart; omega
  refine CallFrame.step hcf1 hpc1 hcell hP (X := InRange (R 80 m + BitVec.ofNat 64 8) 24)
    (fun d' hq => ⟨by rw [← show st1.data.regs.get64 .rdi = _ from hdi1]; exact hq.2.1, hq.2.2⟩)
    (words_off hBn rfl (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  have hsp2' : rspOf st2.data = R 80 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : reg st2.data .rbx = outOf m := (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ hbx).trans hA.rbx)
  have h142 : reg st2.data .r14 = R 80 m + BitVec.ofNat 64 8 := (hcs2 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans
    (eval_ptr rfl 8))
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (InRange (R 80 m + BitVec.ofNat 64 8) 24) := by
    rw [← show st1.data.regs.get64 .rdi = _ from hdi1]; exact hq.2.1
  have hcw : ∀ t < 2, word st2.data.dmem (R 80 m + BitVec.ofNat 64 (8 + 8 * t)) =
      word m.dmem (srcC m + BitVec.ofNat 64 (8 * t)) := by
    intro t ht
    have h := hq.1 t (by omega)
    rw [show st1.data.regs.get64 .rdi = _ from hdi1, hsrc, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rw [h]
    refine fr1.word fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact out_frame hs cp.sW cp.sNw (8 * t + i) (by omega)
  have oW := hpre.oW
  have o0 := hpre.oNw
  unfold Apart at oW
  unfold NoWrap at o0
  have hBm2 : Mapped st2.data.dmem (R 80 m) 88 := hBm0.of_kept hcf2.kept
  have hom2 := hpre.oMap.of_kept hcf2.kept
  let EC := Env.ofMachine st2.data [(R 80 m, 88), (outOf m, 24)] (fun _ => 0) 0
  have hwfC : EC.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, ⟨hom2, hpre.oNw⟩, trivial⟩
    (by
      show List.Pairwise _ [(R 80 m, 88), (outOf m, 24)]
      pairwise_apart)
  have hmC : Match EC SC st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, h142.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  ok_split wC_ok with hspC hpopC hw0 hw8 hw16 hwwC hrC
  refine walk_then hp wC hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hWC : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval EC := fun o ho => hm3.word hwfC (r := 1) (sz := 24) (by rw [hrC]; rfl) rfl ho
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (outOf m) 24) := by
    have h := hm3.sameOutside_range hwfC hwwC (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf2 fun q hq => (hcs2 q (by
    simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rfl)).trans
      ((hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))).trans (hA.keep q hq))
  refine ⟨exit_ret (r := 0) rfl hBm2 (o := 80) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspC (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun _ => ⟨?_, ?_, ?_, ?_⟩, fun h => absurd hlt (by omega),
    exit_saved hm3 rfl hBm2 hpopC hpops hkeep, hcf2.kept.trans (hm3.kept hwfC), hm3.df.trans hcf2.df⟩
  · have h := hWC 0 (by decide)
    rw [BitVec.add_zero, hw0] at h
    exact h
  · rw [hWC 8 (by decide), hw8]
    show EC.load 0 8 8 = _
    rw [load_eq (r := 0) rfl hBm2 (by decide)]
    have h := hcw 0 (by decide)
    simpa only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] using h
  · rw [hWC 16 (by decide), hw16]
    show EC.load 0 16 8 = _
    rw [load_eq (r := 0) rfl hBm2 (by decide)]
    exact hcw 1 (by decide)
  · refine ((fr1.trans hf2).trans hf3).mono fun q h => ?_
    rcases h with (h | h) | h
    · exact .inr (inW0 hs h)
    · exact .inr (inW hs (by decide) h)
    · exact .inl h

/-- **The fault**: from the test's other side, `fault(Fault::OutOfMemory)` (a nonnull box), `Err` and the box into the
result. -/
theorem errPath {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    (hge : 2 ^ 28 ≤ cOf m) (st : MachineState) (hA : At k m 10 st) : Eventually (stepX) (Ret m) st := by
  have hs := hpre.stk
  obtain ⟨hB, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have b0 := hBn
  unfold NoWrap at b0
  have g := hs.wG
  have bnw := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at bnw
  have hBm : Mapped st.data.dmem (R 80 m) 88 := hBm0.of_kept hA.cf.kept
  let E := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wF_ok with hdi hsp hcs htag hww hr
  refine walk_then hp wF hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = R 80 m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 8)
  have hcs1 : ∀ r, calleeSaved r = true → reg st1.data r = reg st.data r := fun r hr => hm1.calleeSaved hcs r hr
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 80 m) 12) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 0) (hi := 12) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hA.cf.kept.trans (hm1.kept hwf)
  have hBm1 : Mapped st1.data.dmem (R 80 m) 88 := hBm0.of_kept hk1
  have fr1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m) 80) :=
    (hA.frame.trans hf1).mono fun q h => h.elim id fun h => h.mono (by omega)
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf hww (r := 0) (sz := 88) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have htag1 := (hm1.loadSym hwf (r := 0) (o := 8) (n := 4) rfl (by decide) (by decide)).1
  rw [htag] at htag1
  have e8 := frame_nat hBn (o := 8) (by decide)
  have W16 : W 16 st1.data = W 96 m := by
    unfold W
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), toNat_below (by omega), hB]
    omega
  have hP : ExecFault.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, hB]; omega, ?_, ?_, ?_, hm1.df.trans (hA.cf.df.trans hs.df)⟩, ?_, ?_, ?_, ?_⟩
    · rw [W16]; exact (hs.wMap.mono (by omega)).of_kept hk1
    · rw [W16]; exact hs.wNw.mono (by omega)
    · rw [W16]; exact hs.wG.mono (by omega) (Nat.le_refl _)
    · unfold ExecFault.fOf
      rw [hdi1]
      exact (frame_part hBm1 hBn (Kept.refl _) (o := 8) (n := 56) (by decide) (by decide)).1
    · unfold ExecFault.fOf
      rw [hdi1]
      exact (frame_part hBm1 hBn (Kept.refl _) (o := 8) (n := 56) (by decide) (by decide)).2
    · unfold ExecFault.fOf
      rw [hdi1, W16]
      unfold Apart
      omega
    · unfold ExecFault.fOf
      rw [hdi1]
      unfold Apart
      omega
  refine call_leaf hpc1 hfault hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, h16, hF, hadd, hcp, hfr, hsv⟩ := hq
  rw [W16] at hfr
  have hcf2 : CallFrame m (R 80 m) (ws m) st2.data := hcf1.call hsv hfr fun p hp j hj hx => by
    have ho : 64 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have e := frame_nat hBn (o := p.1 + j) (by omega)
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hBm1 _ (by omega)) hx
    · rw [inRange_iff (by omega), e] at hx
      omega
    · rw [inRange_iff (by omega), e] at hx
      omega
  have hsp2' : rspOf st2.data = R 80 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans ((hcs1 .rbx rfl).trans hA.rbx)
  have oW := hpre.oW
  have o0 := hpre.oNw
  unfold Apart at oW
  unfold NoWrap at o0
  have hBm2 : Mapped st2.data.dmem (R 80 m) 88 := hBm0.of_kept hcf2.kept
  have hom2 := hpre.oMap.of_kept hcf2.kept
  let EB := Env.ofMachine st2.data [(R 80 m, 88), (outOf m, 24)] (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, ⟨hom2, hpre.oNw⟩, trivial⟩
    (by
      show List.Pairwise _ [(R 80 m, 88), (outOf m, 24)]
      pairwise_apart)
  have hmB : Match EB SB st2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, hbx2.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hspB hpopB hw0 hw8 hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hWB : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wB.S0.mem 1 o 8).eval EB := fun o ho => hm3.word hwfB (r := 1) (sz := 24) (by rw [hrB]; rfl) rfl ho
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (outOf m) 24) := by
    have h := hm3.sameOutside_range hwfB hwwB (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hbox : box m st3.data = reg st2.data .rax := by
    unfold box
    rw [hWB 8 (by decide), hw8]
    rfl
  have aop : Apart (outOf m) 24 (reg st2.data .rax) 56 :=
    (AllocZeroed.fresh_apart hF (by decide) (hpre.oMap.of_kept hk1) (by decide) hpre.oNw).symm
  have hlv1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq fr1 fun i hi h => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun i hi h =>
    not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf2 fun q hq => (hsv.1 q (by
    simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rfl)).trans ((hcs1 q (by
    simp only [kept4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rfl)).trans (hA.keep q hq))
  refine ⟨exit_ret (r := 0) rfl hBm2 (o := 80) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspB (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩
  unfold Post
  rw [hbox]
  refine ⟨fun h => absurd h (by omega), fun _ => ⟨?_, hp0, h16,
    ⟨hF.1, fun i hi => ?_, hF.2.2.1.of_kept (hm3.kept hwfB), hF.2.2.2⟩,
    ⟨by rw [hlv3]; exact hadd.1, fun q hq => (hlv3 q).trans ((hadd.2 q hq).trans (hlv1 q)),
      (hlv1 _).symm.trans hadd.3⟩, ?_, ?_⟩,
    exit_saved hm3 rfl hBm2 hpopB hpops hkeep, hcf2.kept.trans (hm3.kept hwfB), hm3.df.trans hcf2.df⟩
  · have h := hWB 0 (by decide)
    rw [BitVec.add_zero, hw0] at h
    exact h
  · rcases hmq : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk1 _ (by rw [hmq]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · unfold wordN
    rw [loadInt_shift (d := st1.data.dmem) (a := R 80 m + BitVec.ofNat 64 8)
      (frame_part hBm1 hBn (Kept.refl _) (o := 8) (n := 4) (by decide) (by decide)).1 fun i hi => ?_, htag1]
    · rfl
    · refine (hf3 _ (not_inRange_of_apart aop.symm hF.1 hpre.oNw (by omega))).trans ?_
      have h := hcp i (by omega)
      unfold ExecFault.fOf at h
      rw [hdi1] at h
      exact h
  · refine ((fr1.trans hfr).trans hf3).mono fun q h => ?_
    rcases h with (h | h | h | h) | h
    · exact .inr (.inr (.inr (inW0 hs h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (h.mono (by omega))))
    · exact .inl h

/-- **The contract**: placed anywhere, `word_at` gives `Ok` and cell `fp + offset`'s word, or `Err` and a boxed
`Fault::OutOfMemory` past `MAX_CELLS`. -/
theorem spec {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    (hfault : Spec (Labels.label faultL) ExecFault.Pre ExecFault.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  obtain ⟨hBm, hBn⟩ := frame_ok hs
  let EA := Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hbx hcx hsp hsi hdx hk hw64 hw72 hw80 hww hr
  have hsum : sumS.eval EA = BitVec.ofNat 64 (cOf m) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, show sumS.eval EA = BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (reg m .rcx))
      (UnOp.apply .trunc .W32 (reg m .r8)) from rfl, sum_toNat]
    unfold cOf
    omega
  have hcond : (SBool.cmp .ult .W64 sumS (.lit 268435456)).eval EA = decide (cOf m < 2 ^ 28) := by
    show CmpOp.apply .ult .W64 (sumS.eval EA) (BitVec.ofNat 64 268435456) = _
    rw [hsum]
    simp only [CmpOp.apply, low_W64]
    exact ult_iff _ (by unfold cOf; omega)
  have mk : ∀ j (st1 : MachineState), Match EA wA.S0 st1.data → st1.pc = Host.addrOf (k + j) → At k m j st1 := by
    intro j st1 hm1 hpc1
    have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (R 80 m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [hr]; rfl) rfl ho
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8), hm1.regs .rbx _ hbx, (hm1.regs .rcx _ hcx).trans hsum,
      hm1.regs .rsi _ hsi, hm1.regs .rdx _ hdx, fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq)),
      ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩, ?_⟩
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact (hW1 64 (by decide)).trans (by rw [hw64]; rfl)
      · exact (hW1 72 (by decide)).trans (by rw [hw72]; rfl)
      · refine (hW1 80 (by decide)).trans ?_
        rw [hw80]
        show EA.load 0 80 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hBm (by decide), r_add]
    · have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 64) (hi := 80) rfl (hBn.mono (by omega))
        (by decide)
      exact h.mono fun q hq => InRange.widen0 hq (by decide) (hBn.mono (by decide))
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · have h : (SBool.cmp .ult .W64 sumS (.lit 268435456)).eval EA = true := hc.1
    rw [hcond] at h
    exact okPath hp hcell hpre (of_decide_eq_true h) st1 (mk 15 st1 hm1 hpc1)
  · have h : (SBool.cmp .ult .W64 sumS (.lit 268435456)).eval EA = false := hc.1
    rw [hcond] at h
    exact errPath hp hfault hpre (by have := of_decide_eq_false h; omega) st1 (mk 10 st1 hm1 hpc1)

end

end

end

end X86.Pilot.WordAt
