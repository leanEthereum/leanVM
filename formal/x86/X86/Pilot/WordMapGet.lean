module

public import X86.Pilot.WordMapSlot
public import X86.Spec.Frame
public import X86.Code.F.Get
public meta import X86.Code.F.Get
public meta import X86.Sym

/-!
# Pilot: `cpu::hints::WordMap::get`, a call to `slot`

`WordMap::get(&self, key)` (`crates/stable_prover/lean_vm_core/src/cpu/hints.rs`): `None` for an empty table, else
the value at the slot `slot` finds, as an `Option<u32>` in EAX (the slot's tag) and EDX (its value). LTO passes the
slots' address and count and the key as `slot` takes them. Two walks joined by `slot`'s contract; the probe depends
only on the slots' bytes (`probe_congr`) and stays in the table (`probe_lt`).
-/

namespace X86.Pilot.WordMapGet

open X86.Sym X86.Code.F.Get
open X86.Pilot.WordMapSlot (slotsOf lenOf keyOf stops probe probe_succ hashOf occ keyAt)

@[expose] public section

def slotL : Label := "_RNvMNtNtCs4nM0eZA0bsD_19stable_lean_vm_core3cpu5hintsNtB2_7WordMap4slot"

/-- The pushes, `slot`'s return address and the return address (region 0, from `slot`'s RSP). -/
def SA : SState := init [40] [(.rsp, .ptr 0 32)]

/-- The slot at RAX. -/
def atS : Sym := .bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
  (.lit 2))) (.lit 8))

/-- After `slot`: the pushes and the return address (region 0), the slot (region 1). -/
def SB : SState := (init [32, 24] [(.rsp, .ptr 0 0)]).withAlias atS 1 0

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 9 SB

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

theorem wA_ok : (wA.S0.reg .rax == some (.lit 0) && wA.S0.reg .rsp == some (.ptr 0 40) && csOk wA.S0 &&
    writesWithin wA.S0 [(0, 0, 32)] && wA.S0.regions == [40] &&
    wA.S1.reg .rdi == some (.reg .rdi) && wA.S1.reg .rsi == some (.reg .rsi) && wA.S1.reg .rdx == some (.reg .rdx) &&
    wA.S1.reg .rsp == some (.ptr 0 0) && wA.S1.reg .rbx == some (.reg .rdi) && wA.S1.reg .r14 == some (.reg .rsi) &&
    kept4.all (fun q => wA.S1.reg q == some (.reg q)) &&
    loadSym wA.S1.mem 0 16 8 == .reg .rbx && loadSym wA.S1.mem 0 24 8 == .reg .r14 &&
    writesWithin wA.S1 [(0, 0, 32)] && wA.S1.regions == [40]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rax == some (.load 1 0 4) && wB.S1.reg .rdx == some (.load 1 16 4) &&
    wB.S1.reg .rsp == some (.ptr 0 32) && wB.S1.reg .rbx == some (.load 0 8 8) &&
    wB.S1.reg .r14 == some (.load 0 16 8) && kept4.all (fun q => wB.S1.reg q == some (.reg q)) &&
    wB.S1.mem == []) = true := by decide +kernel

theorem probe_lt {d : DataMem} {P key : BitVec 64} {n : Nat} (hn : 0 < n) :
    ∀ f i, i < n → probe d P key n f i < n
  | 0, _, hi => hi
  | f + 1, i, hi => by
    rw [probe_succ]
    split
    · exact hi
    · exact probe_lt hn f _ (Nat.mod_lt _ hn)

theorem probe_congr {d d' : DataMem} {P key : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, stops d' P key i = stops d P key i) : ∀ f i, i < n → probe d' P key n f i = probe d P key n f i
  | 0, _, _ => rfl
  | f + 1, i, hi => by
    rw [probe_succ, probe_succ, h i hi, probe_congr hn h f _ (Nat.mod_lt _ hn)]

/-- The probe's stops read only the slots' bytes. -/
theorem stops_congr {d d' : DataMem} {P key : BitVec 64} {n : Nat} {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ i < n, ∀ j < 24, ¬R (P + BitVec.ofNat 64 (24 * i + j))) : ∀ i < n, stops d' P key i = stops d P key i := by
  intro i hi
  have ho : wordN d' (P + BitVec.ofNat 64 (24 * i)) 4 = wordN d (P + BitVec.ofNat 64 (24 * i)) 4 :=
    hs.wordN fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hR i hi j (by omega)
  have hk : word d' (P + BitVec.ofNat 64 (24 * i + 8)) = word d (P + BitVec.ofNat 64 (24 * i + 8)) :=
    hs.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 8 + j = 24 * i + (8 + j) by omega]
      exact hR i hi (8 + j) (by omega)
  simp only [stops, occ, keyAt, ho, hk]

/-- The stack: the pushes and `slot`'s return address below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32
/-- The probe's slot. -/
def idxOf (m : MachineData) : Nat :=
  probe m.dmem (slotsOf m) (keyOf m) (lenOf m) (lenOf m) (hashOf (keyOf m) (lenOf m))
def slotA (m : MachineData) : BitVec 64 := slotsOf m + BitVec.ofNat 64 (24 * idxOf m)

/-- A table `slot` can probe: `slot`'s precondition, the slots apart from the stack. -/
structure Tbl (m : MachineData) : Prop where
  two : 2 ≤ lenOf m
  pow : lenOf m = 2 ^ (lenOf m).log2
  sMap : Mapped m.dmem (slotsOf m) (24 * lenOf m)
  sNw : NoWrap (slotsOf m) (24 * lenOf m)
  sF : Apart (slotsOf m) (24 * lenOf m) (F m) 40
  found : ∃ j < lenOf m, stops m.dmem (slotsOf m) (keyOf m) ((hashOf (keyOf m) (lenOf m) + j) % lenOf m) = true

/-- The precondition: the stack data memory, not wrapping; a table `slot` can probe unless it is empty. -/
structure Pre (m : MachineData) : Prop where
  kLo : 32 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 40
  kNw : NoWrap (F m) 40
  tbl : lenOf m ≠ 0 → Tbl m

/-- The postcondition: `None` (EAX 0) for an empty table, else the slot's tag in EAX and value in EDX; memory but the
stack kept; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (lenOf m = 0 → m'.regs.get64 .rax = 0) ∧
  (lenOf m ≠ 0 → m'.regs.get64 .rax = wordN m.dmem (slotA m) 4 ∧
    m'.regs.get64 .rdx = wordN m.dmem (slotA m + BitVec.ofNat 64 16) 4) ∧
  SameOutside m.dmem m'.dmem (InRange (F m) 32) ∧ Saved m m'

theorem fk_add (m : MachineData) : F m + BitVec.ofNat 64 32 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [Host]

theorem spec {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine m [(F m, 40)] (fun _ => 0) (Host.addrOf (k + 9)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.kMap, hpre.kNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 32).trans (fk_add m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hsp0⟩, hcs0⟩, hww0⟩, hr0⟩, hdi1⟩, hsi1⟩, hdx1⟩, hsp1⟩, hbx1⟩, h141⟩, hk41⟩,
    hwbx⟩, hw14⟩, hww1⟩, hr1⟩ := hok
  have hframe : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(0, 0, 32)] = true →
      S.regions = [40] → SameOutside m.dmem st'.data.dmem (InRange (F m) 32) := by
    intro S st' hm' hww hr
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hret0 : (Sym.load 0 32 8).eval E = word m.dmem (rspOf m) := by
    show E.load 0 32 8 = _
    rw [load_eq (r := 0) rfl hpre.kMap (by decide), fk_add]
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval E = b →
      (b = true ↔ lenOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, beq_iff_eq]
    unfold lenOf
    constructor
    · intro h; rw [show E.regs .rsi = m.regs.get64 .rsi from rfl] at h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [show E.regs .rsi = m.regs.get64 .rsi from rfl, h]; rfl)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · -- An empty table.
    have h0 := (hz _ hc.1).mp rfl
    have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 32 8).eval E) := hpc'
    refine ⟨by rw [hpc0, hret0]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 40).trans
      (by rw [← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add])), fun _ => (hm'.regs .rax _ hax0).trans rfl,
      fun h => absurd h0 h, hframe _ st' hm' hww0 hr0, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
  · -- The table: `slot`, then its slot.
    have hn0 : lenOf m ≠ 0 := fun h => absurd ((hz _ hc.1).mpr h) (by decide)
    have ht := hpre.tbl hn0
    have s0 := ht.sNw
    unfold NoWrap at s0
    have hn : 0 < lenOf m := by have := ht.two; omega
    have hf1 := hframe _ st1 hm1 hww1 hr1
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
    have hsp1' : rspOf st1.data = F m := (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hsl1 : slotsOf st1.data = slotsOf m := hm1.regs .rdi _ hdi1
    have hln1 : lenOf st1.data = lenOf m := congrArg BitVec.toNat (hm1.regs .rsi _ hsi1)
    have hky1 : keyOf st1.data = keyOf m := hm1.regs .rdx _ hdx1
    have hR : ∀ i < lenOf m, ∀ j < 24, ¬InRange (F m) 32 (slotsOf m + BitVec.ofNat 64 (24 * i + j)) := by
      intro i hi j hj
      have h := ht.sF.symm.notIn hpre.kNw ht.sNw (n := 32) (o := 24 * i + j) (w := 1) (j := 0) (by decide) (by omega)
        (by decide)
      rwa [BitVec.add_zero] at h
    have hst1 := stops_congr (key := keyOf m) hf1 hR
    have hpreS : WordMapSlot.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hln1]; exact ht.two
      · rw [hln1]; exact ht.pow
      · rw [hsl1, hln1]; exact ht.sMap.of_kept hk1
      · rw [hsl1, hln1]; exact ht.sNw
      · rw [hsp1']; exact (hpre.kMap.mono (n' := 8) (by decide)).of_kept hk1
      · rw [hsp1']; exact hpre.kNw.mono (n' := 8) (by decide)
      · rw [hsl1, hln1, hsp1']; exact ht.sF.mono (m := 24 * lenOf m) (m' := 8) (Nat.le_refl _) (by decide)
      · rw [hsl1, hln1, hky1]
        obtain ⟨j, hj, hs⟩ := ht.found
        exact ⟨j, hj, by rw [hst1 _ (Nat.mod_lt _ hn)]; exact hs⟩
    refine call_leaf hpc1 hsl hpreS fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hax2, hd2, hsv2⟩ := hQ
    rw [hsl1, hln1, hky1, probe_congr hn hst1 _ _ (WordMapSlot.hash_lt ht.pow hn (m.regs.get64 .rsi).isLt)] at hax2
    have hidx : idxOf m < lenOf m := probe_lt hn _ _ (WordMapSlot.hash_lt ht.pow hn (m.regs.get64 .rsi).isLt)
    have hk2 : Kept m.dmem st2.data.dmem := hd2 ▸ hk1
    have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
    have hbx2 : st2.data.regs.get64 .rbx = slotsOf m := (hsv2.1 .rbx rfl).trans (hm1.regs .rbx _ hbx1)
    have h142 : st2.data.regs.get64 .r14 = m.regs.get64 .rsi := (hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ h141)
    have hsF : Apart (F m + BitVec.ofNat 64 8) 32 (slotA m) 24 :=
      ht.sF.symm.shift hpre.kNw ht.sNw (by decide) (by omega) (by decide) (by decide)
    let EB := Env.ofMachine st2.data [(F m + BitVec.ofNat 64 8, 32), (slotA m, 24)] (fun _ => 0) 0
    have hmS : Mapped st2.data.dmem (slotA m) 24 :=
      (ht.sMap.shift (o := 24 * idxOf m) (n' := 24) (by omega)).of_kept hk2
    have hmK : Mapped st2.data.dmem (F m + BitVec.ofNat 64 8) 32 :=
      (hpre.kMap.shift (o := 8) (n' := 32) (by decide)).of_kept hk2
    have hnS : NoWrap (slotA m) 24 := ht.sNw.shift (o := 24 * idxOf m) (n' := 24) (by omega) (by decide)
    have hnK : NoWrap (F m + BitVec.ofNat 64 8) 32 := hpre.kNw.shift (o := 8) (n' := 32) (by decide) (by decide)
    have hwf2 : EB.WF := Env.wf_of ⟨⟨hmK, hnK⟩, ⟨hmS, hnS⟩, trivial⟩ (by simp [EB, hsF])
    have hm2 : Match EB SB st2.data := by
      have h0 : Match EB (init [32, 24] [(.rsp, .ptr 0 0)]) st2.data :=
        match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp2'.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
          trivial trivial trivial
      refine h0.withAlias ?_
      show BinOp.apply .add .W64 (st2.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st2.data.regs.get64 .rax) (BinOp.apply .mul .W64 (st2.data.regs.get64 .rax) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := slotA m) (n := 24) rfl, hbx2, show st2.data.regs.get64 .rax =
        BitVec.ofNat 64 (idxOf m) from hax2]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [slotA, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
      generalize idxOf m = t at hidx ⊢
      omega
    have hok := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hax3, hdx3⟩, hsp3⟩, hbx3⟩, h143⟩, hk43⟩, hmem3⟩ := hok
    have hst : ∀ o, 8 ≤ o → o + 8 ≤ 40 → word st2.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [hd2]
      exact hm1.word hwf (r := 0) (sz := 40) (by rw [hr1]; rfl) rfl h2
    have hlK : ∀ o, o + 8 ≤ 32 → (Sym.load 0 o 8).eval EB = word st2.data.dmem (F m + BitVec.ofNat 64 (8 + o)) :=
      fun o ho => by
        show EB.load 0 o 8 = _
        rw [load_eq (r := 0) rfl hmK ho, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hwS : ∀ o, o + 4 ≤ 24 → (Sym.load 1 o 4).eval EB = wordN m.dmem (slotA m + BitVec.ofNat 64 o) 4 :=
      fun o ho => by
        show EB.load 1 o 4 = _
        rw [load_eqN (r := 1) rfl hmS ho, hd2]
        exact hf1.wordN fun j hj => by
          unfold slotA
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact hR _ hidx (o + j) (by omega)
    refine walk_then hp wB hwf2 (by walk_ret) hpc2 hm2 ⟨fun _ ⟨_, hc0, _⟩ => ?_,
      fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    · -- Past the table: impossible.
      exfalso
      have h : (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .r14))).eval EB = true := hc0.1
      simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
      rw [show (Sym.reg .rax).eval EB = BitVec.ofNat 64 (idxOf m) from hax2, show (Sym.reg .r14).eval EB = _ from h142,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show idxOf m < 2 ^ 64 by
          have := (m.regs.get64 .rsi).isLt; simp only [Width.bits] at this; unfold lenOf at hidx; omega)] at h
      exact h hidx
    · have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 hmem3
      have hpc3' : st3.pc = Int64.ofBitVec ((Sym.load 0 24 8).eval EB) := hpc3
      refine ⟨?_, ?_, fun h => absurd h hn0, fun _ => ⟨?_, ?_⟩, by rw [hd3, hd2]; exact hf1, ?_⟩
      · rw [hpc3', hlK 24 (by decide), hd2, show F m + BitVec.ofNat 64 (8 + 24) = F m + BitVec.ofNat 64 32 from rfl,
          hf1.word fun j hj => by range_omega, fk_add]
        rfl
      · rw [show rspOf st3.data = _ from hm3.regs .rsp _ hsp3]
        refine (eval_ptr (env := EB) (r := 0) (sz := 32) rfl 32).trans ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← fk_add m, BitVec.add_assoc, ← BitVec.ofNat_add]
      · rw [hm3.regs .rax _ hax3, hwS 0 (by decide), BitVec.add_zero]
      · rw [hm3.regs .rdx _ hdx3, hwS 16 (by decide)]
      · refine ⟨fun r hr => ?_, hd3 ▸ hk2, hm3.df.trans (hsv2.2.2.trans hm1.df)⟩
        have hcases : r = .rbx ∨ r = .r14 ∨ r ∈ kept4 := by cases r <;> simp_all [calleeSaved, kept4]
        rcases hcases with rfl | rfl | hmem
        · rw [hm3.regs .rbx _ hbx3, hlK 8 (by decide), hst 16 (by decide) (by decide), hwbx]
          rfl
        · rw [hm3.regs .r14 _ h143, hlK 16 (by decide), hst 24 (by decide) (by decide), hw14]
          rfl
        · have hA := beq_iff_eq.mp (List.all_eq_true.mp hk41 r hmem)
          have hB := beq_iff_eq.mp (List.all_eq_true.mp hk43 r hmem)
          exact (hm3.regs r _ hB).trans ((hsv2.1 r hr).trans (hm1.regs r _ hA))

end

end

end X86.Pilot.WordMapGet
