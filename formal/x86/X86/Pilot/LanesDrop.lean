module

public import X86.Spec.Alloc
public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Ptr_drop_glue_48157cda
public meta import X86.Code.F.Ptr_drop_glue_48157cda
public meta import X86.Sym

/-!
# Pilot: `drop_glue::<whir_lanes::Lanes>`, a `free`

Dropping a `Lanes` (`crates/stable_prover/pcs/src/whir_lanes.rs`) frees its vector's buffer when the capacity is
nonzero: `Folded`'s `coefs` (capacity at 0, pointer at 8), or `Stack`'s `words` (tagged by a capacity of `-1` at 0, a
niche; capacity at 8, pointer at 16). `free` is libc's: its contract is a hypothesis (`X86.Spec.Alloc`), entered by a
tail jump.
-/

namespace X86.Pilot.LanesDrop

open X86.Sym X86.Code.F.Ptr_drop_glue_48157cda X86.Alloc X86.AllocModel

@[expose] public section

/-- `self` (region 0), the return address (region 1). -/
def S0 : SState := init [24, 8] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 0)]

sym_walk w0 := run code jumps [] 0 S0

theorem w0_ok : (w0.S0.reg .rsp == some (.ptr 1 8) && csOk w0.S0 && w0.S0.mem == [] &&
    w0.S1.reg .rdi == some (.load 0 8 8) && w0.S1.reg .rsp == some (.ptr 1 0) && csOk w0.S1 && w0.S1.mem == [] &&
    w0.S2.reg .rsp == some (.ptr 1 8) && csOk w0.S2 && w0.S2.mem == [] &&
    w0.S3.reg .rdi == some (.load 0 16 8) && w0.S3.reg .rsp == some (.ptr 1 0) && csOk w0.S3 &&
    w0.S3.mem == []) = true := by decide +kernel

theorem niche_eq : BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 := by decide

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def wOf (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
/-- `Stack`, by the niche. -/
def isStack (m : MachineData) : Bool := wOf m 0 == BitVec.allOnes 64
/-- The vector's capacity and buffer. -/
def capOf (m : MachineData) : BitVec 64 := if isStack m then wOf m 8 else wOf m 0
def bufOf (m : MachineData) : BitVec 64 := if isStack m then wOf m 16 else wOf m 8

section
variable [XHostV] [AllocModel]

/-- The precondition: `self`'s 24 bytes data memory, not wrapping, apart from `free`'s stack; `free`'s precondition;
a nonzero capacity's buffer a live block (the vector owns it). -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) 24
  sNw : NoWrap (selfOf m) 24
  sW : Apart (selfOf m) 24 (win m) (stack + 8)
  call : Base m
  own : capOf m ≠ 0 → bufOf m ≠ 0 ∧ ∃ n, Owned m (bufOf m) n

/-- The postcondition: a zero capacity changes nothing; else the buffer freed as `free`'s contract says. -/
def Post (m m' : MachineData) : Prop :=
  (capOf m = 0 → m'.dmem = m.dmem ∧ Saved m m') ∧
  (capOf m ≠ 0 → ∀ n, live m.dmem (bufOf m) = some n →
    (∀ i < n, m'.dmem.get? (bufOf m + BitVec.ofNat 64 i) = none) ∧ live m'.dmem (bufOf m) = none ∧
    (∀ q, q ≠ bufOf m → live m'.dmem q = live m.dmem q) ∧ AFrame m m' (InRange (bufOf m) n) ∧
    SavedOut m m' (InRange (bufOf m) n))

theorem spec {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hsw := hpre.sW
  have hb := hpre.call
  have wn := hb.wNw
  have hs := hb.sp
  unfold Apart at hsw
  unfold NoWrap at wn
  have hwr : win m + BitVec.ofNat 64 stack = rspOf m := by unfold win; exact BitVec.sub_add_cancel _ _
  have hkm : Mapped m.dmem (rspOf m) 8 := by rw [← hwr]; exact hb.wMap.shift (by omega)
  have hkn : NoWrap (rspOf m) 8 := by rw [← hwr]; exact hb.wNw.shift (by omega) (by decide)
  have hap : Apart (selfOf m) 24 (rspOf m) 8 := by
    unfold Apart; rw [← hwr, toNat_add_ofNat _ _ (by omega)]; omega
  let E := Env.ofMachine m [(selfOf m, 24), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hkm, hkn⟩, trivial⟩ (by simp [E, hap])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
  have hw : ∀ o, o + 8 ≤ 24 → (Sym.load 0 o 8).eval E = wOf m o := fun o ho => load_eq (r := 0) rfl hpre.sMap ho
  have hok := w0_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp0, hcs0⟩, hm0⟩, hdi1⟩, hsp1⟩, hcs1⟩, hm1⟩, hspB⟩, hcsB⟩, hmB⟩, hdi2⟩, hsp2⟩, hcs2⟩, hm2⟩ := hok
  -- A return without a free.
  have noFree : ∀ (S : SState) (st : MachineState), Match E S st.data → S.reg .rsp = some (.ptr 1 8) →
      csOk S = true → S.mem = [] → st.pc = Int64.ofBitVec ((Sym.load 1 0 8).eval E) → capOf m = 0 →
      st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data := by
    intro S st hm' hspS hcsS hmS hpc hc
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmS
    obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 1) (sz := 8) rfl hkm (by decide) rfl hspS hpc
    exact ⟨hpcR, hspR, fun _ => ⟨hd, hm'.calleeSaved hcsS, hd ▸ Kept.refl _, hm'.df⟩, fun h => absurd hc h⟩
  -- The tail jump to `free`.
  have toFree : ∀ (S : SState) (d : MachineData), Match E S d → S.reg .rdi = some (.load 0 (if isStack m then 16 else 8) 8) →
      S.reg .rsp = some (.ptr 1 0) → csOk S = true → S.mem = [] → capOf m ≠ 0 →
      Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
        ⟨d, Labels.label "free"⟩ := by
    intro S d hm' hdi hsp hcs hmem hc
    have hd : d.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
    have hsp' : rspOf d = rspOf m := (hm'.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdi' : reg d .rdi = bufOf m := by
      rw [show reg d .rdi = _ from hm'.regs .rdi _ hdi]
      unfold bufOf
      cases h : isStack m
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hdi ⊢; exact hw 8 (by decide)
      · simp only [h, ↓reduceIte] at hdi ⊢; exact hw 16 (by decide)
    have hwin : win d = win m := by unfold win; rw [hsp']
    obtain ⟨hb0, n, hown⟩ := hpre.own hc
    have hown' : Owned d (bufOf m) n := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hown
      exact ⟨by rw [hd]; exact h1, by rw [hd]; exact h2, h3, h4, by rw [hwin]; exact h5⟩
    have hpreF : FreePre d := by
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, .inr ⟨n, by rw [hdi']; exact hown'⟩⟩
      · rw [hsp']; exact hb.sp
      · rw [hwin, hd]; exact hb.wMap
      · rw [hwin]; exact hb.wNw
      · rw [hwin]; exact hb.wG
      · rw [hm'.df]; exact hb.df
    refine Eventually.bind (hfree d hpreF) fun st2 ⟨hpc2, hspF, _, hq⟩ => .done _ ⟨?_, ?_, ?_, ?_⟩
    · rw [hpc2]; unfold retOf; rw [hsp', hd]
    · rw [hspF, hsp']
    · exact fun h => absurd h hc
    · intro _ n' hn'
      rw [hdi'] at hq
      obtain ⟨h1, h2, h3, h4, h5⟩ := hq n' (by rw [hd]; exact hn') hb0
      refine ⟨h1, h2, fun q hq => (h3 q hq).trans (by rw [hd]), ?_, ?_⟩
      · unfold AFrame at h4 ⊢; rw [hwin, hd] at h4; exact h4
      · obtain ⟨r1, r2, r3⟩ := h5
        refine ⟨fun r hr => (r1 r hr).trans (hm'.calleeSaved hcs r hr), fun q hq => by rw [← hd]; exact r2 q hq,
          r3.trans hm'.df⟩
  have h0 : ∀ {b : Bool}, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 0 8).eval E)
      ((Sym.load 0 0 8).eval E)) (BitVec.ofNat 64 0) = b → (b = true ↔ wOf m 0 = 0) := by
    intro b hb
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hw 0 (by decide)] at hb
    rw [← hb, beq_iff_eq]
    rfl
  have hn : ∀ {b : Bool}, (!CmpOp.apply .eq .W64 ((Sym.load 0 0 8).eval E) (BitVec.ofNat 64 18446744073709551615)) = b →
      b = !isStack m := by
    intro b hb
    simp only [CmpOp.apply, low_W64, hw 0 (by decide), niche_eq] at hb
    rw [← hb]
    rfl
  have h8 : ∀ {b : Bool}, CmpOp.apply .eq .W64 ((Sym.load 0 8 8).eval E) (BitVec.ofNat 64 0) = b →
      (b = true ↔ wOf m 8 = 0) := by
    intro b hb
    simp only [CmpOp.apply, low_W64, hw 8 (by decide)] at hb
    rw [← hb, beq_iff_eq]
    rfl
  have hnot0 : isStack m = false → wOf m 0 = 0 → capOf m = 0 := fun hs hz => by
    unfold capOf; simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hz
  have hsb : ∀ {b : Bool}, (!CmpOp.apply .eq .W64 ((Sym.load 0 0 8).eval E) (BitVec.ofNat 64 18446744073709551615)) = b →
      isStack m = !b := fun hb => by rw [hn hb]; simp
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', hc, hpc⟩ => .done _ ?_,
    fun ⟨d, pc⟩ ⟨hm', hc, hpc⟩ => ?_, fun st ⟨hm', hc, hpc⟩ => .done _ ?_, fun ⟨d, pc⟩ ⟨hm', hc, hpc⟩ => ?_, trivial⟩
  · have hz := (h0 hc.1).mp rfl
    have hs : isStack m = false := by unfold isStack; rw [hz]; decide
    exact noFree _ st hm' hsp0 hcs0 hm0 hpc (hnot0 hs hz)
  · simp only [Stop.Ok] at hpc
    subst hpc
    have hs : isStack m = false := hsb hc.1
    have hz : wOf m 0 ≠ 0 := fun h => absurd ((h0 hc.2.1).mpr h) (by decide)
    refine toFree _ d hm' (by simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hdi1) hsp1 hcs1 hm1 ?_
    unfold capOf; simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hz
  · have hs : isStack m = true := hsb hc.2.1
    have hz := (h8 hc.1).mp rfl
    exact noFree _ st hm' hspB hcsB hmB hpc (by unfold capOf; simp only [hs, ↓reduceIte]; exact hz)
  · simp only [Stop.Ok] at hpc
    subst hpc
    have hs : isStack m = true := hsb hc.2.1
    have hz : wOf m 8 ≠ 0 := fun h => absurd ((h8 hc.1).mpr h) (by decide)
    refine toFree _ d hm' (by simp only [hs, ↓reduceIte]; exact hdi2) hsp2 hcs2 hm2 ?_
    unfold capOf; simp only [hs, ↓reduceIte]; exact hz

end

end

end X86.Pilot.LanesDrop
