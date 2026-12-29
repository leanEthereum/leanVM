module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegE5
import ProverAsm.Bus.X64.LayoutOf.Tail.SegJ
import Elf.X64.Sym.ReplaceLow
import ProverAsm.Heavy

/-!
# `layout_of`, directives 741 to 763: the drop of the tables

`step741`: the test of the capacity, whose flag is one byte of the frame. `step746`, `step759`: the drops. `sizes_all`:
from 584 to 763, the state `P763` of `Borders`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Model.Layout.Verifier (tablesRs TableRs)
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Al8 heightsOf inRegions_one inRegions_nil inRegions_append inRegions_perm
  off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- **After the loop**: the sizes, and what is left of the tables' `Vec`. -/
structure DnE (rows : Vector Nat 6) (lb lm : Nat) (P : (Nat → BitVec 64) → DataMem → Prop) (q : BitVec 64) (cT : Nat)
    (p : BitVec 64) (c : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  keep : P g d
  g90 : (g 90).toNat = cT
  g91 : g 91 = q
  g124 : (g 124).toNat = c
  g125 : g 125 = p
  flag : BitVec.setWidth 8 (g 133) = 0#8
  arr : Arr8 d p (kpE rows lb lm 6)
  room : 210 ≤ c
  al : Al8 p

end

public section

variable {rows : Vector Nat 6} {lb lm c cT : Nat} {q p : BitVec 64} {bl hT : List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g g' : Nat → BitVec 64} {d d' : DataMem}

theorem arr_tables : ∀ (ts : List TableRs) {a : BitVec 64} {hT : List Blk}, ArrAt TableE 104 d a ts hT →
    ∃ ss : List TableShape, ss.length = ts.length ∧ hT = ss.flatMap TableShape.blocks ∧
      ∀ i (h : i < ts.length) (h' : i < ss.length), TableAt d (off a (104 * i)) ts[i] ss[i]
  | [], _, _, h => ⟨[], rfl, h, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | t :: ts, a, _, ⟨_, h2, rfl, ⟨s, hs, rfl⟩, hr⟩ => by
    obtain ⟨ss, l1, rfl, l3⟩ := arr_tables ts hr
    refine ⟨s :: ss, by rw [List.length_cons, List.length_cons, l1], by rw [List.flatMap_cons], fun i h h' ↦ ?_⟩
    cases i with
    | zero =>
      show TableAt d (off a 0) t s
      rwa [show off a 0 = a from BitVec.add_zero a]
    | succ i =>
      have := l3 i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
      rw [off_off, show 104 + 104 * i = 104 * (i + 1) by omega] at this
      exact this

theorem DnE.move (hP : Keeps 42 bl P) (h : DnE rows lb lm P q cT p c g d) (hg : KG 42 g g')
    (hs : ∀ i ∈ [90, 91, 124, 125, 133], g' i = g i) (hd : Agr ([(p, 8 * c)] ++ bl) d d') :
    DnE rows lb lm P q cT p c g' d' where
  keep := hP g g' d d' hg (hd.sub fun b hb ↦ List.mem_append_right _ hb) h.keep
  g90 := (congrArg BitVec.toNat (hs 90 (by decide))).trans h.g90
  g91 := (hs 91 (by decide)).trans h.g91
  g124 := (congrArg BitVec.toNat (hs 124 (by decide))).trans h.g124
  g125 := (hs 125 (by decide)).trans h.g125
  flag := (congrArg (BitVec.setWidth 8) (hs 133 (by decide))).trans h.flag
  arr := arr8_move h.arr (n := 8 * c) (by rw [kpE_len (Nat.le_refl 6)]; exact Nat.mul_le_mul_left 8 h.room)
    (hd.sub fun b hb ↦ List.mem_append_left _ hb)
  room := h.room
  al := h.al

theorem flag_byte {x : BitVec 64} (h : BitVec.setWidth 8 x = 0#8) :
    NativeRustcX64.Sym.byteOf (UnOp.apply .trunc .W32 x) 0 = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 0) 0 := by
  have h1 : x.toNat % 256 = 0 := by
    have := congrArg BitVec.toNat h
    simpa using this
  apply UInt8.toNat_inj.mp
  simp [NativeRustcX64.Sym.byteOf, UnOp.apply, low, ext]
  omega

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {st : MachineState}

/-- The flag's register: its low byte is 0. -/
theorem flag_zero {env : Env} (h : env.vars 124 ≠ 0) : BitVec.setWidth 8 (flE.eval env) = 0#8 := by
  have h1 : (Sym.ite (.cmp .eq .W64 (.var 124) (.lit 0)) (.lit 1) (.lit 0)).eval env = 0 := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    rw [show (env.vars 124 == BitVec.ofNat 64 0) = false from beq_eq_false_iff_ne.mpr h]
    rfl
  show BitVec.setWidth 8 ((env.regs .rax).replaceLow (low .W8 (Sym.eval env (.ite (.cmp .eq .W64 (.var 124) (.lit 0))
      (.lit 1) (.lit 0))))) = _
  rw [h1]
  exact setWidth_replaceLow _ _

/-- **Other known words at a cut**, of any size, from the memory's bytes. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.rewordB {z : Pm} {nb : Nat} {wr : List Nat} {A : Cut2}
    {bl : (Nat → BitVec 64) → List Blk} (hA : AtO z k nb wr A bl P g st) (ws : List Write)
    (hws : ∀ w ∈ ws, w ∈ A.words ∨ ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    AtO z k nb wr { A with words := ws } bl P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with
    known := fun w hw i hi ↦ (hws w hw).elim (fun hw ↦ hA.m.known w hw i hi) fun h ↦ h i hi },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **741 to 746.** -/
theorem step741 (e : TailEnv Stp rt S Sc σ0 m0 k) (hP : Keeps 42 bl P)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] e741 (fun _ ↦ hdB hT q cT p c bl) (HdE rows lb lm P hT q cT p c 6) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] e746
      (fun _ ↦ hdB hT q cT p c bl) (fun g d ↦ DnE rows lb lm P q cT p c g d ∧ ArrAt TableE 104 d q tablesRs hT ∧
        6 ≤ cT) g' st1) st := by
  refine At2.walk e.hp hA (cuts := [746]) (jt := J) (shape1 uN) ⟨trivial, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  refine .done _ ⟨_, AtO.go (B := e746) (σs := [(133, flE)]) e.ok hA hm hpc vN rfl (fun _ ↦ rfl) .rfl fun d hd ↦ ?_⟩
  have hks : ∀ i ∈ [90, 91, 124, 125], gOf [(133, flE)] (e741.envAt k g st.data) i = g i := fun i hi ↦ by
    have : ∀ i ∈ [90, 91, 124, 125], keepG [(133, flE)] [] [] i = true := by decide
    exact gOf_other (this i hi)
  have h210 : 210 ≤ c := hd.room
  refine ⟨⟨hP g _ d d (gOf_kg (by decide)) (fun _ _ ↦ rfl) hd.keep,
    (congrArg BitVec.toNat (hks 90 (by decide))).trans hd.g90, (hks 91 (by decide)).trans hd.g91,
    (congrArg BitVec.toNat (hks 124 (by decide))).trans hd.g124, (hks 125 (by decide)).trans hd.g125,
    flag_zero fun h ↦ ?_, hd.arr, h210, hd.al⟩, hd.tab, hd.hok.1⟩
  have h1 := hd.g124
  rw [show g 124 = 0 from h] at h1
  have : (0 : BitVec 64).toNat = 0 := rfl
  omega

theorem rs746 : rsOk 912 8 e746 = true ∧ limF.all (limOk 912 8 [1] e746) = true := by decide +kernel

/-- **The drop of the six tables.** -/
theorem step746 (e : TailEnv Stp rt S Sc σ0 m0 k) (hdr : DropTablesTo Stp rt Sc) (hP : Keeps 42 bl P)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] e746 (fun _ ↦ hdB hT q cT p c bl)
      (fun g d ↦ DnE rows lb lm P q cT p c g d ∧ ArrAt TableE 104 d q tablesRs hT ∧ 6 ≤ cT) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] e759
      (fun _ ↦ [(q, 104 * cT)] ++ ([(p, 8 * c)] ++ bl)) (fun g d ↦ DnE rows lb lm P q cT p c g d ∧ 6 ≤ cT) g' st1) ∨
        Stp st1) st := by
  refine At2.walk e.hp hA (cuts := []) (jt := J) (shape1 uO) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨σ1, H1⟩ := leaf_held e hA rs746.1 rs746.2 vO hm
  obtain ⟨hD, hT1, h6⟩ := H1.box _ fun _ _ _ ↦ rfl
  obtain ⟨ss, l1, rfl, l3⟩ := arr_tables tablesRs hT1
  obtain ⟨k1, k2⟩ := bAnd vO
  have rdi : reg st1.data .rdi = q := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get yO (q := (.rdi, .var 91)) (by simp))]
    exact hD.g91
  have hpm : (hdB (ss.flatMap TableShape.blocks) q cT p c bl).Perm (ss.flatMap TableShape.blocks ++
      ([(q, 104 * cT)] ++ ([(p, 8 * c)] ++ bl))) := by
    unfold hdB
    simp only [List.append_assoc]
    exact .rfl
  have hqm : (q, 104 * cT) ∈ hdB (ss.flatMap TableShape.blocks) q cT p c bl := by simp [hdB]
  have hw : q.toNat + 104 * cT ≤ 2 ^ 64 := H1.wrap hqm
  have hin : ∀ a, InRange q 624 a → InRange q (104 * cT) a := fun a ha ↦ by
    rw [← show off q 0 = q from BitVec.add_zero q] at ha
    exact part_in hw (by omega) (by omega) ha
  refine (AtO.callH (B := e759) (P' := fun came g d ↦ came = [] ∧ DnE rows lb lm P q cT p c g d) e.ok hA hm hpc (hdr ss)
    k1 k2 e.hS hpm (fun a h ↦ (inRegions_nil h).elim) (fun σ H hsp b hb ↦ ?_) (List.pairwise_singleton _ _)
    (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h) (fun _ _ _ ↦ ⟨?_, l1, ?_⟩)
    fun σ came d2 H h1 hs _ d' hd' ↦ ⟨h1, ?_⟩).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hC⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.mp hb
    show 0 < 624 ∧ NoWrap (reg st1.data .rdi) 624 ∧ ∀ a, InRange (reg st1.data .rdi) 624 a → _
    rw [rdi]
    exact ⟨Nat.succ_pos 623, by show q.toNat + 624 ≤ 2 ^ 64; omega, fun a ha ↦
      ⟨.inr ⟨(q, 104 * cT), by simp, hin a ha⟩, (H.quiet e.ok hsp e.hS ⟨_, hqm, hin a ha⟩).1⟩⟩
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (regs_get yO (q := (.rsi, .lit 6)) (by simp))]
    rfl
  · rw [rdi]
    exact l3
  · rw [gC_nil]
    refine (H.box _ fun _ _ _ ↦ rfl).1.move hP (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a ha ↦ ?_
    have ha' : InRegions ([(q, 104 * cT)] ++ ([(p, 8 * c)] ++ bl)) a := inRegions_append.mpr (.inr ha)
    exact (hd' a (inRegions_append.mpr (.inr ha')) fun h ↦ (inRegions_nil h).elim).trans (hs a ha')
  · obtain ⟨rfl, -⟩ := hC.facts
    exact ⟨g', weak hC fun d hd ↦ ⟨hd.2, h6⟩⟩

theorem w763 : ∀ w ∈ k763.words, w ∈ e763.words ∨ w = ⟨0, 124, 1, .lit 0⟩ := by decide +kernel

/-- **The free of the tables' buffer, and the state at 763.** -/
theorem step759 (e : TailEnv Stp rt S Sc σ0 m0 k) (hfr : FreeSpec rt Sc) (hP : Keeps 42 bl P)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] e759 (fun _ ↦ [(q, 104 * cT)] ++ ([(p, 8 * c)] ++ bl))
      (fun g d ↦ DnE rows lb lm P q cT p c g d ∧ 6 ≤ cT) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c763 (B763 bl)
      (P763 P (columnKappasRs lm lb (heightsOf rows))) g' st1) ∨ Stp st1) st := by
  obtain ⟨hD, h6⟩ := hA.facts
  refine At2.walk e.hp hA (cuts := [763]) (jt := J) (shape2 uP) ⟨trivial, rfl, trivial⟩ ⟨fun st1 hh ↦ ?_,
    fun st1 hh ↦ ?_, trivial⟩
  · have h0 : (SBool.cmp .eq .W64 (.var 90) (.lit 0)).eval (e759.envAt k g st.data) = true := hh.2.1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq] at h0
    have h1 := hD.g90
    rw [show g 90 = BitVec.ofNat 64 0 from h0] at h1
    have : (BitVec.ofNat 64 0).toNat = 0 := rfl
    omega
  obtain ⟨hm, hpc⟩ := holds_get hh
  obtain ⟨k1, k2⟩ := bAnd vP
  refine (AtO.callH (B := e763) (P' := fun came g d ↦ came = [] ∧ DnE rows lb lm P q cT p c g d) e.ok hA hm hpc
    (freeTo hfr q (104 * cT)) k1 k2 e.hS .rfl (fun a h ↦ (inRegions_nil h).elim) (fun _ _ _ _ hb ↦ nomatch hb) .nil
    (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h) (fun _ _ _ ↦ ?_)
    fun σ came d2 H h1 hs _ d' hd' ↦ ⟨h1, ?_⟩).mono fun st2 h ↦ h.imp_left fun ⟨came, g1, hC⟩ ↦ ?_
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (regs_get yP (q := (.rdi, .var 91)) (by simp))]
    exact hD.g91
  · rw [gC_nil]
    exact (H.box _ fun _ _ _ ↦ rfl).1.move hP (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun a ha ↦
      (hd' a (inRegions_append.mpr (.inr ha)) fun h ↦ (inRegions_nil h).elim).trans (hs a ha)
  · obtain ⟨rfl, hF⟩ := hC.facts
    have hB := AtO.rewordB (A := e763) hC k763.words fun w hw ↦ (w763 w hw).imp_right fun h i hi ↦ ?_
    swap
    · subst h
      obtain rfl : i = 0 := by simp only at hi; omega
      have := hC.m.known ⟨0, 124, 4, .un .trunc .W32 (.var 133)⟩ (by decide +kernel) 0 (Nat.succ_pos 3)
      exact this.trans (congrArg some (flag_byte hF.flag))
    replace hB : AtO (lz rt S σ0 m0) k (nbT []) [1] k763 (fun _ ↦ [(p, 8 * c)] ++ bl) _ g1 st2 := hB
    have e90 : gOf σQ (k763.envAt k g1 st2.data) 90 = p := hF.g125
    have e91 : (gOf σQ (k763.envAt k g1 st2.data) 91).toNat = c := hF.g124
    refine ⟨_, AtO.named (AtO.go (B := c763) (bl' := [(p, 8 * c)] ++ bl) (P' := P763 P (columnKappasRs lm lb
      (heightsOf rows))) e.ok hB hB.m hB.pc vQ rfl (fun _ ↦ rfl) .rfl fun d hd ↦ ?_) ?_⟩
    · obtain ⟨-, hd⟩ := hd
      refine ⟨hP g1 _ d d (fun i h1 h2 ↦ gOf_low (by decide) h2) (fun _ _ ↦ rfl) hd.keep, ?_, ?_, ?_⟩
      · rw [e90, ← kpE_all]
        exact hd.arr
      · rw [e91]
        exact hd.room
      · rw [e90]
        exact hd.al
    · show [(p, 8 * c)] ++ bl = (gOf σQ (k763.envAt k g1 st2.data) 90, 8 * (gOf σQ (k763.envAt k g1 st2.data) 91).toNat)
        :: bl
      rw [e90, e91]
      rfl

/-- **584 to 763.** -/
theorem sizes_all (e : TailEnv Stp rt S Sc σ0 m0 k) (C : CalE Stp rt Sc) (hP : Keeps 42 bl P)
    (htau : ∀ g d, P g d → ∀ i < 6, (g (70 + i)).toNat = kaT rows i) (hka : ∀ i < 6, kaT rows i ≤ 30)
    (hlm : (reg m0 .rdx).toNat = lm) (hlb : (reg m0 .rsi).toNat = lb)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] c584 (fun _ ↦ bl) P g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c763 (B763 bl)
      (P763 P (columnKappasRs lm lb (heightsOf rows))) g' st1) ∨ Stp st1) st := by
  refine Eventually.bind (step584 e C.tab hP hA) fun st1 h1 ↦ ?_
  rcases h1 with ⟨hT, g1, h1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  refine Eventually.bind (step587 e C.mal hP htau hka hlm hlb h1) fun st2 h2 ↦ ?_
  rcases h2 with ⟨p, g2, h2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  refine Eventually.bind (sizes_run e C hP htau 5 0 p 6 g2 st2 rfl h2) fun st3 h3 ↦ ?_
  rcases h3 with ⟨p, c, g3, h3⟩ | h3
  swap
  · exact .done _ (.inr h3)
  refine Eventually.bind (step741 e hP h3) fun st4 ⟨g4, h4⟩ ↦ ?_
  refine Eventually.bind (step746 e C.drop hP h4) fun st5 h5 ↦ ?_
  rcases h5 with ⟨g5, h5⟩ | h5
  swap
  · exact .done _ (.inr h5)
  exact step759 e C.free hP h5

end

#guard_axioms sizes_all

end ProverAsm.Bus.X64.LayoutOf.Tail
