module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Steps
import ProverAsm.Heavy

/-!
# `layout_of`, directives 305 to 353: the first call of `tables()` and the block of the six pairs
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks mal mal_ne Al8 null_test inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutTables (TablesAt tablesLabel)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The contract of `tables()` in the form `CTo`. -/
def TabTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  CTo Stp rt S tablesLabel (fun m ↦ objAt m [(.rdi, 24)]) (fun m ↦ [(reg m .rdi, 24)]) []
    (fun σ m ↦ (rspOf m).toNat % 16 = 8 ∧ ImageRead layoutImage σ S [(reg m .rdi, 24)] m ∧
      ImageRead formatImage σ S [(reg m .rdi, 24)] m)
    fun m came m' ↦ ∃ s, came = s.blocks ∧ TablesAt m'.dmem (reg m .rdi) tablesRs s

/-- **The six tables**, their capacity ghost 90 and their buffer ghost 91. -/
def TabP (hT : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  HdrOk (g 90).toNat (g 91) 6 ∧ ArrAt TableE 104 d (g 91) tablesRs hT

/-- Their buffer. -/
def bufT (g : Nat → BitVec 64) : List Blk := [(g 91, 104 * (g 90).toNat)]

/-- **The loop's head**, `n` tables done: ghost 93 is the block of the pairs, `hp` the heap blocks of the pairs done. -/
def LpP (P : (Nat → BitVec 64) → DataMem → Prop) (hT hp B : List Blk) (n : Nat) (g : Nat → BitVec 64) (d : DataMem) :
    Prop :=
  P g d ∧ TabP hT g d ∧ ArrAt PairE 48 d (g 93) (prs.take n) hp ∧ Al8 (g 93) ∧ g 93 ≠ 0 ∧ g 94 = off (g 93) (48 * n) ∧
    g 98 = off (g 91) (104 * n + 88) ∧ (g 97).toNat = n ∧ B = bufT g

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {bl : List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **The call of `tables()`.** -/
theorem step305 (e : TailEnv Stp rt S Sc σ0 m0 k) (hT : TabTo Stp rt Sc) (hP : Keeps 40 bl P)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c305 (fun _ ↦ bl) P g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hT B g', AtO (lz rt S σ0 m0) k (nbT []) [1] k331
      (fun _ ↦ hT ++ B ++ bl) (fun g d ↦ P g d ∧ TabP hT g d ∧ B = bufT g) g' st1) ∨ Stp st1) st := by
  have hr : rsOk 912 (nbT []) c305 = true := by decide +kernel
  have hb0 := hA.b0 hr
  refine At2.walk e.hp hA (cuts := []) (jt := J) w305 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨k1, k2⟩ := bAnd ck305
  have rdi : reg st1.data .rdi = off (lz rt S σ0 m0).base 512 := reg_ptr hm 512 rg305 hb0
  have hlim : ∀ {a}, InLim (c305.envAt k g st.data) [(0, 512, 536)] a ↔ InRange (off (lz rt S σ0 m0).base 512) 24 a :=
    e.lim (o := 512) (n := 24) hA hr (by decide) (by decide)
  refine (AtO.callK (B := c331) (P' := fun came g d ↦ P g d ∧ (g 92).toNat = 6 ∧ ∃ hT, TabP hT g d ∧
    came.Perm (hT ++ bufT g)) e.ok hA hm hpc hT k1 k2 e.hS (gv := []) (rest := bl) .rfl
    (fun a h ↦ (inRegions_nil h).elim) (fun hsp b hb ↦ ?_) (List.pairwise_singleton _ _) (fun a ha ↦ ?_)
    (fun a ha ↦ e.mine (by decide) (by decide) (hlim.mp ha)) (fun σ H hsp ↦ ?_)
    fun σ came d2 H hq hs _ d' hd' ↦ ?_).mono fun st2 h ↦ h.imp_left fun ⟨came, g', hB⟩ ↦ ?_
  · obtain rfl := List.mem_singleton.mp hb
    exact e.ob hsp (o := 512) (by decide) (by decide) (Nat.succ_pos 23) rdi
  · exact hlim.mpr ((congrArg (InRange · 24 a) rdi).mp (inRegions_one.mp ha))
  · have ha : ∀ a, InRegions [(reg st1.data .rdi, 24)] a → (lz rt S σ0 m0).Mine a ∨ InRegions bl a := fun a h ↦
      .inl (e.mine (o := 512) (n := 24) (by decide) (by decide) ((congrArg (InRange · 24 a) rdi).mp
          (inRegions_one.mp h)))
    exact ⟨(congrArg (·.toNat % 16) hsp).trans e.base_al.1, e.image e.img H hsp ha, e.image e.fmt H hsp ha⟩
  · obtain ⟨sh, rfl, ht⟩ := hq
    rw [rdi] at ht
    obtain ⟨hT, ⟨u0, u1, u2⟩, h1, h2, h3⟩ := tables_buf ht
    have e90 : (gC [] [] [(0, 512, 90), (0, 520, 91), (0, 528, 92)]
        (c305.envAt k g st.data) d2 90).toNat = sh.buf.cap := by
      show (word d2.dmem ((c305.envAt k g st.data).base 0 + BitVec.ofNat 64 512)).toNat = _
      rw [hb0]
      exact word_of u0
    have e91 : gC [] [] [(0, 512, 90), (0, 520, 91), (0, 528, 92)] (c305.envAt k g st.data) d2 91 = sh.buf.ptr := by
      apply BitVec.eq_of_toNat_eq
      show (word d2.dmem ((c305.envAt k g st.data).base 0 + BitVec.ofNat 64 520)).toNat = _
      rw [hb0]
      rw [off_off] at u1
      exact word_of u1
    have e92 : (gC [] [] [(0, 512, 90), (0, 520, 91), (0, 528, 92)] (c305.envAt k g st.data) d2 92).toNat = 6 := by
      show (word d2.dmem ((c305.envAt k g st.data).base 0 + BitVec.ofNat 64 528)).toNat = _
      rw [hb0]
      rw [off_off] at u2
      exact word_of u2
    have hag : Agr (sh.blocks ++ bl) d2.dmem d' := fun a ha ↦ hd' a ha inRegions_nil
    refine ⟨hP g _ st1.data.dmem d' (fun j _ hj ↦ gC_low (by decide) hj)
      (fun a ha ↦ (hag a (inRegions_append.mpr (.inr ha))).trans (hs a ha)) (H.box _ fun _ _ _ ↦ rfl), e92, hT, ⟨?_,
          ?_⟩,
      ?_⟩
    · rw [e90, e91]
      exact h1
    · rw [e91]
      exact arr_agr tableE_movable h2 (c := sh.buf.cap) h1.1 (hag.sub fun b hb ↦
        List.mem_append_left _ (h3.mem_iff.mpr hb))
    · unfold bufT
      rw [e90, e91]
      exact h3
  · obtain ⟨p1, p2, hT, p3, p4⟩ := hB.facts
    have hr' : rsOk 912 (nbT []) c331 = true := by decide +kernel
    refine ⟨hT, bufT g', g', AtO.conv (A := k331) (P := fun g d ↦ P g d ∧ (g 92).toNat = 6 ∧ ∃ hT, TabP hT g d ∧
      came.Perm (hT ++ bufT g)) (AtO.reword (A := c331) hB k331.words fun w hw ↦ ?_) rfl (p4.symm.append_right _)
      fun d hd ↦ ⟨hP g' g' _ d (fun _ _ _ ↦ rfl) (hd.sub fun b hb ↦ List.mem_append_right _ hb) p1, ⟨p3.1, ?_⟩, rfl⟩⟩
    · have hx : w ∈ c331.words ∨ w = sp 520 (.lit 6) := by
        have : ∀ w ∈ k331.words, w ∈ c331.words ∨ w = sp 520 (.lit 6) := by decide +kernel
        exact this w hw
      refine hx.imp_right fun h ↦ ⟨by rw [h]; rfl, ?_⟩
      subst h
      have hw := hB.m.known (sp 520 (.var 92)) (by decide +kernel)
      have hu : UsizeAt st2.data.dmem (off ((c331.envAt k g' st2.data).base 0) 528) (g' 92).toNat :=
        ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ by
          have := hw i hi
          rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      rw [p2] at hu
      exact hu
    · exact arr_agr tableE_movable p3.2 (c := (g' 90).toNat) p3.1.1 (hd.sub fun b hb ↦
        List.mem_append_left _ (p4.mem_iff.mpr hb))

/-- **The block of the six pairs, and the loop's entry.** -/
theorem step331 (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hP : Keeps 40 bl P) {hT B : List Blk}
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] k331 (fun _ ↦ hT ++ B ++ bl)
      (fun g d ↦ P g d ∧ TabP hT g d ∧ B = bufT g) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c353
      (fun _ ↦ [(g' 93, 288)] ++ [] ++ (hT ++ B ++ bl)) (LpP P hT [] B 0) g' st1) ∨ Stp st1) st := by
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c340
    (fun g ↦ mal (g 93) 288 ++ (hT ++ B ++ bl)) (fun g d ↦ (P g d ∧ TabP hT g d ∧ B = bufT g) ∧
      (g 93 ≠ 0 → Al8 (g 93))) g' st1) ?_ fun st1 ⟨g1, hB⟩ ↦ ?_
  · refine At2.walk e.hp hA (cuts := [353]) (jt := J) w331 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨k1, k2⟩ := bAnd ck331
    refine AtO.alloc (j := 93) (sz := 288) e.ok hA hm hpc hmal e.hS k1 k2 ?_ (by decide) (fun d2 ↦ rfl) fun d2 d ha hq ↦
      ⟨⟨hP g _ d d (fun j _ hj ↦ gC_low (by decide) hj) (fun _ _ ↦ rfl) hq.1, hq.2⟩, ha⟩
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rg331]
    rfl
  · refine At2.walk e.hp hB (cuts := [353]) (jt := J) w340 ⟨rfl, trivial, trivial⟩ ⟨fun st2 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st2 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · exact .done _ (.inr (e.stop _ (ProverAsm.Bus.X64.LayoutOf.Body.allocStop_of hm hpc (.inr ⟨rfl, rg340⟩))))
    · have hne : g1 93 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 93) hc.1).mp h)
      have hB' : AtO (lz rt S σ0 m0) k (nbT []) [1] c340 (fun _ ↦ mal (g1 93) 288 ++ (hT ++ B ++ bl)) _ g1 st1 := hB.cst
      refine .done _ (.inl ⟨_, AtO.go (B := c353) e.ok hB' hm hpc ck340 rfl (fun _ ↦ rfl) ?_ fun d hq ↦ ?_⟩)
      · rw [mal_ne hne]
        exact .rfl
      · obtain ⟨⟨q1, q2, q3⟩, q4⟩ := hq
        refine ⟨hP g1 _ d d (fun j _ hj ↦ gOf_low (by decide) hj) (fun _ _ ↦ rfl) q1, q2, rfl, q4 hne, hne, ?_, ?_, rfl,
          q3⟩
        · exact (BitVec.add_zero _).symm
        · show BinOp.apply .add .W64 (g1 91) (BitVec.ofNat 64 88) = _
          simp only [BinOp.apply, low_W64, ext_W64]
          rfl

end

#guard_axioms step305
#guard_axioms step331

end ProverAsm.Bus.X64.LayoutOf.Tail
