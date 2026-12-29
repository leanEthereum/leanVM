module

public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Kit
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkA
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkB
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkC
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkD
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkE
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkF
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkG
import ProverAsm.Bus.X64.LayoutOf.Tail.SegJ
import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the tree of the stacked columns

`segH`: from the 108 pairs in order to the tree `TreeAt`, or a stop of the allocator.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks Same leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64 (bytes_of_usizeAt usizeAt_of_bytes byteOf_ofNat)

set_option linter.unusedSectionVars false

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {R bl : List Blk} {Q : DataMem → Prop} {A B : Cut2} {g g0 : Nat → BitVec 64} {st : MachineState} {kap : List Nat}
  {P : (Nat → BitVec 64) → DataMem → Prop}

/-! ## The words -/

omit [Host] in
theorem ky_lt (i : Nat) (h : i < 108) : ky i < 2 ^ 64 := by unfold ky; split <;> [skip; split] <;> omega

omit [Host] in
theorem ky_kv {i : Nat} (h : i < 108) : (kvOf kap i).1 = ky i :=
  of_decide_eq_true (List.all_eq_true.mp ky_eq i (List.mem_range.mpr h))

omit [Host] in
theorem usize_agr {d d' : DataMem} {p : BitVec 64} {n o v : Nat} {L : List Blk} (h : UsizeAt d (off p o) v)
    (hb : (p, n) ∈ L) (ho : o + 8 ≤ n) (hd : Agr L d d') : UsizeAt d' (off p o) v :=
  ProverAsm.Bus.X64.LayoutTables.UsizeAt.move h fun j hj ↦ hd _ ⟨_, hb, by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base (show o + j < n by omega)⟩

omit [Host] in
theorem word_agr {d d' : DataMem} {p : BitVec 64} {n o v m : Nat} {L : List Blk}
    (h : ProverAsm.Runtime.WordAt d (off p o) m v) (hb : (p, n) ∈ L) (ho : o + m ≤ n) (hd : Agr L d d') :
    ProverAsm.Runtime.WordAt d' (off p o) m v := by
  have he : ∀ i < m, d'.get? (off p o + BitVec.ofNat 64 i) = d.get? (off p o + BitVec.ofNat 64 i) := fun j hj ↦
    hd _ ⟨_, hb, by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_base (show o + j < n by omega)⟩
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold ProverAsm.Runtime.wordOf
  rw [List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]]

omit [Host] in
/-- The tree reads only its blocks. -/
theorem tree_agr {d d' : DataMem} {r : BitVec 64} {l : Nat → BitVec 64} {kv : Nat → Nat × Nat} {L : List Blk}
    (h : TreeAt d r l kv) (hb : ∀ b ∈ treeBlocks r l, b ∈ L) (hd : Agr L d d') : TreeAt d' r l kv := by
  have hr : (r, 288) ∈ L := hb _ (.head _)
  have hl : ∀ j < 10, (l j, 192) ∈ L := fun j hj ↦ hb _ (.tail _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hln : ∀ j, leafLen j ≤ 11 := fun j ↦ by unfold leafLen; split <;> [skip; split] <;> omega
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have hU : ∀ {a : BitVec 64} {v n : Nat}, UsizeAt d a v → (a, n) ∈ L → 8 ≤ n →
      UsizeAt d' a v := fun {a v n} h hb hn ↦ by
    have := usize_agr (o := 0) (by rw [hz]; exact h) hb (by omega) hd
    rwa [hz] at this
  exact ⟨hU h.parent hr (by decide), word_agr h.len hr (by decide) hd,
    fun i hi ↦ ⟨usize_agr (h.pairs i hi).1 hr (by omega) hd, usize_agr (h.pairs i hi).2 hr (by omega) hd⟩,
    fun j hj ↦ usize_agr (h.edges j hj) hr (by omega) hd,
    fun j hj ↦ ⟨hU (h.leafParent j hj).1 (hl j hj) (by decide),
      word_agr (h.leafParent j hj).2.1 (hl j hj) (by decide) hd,
      word_agr (h.leafParent j hj).2.2 (hl j hj) (by decide) hd⟩,
    fun j hj i hi ↦ ⟨usize_agr (h.leafPairs j hj i hi).1 (hl j hj) (by have := hln j; omega) hd,
      usize_agr (h.leafPairs j hj i hi).2 (hl j hj) (by have := hln j; omega) hd⟩⟩

/-! ## The start -/

/-- **A cut's free ghosts, set**: no region is open. -/
theorem setGs {z : Pm} {nb : Nat} {wr : List Nat} {L : List Blk} {Q : DataMem → Prop} {f : Nat → BitVec 64}
    (hA : AtO z k nb wr A (fun _ ↦ L) (fun _ ↦ Q) g st) (hn : A.rs.length = nb) :
    ∀ js : List Nat, (∀ j ∈ js, 18 ≤ j ∧ (∀ p ∈ A.rs, p.1 ≠ j) ∧ stFree (some j) A.S = true) →
      ∃ g', AtO z k nb wr A (fun _ ↦ L) (fun _ ↦ Q) g' st ∧ (∀ j ∈ js, g' j = f j) ∧ ∀ j, j ∉ js → g' j = g j
  | [], _ => ⟨g, hA, (fun _ h ↦ nomatch h), fun _ _ ↦ rfl⟩
  | j :: js, h => by
    obtain ⟨g', hB, hg, hg'⟩ := setGs (f := f) hA hn js fun i hi ↦ h i (List.mem_cons_of_mem _ hi)
    obtain ⟨h1, h2, h3⟩ := h j List.mem_cons_self
    have hbl : ∀ g : Nat → BitVec 64, blks nb A g = [] := fun g ↦ by
      refine List.drop_eq_nil_of_le ?_
      rw [← hn]
      exact Nat.le_of_eq (List.length_map _)
    obtain ⟨hw, σ', H⟩ := hB.p
    rw [hbl] at H
    refine ⟨setG g' j (f j), At2.update hB h1 h2 h3 (fun _ ↦ Iff.rfl) ⟨fun r hr ↦ ?_, σ', by rw [hbl]; exact H⟩,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [regions_setG h2]
      exact hw r hr
    · by_cases e : i = j
      · rw [e]
        exact setG_eq
      · rw [setG_ne e]
        exact hg i ((List.mem_cons.mp hi).resolve_left e)
    · rw [setG_ne fun e : i = j ↦ hi (by rw [e]; exact List.mem_cons_self)]
      exact hg' i fun h ↦ hi (List.mem_cons_of_mem _ h)

/-- The values of the pairs. -/
def valG (kap : List Nat) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (kvOf kap (j - 200)).2

/-- What the build keeps. -/
def Kp (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d ∧ TotP kap g

/-- The block of the sizes and the blocks that stay. -/
def Rg (bl : List Blk) (g : Nat → BitVec 64) : List Blk := (g 92, 864) :: kapB g :: bl

omit [Host] in
theorem kp_stays (hP : Keeps 42 bl P) (hk : kap.length = 210) : Stays (kapB g :: bl) (Kp P kap g) := fun d d' hd h ↦
  ⟨hP g g d d' (fun _ _ _ ↦ rfl) (hd.sub fun _ hb ↦ .tail _ hb) h.1, by
    refine ⟨fun i hi ↦ ?_, h.2.1.2⟩
    exact usize_agr (h.2.1.1 i hi) (.head _) (by have := h.2.1.2.1; omega) hd, h.2.2⟩

omit [Host] in
theorem stays_mono {L : List Blk} (h : Stays R Q) (hs : ∀ b ∈ R, b ∈ L) : Stays L Q := fun d d' hd ↦ h d d' (hd.sub hs)

/-- **The pairs' block open**, its words known. -/
theorem start (e : TailEnv Stp rt S Sc σ0 m0 k) (hk : KapOk kap) (hP : Keeps 42 bl P)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c1234 (B1234 bl) (P1234 P kap) g st) :
    ∃ g', (∀ i < 108, g' (200 + i) = BitVec.ofNat 64 (kvOf kap i).2) ∧
      St rt S σ0 m0 k (Rg bl g') (Kp P kap g') o0 [] g' st := by
  have hfr : ∀ j ∈ (List.range 108).map (200 + ·), 18 ≤ j ∧ (∀ p ∈ c1234.rs, p.1 ≠ j) ∧
      stFree (some j) c1234.S = true := fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    refine ⟨by omega, fun p hp' h ↦ ?_, List.all_eq_true.mp ckG i hi⟩
    have : c1234.rs.all (fun p ↦ decide (p.1 < 200)) = true := by decide +kernel
    have := of_decide_eq_true (List.all_eq_true.mp this p hp')
    omega
  obtain ⟨g', hB, h1, h2⟩ := setGs (f := valG kap) (weak hA.cst (P' := fun _ ↦ P1234 P kap g) fun _ h ↦ h)
    (by decide +kernel) _ hfr
  have hlow : ∀ j < 200, g' j = g j := fun j hj ↦ h2 j fun h ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    omega
  have hkp : ∀ d, P1234 P kap g d → Kp P kap g' d := fun d h ↦ by
    refine ⟨hP g g' d d (fun j _ hj ↦ hlow j (by omega)) (fun _ _ ↦ rfl) h.1, ?_, ?_⟩
    · unfold KapP
      rw [hlow 90 (by decide), hlow 91 (by decide)]
      exact h.2.1
    · unfold TotP
      rw [hlow 94 (by decide), hlow 95 (by decide)]
      exact h.2.2.1
  have hbl : B1234 bl g = [] ++ ([(g' 93, 1728)] ++ Rg bl g') := by
    unfold B1234 Rg kapB
    rw [hlow 93 (by decide), hlow 92 (by decide), hlow 90 (by decide), hlow 91 (by decide)]
    rfl
  obtain ⟨-, σ1, H1⟩ := hB.p
  have hp0 := H1.box _ fun _ _ _ ↦ rfl
  obtain ⟨ok, ck⟩ := bAnd ckP
  have ok := edgeOk2_of_edgeOkF ok
  have hO : St rt S σ0 m0 k (Rg bl g') (Kp P kap g') p0 [] g' st := by
    refine AtO.edge (B := p0) (σs := []) (bl' := fun g'' ↦ [] ++ (blks 8 p0 g'' ++ Rg bl g'))
      (P' := fun _ ↦ Kp P kap g') e.ok hB hB.m hB.pc ok ck fun σ' H ↦ ?_
    show HeldO _ ([] ++ ([(g' 93, 1728)] ++ Rg bl g')) [(g' 93, 1728)] _ σ' _
    change HeldO _ (B1234 bl g) [] _ σ' _ at H
    rw [hbl] at H
    have hm : (g' 93, 1728) ∈ [] ++ ([(g' 93, 1728)] ++ Rg bl g') := .head _
    obtain ⟨-, a1, -, -, a2, -⟩ := H.apart.2.2 _ (H.block hm)
    refine H.move .rfl ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩ fun d hd ↦ ?_
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨a2, a1, fun a ha ↦ ⟨_, hm, ha⟩⟩
    · refine stays_mono (kp_stays hP hk.1) (fun b hb ↦ .tail _ hb) st.data.dmem d (fun a ha ↦ hd a
        (inRegions_append.mpr (.inr (inRegions_append.mpr (.inr ha)))) (off_open H ha)) (hkp _ hp0)
  refine ⟨g', fun i hi ↦ ?_, AtO.learn hO (pairsW 8 0) fun w hw ↦ ?_⟩
  · rw [h1 (200 + i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), valG, Nat.add_sub_cancel_left]
  · have hb8 : (p0.envAt k g' st.data).base 8 = g 93 := (Env.base_eq (n := 1728) rfl).trans (hlow 93 (by decide))
    unfold pairsW at hw
    obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
    have hi : i < 108 := List.mem_range.mp hi
    obtain ⟨u1, u2⟩ := hp0.2.2.2.2 i hi
    simp only [Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine ⟨rfl, ?_⟩
      show UsizeAt _ (off ((p0.envAt k g' st.data).base 8) (16 * i)) (BitVec.ofNat 64 (ky i)).toNat
      rw [hb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ky_lt i hi), ← ky_kv (kap := kap) hi]
      exact u1
    · refine ⟨rfl, ?_⟩
      show UsizeAt _ (off ((p0.envAt k g' st.data).base 8) (16 * i + 8)) (g' (200 + i)).toNat
      rw [hb8, h1 (200 + i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), valG, Nat.add_sub_cancel_left,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt u2.1]
      exact u2

/-! ## The build -/

/-- The ghosts that the build does not set. -/
def Gk (g0 g : Nat → BitVec 64) : Prop := ∀ i, i ≠ 96 → ¬ (100 ≤ i ∧ i < 110) → g i = g0 i

omit [Host] in
theorem ckL (j : Nat) (h1 : 1 ≤ j) (h2 : j < 9) : leafCk j = true := by
  interval_cases j
  exacts [ckL1, ckL2, ckL3, ckL4, ckL5, ckL6, ckL7, ckL8]

/-- **All pairs in the tree**: the ten leaves and the root are open. -/
theorem build (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hQ : Stays R Q)
    (hA : St rt S σ0 m0 k R Q o0 [] g0 st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', Gk g0 g' ∧ St rt S σ0 m0 k R Q (vC 9) [] g' st1) ∨ Stp st1) st := by
  have hN : ∀ {A B C : Cut2} {ns : List Nat} {j sz : Nat} {g : Nat → BitVec 64} {st : MachineState},
      8 ≤ sz → sz < 2 ^ 64 →
      (j = 96 ∨ 100 ≤ j ∧ j < 110) →
      (toCall ns A B "malloc" [(.rdi, .lit sz)] [(.rax, j)] [] [] [] && toNew B C j) = true →
      B.rs = A.rs → C.rs = B.rs ++ [(j, sz)] → 8 ≤ B.rs.length → Gk g0 g → St rt S σ0 m0 k R Q A [] g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', Gk g0 g' ∧ St rt S σ0 m0 k R Q C [] g' st1) ∨ Stp st1) st :=
    fun h1 h2 hj hck hr hr' h8 hg hA ↦ by
      obtain ⟨k1, k2⟩ := bAnd hck
      refine (St.new e.hp e.ok e.hS hQ e.stop hmal h1 h2 k1 k2 hr hr' h8 hA).mono fun st1 h ↦ h.imp_left
        fun ⟨g', h1, h2⟩ ↦ ⟨g', fun i hi hi' ↦ (h1 i fun e ↦ ?_).trans (hg i hi hi'), h2⟩
      subst e
      exact hj.elim hi hi'
  have hL : ∀ (n j : Nat) (g : Nat → BitVec 64) (st : MachineState), j + n = 9 → 1 ≤ j → Gk g0 g →
      St rt S σ0 m0 k R Q (vC j) [] g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', Gk g0 g' ∧ St rt S σ0 m0 k R Q (vC 9) [] g' st1) ∨ Stp st1) st := by
    intro n
    induction n with
    | zero =>
      intro j g st hj _ hg h
      obtain rfl : j = 9 := hj
      exact .done _ (.inl ⟨g, hg, h⟩)
    | succ n ih =>
      intro j g st hj h1 hg h
      have hck : leafCk j = true := ckL j h1 (by omega)
      refine Eventually.bind (hN (B := uC (j + 1)) (C := vC (j + 1)) (j := 101 + j) (by decide) (by decide)
        (.inr ⟨by omega, by omega⟩) hck ?_ ?_ ?_ hg h) fun st1 h ↦ h.elim
          (fun ⟨g1, hg1, h1⟩ ↦ ih (j + 1) g1 st1 (by omega) (by omega) hg1 h1) fun h ↦ .done _ (.inr h)
      · show (_ : List (Nat × Nat)) ++ rsU (j + 1) = _ ++ (rsU j ++ [(100 + j, 192)])
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        unfold rsU
        simp only [Nat.add_sub_cancel, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.cons_append,
          show 100 + (i + 1) = 101 + i by omega]
      · show (_ : List (Nat × Nat)) ++ (rsU (j + 1) ++ [(100 + (j + 1), 192)]) = (_ ++ rsU (j + 1)) ++ [(101 + j, 192)]
        rw [List.append_assoc, show 100 + (j + 1) = 101 + j by omega]
      · exact Nat.le_trans (show 8 ≤ (eT [] bdA).rs.length by decide +kernel) (by
          show _ ≤ ((eT [] bdA).rs ++ rsU (j + 1)).length
          rw [List.length_append]
          exact Nat.le_add_right _ _)
  refine Eventually.bind (hN (B := Tree.m0) (C := v0) (by decide) (by decide) (.inr (by decide)) ckO rfl rfl
    (by decide +kernel) (fun _ _ _ ↦ rfl) hA) fun st1 h ↦ h.elim (fun ⟨g1, hg1, h1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (hN (B := m1) (C := v1) (by decide) (by decide) (.inl rfl) ckV rfl rfl
    (by decide +kernel) hg1 h1) fun st2 h ↦ h.elim (fun ⟨g2, hg2, h2⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (hN (B := uC 1) (C := vC 1) (by decide) (by decide) (.inr (by decide)) ckU rfl rfl
    (by decide +kernel) hg2 h2) fun st3 h ↦ h.elim (fun ⟨g3, hg3, h3⟩ ↦ hL 8 1 g3 st3 rfl (by decide) hg3 h3)
      fun h ↦ .done _ (.inr h)

/-! ## The right border -/

omit [Host] in
theorem off_num {p : BitVec 64} {n o m : Nat} (h : NoWrap p n) (ho : o + m ≤ n) (h0 : 0 < m) :
    (off p o).toNat = p.toNat + o := by
  unfold NoWrap at h
  exact NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)

omit [Host] in
/-- A part of a block. -/
theorem part_in {p a : BitVec 64} {n o m : Nat} (ho : o + m ≤ n) (ha : InRange (off p o) m a) :
    InRange p n a := by
  obtain ⟨i, hi, rfl⟩ := range_offset ha
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_base (by omega)

/-- **A call that writes nothing and takes no block.** -/
theorem move_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hmov : MemmoveSpec Sc) (hQ : Stays R Q) {o : Nat} (ho : o < 192)
    (hck : toCall [] A B "memmove" [(.rdi, .ptr 18 o), (.rdx, .lit 0)] [] [] [] [] = true) (hrs : B.rs = A.rs)
    (h18 : (A.regions g)[18]? = some (g 109, 192)) (hA : St rt S σ0 m0 k R Q A [] g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ St rt S σ0 m0 k R Q B [] g st1 ∨ Stp st1) st := by
  have hbb : blks 8 B g = blks 8 A g := by
    show List.drop 8 (B.rs.map _) = _
    rw [hrs]
    rfl
  refine (St.call e.hp e.ok e.hS hQ hck (moveTo hmov) hbb hA (X := fun _ ↦ True) (fun a ⟨_, h, _⟩ ↦ nomatch h)
    fun Sy st1 hm hr _ ↦ ⟨(fun _ h ↦ nomatch h), .nil, (fun a h ↦ (inRegions_nil h).elim), fun σ H hsp ↦ ?_,
      fun came d2 h ↦ ⟨h, trivial⟩⟩).mono fun st2 h ↦ h.imp_left fun ⟨g', h1, _, h2⟩ ↦ by
        rwa [show g' = g from funext fun j ↦ h1 j fun _ h ↦ nomatch h] at h2
  have hdi : reg st1.data .rdi = off (g 109) o := by
    rw [hr (.rdi, .ptr 18 o) (.head _)]
    show (A.envAt k g st.data).base 18 + BitVec.ofInt 64 o = _
    rw [Env.base_eq (env := A.envAt k g st.data) h18, off, BitVec.ofInt_natCast]
  refine ⟨hr (.rdx, .lit 0) (.tail _ (.head _)), fun hin ↦ ?_⟩
  rw [hdi, hsp] at hin
  refine H.mine_off e.ok (a := off (g 109) o) ?_ (slot_mine e.ok (o := 0) (n := 8)
    (show 0 + 8 ≤ 912 by decide) (by decide) (by
    rw [show off (lz rt S σ0 m0).base 0 = (lz rt S σ0 m0).base from BitVec.add_zero _]
    exact hin))
  refine inRegions_append.mpr (.inr (inRegions_append.mpr (.inl ⟨(g 109, 192), ?_, inRange_base ho⟩)))
  exact List.mem_of_getElem? (i := 10) (by unfold blks; rw [List.getElem?_drop]; exact h18)

/-- **The copy of four words** from leaf 8 to leaf 9. -/
theorem copy_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hcpy : MemcpySpec Sc) (hQ : Stays R Q) {o j : Nat} {v : Nat → Sym}
    (ho : o + 88 ≤ 192) (hck : copyCk A B o j v = true) (hrs : B.rs = A.rs)
    (h17 : (A.regions g)[17]? = some (g 108, 192)) (h18 : (A.regions g)[18]? = some (g 109, 192))
    (hA : St rt S σ0 m0 k R Q A [] g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', (∀ i, ¬ (j ≤ i ∧ i < j + 4) → g' i = g i) ∧
      (∀ t < 4, g' (j + t) = (v t).eval (A.envAt k g st.data)) ∧ St rt S σ0 m0 k R Q B [] g' st1) ∨ Stp st1) st := by
  obtain ⟨-, σ1, H0⟩ := hA.p
  have hbb : blks 8 B g = blks 8 A g := by
    show List.drop 8 (B.rs.map _) = _
    rw [hrs]
    rfl
  have g17 : (blks 8 A g)[9]? = some (g 108, 192) := by unfold blks; rw [List.getElem?_drop]; exact h17
  have g18 : (blks 8 A g)[10]? = some (g 109, 192) := by unfold blks; rw [List.getElem?_drop]; exact h18
  have m17 := List.mem_of_getElem? g17
  have m18 := List.mem_of_getElem? g18
  have w17 : NoWrap (g 108) 192 := (H0.opn.1 _ m17).2.1
  have w18 : NoWrap (g 109) 192 := (H0.opn.1 _ m18).2.1
  have hap : Apart (g 108) 192 (g 109) 192 := by
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp g17
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp g18
    have := List.pairwise_iff_getElem.mp H0.opn.2 9 10 l1 l2 (by decide)
    rwa [e1, e2] at this
  have n1 : (off (g 108) (o + 56)).toNat = (g 108).toNat + (o + 56) := off_num (m := 32) w17 (by omega) (by decide)
  have n2 : (off (g 109) o).toNat = (g 109).toNat + o := off_num (m := 32) w18 (by omega) (by decide)
  have b17 : (A.envAt k g st.data).base 17 = g 108 := Env.base_eq (env := A.envAt k g st.data) h17
  have b18 : (A.envAt k g st.data).base 18 = g 109 := Env.base_eq (env := A.envAt k g st.data) h18
  have hlim : ∀ a, InLim (A.envAt k g st.data) [(18, o, o + 32)] a ↔ InRange (off (g 109) o) 32 a := fun a ↦ by
    unfold NoWrap at w18
    rw [NativeRustcX64.Sym.inRange_iff (by rw [n2]; omega), n2]
    constructor
    · rintro ⟨x, hx, b, sz, hb', h1, h2⟩
      rw [List.mem_singleton] at hx
      subst hx
      rw [show (A.envAt k g st.data).regions[18]? = _ from h18] at hb'
      cases hb'
      simp only at h1 h2
      omega
    · intro h
      exact ⟨_, List.mem_singleton_self _, _, _, h18, by simp only; omega, by simp only; omega⟩
  have hrm : ∀ i, ¬ (j ≤ i ∧ i < j + 4) → ∀ q ∈ res4 o j, q.2.2 ≠ i := fun i hi q hq h ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp ht
    simp only at h
    omega
  refine (St.call e.hp e.ok e.hS hQ hck (copyTo hcpy (n := 32) (by decide)) hbb hA
    (X := fun g' ↦ ∀ t < 4, g' (j + t) = (v t).eval (A.envAt k g st.data))
    (fun a h ↦ ⟨_, m18, part_in (by omega) ((hlim a).mp h)⟩) fun Sy st1 hm hr hkp ↦ ?_).mono
      fun st2 h ↦ h.imp_left fun ⟨g', h1, h2, h3⟩ ↦ ⟨g', fun i hi ↦ h1 i (hrm i hi), h2, h3⟩
  have hdi : reg st1.data .rdi = off (g 109) o := by
    rw [hr (.rdi, .ptr 18 o) (.head _)]
    show (A.envAt k g st.data).base 18 + BitVec.ofInt 64 o = _
    rw [b18, off, BitVec.ofInt_natCast]
  have hsi : reg st1.data .rsi = off (g 108) (o + 56) := by
    rw [hr (.rsi, .ptr 17 (o + 56)) (.tail _ (.head _))]
    show (A.envAt k g st.data).base 17 + BitVec.ofInt 64 ((o : Int) + 56) = _
    rw [b17, off, show (o : Int) + 56 = ((o + 56 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  refine ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _, fun a h ↦ ?_, fun σ H hsp ↦ ?_, fun came d2 ⟨h1, h2⟩ ↦ ⟨h1,
    fun t ht ↦ ?_⟩⟩
  · obtain rfl := List.mem_singleton.mp hb
    rw [hdi]
    refine ⟨Nat.succ_pos 31, ?_, fun a ha ↦ ⟨_, m18, part_in (by omega) ha⟩⟩
    unfold NoWrap at w18 ⊢
    rw [n2]
    omega
  · have := inRegions_one.mp h
    rw [hdi] at this
    exact (hlim a).mpr this
  · rw [hdi, hsi]
    refine ⟨hr (.rdx, .lit 32) (.tail _ (.tail _ (.head _))), by decide, fun i hi ↦ ?_, ?_, ?_⟩
    · have hm : (g 108, 192) ∈ [] ++ (blks 8 A g ++ R) := List.mem_append_right [] (List.mem_append_left _ m17)
      have hl := (H.apart.2.2 _ (H.block hm)).1 (o + 56 + i) (by simp only; omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at hl
    · unfold NoWrap at w17 ⊢
      rw [n1]
      omega
    · unfold Apart at hap ⊢
      rw [n1, n2]
      omega
  · have hw : UsizeAt st1.data.dmem (off (g 108) (o + 56 + 8 * t)) ((v t).eval (A.envAt k g st.data)).toNat :=
      leafWord (st := st) hm (hkp _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)) h17
    have hd : UsizeAt d2.dmem (off (g 109) (o + 8 * t)) ((v t).eval (A.envAt k g st.data)).toNat := by
      refine usizeAt_of_bytes fun i hi ↦ ?_
      have h3 := h2 (8 * t + i) (by omega)
      have h4 := bytes_of_usizeAt hw i hi
      rw [hdi, hsi] at h3
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add] at h3 h4 ⊢
      rw [show o + 8 * t + i = o + (8 * t + i) by omega, h3,
        show o + 56 + (8 * t + i) = o + 56 + 8 * t + i by omega, h4, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hg : gC [] [] (res4 o j) (A.envAt k g st.data) d2 (j + t) =
        word d2.dmem ((A.envAt k g st.data).base 18 + BitVec.ofNat 64 (o + 8 * t)) := by
      unfold gC res4
      obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      all_goals simp [List.range_succ]
    rw [hg, b18]
    exact BitVec.eq_of_toNat_eq (word_of hd)

/-! ## The end -/

/-- The four pairs that the copies moved. -/
def Moved (kap : List Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ t < 4, g (110 + t) = BitVec.ofNat 64 (ky (103 + t)) ∧ g (114 + t) = BitVec.ofNat 64 (kvOf kap (103 + t)).2

omit [Host] in
theorem lq_get (j : Nat) (h : j < 10) : (z0.regions g)[lq j]? = some (lfG g j, 192) := by
  interval_cases j <;> rfl

/-- **The tree** from the words of the last cut. -/
theorem tree_at (hw : ∀ w ∈ z0.words, ∀ i < w.n, st.data.dmem.get? ((z0.envAt k g st.data).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (z0.envAt k g st.data)) i))
    (hv : ∀ i < 108, g (200 + i) = BitVec.ofNat 64 (kvOf kap i).2) (hlt : ∀ i < 108, (kvOf kap i).2 < 2 ^ 64)
    (hm : Moved kap g) : TreeAt st.data.dmem (g 96) (lfG g) (kvOf kap) := by
  have b9 : (z0.envAt k g st.data).base 9 = g 96 := Env.base_eq (n := 288) rfl
  have bl : ∀ j < 10, (z0.envAt k g st.data).base (lq j) = lfG g j := fun j hj ↦
    Env.base_eq (env := z0.envAt k g st.data) (lq_get j hj)
  have W : ∀ {q o n x : Nat} {b : BitVec 64} {v : Sym}, z0.words.contains ⟨q, o, n, v⟩ = true →
      (z0.envAt k g st.data).base q = b → v.eval (z0.envAt k g st.data) = BitVec.ofNat 64 x → x < 2 ^ 64 → x < 256 ^ n →
      ProverAsm.Runtime.WordAt st.data.dmem (off b o) n x := fun {q o n x b v} h hb hv hx hx' ↦ by
    refine wordAt_of_digits hx' fun i hi ↦ ?_
    have := hw _ (List.contains_iff_mem.mp h) i hi
    simp only at this
    rw [hb, hv, byteOf_ofNat hx, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this
  have U : ∀ {q o x : Nat} {b : BitVec 64} {v : Sym}, z0.words.contains ⟨q, o, 8, v⟩ = true →
      (z0.envAt k g st.data).base q = b → v.eval (z0.envAt k g st.data) = BitVec.ofNat 64 x → x < 2 ^ 64 →
      UsizeAt st.data.dmem (off b o) x := fun h hb hv hx ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (W h hb hv hx hx) hx
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have hp : ∀ {q : Nat} {b : BitVec 64}, (z0.envAt k g st.data).base q = b →
      (Sym.ptr q 0).eval (z0.envAt k g st.data) = BitVec.ofNat 64 b.toNat := fun {q b} h ↦ by
    show (z0.envAt k g st.data).base q + BitVec.ofInt 64 0 = _
    rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_zero _
  obtain ⟨hR, hL⟩ := bAnd ckT
  unfold rootZ at hR
  simp only [Bool.and_eq_true] at hR
  obtain ⟨⟨r1, r2⟩, r3⟩ := hR
  have hL : ∀ j < 10, leafZ j = true := fun j hj ↦ List.all_eq_true.mp hL j (List.mem_range.mpr hj)
  have h108 : ∀ j < 10, ∀ i < leafLen j, leafAt j + i < 108 := fun j hj i hi ↦ by
    unfold leafLen at hi
    unfold leafAt
    split at hi <;> [skip; split at hi] <;> split <;> omega
  refine ⟨?_, W r2 b9 rfl (by decide) (by decide), fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj i hi ↦ ?_⟩
  · have := U r1 b9 rfl (by decide)
    rwa [hz] at this
  · have := List.all_eq_true.mp r3 i (List.mem_range.mpr hi)
    obtain ⟨p1, p2⟩ := bAnd this
    have hr : rootAt i < 108 := by unfold rootAt; split <;> omega
    rw [ky_kv hr]
    exact ⟨U p1 b9 rfl (ky_lt _ hr), U p2 b9 (hv _ hr) (hlt _ hr)⟩
  · have := hL j hj
    unfold leafZ at this
    simp only [Bool.and_eq_true] at this
    exact U this.1.1.1.1 b9 (hp (bl j hj)) (lfG g j).isLt
  · have := hL j hj
    unfold leafZ at this
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨-, q1⟩, q2⟩, q3⟩, -⟩ := this
    have hl : leafLen j < 256 := by unfold leafLen; split <;> [skip; split] <;> omega
    refine ⟨?_, W q2 (bl j hj) rfl (by omega) (by omega), W q3 (bl j hj) rfl (by omega) (by omega)⟩
    have := U q1 (bl j hj) (hp b9) (g 96).isLt
    rwa [hz] at this
  · have := hL j hj
    unfold leafZ at this
    simp only [Bool.and_eq_true] at this
    obtain ⟨p1, p2⟩ := bAnd (List.all_eq_true.mp this.2 i (List.mem_range.mpr hi))
    have hr := h108 j hj i hi
    show UsizeAt _ _ (kvOf kap (leafAt j + i)).1 ∧ UsizeAt _ _ (kvOf kap (leafAt j + i)).2
    rw [ky_kv hr]
    refine ⟨U p1 (bl j hj) ?_ (ky_lt _ hr), U p2 (bl j hj) ?_ (hlt _ hr)⟩
    · unfold kS
      split
      · rename_i h
        obtain ⟨rfl, h⟩ := h
        exact (hm i h).1
      · rfl
    · unfold vS
      split
      · rename_i h
        obtain ⟨rfl, h⟩ := h
        exact (hm i h).2
      · exact hv _ hr

/-- **1234 to 1479.** -/
theorem segH (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hfree : FreeSpec rt Sc) (hcpy : MemcpySpec Sc)
    (hmov : MemmoveSpec Sc) : SegH Stp rt S σ0 m0 k := by
  intro kap bl P hk hP g st hA
  have hlt : ∀ i < 108, (kvOf kap i).2 < 2 ^ 64 := fun i hi ↦ by
    obtain ⟨-, σ1, H1⟩ := hA.p
    exact ((H1.box _ fun _ _ _ ↦ rfl).2.2.2.2 i hi).2.1
  obtain ⟨g0, hv, h0⟩ := start e hk hP hA
  have hQ1 : Stays (kapB g0 :: bl) (Kp P kap g0) := kp_stays hP hk.1
  have hQ : Stays (Rg bl g0) (Kp P kap g0) := stays_mono hQ1 fun b hb ↦ .tail _ hb
  refine Eventually.bind (build e hmal hQ h0) fun st1 h ↦ h.elim (fun ⟨g1, hg1, h1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  -- the block of the pairs
  refine Eventually.bind (St.cut (B := x0) (ex' := [(g1 93, 1728)]) e.hp e.ok ckX (List.sublist_cons_self _ _) .rfl h1)
    fun st2 h2 ↦ ?_
  refine Eventually.bind (St.call (B := x1) e.hp e.ok e.hS hQ ckF (freeTo hfree (g1 93) 1728) rfl h2 (X := fun _ ↦ True)
    (fun a ⟨_, h, _⟩ ↦ nomatch h) fun Sy st' hm hr _ ↦ ⟨(fun _ h ↦ nomatch h), .nil, (fun a h ↦ (inRegions_nil h).elim),
      (fun _ _ _ ↦ hr (.rdi, .var 93) (.head _)), fun came d2 h ↦ ⟨h, trivial⟩⟩)
      fun st3 h ↦ h.elim (fun ⟨g3, hg3, _, h3⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  obtain rfl : g3 = g1 := funext fun j ↦ hg3 j fun _ h ↦ nomatch h
  -- the right border
  refine Eventually.bind (move_step (B := y1) e hmov hQ (by decide) ckM1 rfl rfl h3) fun st4 h ↦ h.elim (fun h4 ↦ ?_)
    fun h ↦ .done _ (.inr h)
  refine Eventually.bind (move_step (B := y2) e hmov hQ (by decide) ckM2 rfl rfl h4) fun st5 h ↦ h.elim (fun h5 ↦ ?_)
    fun h ↦ .done _ (.inr h)
  refine Eventually.bind (copy_step (B := y3) e hcpy hQ (by decide) ckC1 rfl rfl rfl h5) fun st6 h ↦
    h.elim (fun ⟨g6, a6, b6, h6⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (copy_step (B := y4) e hcpy hQ (by decide) ckC2 rfl rfl rfl h6) fun st7 h ↦
    h.elim (fun ⟨g7, a7, b7, h7⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  have hg7 : ∀ i, i ≠ 96 → ¬ (100 ≤ i ∧ i < 118) → g7 i = g0 i := fun i h1 h2 ↦
    (a7 i (by omega)).trans ((a6 i (by omega)).trans (hg1 i h1 (by omega)))
  have hmv : Moved kap g7 := fun t ht ↦ ⟨(a7 _ (by omega)).trans (b6 t ht), (b7 t ht).trans (by
    show g6 (303 + t) = _
    rw [a6 _ (by omega), hg1 _ (by omega) (by omega), show 303 + t = 200 + (103 + t) by omega, hv _ (by omega)])⟩
  -- the block of the sizes
  have h7' : St rt S σ0 m0 k (kapB g0 :: bl) (Kp P kap g0) y4 [(g0 92, 864)] g7 st7 := by
    obtain ⟨hw, σ1, H⟩ := h7.p
    have hpm : ([(g0 92, 864)] ++ (blks 8 y4 g7 ++ kapB g0 :: bl)).Perm ([] ++ (blks 8 y4 g7 ++ Rg bl g0)) :=
      (List.perm_middle (l₁ := blks 8 y4 g7) (l₂ := kapB g0 :: bl) (a := (g0 92, 864))).symm
    exact ⟨h7.pc, h7.fixed, h7.wf, h7.m, h7.kept, h7.frame, h7.outer, h7.born, hw, σ1, H.move hpm
      ⟨fun r hr ↦ ⟨(H.opn.1 r hr).1, (H.opn.1 r hr).2.1, fun a ha ↦ inRegions_append.mpr (.inr (inRegions_append.mpr
        (.inl ⟨r, hr, ha⟩)))⟩, H.opn.2⟩ fun d hd ↦ H.box d fun a ha ↦ hd a
          ((inRegions_perm hpm).mpr ha)⟩
  refine Eventually.bind (St.call (B := z0) e.hp e.ok e.hS hQ1 ckS (freeTo hfree (g0 92) 864) rfl h7'
    (X := fun _ ↦ True) (fun a ⟨_, h, _⟩ ↦ nomatch h) fun Sy st' hm hr _ ↦
      ⟨(fun _ h ↦ nomatch h), .nil, (fun a h ↦ (inRegions_nil h).elim),
        (fun _ _ _ ↦ (hr (.rdi, .var 92) (.head _)).trans (hg7 92 (by decide) (by decide))),
      fun came d2 h ↦ ⟨h, trivial⟩⟩)
      fun st8 h ↦ h.elim (fun ⟨g8, hg8, _, h8⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  obtain rfl : g8 = g7 := funext fun j ↦ hg8 j fun _ h ↦ nomatch h
  -- the tree closed
  have hT : TreeAt st8.data.dmem (g8 96) (lfG g8) (kvOf kap) := tree_at h8.m.known
    (fun i hi ↦ (hg7 _ (by omega) (by omega)).trans (hv i hi)) hlt hmv
  have hK : ∀ d, Kp P kap g0 d → P g8 d ∧ KapP kap g8 d ∧ TotP kap g8 := fun d h ↦ by
    refine ⟨hP g0 g8 d d (fun j _ hj ↦ hg7 j (by omega) (by omega)) (fun _ _ ↦ rfl) h.1, ?_, ?_⟩
    · unfold KapP
      rw [hg7 90 (by decide) (by decide), hg7 91 (by decide) (by decide)]
      exact h.2.1
    · unfold TotP
      rw [hg7 94 (by decide) (by decide), hg7 95 (by decide) (by decide)]
      exact h.2.2
  have hbl : (B1479 bl g8).Perm ([] ++ (blks 8 z0 g8 ++ kapB g0 :: bl)) := by
    unfold B1479 kapB
    rw [hg7 90 (by decide) (by decide), hg7 91 (by decide) (by decide)]
    exact (List.Perm.swap _ _ _).append_right _
  obtain ⟨hc, hk1⟩ := bAnd ckZ
  obtain ⟨ok, ck⟩ := bAnd hk1
  have ok := edgeOk2_of_edgeOkF ok
  have hs : gOf (shut tree) (z0.envAt k g8 st8.data) = g8 := gOf_shut hc
  have h9 : AtO (lz rt S σ0 m0) k 8 [1] z1 (fun g ↦ [] ++ (blks 8 z1 g ++ B1479 bl g8))
      (fun _ ↦ P1479 P kap g8) g8 st8 := by
    have := AtO.edge (B := z1) (σs := shut tree) (bl' := fun g ↦ [] ++ (blks 8 z1 g ++ B1479 bl g8))
      (P' := fun _ ↦ P1479 P kap g8) e.ok h8 h8.m h8.pc ok ck fun σ' H ↦ by
        rw [hs]
        refine H.move hbl opIn_nil fun d hd ↦ ?_
        have hd : Agr (B1479 bl g8) st8.data.dmem d := fun a ha ↦ hd a ha inRegions_nil
        obtain ⟨p1, p2, p3⟩ := hK d (H.box d fun a ha _ ↦ hd a ((inRegions_perm hbl).mpr ha))
        exact ⟨p1, p2, p3, tree_agr hT (fun b hb ↦ List.mem_append_left _ hb) hd⟩
    rwa [hs] at this
  exact (St.cut (B := c1479) (ex' := []) e.hp e.ok ckE (List.Sublist.refl _) .rfl h9).mono fun st9 h ↦ by
    obtain ⟨hw, σ1, H⟩ := h.p
    exact .inl ⟨g8, h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, hw, σ1, H⟩

end

#guard_axioms segH

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
