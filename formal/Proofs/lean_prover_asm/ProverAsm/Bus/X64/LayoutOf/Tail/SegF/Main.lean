module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Main
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkA
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkA
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkB
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkC
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkD
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkE
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkF
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkG
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkH
import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.ChkI
import ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Kit
import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import ProverAsm.Bus.X64.LayoutOf.Fn.Vec
import ProverAsm.Heavy

/-!
# `layout_of`, directives 763 to 1047: the stacked columns and their sizes

- `mal_step`: a `malloc` and the test of its result;
- `find_step`, `push_step`: one round of the filter;
- `segF`: the 108 columns with a block of their own, and their sizes.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Filter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Known
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout
open ProverAsm.Bus.X64.LayoutOf.Body (Al8 Blk blks Same mal mal_ne vblk null_test leafWord inRegions_one inRegions_nil
  inRegions_append inRegions_perm off_off allocStop_of live_apart)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky ky_eq ky_lt liveC shut gOf_shut setGs usize_agr Stays kp_stays)
open ProverAsm.Runtime.X64.ReserveVerifier (reserveSym ReservePre ReserveAllocSpec GrowFits)
open ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64 (usizeAt_of_bytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts that the filter does not set. -/
def Gq (g0 g : Nat → BitVec 64) : Prop := ∀ j, j ≠ 92 → j ≠ 97 → j ≠ 98 → j ≠ 99 → g j = g0 j

/-- The buffer of the columns, then the other blocks. -/
def bfB (R : List Blk) (g : Nat → BitVec 64) : List Blk := (g 97, 8 * (g 98).toNat) :: R

/-- `n` columns are in the buffer, which has at least `m` places. -/
def Ls (g0 : Nat → BitVec 64) (Q : DataMem → Prop) (n m : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Gq g0 g ∧ Q d ∧ Al8 (g 97) ∧ m ≤ (g 98).toNat ∧ ∀ j < n, UsizeAt d (off (g 97) (8 * j)) (ky j)

/-- At a cut of the filter. -/
abbrev Ft [Host] (z : Pm) (k : Nat) (R : List Blk) (Q : DataMem → Prop) (g0 : Nat → BitVec 64) (A : Cut2) (n m : Nat)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtO z k 22 [1] A (fun _ ↦ bfB R g) (fun _ ↦ Ls g0 Q n m g) g st

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb i j sz n m : Nat} {σ0 : RtState}
  {m0 : MachineData} {R L L' bl : List Blk} {Q Q' : DataMem → Prop} {A B C : Cut2} {g g0 : Nat → BitVec 64}
  {st : MachineState} {kap : List Nat} {P : (Nat → BitVec 64) → DataMem → Prop} {z : Pm} {ns : List Nat}
  {σs : List (Nat × Sym)} {kp : List Write}

/-! ## General steps -/

/-- **A walk with all leaves at one cut**, where the state meets `f`. -/
theorem walk_to {jt : List (Nat × Nat)} {f : SState → Bool} (hp : Placed code k) (O : z.Ok) (hz : z.F = 912)
    (hck : toCk jt nb ns σs A B f = true) (hA : AtO z k nb [1] A (fun _ ↦ L) (fun _ ↦ Q) g st)
    (h : ∀ (Sy : SState) (st1 : MachineState), Match (A.envAt k g st.data) Sy st1.data →
      f Sy = true → ∀ σ, HeldO z L (blks nb A g) Q σ st1.data →
        HeldO z L' (blks nb B (gOf σs (A.envAt k g st.data))) Q' σ st1.data) :
    Eventually (step1 Host.exe) (AtO z k nb [1] B (fun _ ↦ L') (fun _ ↦ Q') (gOf σs (A.envAt k g st.data))) st := by
  unfold toCk at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  refine At2.walk hp hA (cuts := ns) (jt := jt) hw (allOf_of_forall fun lf hl ↦ ?_)
    (allOf_of_forall fun lf hl st1 ⟨hm, _, hpc⟩ ↦ ?_) <;> have h1 := hck lf hl <;> split at h1
  · rename_i e
    rw [e]
    trivial
  · cases h1
  · rename_i e
    rw [e] at hpc
    simp only [Bool.and_eq_true, decide_eq_true_eq, eN] at h1
    obtain ⟨⟨rfl, hf⟩, ok, ck⟩ := h1
    exact .done _ (AtO.edge (B := B) (σs := σs) (bl' := fun _ ↦ L') (P' := fun _ ↦ Q') O hA hm hpc
      (edgeOk2_of_edgeOkF ok) (by rw [hz]; exact ck) (h _ st1 hm hf))
  · cases h1

/-- **A walk with all leaves at one cut**, where the words `kp` are known. -/
theorem one_step {jt : List (Nat × Nat)} (hp : Placed code k) (O : z.Ok) (hz : z.F = 912)
    (hck : oneCk jt nb ns σs A B kp = true) (hA : AtO z k nb [1] A (fun _ ↦ L) (fun _ ↦ Q) g st)
    (h : ∀ (Sy : SState) (st1 : MachineState), Match (A.envAt k g st.data) Sy st1.data →
      (∀ w ∈ kp, wordOk [] [] A.toCut A.toCut Sy w = true) → ∀ σ, HeldO z L (blks nb A g) Q σ st1.data →
        HeldO z L' (blks nb B (gOf σs (A.envAt k g st.data))) Q' σ st1.data) :
    Eventually (step1 Host.exe) (AtO z k nb [1] B (fun _ ↦ L') (fun _ ↦ Q') (gOf σs (A.envAt k g st.data))) st :=
  walk_to hp O hz hck hA fun Sy st1 hm hf ↦
    h Sy st1 hm fun w hw ↦ wordOk_of_wordOkF rfl (List.all_eq_true.mp hf w hw)

/-- **A walk to a call**: each leaf is at the call, or its conditions are not possible. -/
theorem call_to {jt : List (Nat × Nat)} {l : Label} {args : List (Reg64 × Sym)} {res : List (Reg64 × Nat)}
    {resM clim : List (Nat × Nat × Nat)} {dead : List (SBool × Bool)} {X : MachineState → Prop} (hp : Placed code k)
    (hck : calCk jt nb ns A B l args res resM clim dead = true)
    (hA : AtO z k nb [1] A (fun _ ↦ L) (fun _ ↦ Q) g st)
    (hd : ∀ c ∈ dead, c.1.eval (A.envAt k g st.data) ≠ c.2)
    (h : ∀ (Sy : SState) (st1 : MachineState), Match (A.envAt k g st.data) Sy st1.data →
      Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i) →
      callOk2 [] res resM A B B.rs.length Sy A.dirty clim [] = true →
      callCk 912 nb [1] A B [] res resM Sy A.dirty clim = true →
      (∀ q ∈ args, reg st1.data q.1 = q.2.eval (A.envAt k g st.data)) → Eventually (step1 Host.exe) X st1) :
    Eventually (step1 Host.exe) X st := by
  unfold calCk at hck
  rw [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨hr, hck⟩ := hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  refine At2.walk hp hA (cuts := ns) (jt := jt) hw (allOf_of_forall fun lf hl ↦ ?_)
    (allOf_of_forall fun lf hl st1 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h1 := hck lf hl <;> split at h1
  · rename_i l' i e
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := h1
    rw [e]
    show (Host.addrOf (k + A.ret)).toBitVec = _
    rw [hr]
  · rename_i e
    rw [e]
    trivial
  · cases h1
  · rename_i l' i e
    rw [e] at hpc
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨rfl, rfl⟩, hrg⟩, hkf⟩ := h1
    obtain ⟨ok, ck⟩ := bAnd hkf
    exact h _ st1 hm hpc (callOk2_of_callOkX ok) ck fun q hq ↦
      hm.regs _ _ (of_decide_eq_true (List.all_eq_true.mp hrg q hq))
  · obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp h1
    exact absurd (mem_of_allOf hcs hc1) (hd c (List.contains_iff_mem.mp hc2))
  · cases h1

/-- **A `malloc` and the test of its result**, ghost `j`: the block is new, or the code stops. -/
theorem mal_step {jt : List (Nat × Nat)} (hp : Placed code k) (O : z.Ok) (hz : z.F = 912) (hS : Sc + 912 ≤ z.S)
    (hstop : ∀ st, AllocStop st → Stp st) (hmal : MallocSpec z.rt Sc) (h1 : malCk jt nb A B j sz = true)
    (h2 : nulCk jt nb B C j = true) (hs : 8 ≤ sz) (hs' : sz < 2 ^ 64) (hC : ∀ g, blks nb C g = [])
    (hA : AtO z k nb [1] A (fun _ ↦ L) (fun _ ↦ Q) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', (∀ i, i ≠ j → g' i = g i) ∧ g' j ≠ 0 ∧ Al8 (g' j) ∧
      AtO z k nb [1] C (fun _ ↦ (g' j, sz) :: L) (fun _ ↦ Q) g' st1) ∨ Stp st1) st := by
  refine Eventually.bind (p := fun st1 ↦ ∃ g1, AtO z k nb [1] B (fun g1 ↦ mal (g1 j) sz ++ L)
    (fun g1 d ↦ (∀ i, i ≠ j → g1 i = g i) ∧ (g1 j ≠ 0 → Al8 (g1 j)) ∧ Q d) g1 st1) ?_ fun st1 ⟨g1, hB⟩ ↦ ?_
  · unfold malCk at h1
    split at h1
    swap
    · cases h1
    rename_i cs Sy l i hw
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨rfl, rfl, hr, hrdi⟩, hkf⟩ := h1
    obtain ⟨ok, ck⟩ := bAnd hkf
    refine At2.walk hp hA (cuts := []) (jt := jt) hw ⟨by
      show (Host.addrOf (k + A.ret)).toBitVec = _
      rw [hr], trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have hgi : ∀ d2 i, i ≠ j → Cfg.gC [] [(.rax, j)] [] (A.envAt k g st.data) d2 i = g i := fun d2 i hi ↦ by
      unfold Cfg.gC
      rw [List.find?_cons_of_neg (by simpa only [beq_iff_eq] using fun h : j = i ↦ hi h.symm), List.find?_nil]
      rfl
    have hgj : ∀ d2, Cfg.gC [] [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax := fun d2 ↦ by
      unfold Cfg.gC
      rw [List.find?_cons_of_pos (by simp)]
    refine AtO.alloc (B := B) (j := j) (sz := sz) (bl' := fun g' ↦ mal (g' j) sz ++ L) O hA hm hpc hmal
      (by rw [hz]; exact hS) (callOk2_of_callOkX ok) (by rw [hz]; exact ck) ?_ hs (fun d2 ↦ by simp only [hgj])
      fun d2 d ha hq ↦ ⟨hgi d2, ha, hq⟩
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (BitVec.ofNat 64 sz).toNat = sz
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs']
  unfold nulCk at h2
  split at h2
  swap
  · cases h2
  rename_i lv hw
  have hck := List.all_eq_true.mp h2
  refine At2.walk hp hB (cuts := [C.i]) (jt := jt) hw (allOf_of_forall fun lf hl ↦ ?_)
    (allOf_of_forall fun lf hl st2 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h := hck lf hl <;> unfold nulS at h <;> split at h
  · rename_i e'
    obtain ⟨-, rfl, -⟩ := of_decide_eq_true h
    rw [e']
    rfl
  · rename_i e'
    rw [e']
    trivial
  · cases h
  · rename_i e'
    obtain ⟨hl', -, hr⟩ := of_decide_eq_true h
    rw [e'] at hpc
    exact .done _ (.inr (hstop _ (allocStop_of hm hpc (.inr ⟨hl', hr⟩))))
  · rename_i i e'
    rw [e'] at hpc
    simp only [Bool.and_eq_true, decide_eq_true_eq, eN] at h
    obtain ⟨⟨rfl, hc⟩, ok, ck⟩ := h
    obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hc
    obtain rfl := of_decide_eq_true hc2
    have hne : g1 j ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var j) (mem_of_allOf hcs hc1)).mp h)
    obtain ⟨-, σ1, H1⟩ := hB.p
    obtain ⟨f1, f2, -⟩ := H1.box _ fun _ _ _ ↦ rfl
    refine .done _ (.inl ⟨g1, f1, hne, f2 hne, ?_⟩)
    refine AtO.edge (B := C) (σs := []) (bl' := fun _ ↦ (g1 j, sz) :: L) (P' := fun _ ↦ Q) O hB hm hpc
      (edgeOk2_of_edgeOkF ok) (by rw [hz]; exact ck) fun σ' H ↦ ?_
    rw [hC]
    refine H.move (.of_eq (by rw [mal_ne hne]; rfl)) opIn_nil fun d hd ↦
      (H.box d fun a ha _ ↦ hd a ?_ inRegions_nil).2.2
    rw [mal_ne hne] at ha
    exact ha
  · cases h

omit [Host] in
theorem blks_nil (A : Cut2) (h : A.rs = a0.rs) (g : Nat → BitVec 64) : blks 22 A g = [] := by
  unfold blks Cut.regions
  refine List.drop_eq_nil_of_le ?_
  rw [List.length_map, h]
  exact Nat.le_of_eq (by decide +kernel)

omit [Host] in
theorem nx_rs (i : Nat) : (nx i).rs = a0.rs := by unfold nx; split <;> rfl

/-! ## The search -/

omit [Host] in
theorem findCk_of (h : i < 107) : findCk i = true := by
  have key : ∀ {a b : Nat}, ((List.range b).all fun i ↦ findCk (a + i)) = true → a ≤ i → i < a + b → findCk i = true :=
    fun {a b} h h1 h2 ↦ by
      have := List.all_eq_true.mp h (i - a) (List.mem_range.mpr (by omega))
      rwa [Nat.add_sub_cancel' h1] at this
  rcases (by omega : i < 14 ∨ 14 ≤ i ∧ i < 28 ∨ 28 ≤ i ∧ i < 42 ∨ 42 ≤ i ∧ i < 56 ∨ 56 ≤ i ∧ i < 70 ∨
    70 ≤ i ∧ i < 88 ∨ 88 ≤ i) with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact key ckFC (Nat.zero_le i) h1
  · exact key ckFD h1.1 h1.2
  · exact key ckFE h1.1 h1.2
  · exact key ckFF h1.1 h1.2
  · exact key ckFG h1.1 h1.2
  · exact key ckFH h1.1 h1.2
  · exact key ckFI h1 h

/-- The test of the capacity. -/
theorem room (h : (roomC i true).1.eval (A.envAt k g st.data) = true) (hi : i < 107) (hc : i + 1 ≤ (g 98).toNat) :
    i + 2 ≤ (g 98).toNat := by
  have h1 : (!(low .W64 (BitVec.ofNat 64 (i + 1)) == low .W64 (g 98))) = true := h
  rw [low_W64, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
  refine Nat.lt_of_le_of_ne hc fun e ↦ h1 (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact e

theorem full (h : (roomC i false).1.eval (A.envAt k g st.data) = false) (hi : i < 107) : (g 98).toNat = i + 1 := by
  have h1 : (!(low .W64 (BitVec.ofNat 64 (i + 1)) == low .W64 (g 98))) = false := h
  rw [low_W64, low_W64, Bool.not_eq_false', beq_iff_eq] at h1
  rw [← h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **The search for column `i + 1`**, and the growth of the buffer if it is full. -/
theorem find_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hres : ReserveAllocSpec rt Sc 8) (hQ : Stays R Q) (hi : i < 107)
    (hA : Ft (lz rt S σ0 m0) k R Q g0 (sC i) (i + 1) (i + 1) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', Ft (lz rt S σ0 m0) k R Q g0 (pC i) (i + 1) (i + 2) g' st1) ∨ Stp st1)
      st := by
  have hck := findCk_of hi
  unfold findCk at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  refine At2.walkX e.hp hA (cuts := [796]) (jt := jF) hw (fun lf hl ↦ ?_) (fun lf hl st1 ⟨hm, hcs, hpc⟩ ↦ ?_) <;>
    have h := hck lf hl <;> unfold findS at h <;> split at h
  · rename_i e'
    rw [e']
    trivial
  · rename_i e'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨-, rfl⟩, -⟩, -⟩, -⟩, -⟩ := h
    rw [e']
    rfl
  · cases h
  · rename_i j e'
    rw [e'] at hpc
    simp only [Bool.and_eq_true, decide_eq_true_eq, eN] at h
    obtain ⟨⟨rfl, hc⟩, ok, ck⟩ := h
    obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hc
    obtain rfl := of_decide_eq_true hc2
    refine .done _ (.inl ⟨g, AtO.edge (B := pC i) (σs := []) (bl' := fun _ ↦ bfB R g)
      (P' := fun _ ↦ Ls g0 Q (i + 1) (i + 2) g) e.ok hA hm hpc (edgeOk2_of_edgeOkF ok) ck fun σ' H ↦ ?_⟩)
    rw [blks_nil (sC i) rfl] at H
    rw [blks_nil (pC i) rfl]
    refine H.move .rfl opIn_nil fun d hd ↦ ?_
    obtain ⟨p1, p2, p3, p4, p5⟩ := H.box d hd
    exact ⟨p1, p2, p3, room (mem_of_allOf hcs hc1) hi p4, p5⟩
  · rename_i l j e'
    rw [e'] at hpc
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hc⟩, hrg⟩, hwd⟩, hkf⟩ := h
    obtain ⟨ok, ck⟩ := bAnd hkf
    have ok := callOk2_of_callOkX ok
    obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hc
    obtain rfl := of_decide_eq_true hc2
    have hcap : (g 98).toNat = i + 1 := full (mem_of_allOf hcs hc1) hi
    have hrs : rsOk 912 22 (sC i) = true ∧ writesWithin lf.S (sC i).dirty = true ∧
        (sC i).dirty.all (limOk 912 22 [1] (sC i)) = true := by
      have h1 := ck
      have h2 := ok
      simp only [callCk, Bool.and_eq_true, List.all_append] at h1
      simp only [callOk2, Bool.and_eq_true] at h2
      exact ⟨h1.1.1.1.1.1.1, h2.1.1.1.1.2, h1.1.1.1.1.2.1.1⟩
    have hb0 := hA.b0 (z := lz rt S σ0 m0) hrs.1
    have hr0 : ((sC i).regions g)[0]? = some ((lz rt S σ0 m0).base, 920) := hA.reg0 (z := lz rt S σ0 m0) hrs.1
    have hreg : ∀ q ∈ ([(.rdi, .ptr 0 24), (.rsi, .lit (i + 1)), (.rdx, .lit 1), (.rcx, .lit 8)] : List (Reg64 × Sym)),
        reg st1.data q.1 = q.2.eval ((sC i).envAt k g st.data) := fun q hq ↦
      hm.regs _ _ (of_decide_eq_true (List.all_eq_true.mp hrg q hq))
    have hrdi : reg st1.data .rdi = off (lz rt S σ0 m0).base 24 := by
      rw [hreg (.rdi, .ptr 0 24) (.head _)]
      show ((sC i).envAt k g st.data).base 0 + BitVec.ofInt 64 24 = _
      rw [hb0]
      rfl
    have hnat : ∀ {q : Reg64} {v : Nat}, reg st1.data q = BitVec.ofNat 64 v → v < 2 ^ 64 → (reg st1.data q).toNat = v :=
      fun h h' ↦ by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h']
    have hrsi : (reg st1.data .rsi).toNat = i + 1 := hnat (hreg (.rsi, .lit (i + 1)) (.tail _ (.head _))) (by omega)
    have hrdx : (reg st1.data .rdx).toNat = 1 := hnat (hreg (.rdx, .lit 1) (.tail _ (.tail _ (.head _)))) (by decide)
    have hrcx : (reg st1.data .rcx).toNat = 8 := hnat (hreg (.rcx, .lit 8) (.tail _ (.tail _ (.tail _ (.head _)))))
      (by decide)
    have hwc : UsizeAt st1.data.dmem (off (lz rt S σ0 m0).base 24) (i + 1) := by
      rw [← hcap]
      exact leafWord (st := st) (v := .var 98) hm (wordOk_of_wordOkF rfl (List.all_eq_true.mp hwd _ (.head _))) hr0
    have hwq : UsizeAt st1.data.dmem (off (off (lz rt S σ0 m0).base 24) 8) (g 97).toNat := by
      rw [off_off]
      exact leafWord (st := st) (v := .var 97) hm
        (wordOk_of_wordOkF rfl (List.all_eq_true.mp hwd _ (.tail _ (.head _)))) hr0
    have hh : ∀ σ, HeldO (lz rt S σ0 m0) (bfB R g) [] (Ls g0 Q (i + 1) (i + 1) g) σ st1.data →
        rspOf st1.data = (lz rt S σ0 m0).base → ReservePre rt Sc 8 σ ⟨BitVec.ofNat 64 (i + 1), g 97⟩ st1.data := by
      intro σ H hsp
      obtain ⟨q1, q2, q3⟩ := e.ob hsp (o := 24) (n := 16) (rest := []) (by decide) (by decide) (by decide) rfl
      obtain ⟨p1, p2, p3, p4, p5⟩ := H.rawPre e.ok hsp e.hS (by show 8 ≤ 912; decide) (c := i + 1) (n := 8) q2
        (fun x hx ↦ ⟨(q3 x hx).1.elim id fun h ↦ (inRegions_nil h).elim, (q3 x hx).2⟩) hwc hwq fun b hb ↦ by
          unfold vblk at hb
          rw [ite_eq_right (by omega), List.mem_singleton] at hb
          subst hb
          unfold bfB
          rw [hcap]
          exact .head _
      refine ⟨⟨H.df, H.rtPre e.ok hsp e.hS, by rw [hrdi]; exact p1, ?_, p2, (fun h ↦ nomatch h), by rw [hrdi]; exact p3,
        by rw [hrdi]; exact p4, by rw [hrdi]; exact p5⟩, hrcx⟩
      rw [hrsi]
      show i + 1 ≤ (BitVec.ofNat 64 (i + 1)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine Eventually.bind (p := fun st2 ↦ (∃ g', Ft (lz rt S σ0 m0) k R Q g0 (gC i) (i + 1) (i + 2) g' st2) ∨ Stp st2)
      ?_ fun st2 h ↦ h.elim (fun ⟨g2, h2⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
    · refine (AtO.grown (B := gC i) (Stp := Stp) (n := 8) (keep := i + 1) (c := i + 1) (r := 0) (o := 24) (jc := 98)
        (jp := 97) (q := g 97) (a := off (lz rt S σ0 m0).base 24) (rest := R) (Pc := fun c ↦ i + 2 ≤ c)
        (Pre := fun σ m ↦ ReservePre rt Sc 8 σ ⟨BitVec.ofNat 64 (i + 1), g 97⟩ m ∧ (reg m .rsi).toNat = i + 1 ∧
          (reg m .rdx).toNat = 1) (bl' := bfB R) (P' := Ls g0 Q (i + 1) (i + 2)) e.ok hA hm hpc (fun σ m hpre ↦ ?_) ok
        ck
        e.hS (by decide) hrdi (by rw [hb0]) (fun x ↦ e.lim hA hrs.1 (o := 24) (n := 16) (by decide) (by decide))
        (by omega) (fun x hx ↦ by omega) (fun x hx ↦ e.mine (o := 24) (n := 16) (by decide) (by decide) hx) ?_
        (fun x hx ↦ by rw [blks_nil (sC i) rfl] at hx; exact (inRegions_nil hx).elim)
        (fun σ H hrt hsp ↦ ⟨hh σ (by rw [blks_nil (sC i) rfl] at H; exact H) hsp, hrsi, hrdx⟩) (fun d2 ↦ rfl) ?_).mono
          fun st2 h ↦ h.imp_left fun ⟨g', h⟩ ↦ ⟨g', ?_⟩
      · have hf : GrowFits 8 ⟨BitVec.ofNat 64 (i + 1), g 97⟩ m := by
          unfold GrowFits
          rw [hpre.2.1, hpre.2.2]
          show 8 * max (i + 1 + 1) (max (2 * (BitVec.ofNat 64 (i + 1)).toNat) 4) + 8 ≤ 2 ^ 63
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        refine (hres σ _ m ⟨hpre.1, hf⟩).mono fun st2 hs ↦ hs.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩) fun h ↦
          e.stop _ (h.2 trivial)
        unfold ReservePostFor at h3
        rw [hpre.2.1, hpre.2.2] at h3
        exact h3
      · unfold bfB vblk
        rw [hcap, ite_eq_right (by omega)]
        exact .rfl
      · intro d2 d g' hc' hsz hal hcp hsame
        obtain ⟨σ1, H1⟩ := hA.p.2
        have H := hA.leaf e.ok hrs.1 hrs.2.2 hrs.2.1 hm H1
        rw [blks_nil (sC i) rfl] at H hcp hsame
        obtain ⟨p1, p2, p3, p4, p5⟩ := H.box _ fun _ _ _ ↦ rfl
        have hg : ∀ j, j ≠ 98 → j ≠ 97 → g' j = g j := fun j h1 h2 ↦ by
          show Cfg.gC [] [] [(0, 24, 98), (0, 32, 97)] _ d2 j = _
          unfold Cfg.gC
          rw [List.find?_nil, List.find?_cons_of_neg (by simpa using fun h ↦ h1 h.symm),
            List.find?_cons_of_neg (by simpa using fun h ↦ h2 h.symm), List.find?_nil]
          rfl
        have hsm : Same st1.data.dmem d (g 97) (g' 97) (8 * (i + 1)) := fun x hx ↦ by
          refine (hcp x hx (fun _ h ↦ nomatch h) (by omega)).trans ?_
          have hb := (H.block_byte (a := g 97 + BitVec.ofNat 64 x) ⟨_, .head _, inRange_base (by omega)⟩).1
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hb
          rw [hv]
          rfl
        refine ⟨fun j h1 h2 h3 h4 ↦ (hg j h3 h2).trans (p1 j h1 h2 h3 h4),
          hQ _ _ (fun a ha ↦ hsame a ha inRegions_nil) p2, hal, hc', fun j hj ↦ ?_⟩
        exact (hsm.shift (o := 8 * j) (m := 8) (by omega)).usize (by decide) (p5 j hj)
      · obtain ⟨hw', σ1, H⟩ := h.p
        exact ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, hw', σ1, H⟩
    · have hck := List.all_eq_true.mp ckP i (List.mem_range.mpr hi)
      unfold pushCk at hck
      simp only [Bool.and_eq_true] at hck
      refine (one_step (B := pC i) (L' := bfB R g2) (Q' := Ls g0 Q (i + 1) (i + 2) g2) e.hp e.ok rfl hck.1.1.1 h2
        fun Sy st3 _ _ σ H ↦ ?_).mono fun st3 h ↦ .inl ⟨g2, h⟩
      rw [blks_nil (gC i) rfl] at H
      rw [blks_nil (pC i) rfl]
      exact H
  · cases h

/-! ## The push -/

theorem buf_eval {env : Env} {b p : BitVec 64} {n : Nat} (hb : env.base 22 = b) (h : b = off p (8 * n)) :
    (bufS n).eval env = p := by
  show env.base 22 + BitVec.ofInt 64 (-((8 * n : Nat) : Int)) = p
  rw [hb, h, off, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

/-- **The push of column `i + 1`.** -/
theorem push_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hQ : Stays R Q) (hi : i < 107)
    (hA : Ft (lz rt S σ0 m0) k R Q g0 (pC i) (i + 1) (i + 2) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ ∃ g', Ft (lz rt S σ0 m0) k R Q g0 (nx i) (i + 2) (i + 2) g' st1) st := by
  have hck := List.all_eq_true.mp ckP i (List.mem_range.mpr hi)
  unfold pushCk at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨⟨-, hfree⟩, hopen⟩, hpush⟩ := hck
  obtain ⟨ok, ck⟩ := bAnd hopen
  -- the place's address, ghost 99
  obtain ⟨g', hB, hg1, hg2⟩ := setGs (f := fun _ ↦ off (g 97) (8 * (i + 1))) hA (by
    show a0.rs.length = 22
    decide +kernel) [99] fun j hj ↦ by
      obtain rfl := List.mem_singleton.mp hj
      refine ⟨by decide, fun p hp ↦ ?_, hfree⟩
      have : a0.rs.all (fun p : Nat × Nat ↦ decide (p.1 ≠ 99)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp this p hp)
  have h99 : g' 99 = off (g 97) (8 * (i + 1)) := hg1 99 (.head _)
  have hg : ∀ j, j ≠ 99 → g' j = g j := fun j hj ↦ hg2 j fun h ↦ hj (List.mem_singleton.mp h)
  have hq : ∀ g, blks 22 (q0 i) g = [(g 99, 8)] := fun g ↦ by
    show List.drop 22 ((a0.rs ++ [(99, 8)]).map fun p : Nat × Nat ↦ (g p.1, p.2)) = _
    rw [List.map_append, List.drop_append_of_le_length (by rw [List.length_map]; decide +kernel),
      List.drop_eq_nil_of_le (by rw [List.length_map]; decide +kernel)]
    rfl
  -- the place open
  have hO : AtO (lz rt S σ0 m0) k 22 [1] (q0 i) (fun _ ↦ bfB R g) (fun _ ↦ Ls g0 Q (i + 1) (i + 2) g) g' st := by
    refine AtO.edge (B := q0 i) (σs := []) (bl' := fun _ ↦ bfB R g) (P' := fun _ ↦ Ls g0 Q (i + 1) (i + 2) g) e.ok hB
      hB.m hB.pc (edgeOk2_of_edgeOkF ok) ck fun σ H ↦ ?_
    show HeldO _ _ (blks 22 (q0 i) g') _ σ _
    rw [hq, h99]
    rw [blks_nil (pC i) rfl] at H
    obtain ⟨p1, p2, p3, p4, p5⟩ := H.box _ fun _ _ _ ↦ rfl
    have hnw : NoWrap (g 97) (8 * (g 98).toNat) := (H.apart.2.2 _ (H.block (.head _))).2.1
    refine H.move .rfl (opIn_of (rest := (lz rt S σ0 m0).r0) (ps := [(0, 8 * (i + 1), 8)]) H.apart H.live
      (fun q hq ↦ ?_) (List.pairwise_singleton _ _) rfl) fun d hd ↦ ⟨p1, ?_, p3, p4, fun j hj ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨_, rfl, by simp only; omega, Nat.succ_pos 7⟩
    · refine hQ _ _ (fun a ⟨b, hb, ha⟩ ↦ hd a ⟨b, .tail _ hb, ha⟩ fun h ↦ ?_) p2
      refine live_apart (l := [(g 97, 8 * (g 98).toNat)]) (l' := R) H.apart H.live ?_ ⟨b, hb, ha⟩
      refine inRegions_one.mpr ?_
      obtain ⟨x, hx, rfl⟩ := range_offset (inRegions_one.mp h)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_base (by omega)
    · refine ProverAsm.Bus.X64.LayoutTables.UsizeAt.move (p5 j hj) fun x hx ↦ ?_
      unfold NoWrap at hnw
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine hd _ ⟨_, .head _, inRange_base (by omega)⟩ fun h ↦ ?_
      have h := inRegions_one.mp h
      rw [NativeRustcX64.Sym.inRange_iff (by
        rw [off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
        omega), off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega),
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at h
      omega
  have h22 : ∀ {A : Cut2} {d : MachineData}, A.rs = (q0 i).rs → (A.envAt k g' d).base 22 = g' 99 := fun {A d} h ↦ by
    refine Env.base_eq (env := A.envAt k g' d) (n := 8) ?_
    show (A.regions g')[22]? = _
    rw [Cut.regions_get, h]
    rfl
  have hbuf : ∀ {A : Cut2} {d : MachineData}, A.rs = (q0 i).rs → (bufS (i + 1)).eval (A.envAt k g' d) = g 97 :=
    fun h ↦ buf_eval (h22 h) h99
  have hrs : rsOk 912 22 (pC i) = true ∧ rsOk 912 22 (q0 i) = true := by
    simp only [edgeCk, Bool.and_eq_true] at ck
    exact ⟨ck.1.1.1.2, ck.1.1.2⟩
  have hw24 : UsizeAt st.data.dmem (off (((q0 i).envAt k g' st.data).base 0) 32) (g 97).toNat := by
    rw [hO.b0 (z := lz rt S σ0 m0) hrs.2, ← hA.b0 (z := lz rt S σ0 m0) hrs.1]
    exact usizeAt_of_bytes fun x hx ↦ by
      have := hA.m.known (sp 24 (.var 97)) (by
        show _ ∈ _ ++ (_ :: _ ++ wsL (i + 1))
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))) x hx
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this
  have hC1 := Drift.AtO.learnReg (AtO.learn hO [sp 24 (bufS (i + 1))] fun w hw ↦ by
    obtain rfl := List.mem_singleton.mp hw
    refine ⟨rfl, ?_⟩
    show UsizeAt _ (off (((q0 i).envAt k g' st.data).base 0) 32) ((bufS (i + 1)).eval _).toNat
    rw [hbuf rfl]
    exact hw24) (r := .rax) (v := bufS (i + 1)) (((hA.m.regs .rax (.var 97) rfl)).trans (hbuf rfl).symm)
  have hC : AtO (lz rt S σ0 m0) k 22 [1] (qC i) (fun _ ↦ bfB R g) (fun _ ↦ Ls g0 Q (i + 1) (i + 2) g) g' st := hC1
  -- the push
  have hs : gOf [(97, bufS (i + 1))] ((qC i).envAt k g' st.data) = g' := by
    funext j
    unfold gOf sv
    by_cases h : j = 97
    · subst h
      exact (hbuf rfl).trans (hg 97 (by decide)).symm
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h]
      rfl
  have hbb : bfB R g' = bfB R g := by unfold bfB; rw [hg 97 (by decide), hg 98 (by decide)]
  refine (one_step (B := nx i) (L' := bfB R g') (Q' := Ls g0 Q (i + 2) (i + 2) g') e.hp e.ok rfl hpush hC
    fun Sy st1 hm hkp σ H ↦ ?_).mono fun st1 h ↦ ⟨g', by rw [hs] at h; exact h⟩
  rw [blks_nil _ (nx_rs i), hbb]
  have hq' : blks 22 (qC i) g' = [(g' 99, 8)] := hq g'
  rw [hq'] at H
  refine H.move .rfl opIn_nil fun d hd ↦ ?_
  obtain ⟨p1, p2, p3, p4, p5⟩ := H.box d fun a ha _ ↦ hd a ha inRegions_nil
  have h97 := hg 97 (by decide)
  refine ⟨fun j h1 h2 h3 h4 ↦ (hg j h4).trans (p1 j h1 h2 h3 h4), p2, by rw [h97]; exact p3,
    by rw [hg 98 (by decide)]; exact p4, fun j hj ↦ ?_⟩
  rw [h97]
  by_cases h : j = i + 1
  · subst h
    have hr : ((qC i).regions g')[22]? = some (g' 99, 8) := by
      rw [Cut.regions_get]
      rfl
    have := leafWord (st := st) (v := .lit (ky (i + 1))) hm (hkp _ (.head _)) hr
    rw [show off (g' 99) 0 = g' 99 from BitVec.add_zero _, h99,
      show ((Sym.lit (ky (i + 1))).eval ((qC i).envAt k g' st.data)).toNat = ky (i + 1) by
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ky_lt _ (by omega))]] at this
    exact usize_agr this (L := bfB R g) (.head _) (by omega) fun a ha ↦ hd a ha inRegions_nil
  · exact p5 j (by omega)

/-- **All the rounds.** -/
theorem filter (e : TailEnv Stp rt S Sc σ0 m0 k) (hres : ReserveAllocSpec rt Sc 8) (hQ : Stays R Q) :
    ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + n = 106 →
      Ft (lz rt S σ0 m0) k R Q g0 (sC i) (i + 1) (i + 1) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', Ft (lz rt S σ0 m0) k R Q g0 eC 108 108 g' st1) ∨ Stp st1) st
  | 0, i, g, st, hn, h => by
    obtain rfl : i = 106 := hn
    refine Eventually.bind (find_step e hres hQ (by decide) h) fun st1 h ↦ h.elim (fun ⟨g1, h1⟩ ↦ ?_) fun h ↦
      .done _ (.inr h)
    exact (push_step e hQ (by decide) h1).mono fun st2 h ↦ .inl h
  | n + 1, i, g, st, hn, h => by
    refine Eventually.bind (find_step e hres hQ (by omega) h) fun st1 h ↦ h.elim (fun ⟨g1, h1⟩ ↦ ?_) fun h ↦
      .done _ (.inr h)
    refine Eventually.bind (push_step e hQ (by omega) h1) fun st2 ⟨g2, h2⟩ ↦
      filter e hres hQ n (i + 1) g2 st2 (by omega) ?_
    rwa [show nx i = sC (i + 1) from ite_eq_left (by omega)] at h2

/-! ## The segment -/

omit [Host] in
/-- The constants `cs` are in the program's file. -/
theorem consts_fixed [Kraken.Labels] {cs : List (Label × Nat)} (hck : cstCk cs = true) :
    ∀ q ∈ cs, 0 < q.2 ∧ (addrOf q.1, q.2) ∈ layoutImage.fixed := fun q hq ↦ by
  have h := List.all_eq_true.mp hck q hq
  split at h
  · rename_i t ht
    unfold tabOf at ht
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    have hm : t ∈ layoutImage.tables := List.mem_of_find?_eq_some ht
    have hn : t.1 = q.1 := by simpa using List.find?_some ht
    have := mem_fixed_table hm
    rw [hn, h2] at this
    exact ⟨h1, this⟩
  · cases h

/-- **The constants** `cs` have their words `ws`, in every state of the function. -/
theorem consts {cs : List (Label × Nat)} {ws : List Write} (e : TailEnv Stp rt S Sc σ0 m0 k)
    (hck : ws.all (cstW cs A) = true) (hA : AtO (lz rt S σ0 m0) k nb [1] A (fun _ ↦ L) (fun _ ↦ Q) g st) :
    AtO (lz rt S σ0 m0) k nb [1] { A with words := A.words ++ ws } (fun _ ↦ L) (fun _ ↦ Q) g st := by
  obtain ⟨-, σ, H⟩ := hA.p
  have hf := H.file e.img (fun a ⟨b, hb, h⟩ ↦ ⟨b, by
    obtain rfl := List.mem_singleton.mp hb
    exact .head _, h⟩) fun _ h ↦ (inRegions_nil h).elim
  refine AtO.learn hA ws fun w hw ↦ ?_
  have h := List.all_eq_true.mp hck w hw
  unfold cstW at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  split at h
  · rename_i q v hq hv
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h, hl⟩ := h
    split at h
    · rename_i t ht
      unfold tabOf at ht
      have hm : t ∈ layoutImage.tables := List.mem_of_find?_eq_some ht
      have hn : t.1 = q.1 := by simpa using List.find?_some ht
      refine ⟨h2, ?_⟩
      rw [hv]
      refine usizeAt_of_bytes fun i hi ↦ ?_
      have hb := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
      obtain ⟨hlt, hb⟩ := List.getElem?_eq_some_iff.mp hb
      have := (hf.table t hm).1 (w.off + i) hlt
      rw [hb, hn] at this
      rw [show (A.envAt k g st.data).base w.r = (Kraken.label! q.1).toBitVec from hA.m.labels _ _ hl, off,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this
    · cases h
  · cases h

/-- **763 to 1047.** -/
theorem segF (e : TailEnv Stp rt S Sc σ0 m0 k) (hmal : MallocSpec rt Sc) (hres : ReserveAllocSpec rt Sc 8) :
    SegF Stp rt S σ0 m0 k := by
  intro kap bl P hk hP g st hA
  -- the constants
  obtain ⟨g0, hk0, hk1, hB⟩ := e.toCs (cs := cs) (ret := 768) (regs := rgS)
    (ws := wsS ++ ProverAsm.Bus.X64.LayoutOf.Body.sgW) hA rfl (consts_fixed ckC) (by decide) rb0
  have hQ : Stays (kapB g0 :: bl) fun d ↦ P g0 d ∧ KapP kap g0 d := fun d d' hd h ↦
    ⟨hP g0 g0 d d' (fun _ _ _ ↦ rfl) (hd.sub fun _ hb ↦ .tail _ hb) h.1, by
      refine ⟨fun i hi ↦ ?_, h.2.2⟩
      exact usize_agr (h.2.1 i hi) (.head _) (by have := h.2.2.1; have := hk.1; omega) hd⟩
  have hb1 : B763 bl g = kapB g0 :: bl := by unfold B763 kapB; rw [hk1 90 (by decide), hk1 91 (by decide)]
  have hB1 : AtO (lz rt S σ0 m0) k 22 [1] a0 (fun _ ↦ kapB g0 :: bl) (fun _ d ↦ P g0 d ∧ KapP kap g0 d) g0 st := by
    have := weak hB (P' := fun _ d ↦ P g0 d ∧ KapP kap g0 d) fun d h ↦
      ⟨hP g g0 d d (fun j h1 h2 ↦ hk0 j (by omega) h2) (fun _ _ ↦ rfl) h.1, by
        unfold KapP
        rw [hk1 90 (by decide), hk1 91 (by decide)]
        exact h.2⟩
    rw [hb1] at this
    exact this
  have h1 : AtO (lz rt S σ0 m0) k 22 [1] a1 _ _ g0 st := consts e ckCw hB1
  -- the buffer with column 0
  refine Eventually.bind (mal_step (B := a2) (C := a3) (j := 97) (sz := 32) e.hp e.ok rfl e.hS e.stop hmal ckM ckN
    (by decide) (by decide) (fun g ↦ blks_nil a3 rfl g) h1) fun st1 h ↦
      h.elim (fun ⟨g1, hg1, _, hal, h2⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  obtain ⟨ok, ck⟩ := bAnd ckO
  have h3 : AtO (lz rt S σ0 m0) k 22 [1] a4 (fun _ ↦ (g1 97, 32) :: kapB g0 :: bl)
      (fun _ d ↦ P g0 d ∧ KapP kap g0 d) g1 st1 := by
    refine AtO.edge (B := a4) (σs := []) (bl' := fun _ ↦ (g1 97, 32) :: kapB g0 :: bl)
      (P' := fun _ d ↦ P g0 d ∧ KapP kap g0 d) e.ok h2 h2.m h2.pc (edgeOk2_of_edgeOkF ok) ck fun σ H ↦ ?_
    show HeldO _ _ [(g1 97, 32)] _ σ _
    rw [blks_nil a3 rfl] at H
    obtain ⟨-, a1, -, -, a2, -⟩ := H.apart.2.2 _ (H.block (.head _))
    refine H.move .rfl ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩ fun d hd ↦ ?_
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨a2, a1, fun a ha ↦ ⟨_, .head _, ha⟩⟩
    · exact hQ _ _ (fun a ⟨b, hb, ha⟩ ↦ hd a ⟨b, .tail _ hb, ha⟩ fun h ↦ live_apart (l := [(g1 97, 32)])
        (l' := kapB g0 :: bl) H.apart H.live h ⟨b, hb, ha⟩) (H.box _ fun _ _ _ ↦ rfl)
  refine Eventually.bind (p := fun st2 ↦ ∃ g2, Ft (lz rt S σ0 m0) k (kapB g0 :: bl) (fun d ↦ P g0 d ∧ KapP kap g0 d) g0
    (sC 0) 1 1 g2 st2) ?_ fun st2 ⟨g2, h4⟩ ↦ ?_
  · have hb22 : (a4.envAt k g1 st1.data).base 22 = g1 97 := Env.base_eq (env := a4.envAt k g1 st1.data) (n := 32) rfl
    have hs : ∀ j, j ≠ 98 → gOf [(97, .ptr 22 0), (98, .lit 4)] (a4.envAt k g1 st1.data) j = g1 j := fun j hj ↦ by
      unfold gOf sv
      by_cases h : j = 97
      · subst h
        show (a4.envAt k g1 st1.data).base 22 + BitVec.ofInt 64 0 = _
        rw [hb22]
        exact BitVec.add_zero _
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h, List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
        rfl
    have h98 : gOf [(97, .ptr 22 0), (98, .lit 4)] (a4.envAt k g1 st1.data) 98 = 4 := rfl
    refine (one_step (B := sC 0)
      (L' := bfB (kapB g0 :: bl) (gOf [(97, .ptr 22 0), (98, .lit 4)] (a4.envAt k g1 st1.data)))
      (Q' := Ls g0 (fun d ↦ P g0 d ∧ KapP kap g0 d) 1 1 (gOf [(97, .ptr 22 0), (98, .lit 4)] (a4.envAt k g1 st1.data)))
        e.hp e.ok rfl ckS h3 fun Sy st2 hm hkp σ H ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
    rw [blks_nil (sC 0) rfl]
    have hbb : bfB (kapB g0 :: bl) (gOf [(97, .ptr 22 0), (98, .lit 4)] (a4.envAt k g1 st1.data)) =
        (g1 97, 32) :: kapB g0 :: bl := by
      unfold bfB
      rw [h98, hs 97 (by decide)]
      rfl
    rw [hbb]
    refine H.move .rfl opIn_nil fun d hd ↦ ?_
    refine ⟨fun j h1 h2 h3 h4 ↦ (hs j h3).trans (hg1 j h2), H.box d fun a ha _ ↦ hd a ha inRegions_nil, ?_, ?_,
      fun j hj ↦ ?_⟩
    · rw [hs 97 (by decide)]
      exact hal
    · rw [h98]
      decide
    · obtain rfl : j = 0 := by omega
      rw [hs 97 (by decide)]
      have hr : (a4.regions g1)[22]? = some (g1 97, 32) := rfl
      exact usize_agr (leafWord (st := st1) (v := .lit 0) hm (hkp _ (.head _)) hr) (L := (g1 97, 32) :: kapB g0 :: bl)
        (.head _) (by decide) fun a ha ↦ hd a ha inRegions_nil
  refine Eventually.bind (filter e hres hQ 106 0 g2 st2 rfl h4) fun st3 h ↦ h.elim (fun ⟨g3, h5⟩ ↦ ?_) fun h ↦
    .done _ (.inr h)
  -- the sizes
  obtain ⟨g4, hk4, hk5, h6⟩ := e.toCs (cs := []) (ret := 1032) (regs := rgE) (ws := wsE) h5 (blks_nil eC rfl g3)
    (fun _ h ↦ nomatch h) (by decide) rbE
  have h6 : AtO (lz rt S σ0 m0) k 8 [1] b0 (fun _ ↦ bfB (kapB g0 :: bl) g3)
      (fun _ ↦ Ls g0 (fun d ↦ P g0 d ∧ KapP kap g0 d) 108 108 g3) g4 st3 := h6
  obtain ⟨g5, h7, hv, hv'⟩ := setGs (f := fun j ↦ BitVec.ofNat 64 (kap.getD (j - 400) 0)) h6 (by decide +kernel)
    ((List.range 210).map (400 + ·)) fun j hj ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
      refine ⟨by omega, fun p hp h ↦ ?_, List.all_eq_true.mp ckGb c hc⟩
      have : b0.rs.all (fun p : Nat × Nat ↦ decide (p.1 < 400)) = true := by decide +kernel
      have := of_decide_eq_true (List.all_eq_true.mp this p hp)
      omega
  refine Eventually.bind (mal_step (B := b1) (C := b2) (j := 92) (sz := 864) e.hp e.ok rfl e.hS e.stop hmal ckMb ckNb
    (by decide) (by decide) (fun g ↦ rfl) h7) fun st4 h ↦
      h.elim (fun ⟨g6, hg6, _, hal6, h8⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  obtain ⟨-, σ8, H8⟩ := h8.p
  obtain ⟨p1, ⟨p2, p2'⟩, p3, p4, p5⟩ := H8.box _ fun _ _ _ ↦ rfl
  have hge : ∀ j, 40 ≤ j → j < 400 → j ≠ 92 → g6 j = g3 j := fun j h1 h2 h3 ↦ by
    rw [hg6 j h3, hv' j fun h ↦ by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp h
      omega]
    by_cases h : j < 90
    · exact hk4 j h1 h
    · exact hk5 j (by omega)
  have h97 := hge 97 (by decide) (by decide) (by decide)
  have h98 := hge 98 (by decide) (by decide) (by decide)
  have h90 : g6 90 = g0 90 := (hge 90 (by decide) (by decide) (by decide)).trans
    (p1 90 (by decide) (by decide) (by decide) (by decide))
  have h91 : g6 91 = g0 91 := (hge 91 (by decide) (by decide) (by decide)).trans
    (p1 91 (by decide) (by decide) (by decide) (by decide))
  have hvk : ∀ c < 210, (g6 (400 + c)).toNat = kap.getD c 0 := fun c hc ↦ by
    rw [hg6 _ (by omega), hv _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩), Nat.add_sub_cancel_left,
      BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt ?_
    have h1 := hk.1
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Nat.lt_of_le_of_lt (hk.2 _ (List.getElem_mem _)) (by decide)
  have hL : (g6 92, 864) :: bfB (kapB g0 :: bl) g3 = (g6 92, 864) :: (g6 97, 8 * (g6 98).toNat) :: kapB g6 :: bl := by
    unfold bfB kapB
    rw [h97, h98, h90, h91]
  rw [hL] at h8
  have h108 : 108 ≤ (g6 98).toNat := by rw [h98]; exact p4
  have h210 : 210 ≤ (g6 91).toNat := by rw [h91]; exact p2'.2.1
  -- the columns, the sizes and the new block are open
  obtain ⟨ok, ck⟩ := bAnd ckOb
  have h9 : AtO (lz rt S σ0 m0) k 8 [1] b3 (fun _ ↦ (g6 92, 864) :: (g6 97, 8 * (g6 98).toNat) :: kapB g6 :: bl)
      (fun _ ↦ P g0) g6 st4 := by
    refine AtO.edge (B := b3) (σs := []) (bl' := fun _ ↦ (g6 92, 864) :: (g6 97, 8 * (g6 98).toNat) :: kapB g6 :: bl)
      (P' := fun _ ↦ P g0) e.ok h8 h8.m h8.pc (edgeOk2_of_edgeOkF ok) ck fun σ H ↦ ?_
    show HeldO _ _ [(g6 97, 864), (g6 90, 1680), (g6 92, 864)] _ σ _
    have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
    refine H.move .rfl (opIn_of (rest := (lz rt S σ0 m0).r0) (ps := [(1, 0, 864), (2, 0, 1680), (0, 0, 864)]) H.apart
      H.live (fun q hq ↦ ?_) (by decide) ?_) fun d hd ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, rfl, by simp only; omega, by decide⟩
      · exact ⟨_, rfl, by show 0 + 1680 ≤ 8 * _; omega, by decide⟩
      · exact ⟨_, rfl, Nat.le_refl _, by decide⟩
    · show _ = [(off (g6 97) 0, 864), (off (g6 90) 0, 1680), (off (g6 92) 0, 864)]
      rw [hz, hz, hz]
    · refine hP g0 g0 _ _ (fun _ _ _ ↦ rfl) (fun a ⟨b, hb, ha⟩ ↦
        hd a ⟨b, .tail _ (.tail _ (.tail _ hb)), ha⟩ fun h ↦ ?_) p2
      refine live_apart (l := [(g6 92, 864), (g6 97, 8 * (g6 98).toNat), kapB g6]) (l' := bl) H.apart H.live ?_
        ⟨b, hb, ha⟩
      obtain ⟨q, hq, hqa⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, .tail _ (.head _), Nat.lt_of_lt_of_le hqa (by simp only; omega)⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), Nat.lt_of_lt_of_le hqa (by show 1680 ≤ 8 * _; omega)⟩
      · exact ⟨_, .head _, hqa⟩
  have r8 : ∀ d, (b3.envAt k g6 d).base 8 = g6 97 := fun d ↦ Env.base_eq (env := b3.envAt k g6 d) (n := 864) rfl
  have r9 : ∀ d, (b3.envAt k g6 d).base 9 = g6 90 := fun d ↦ Env.base_eq (env := b3.envAt k g6 d) (n := 1680) rfl
  have h10 : AtO (lz rt S σ0 m0) k 8 [1] b4 (fun _ ↦ (g6 92, 864) :: (g6 97, 8 * (g6 98).toNat) :: kapB g6 :: bl)
      (fun _ ↦ P g0) g6 st4 := AtO.learn h9 (sp 8 (.ptr 9 0) :: (idW ++ kpW)) fun w hw ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨rfl, ?_⟩
      show UsizeAt _ (off ((b3.envAt k g6 st4.data).base 0) 16) ((b3.envAt k g6 st4.data).base 9 +
        BitVec.ofInt 64 0).toNat
      rw [r9, show g6 90 + BitVec.ofInt 64 0 = g6 90 from BitVec.add_zero _]
      refine usizeAt_of_bytes fun x hx ↦ ?_
      have := h8.m.known (sp 8 (.var 90)) (List.contains_iff_mem.mp ckK8) x hx
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this
    rcases List.mem_append.mp hw with hw | hw <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw <;>
      have hi := List.mem_range.mp hi <;> refine ⟨rfl, ?_⟩
    · show UsizeAt _ (off ((b3.envAt k g6 st4.data).base 8) (8 * i)) (BitVec.ofNat 64 (ky i)).toNat
      rw [r8, h97, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ky_lt i hi)]
      exact p5 i hi
    · show UsizeAt _ (off ((b3.envAt k g6 st4.data).base 9) (8 * i)) (g6 (400 + i)).toNat
      have h1 := hk.1
      have := p2'.1 i (by omega)
      rw [r9, h90, hvk i hi, List.getD_eq_getElem _ _ (by omega)]
      exact this
  have hs : gOf (shut [(97, 8), (90, 9), (92, 10)]) (b4.envAt k g6 st4.data) = g6 := gOf_shut ckZb
  refine (one_step (B := c1047) (L' := B1047 bl g6) (Q' := P1047 P kap g6) e.hp e.ok rfl ckWb h10
    fun Sy st5 hm hkp σ H ↦ ?_).mono fun st5 h ↦ .inl ⟨g6, ?_⟩
  swap
  · rw [hs] at h
    obtain ⟨hw5, σ5, H5⟩ := h.p
    exact ⟨h.pc, h.fixed, h.wf, h.m, h.kept, h.frame, h.outer, h.born, hw5, σ5, H5⟩
  rw [hs]
  have hpm : (B1047 bl g6).Perm ((g6 92, 864) :: (g6 97, 8 * (g6 98).toNat) :: kapB g6 :: bl) :=
    List.Perm.swap _ _ _
  refine H.move hpm opIn_nil fun d hd ↦ ?_
  have hd : Agr (B1047 bl g6) st5.data.dmem d := fun a ha ↦ hd a ha inRegions_nil
  have q1 := H.box d fun a ha _ ↦ hd a ((inRegions_perm hpm).mpr ha)
  have m8 : (g6 97, 8 * (g6 98).toNat) ∈ B1047 bl g6 := .head _
  have m9 : (g6 90, 8 * (g6 91).toNat) ∈ B1047 bl g6 := .tail _ (.tail _ (.head _))
  have m10 : (g6 92, 864) ∈ B1047 bl g6 := .tail _ (.head _)
  have w8 : ∀ i < 108, UsizeAt d (off (g6 97) (8 * i)) (ky i) := fun i hi ↦ by
    have := leafWord (st := st4) (b := g6 97) (n := 864) (v := .lit (ky i)) hm (hkp _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))) rfl
    rw [show ((Sym.lit (ky i)).eval (b4.envAt k g6 st4.data)).toNat = ky i by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ky_lt i hi)]] at this
    exact usize_agr this m8 (by omega) hd
  have w9 : ∀ c < 210, UsizeAt d (off (g6 90) (8 * c)) (kap.getD c 0) := fun c hc ↦ by
    have := leafWord (st := st4) (b := g6 90) (n := 1680) (v := .var (400 + c)) hm (hkp _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))) rfl
    rw [show ((Sym.var (400 + c)).eval (b4.envAt k g6 st4.data)).toNat = _ from hvk c hc] at this
    exact usize_agr this m9 (by omega) hd
  have w10 : ∀ i < 108, UsizeAt d (off (g6 92) (8 * i)) (kap.getD (ky i) 0) := fun i hi ↦ by
    have := leafWord (st := st4) (b := g6 92) (n := 864) (v := .var (400 + ky i)) hm (hkp _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))) rfl
    have hky : ky i < 210 := by unfold ky; split <;> [skip; split] <;> omega
    rw [show ((Sym.var (400 + ky i)).eval (b4.envAt k g6 st4.data)).toNat = _ from hvk _ hky] at this
    exact usize_agr this m10 (by omega) hd
  have hlen : (stackedBlocksRs 210).length = 108 := by decide +kernel
  have hget : ∀ i (h : i < (stackedBlocksRs 210).length), (stackedBlocksRs 210)[i] = ky i := fun i h ↦ by
    have := of_decide_eq_true (List.all_eq_true.mp ky_eq i (List.mem_range.mpr (by omega)))
    rwa [List.getD_eq_getElem _ _ h] at this
  refine ⟨hP g0 g6 d d (fun j h1 h2 ↦ (hge j (by omega) (by omega) (by omega)).trans
    (p1 j (by omega) (by omega) (by omega) (by omega))) (fun _ _ ↦ rfl) q1, ⟨fun c hc ↦ ?_, h210, ?_⟩,
      fun i hi ↦ ?_, ?_, h108, fun i hi ↦ ?_, hal6⟩
  · have h1 := hk.1
    have := w9 c (by omega)
    rwa [List.getD_eq_getElem _ _ hc] at this
  · rw [h90]
    exact p2'.2.2
  · rw [hget i hi]
    exact w8 i (by omega)
  · rw [h97]
    exact p3
  · unfold szOf at hi ⊢
    rw [List.length_map] at hi
    rw [List.getElem_map, hget i hi]
    exact w10 i (by omega)

end

#guard_axioms segF

end ProverAsm.Bus.X64.LayoutOf.Tail.Filter
