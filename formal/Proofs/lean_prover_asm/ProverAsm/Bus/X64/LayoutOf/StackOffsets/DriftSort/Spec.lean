module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Run
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.MergeUp

/-!
# `drift::sort`'s contract

The loop, by its cuts: a run's creation from `hd` (`run_made`) reaches its depth `dp`, then the push
`ps` or the merge loop's head `mh`. From `mh` each merge (`m51_run`) returns to `mh` with the stack
one shorter, or to `ps` (`mh_loop`, by induction on the stack's length). Each push past the scan's
end goes back to `hd` or `mh` with the scan (ghost 23) further on (`ps_loop`, by induction on the
words past the scan), until the return `x` (`x_step`).

`drift_spec`: the contract (`DriftSortS`), given `quicksort`'s on at most `32` words (the eager
runs), in the lazy mode `quicksort`'s for limits at most `126`, and `memcpy`'s (the merges).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Model.Sort
open ProverAsm.Commit.X64 (sub_toNat)
open ScratchSort (Hv FrameByte VS)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- Where a run of `drift::sort` ends: its return with `DriftSortPost`, or `Stp`. -/
def Done' [Kraken.Labels] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DriftSortPost rt S σ sizes xs m0 st.data) ∨
    Stp st

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From `x` to the return**: `DriftSortPost`. -/
theorem x_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done' Stp rt S σ sizes xs m0) st := by
  have hb := pre_base hpre
  obtain ⟨hdf, hinv, hreg, -, hv⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hn : (reg m0 .rsi).toNat = xs.length := hpre.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) okXR
  have hw : writesWithin wX.S0 [] = true := by
    have := okXR; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hso := hm.sameOutside_within hA.wf hw
  have hnone : ∀ a, ¬InLim (x.envAt k g st.data) [] a := fun a ⟨q, hq, _⟩ => by cases hq
  have hsc : ∀ {a : BitVec 64}, FrameByte 816 m0 a → scratch m0 S a := fun {a} ha => by
    unfold scratch
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    have := ha.1; have := ha.2; omega
  obtain ⟨hR, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨e1, e2, ⟨LibcWitness.rtPost_frame_rt hpre.1 e3.regs (hA.kept.trans (hm.kept_ro hA.wf))
    (rt.inv_frame σ _ _ hinv fun a _ => hso a (hnone a)) (e4.mono fun a h => ?_) fun l hl i hi h =>
      h.elim (fun h => (hR _ (List.mem_cons_self ..)).2.2 l hl i hi h)
        fun h => (hR _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2 l hl i hi h,
    StackOffsets.UsizesAt.of_eq hv fun i _ => hso _ (hnone _), (Coarsen.df_leaf hm).trans hdf⟩⟩
  have hG : ∀ {a}, VS m0 a → InRange (reg m0 .rdi) (8 * xs.length) a ∨
      InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) a := fun {a} h => by rwa [VS, hn] at h
  rcases h with h | h | h | h
  · rw [List.append_nil] at h
    obtain ⟨q, hq, rest⟩ := h
    obtain rfl := frameCut_x.2 q hq
    exact .inr (.inl (hsc (ScratchSort.dirty_frame hA frameCut_x ⟨_, List.mem_singleton_self _, rest⟩)))
  · exact .inr (.inr (.inl (hG h)))
  · rcases h with h | h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
      omega
    · exact .inr (.inr (.inl (hG h)))
  · exact .inr (.inr (.inr h))

/-- **The merge loop runs to the push**: by induction on the stack's length, each merge one
shorter; the scan kept. -/
theorem mh_loop (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq : Nat} (hSq : Sq + 816 ≤ S) (hqs : eager = false → QuicksortS Stp rt Sq 126) (hcpy : MemcpySpec (S - 816)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, (g 26).toNat = n →
      At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
          g' 23 = g 23) ∨ Stp st) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    obtain ⟨-, -, -, -, -, -, -, W, N, R, rs, ds, hl, -, -, -, h26, -, h2⟩ := hA.p
    have h1 : 1 ≤ (g 26).toNat := by have := hl.2.2.2.2.1.1; omega
    -- Back at `mh` with the stack's length the top's index.
    have back : ∀ {g1 g' : Nat → BitVec 64} {s : MachineState}, g1 23 = g 23 →
        g1 50 = BinOp.apply .sub .W64 (g 26) (BitVec.ofNat 64 1) →
        At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' s
            (rtRel σ.own) → ToMh g1 g' →
        Eventually (step1 Host.exe) (fun st =>
          (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
            g' 23 = g 23) ∨ Stp st) s := fun e1 e50 h ⟨e2, e3⟩ =>
      (ih _ (by rw [e3, e50, sub_toNat (by simp; omega)]; simp; omega) rfl h).mono fun _ h' =>
        h'.imp (fun ⟨g'', h'', e⟩ => ⟨g'', h'', e.trans (e2.trans e1)⟩) id
    refine Eventually.bind (mh_step hp hS hpre hA) fun s h => ?_
    rcases h with ⟨g1, h, e1⟩ | ⟨g1, h, e1, e50⟩
    · exact .done _ (.inl ⟨g1, h, e1⟩)
    refine Eventually.bind (mh2_step hp hS hpre h) fun s h => ?_
    rcases h with ⟨g2, h, e2⟩ | ⟨g2, h, e2⟩ | ⟨g2, h, e2⟩
    · refine Eventually.bind (m51_run hp hS hpre hSq hqs hcpy h) fun s h => ?_
      rcases h with ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩ | h
      · exact back e1 e50 h (e3.keep e2)
      · exact .done _ (.inl ⟨g3, h, e3.trans (e2.1.trans e1)⟩)
      · exact .done _ (.inr h)
    · exact back e1 e50 h e2
    · exact .done _ (.inl ⟨g2, h, e2.trans e1⟩)

/-- **From the push to the return**: by induction on the words past the scan, each push past its
end moving it on. -/
theorem ps_loop (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq Lq : Nat} (hSq : Sq + 816 ≤ S) (hqs32 : QuicksortLeS Stp rt Sq Lq 32)
    (hqs : eager = false → QuicksortS Stp rt Sq 126) (hcpy : MemcpySpec (S - 816)) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, xs.length - (g 23).toNat = n →
      At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (Done' Stp rt S σ sizes xs m0) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    -- A push with the scan at `w`, past `g`'s.
    have hps : ∀ {g' : Nat → BitVec 64} {s : MachineState}, (g 23).toNat < (g' 23).toNat →
        (g' 23).toNat ≤ xs.length →
        At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' s (rtRel σ.own) →
        Eventually (step1 Host.exe) (Done' Stp rt S σ sizes xs m0) s :=
      fun h1 h2 h => ih _ (by omega) rfl h
    -- The merge loop, then such a push.
    have hmh : ∀ {g' : Nat → BitVec 64} {s : MachineState}, (g 23).toNat < (g' 23).toNat →
        (g' 23).toNat ≤ xs.length →
        At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' s (rtRel σ.own) →
        Eventually (step1 Host.exe) (Done' Stp rt S σ sizes xs m0) s := fun h1 h2 h =>
      Eventually.bind (mh_loop hp hS hpre hSq hqs hcpy _ rfl h) fun _ h => h.elim
        (fun ⟨g'', h, e⟩ => hps (by rw [e]; exact h1) (by rw [e]; exact h2) h) fun h => .done _ (.inr h)
    refine Eventually.bind (ps_step hp hS hpre hSq hqs hA) fun s h => ?_
    rcases h with ⟨g1, h, h1, h2⟩ | ⟨g1, h, h1, h2⟩ | ⟨g1, h, h1, h2⟩ | ⟨g1, h⟩ | h
    · refine Eventually.bind (run_made hp hS hpre hSq hqs32 h) fun s h => ?_
      rcases h with ⟨g2, h, e2⟩ | h
      · refine Eventually.bind (dp_step hp hS hpre h) fun s h => ?_
        rcases h with ⟨g3, h, e3⟩ | ⟨g3, h, e3⟩
        · exact hps (by rw [e3, e2]; exact h1) (by rw [e3, e2]; exact h2) h
        · exact hmh (by rw [e3, e2]; exact h1) (by rw [e3, e2]; exact h2) h
      · exact .done _ (.inr h)
    · exact hmh h1 h2 h
    · exact hps h1 h2 h
    · exact x_step hp hS hpre h
    · exact .done _ (.inr h)

/-- **`drift::sort`'s contract**, given `quicksort`'s on at most `32` words, in the lazy mode
`quicksort`'s for limits at most `126`, and `memcpy`'s, each with the stack below the frame. -/
theorem drift_spec (hp : Placed code k) {Sq Lq : Nat} (hS : 816 ≤ S) (hSq : Sq + 816 ≤ S)
    (hqs32 : QuicksortLeS Stp rt Sq Lq 32) (hqs : eager = false → QuicksortS Stp rt Sq 126)
    (hcpy : MemcpySpec (S - 816)) : DriftSortS Stp rt S eager := by
  intro σ sizes xs c sp m0 hpre
  have hl : Kraken.label! driftLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hS hpre) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c0_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c1_step hp hS hpre hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (run_made hp hS hpre hSq hqs32 hA) fun s h => ?_
  rcases h with ⟨_, h, -⟩ | h
  · refine Eventually.bind (dp_step hp hS hpre h) fun s h => ?_
    rcases h with ⟨_, h, -⟩ | ⟨_, h, -⟩
    · exact ps_loop hp hS hpre hSq hqs32 hqs hcpy _ rfl h
    · exact Eventually.bind (mh_loop hp hS hpre hSq hqs hcpy _ rfl h) fun _ h => h.elim
        (fun ⟨_, h, _⟩ => ps_loop hp hS hpre hSq hqs32 hqs hcpy _ rfl h) fun h => .done _ (.inr h)
  · exact .done _ (.inr h)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
