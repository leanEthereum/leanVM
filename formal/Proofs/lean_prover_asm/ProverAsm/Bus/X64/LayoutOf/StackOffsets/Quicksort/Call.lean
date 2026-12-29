module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Exit
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Call

/-!
# `quicksort`: its calls

A callee is entered at the frame's base, 128 bytes below the entry's RSP, with `S'` bytes of stack:
its stack is below the frame (`callee_scratch`), its runtime precondition holds (`callee_rtPre`), and
a range of `v`, the scratch or a region the function only reads is off its stack (`sub_ok`).
`call_at` takes a call leaf from a cut with no born region, whose callee writes only `v` and the
scratch (`G`), to the cut after the call. All are `ScratchSort`'s for the 128-byte frame.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

export ScratchSort (Within RangeOk)

/-- The ranges of the precondition: `v`, the scratch, the regions the function only reads. -/
def rsAll (sizes xs : List Nat) (sp e c : BitVec 64) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) ::
    (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9))

section
variable [Host] {rt : Runtime} {S S' L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The precondition's ranges: each off the stack, none of whose bytes the runtime's; pairwise
apart. -/
theorem rsAll_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    (∀ x ∈ rsAll sizes xs sp e c m0, RangeOk σ S m0 x) ∧
      (rsAll sizes xs sp e c m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 :=
  (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A callee's stack, entered at the frame's base with `S'` bytes, is the function's, below its
frame. -/
theorem callee_stack (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {a : BitVec 64}
    (ha : scratchRet d S' a) : scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 120 := by
  have := ScratchSort.callee_stack (pre_base hpre) hS' hd ha
  exact ⟨this.1, by omega⟩

/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {a : BitVec 64}
    (ha : scratch d S' a) :
    Out σ S m0 a ∧ a.toNat < (rspOf m0).toNat - 128 ∧ scratchRet m0 S a := by
  have := ScratchSort.callee_scratch (pre_base hpre) hS' hd ha
  exact ⟨this.1, by omega, this.2.2⟩

/-- **A callee's runtime precondition**, entered at the frame's base. -/
theorem callee_rtPre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) : RtPre rt S' σ d :=
  ScratchSort.callee_rtPre (pre_base hpre) hS' hd hk hkeep hinv

/-- **A callee's regions**: ranges off the entry's stack are off the callee's. -/
theorem callee_regions (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ x ∈ rs, RangeOk σ S m0 x) (hpw : rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) :
    Regions σ d S' rs :=
  ScratchSort.callee_regions (pre_base hpre) hS' hd hrs hpw

export ScratchSort (ww_of_callOk2 gC_nil)

/-- **A call leaf** to the cut after the call (`ScratchSort.call_at`). -/
theorem call_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hS' : S' + 128 ≤ S) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty)
    (hbd : B.bounds = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A B p Sy (writable A) clim [] = true)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → VS m0 a)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      G (b + BitVec.ofNat 64 i) → InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    (hQc : ∀ d2, Qc st1.data d2 → RtPost rt S' σ σ G st1.data d2 ∧ d2.df = false)
    (hreg : RegsOk σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ d2 : MachineData, Keeps σ S m0 d2.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) d2) =
        (B.envAt k (gOf σ' (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ' : ∀ d2, Qc st1.data d2 → Keeps σ S m0 d2.dmem →
      SameOutside st1.data.dmem d2.dmem
        (fun a => σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) →
      Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ Stp st2) st1 :=
  ScratchSort.call_at (pre_base hpre) hS hS' hA hcA hcB hdB hbd hm hrsp hpc hspec hPc hi hok hG hcl hclv
    hQc hreg hba hal hQ'

/-! ## The callees' preconditions -/

omit [Host] in
/-- A word of a `keySort` of a window of `xs` is a word of `xs`. -/
theorem mem_keySort_window {ys : List Nat} {o m x : Nat}
    (h : x ∈ keySort sizes ((ys.drop o).take m)) : x ∈ ys :=
  List.mem_of_mem_drop (List.mem_of_mem_take ((keySort_perm sizes _).mem_iff.mp h))

/-- **`sort4_stable`'s precondition** on the four words of `xs` from the `o`th, its output at the
scratch's word `j`. -/
theorem sort4_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hinv : rt.Inv σ d.dmem) (hdf : d.df = false) (hkeep : Keeps σ S m0 d.dmem)
    (hv : UsizesAt d.dmem (reg m0 .rdi) xs) {o j : Nat} (ho : o + 4 ≤ xs.length)
    (hj : j + 4 ≤ (reg m0 .rcx).toNat)
    (hrdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * o))
    (hrsi : reg d .rsi = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hrdx : reg d .rdx = sp)
    (hrcx : reg d .rcx = BitVec.ofNat 64 sizes.length) :
    Sort4Pre rt S' σ sizes ((xs.drop o).take 4) d := by
  obtain ⟨-, -, -, hlt, -, hms, -⟩ := pre_parts hpre
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hvs : RangeOk σ S m0 (reg m0 .rdi, 8 * xs.length) := hall _ (by simp [rsAll])
  have hss : RangeOk σ S m0 (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) := hall _ (by simp [rsAll])
  have hsp : RangeOk σ S m0 (sp, 8 * sizes.length) := hall _ (by simp [rsAll, rsMine])
  have hnwv := hvs.1.1
  have hnws := hss.1.1
  unfold NoWrap at hnwv hnws
  simp only at hnwv hnws
  have wv : Within (reg m0 .rdi + BitVec.ofNat 64 (8 * o), 32) (reg m0 .rdi, 8 * xs.length) := by
    unfold Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have ws : Within (reg m0 .rdx + BitVec.ofNat 64 (8 * j), 32)
      (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) := by
    unfold Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have wsp : Within (sp, 8 * sizes.length) (sp, 8 * sizes.length) := ⟨le_rfl, le_rfl⟩
  have ap_vs : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hpw (a' := (reg m0 .rdx, _)) (by simp)
  have ap_vsp : Apart (reg m0 .rdi) (8 * xs.length) sp (8 * sizes.length) :=
    List.rel_of_pairwise_cons hpw (a' := (sp, _)) (by simp [rsMine])
  have ap_ssp : Apart (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) sp (8 * sizes.length) :=
    List.rel_of_pairwise_cons (List.pairwise_cons.mp hpw).2 (a' := (sp, _)) (by simp [rsMine])
  refine ⟨callee_rtPre hpre hS' hd hk hkeep hinv, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, hdf⟩
  · rw [hrdi]; exact UsizesAt.window hv (by decide) ho
  · rw [hrsi]
    intro i hi
    have := hk.getRt (VS.ok hpre (Or.inr (inRange_lt (show 8 * j + i < 8 * (reg m0 .rcx).toNat by omega)))).1
      (hms (8 * j + i) (by omega))
    rwa [addr_add]
  · rw [hrdx]; exact sizes_of hpre hkeep
  · rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsp.1.1; unfold NoWrap at this; omega)]
  · exact fun x hx => hlt x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · rw [hrdi, hrsi, hrdx]
    refine callee_regions hpre hS' hd (fun x hx => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hss.sub ws
      · exact hvs.sub wv
      · exact hsp
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨ws.apart wv (by unfold Apart at ap_vs ⊢; simp only at ap_vs ⊢; omega),
        ws.apart wsp ap_ssp⟩,
        wv.apart wsp ap_vsp⟩

/-- A range of `v` or of the scratch. -/
abbrev InVS (m0 : MachineData) (xs : List Nat) (x : BitVec 64 × Nat) : Prop := ScratchSort.InVS m0 xs x

/-- A range of `v` or of the scratch: off the stack, not the runtime's, apart from `sizes` and the
captured pointer and length, data memory at the entry. -/
theorem InVS.ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {x : BitVec 64 × Nat}
    (h : InVS m0 xs x) :
    RangeOk σ S m0 x ∧ Apart x.1 x.2 sp (8 * sizes.length) ∧ Apart x.1 x.2 c 16 ∧
      Mapped m0.dmem x.1 x.2 := by
  obtain ⟨h1, h2, h3⟩ := ScratchSort.InVS.ok (pre_base hpre) h
  exact ⟨h1, h2 (sp, _) (by simp [rsMine]), h2 (c, _) (by simp [rsMine]), h3⟩

/-- **`bidirectional_merge`'s precondition**: the runs `l` and `r` at RDI, the destination at RDX,
both ranges of `v` or the scratch and apart. -/
theorem merge_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS' : S' + 128 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hinv : rt.Inv σ d.dmem) (hdf : d.df = false) (hkeep : Keeps σ S m0 d.dmem) {l r : List Nat}
    (hsrc : UsizesAt d.dmem (reg d .rdi) (l ++ r)) (hrsi : (reg d .rsi).toNat = (l ++ r).length)
    (hl : l.length = (l ++ r).length / 2) (h2 : 2 ≤ (l ++ r).length) (hls : l.Pairwise (KeyLe sizes))
    (hrs : r.Pairwise (KeyLe sizes)) (hnd : (l ++ r).Nodup) (hlt : ∀ x ∈ l ++ r, x < sizes.length)
    (hrcx : reg d .rcx = c) (hs : InVS m0 xs (reg d .rdi, 8 * (l ++ r).length))
    (hds : InVS m0 xs (reg d .rdx, 8 * (l ++ r).length))
    (hap : Apart (reg d .rdx) (8 * (l ++ r).length) (reg d .rdi) (8 * (l ++ r).length)) :
    MergePre rt S' σ sizes l r sp d := by
  obtain ⟨hs1, hs2, hs3, -⟩ := hs.ok hpre
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hds.ok hpre
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hsp : RangeOk σ S m0 (sp, 8 * sizes.length) := hall _ (by simp [rsAll, rsMine])
  have hc : RangeOk σ S m0 (c, 16) := hall _ (by simp [rsAll, rsMine])
  have hspc : Apart sp (8 * sizes.length) c 16 := by
    have := List.rel_of_pairwise_cons
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2 (a' := (c, 16)) (by simp)
    exact this
  refine ⟨callee_rtPre hpre hS' hd hk hkeep hinv, hsrc, hrsi, hl, h2, hls, hrs, hnd, hlt,
    fun i hi => hk.getRt (hd1.2.1 i hi) (hd4 i hi), by rw [hrcx]; exact (clos_of hpre hkeep).2, ?_, hdf⟩
  rw [hrcx]
  refine callee_regions hpre hS' hd (fun x hx => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hd1
    · exact hs1
    · exact hsp
    · exact hc
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨hap, hd2, hd3⟩, ⟨hs2, hs3⟩, hspc⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
