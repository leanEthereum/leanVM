module

public import ProverAsm.Contract.Commit.MleEvalPar
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Bytes

/-!
# `mle_eval_par`'s jump to `mle_eval`

On a table of `2^|point|` words below `PAR_THRESHOLD`, `mle_eval_par` pushes its six callee-saved registers,
reserves its frame, compares the table's length with `1 << |point|` and `PAR_THRESHOLD`, then restores RSI and RDX,
releases the frame, pops the six registers and jumps to `mle_eval` (pinned assembly, `mle_eval_par`'s entry block).
At the jump RDI, RSI, RDX, RCX, R8, RSP and the direction flag are as at the entry, and memory differs from the
entry's only in the stack below RSP, where the pushes wrote. `mleEvalPre_of_par`: `MleEvalParPre` at the entry
gives `MleEvalPre` at the jump. Its `point.length ≤ 63` is `MleEvalParPre`'s own.
-/

namespace ProverAsm.Contract.Commit.MleEvalPar

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (poolMem_congr once_congr threadOf_congr)

@[expose] public section

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

theorem inRange_of_lt {b : BitVec 64} {n i : Nat} (h : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem length_flatMap_K : ∀ xs : List K, (xs.flatMap K.toBytes).length = 8 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_K xs, K.toBytes,
      NativeRustc.length_wordBytes, List.length_cons]
    omega

theorem length_flatMap_E : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_E xs, List.length_cons]
    simp only [E.toBytes, K.toBytes, List.length_append, NativeRustc.length_wordBytes]
    omega

theorem vtableRegions_dispatch_append (vs ws : List (Label × Label)) [Kraken.Labels] :
    vtableRegions (dispatchVtables (vs ++ ws)) =
      vtableRegions (dispatchVtables vs) ++ vtableRegions (dispatchVtables ws) := by
  simp only [vtableRegions, dispatchVtables, List.map_append]

variable [Kraken.Labels]

/-- **`MleEvalParPre` at `mle_eval_par`'s entry gives `MleEvalPre` at its jump to `mle_eval`**: in a state `m'` whose
argument registers, RSP and direction flag are the entry `m`'s, whose memory keeps `m`'s mapped bytes and is `m`'s
outside the `S` bytes of stack below RSP. -/
theorem mleEvalPre_of_par {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {table : List K} {point : List E} {m m' : MachineData}
    (h : MleEvalParPre rt S σ T pool wp cell sc table point m)
    (hrsp : rspOf m' = rspOf m) (hrdi : reg m' .rdi = reg m .rdi) (hrsi : reg m' .rsi = reg m .rsi)
    (hrdx : reg m' .rdx = reg m .rdx) (hrcx : reg m' .rcx = reg m .rcx) (hr8 : reg m' .r8 = reg m .r8)
    (hdf : m'.df = m.df) (hk : Kept m.dmem m'.dmem) (hd : SameOutside m.dmem m'.dmem (scratch m S)) :
    MleEvalPre rt S σ T pool wp cell sc table point m' := by
  obtain ⟨hdf0, hal, hrt, hpr, hks, hlen, hpt, hpl, hle, hmap, htab, hvt, hro, hrg, hsp, hpf, hsa, hss, htm, htw,
    hin, -⟩ := h
  obtain ⟨hstk, hinv, hla, hno, hgot, hgoff⟩ := hrt
  have ag : ∀ p, ¬ scratchRet m S p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hd p fun hs ↦ hp (scratchRet_of_scratch hs)
  have hSR : scratchRet m' S = scratchRet m S := by
    funext p
    unfold scratchRet
    rw [hrsp]
  have hOS : ∀ a n, OffStack m' S a n = OffStack m S a n := by
    intro a n
    unfold OffStack
    rw [hrsp]
  have hmr : ∀ a b, mleRegions m' a b = mleRegions m a b := by
    intro a b
    unfold mleRegions
    rw [hrdi, hrsi, hrcx]
  -- A byte of one of the regions is off the stack.
  have offR : ∀ r ∈ mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
      (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]),
      ∀ q, InRange r.1 r.2 q → ¬ scratchRet m S q := fun r hr q hq ↦
    -- A region is writable or read-only (`RegionsRo`'s lists): both off the stack.
    Fragment.not_scratchRet_of_offStack hstk
      ((List.mem_append.mp hr).elim (fun h ↦ (hrg.1.1 r h).1) fun h ↦ (hrg.2.1 r h).1) hq
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m'.dmem.get? q = m.dmem.get? q :=
    fun hT q hq ↦ ag q (hsa.2.2.2.1 q (.inl (.inl ⟨hT, .inr (.inl hq)⟩))).1
  -- `mle_eval` reads `IN_TASK`'s `tls_index`, not `WORKER_ID`'s.
  have htls : (tlsIndexRegions [addrOf inTaskTlsIndexLabel]).Sublist
      (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) := by
    unfold tlsIndexRegions
    exact List.Sublist.cons_cons _ (List.nil_sublist _)
  -- The read-only regions: `mle_eval`'s are some of `mle_eval_par`'s; the writable ones are the same.
  have hroSub : (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables) ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel]).Sublist
      (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) := by
    rw [vtableRegions_dispatch_append]
    exact ((List.sublist_append_right _ _).append_left _).append htls
  have hsub := hroSub.append_left
    (mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)])
  have hmono : ∀ {rs rs' : List (BitVec 64 × Nat)}, rs.Sublist rs' → ∀ p, InRegions rs p → InRegions rs' p :=
    fun hs _ ⟨r, hr, h⟩ ↦ ⟨r, hs.subset hr, h⟩
  -- The pool's memory is the same, and so is the memory of its threads.
  have hpmE : ∀ q, PoolMem pool wp T m'.dmem q → PoolMem pool wp T m.dmem q := fun q hq ↦
    (poolMem_congr (harr hq.1) q).mp hq
  have hwmE : ∀ q, WorkerMem σ wp T sc.tbs m'.dmem q → WorkerMem σ wp T sc.tbs m.dmem q := fun q hq ↦ by
    rcases hq with ⟨i, hi, ⟨hT, h0, ho, hin⟩ | hin⟩ | hq
    · refine .inl ⟨i, hi, .inl ⟨hT, h0, once_congr hi (fun q hq ↦ (harr hT q hq).symm) ho, ?_⟩⟩
      rwa [threadOf_congr hi (harr hT)] at hin
    · exact .inl ⟨i, hi, .inr hin⟩
    · exact .inr hq
  refine ⟨by rw [hdf]; exact hdf0, by rw [hrsp]; exact hal, ?_, ?_, ?_, by rw [hrdx]; exact hlen, ?_,
    by rw [hr8]; exact hpl, hle, by rw [hrdi]; exact fun i hi ↦ hk _ (hmap i hi), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun p hp ↦ by rw [hSR]; exact hss p hp, fun i hi ↦ hk _ (htm i hi), ?_, ?_⟩
  · -- `RtPre`
    refine ⟨?_, rt.inv_frame σ _ _ hinv fun p ho ↦ ag p fun hs ↦ hno p hs ho,
      ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩,
      fun p hp ↦ hno p (by rw [hSR] at hp; exact hp),
      ⟨fun l hl ↦ ⟨(hgot.1 l hl).1.of_agree fun i hi ↦ ag _ (hgoff l hl i hi), (hgot.1 l hl).2⟩, hgot.2⟩,
      fun l hl i hi ↦ by rw [hSR]; exact hgoff l hl i hi⟩
    unfold StackOk
    rw [hrsp]
    exact ⟨hstk.1, hstk.2.1, fun i hi ↦ hk _ (hstk.2.2 i hi)⟩
  · -- `PoolReady`: the bytes it reads are off the stack.
    refine PoolReady.of_agree hpr ⟨rfl, rfl⟩
      ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩ (fun q _ ↦ hk q)
      (fun q hq _ ↦ ag q ?_) (fun _ hb ↦ hb) (fun _ hb ↦ hb) fun q hq ↦ .inl hq
    rcases hq with hq | ⟨i, hi, hq⟩
    · exact (hsa.2.2.2.1 q (.inl hq)).1
    · exact hss q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  · -- The table.
    rw [hrsi]
    refine ⟨hks.1, fun i hi ↦
      (ag _ (offR (reg m .rsi, 8 * table.length) ?_ _ (inRange_of_lt ?_))).trans (hks.2 i hi)⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rwa [length_flatMap_K] at hi
  · -- The point.
    rw [hrcx]
    refine fun i hi ↦ (ag _ (offR (reg m .rcx, 24 * point.length) ?_ _ (inRange_of_lt ?_))).trans (hpt i hi)
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · rwa [length_flatMap_E] at hi
  · -- The tables: their own `BufAt` keeps them off the stack.
    intro t ht
    obtain ⟨⟨hb, hal'⟩, hm, hnw, hap⟩ := htab t ht
    refine ⟨⟨fun i hi ↦ (ag _ (Fragment.not_scratchRet_of_offStack hstk ⟨hnw, hap⟩ (inRange_of_lt hi))).trans (hb i hi),
      hal'⟩, fun i hi ↦ hk _ (hm i hi), hnw, ?_⟩
    unfold stackOf
    rw [hrsp]
    exact hap
  · -- `fill_eq_table`'s vtable: its `call` word is in its region.
    intro v hv
    obtain ⟨hw, hnw⟩ := hvt v (List.mem_append_right _ hv)
    refine ⟨hw.of_agree fun i hi ↦ ag _ (offR (addrOf v.1, vtableCall + 8) ?_ _ ?_), hnw⟩
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, List.mem_append_right _ hv, rfl⟩, rfl⟩)))
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_of_lt (by omega)
  · -- `RodataSafe`: the pool's memory is the same.
    intro r hr
    obtain ⟨hm0, hro'⟩ := hro r (hroSub.append_right _ |>.subset hr)
    refine ⟨fun i hi ↦ hk _ (hm0 i hi), fun i hi ↦ ?_⟩
    obtain ⟨ho, hp⟩ := hro' i hi
    exact ⟨ho, fun hpm ↦ hp (hpmE _ hpm)⟩
  · -- `RegionsRo`: the same writable regions, fewer read-only ones.
    rw [hmr]
    unfold RegionsRo Regions
    simp only [hOS]
    exact ⟨hrg.1, fun t ht ↦ hrg.2.1 t (hroSub.subset ht), fun t ht ↦ hrg.2.2 t (hroSub.subset ht)⟩
  · -- `ScratchPre`
    rw [hmr]
    exact fun p hp hin ↦ hsp p hp (hmono hsub p hin)
  · -- `PanicFree`
    rw [hmr]
    unfold PanicFree
    rw [hOS]
    exact ⟨hpf.1, fun p hp hin ↦ hpf.2 p hp (hmono (hsub.append_right _) p hin)⟩
  · -- `SharedApart`: the pool's memory is the same.
    rw [hmr]
    refine ⟨fun q hq ↦ hsa.1 q (hpmE q hq), hsa.2.1, hsa.2.2.1, fun q hq ↦ ?_,
      fun hT q hq ↦ ?_, hsa.2.2.2.2.2.of_agree (fun _ q _ ↦ hk q) fun hT q hq ↦ ag q ?_⟩
    rotate_left
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hsa.2.2.2.2.1 hT q hq
      refine ⟨by rw [hSR]; exact h1, h2, h3, h4, fun r hr hin ↦ (List.mem_append.mp hr).elim (fun hw ↦ ?_) id⟩
      -- a writable region is none of the read-only ones
      have hnw := (hrg.1.1 r hw).1.1
      exact (Fragment.not_apart hnw hnw hin hin (hrg.2.2 r (h5 r (List.mem_append_left _ hw) hin) r hw)).elim
    · -- What a worker's start reads: the slots, vtables and `tls_index`es, all off the stack.
      exact (hsa.2.2.2.2.1 hT q hq).1
    obtain ⟨h1, h2, h3, h4⟩ := hsa.2.2.2.1 q (hq.imp (Or.imp_left (hpmE q)) (hwmE q))
    exact ⟨by rw [hSR]; exact h1, h2, h3, fun hin ↦ h4 (hmono (hsub.append_left _) q hin)⟩
  · -- The `tls_index`'s offset word.
    refine htw.of_agree fun i hi ↦ ag _ (offR (addrOf inTaskTlsIndexLabel, 16) ?_ _ ?_)
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨addrOf inTaskTlsIndexLabel, List.mem_cons_self, rfl⟩))
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_of_lt (by omega)
  · -- `IN_TASK`
    refine hin.of_agree fun i hi ↦ ag _ (offR (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ?_ _ (inRange_of_lt hi))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

end

end ProverAsm.Contract.Commit.MleEvalPar
