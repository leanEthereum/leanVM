module

public import ProverAsm.Bus.X64.LayoutTables.Tables.H343

/-!
# `tables`' phase H: JUMP's padding

From `hMal` a null block ends at `handle_error`, a stop entry (through `hErr`); a block gets `memset` of its first
`len - 1` elements (`hMal_step`), and the code goes on to the last element (`hSet_step`), region 7 of `h347`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- After `memset`: the length (ghost 24) `14`, the bytes (25) `336`, the block (23) a new live block of 336 bytes,
8-aligned, its first 312 bytes zero; JUMP's flushes at the frame's 440. -/
def PSet [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => g 24 = 14 ∧ g 25 = 336 ∧ g 23 ≠ 0 ∧ (g 23).toNat % 8 = 0 ∧
    HFacts rt σ0 m0 440 [(g 23, 336)] g d ∧ BytesAt d.dmem (g 23) (List.replicate 312 0)

/-- At `h347`: `PSet`'s, and the last element (ghost 26) 312 bytes into the block. -/
def P347 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PSet rt σ0 m0 g d ∧ g 26 = g 23 + BitVec.ofNat 64 312

theorem lastElt_eval [Kraken.Labels] {env : Env} (h : env.vars 25 = 336) :
    lastElt.eval env = env.vars 23 + BitVec.ofNat 64 312 := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592)
    (BinOp.apply .add .W64 (env.vars 23) (env.vars 25)) = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h]
  rw [BitVec.add_comm, BitVec.add_assoc]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **From `hMal`**: a null block ends at `handle_error`; a block gets `memset` of its first 312 bytes. -/
theorem hMal_step (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 hMal (PMal rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 hSet (PSet rt σ0 m0) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨h24, h25, hcase⟩ := hA.p
  have hstd : Std0 hMal = true := by decide
  have h17 := (base0 hA hstd).1
  set E0 := hMal.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 2064, 2072) := frame_region hA hstd
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wHMal ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `malloc` failed: `handle_error`
    have hE : AtT k S σ0 m0 hErr (fun _ _ => True) (gOf [] E0) st' :=
      hA.next (B := hErr) hm hpc (σ := []) (p := 7) (lim := [(0, 0, 2064)]) hMal_err (fresh2_none (by decide))
        (fun q hq => by cases hq) (aligned_ok hpre hS (c := hErr) (by decide) (show g 17 = _ from h17))
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
        trivial
    exact At2.walk hp hE (cuts := cuts) (jt := jt) wHErr ⟨rfl, trivial⟩
      ⟨fun st'' ⟨_, _, hpc'⟩ => .done _ (.inl (hpc'.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
        trivial⟩
  · -- one element: JUMP has fourteen
    exfalso
    have h1 : g 24 = BitVec.ofNat 64 1 := (eq_test (.var 24) 1 hc.1).mp rfl
    rw [h24] at h1
    exact absurd h1 (by decide)
  · -- `memset` of the first thirteen elements
    have hn0 : g 23 ≠ 0 := fun h0 => by
      have := (zero_test (.var 23) hc.2.1).mpr h0
      cases this
    obtain ⟨-, h8, hdf, ⟨h22, h22a⟩, σ, s, hrt, hperm, hnb, ht⟩ := hcase.resolve_left fun h => hn0 h.1
    have hlive : ∀ x ∈ [(g 23, 336)] ++ hBlocks g s, x ∈ σ.live := fun x hx =>
      hperm.mem_iff.mpr (List.mem_append_left _ hx)
    have hpw := live_pairwise hrt hperm
    have hB := hnb (g 23, 336) (by simp)
    have hBnw : (g 23).toNat + 336 ≤ 2 ^ 64 := hB.2.1
    have h6 : (hMal.regions g)[6]? = some (g 22, 624) := rfl
    have hblk : ∀ r, 6 ≤ r → ∀ b n, (hMal.regions g)[r]? = some (b, n) →
        ∃ x ∈ σ.live, ∀ i < n, InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
      intro r hr b n hb
      have hr7 : r < 7 := by
        have := regions_lt (B := hMal.toCut) (g' := g) hb
        have : hMal.rs.length = 7 := rfl
        omega
      obtain rfl : r = 6 := by omega
      rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(g 22, 624), hlive _ (by simp [hBlocks]), fun i hi => inRange_add hi⟩
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 2064 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hMal_regs.1]
      show E0.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hs1 := hm.sameOutside_within hA.wf (callOk2_within hMal_call)
    have hrt1 : RtOk rt σ0 m0 σ st1.data :=
      RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha =>
        lim_safe hpre hS hA hstd hrt (lim := [(0, 0, 2064)]) (by decide) hblk ha
    -- a byte of the caller's is in no block
    have hnotB : ∀ {x}, x ∈ [(g 23, 336)] ++ hBlocks g s → ∀ {p}, InRange x.1 x.2 p → ¬Mine σ0 S m0 p :=
      fun hx _ hp => (newBlk_byte (S := S) hnb ⟨_, hx, hp⟩).2.2.1
    have hag1 : Agree st.data.dmem st1.data.dmem s.blocks := fun p ⟨x, hx, hp⟩ => hs1 p fun hl =>
      hnotB (x := x) (by simp [hBlocks, hx]) hp (frame_lim hpre hS hA hstd (by decide) hl)
    have ht1 := HTables.leaf hA hstd hm ht (by decide) hMal_writes hag1
    -- `memset`'s arguments
    have hrdi : reg st1.data .rdi = g 23 := hm.regs .rdi (.var 23) hMal_regs.2.1
    have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) hMal_regs.2.2.1
    have hrdx : (reg st1.data .rdx).toNat = 312 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hMal_regs.2.2.2]
      show (BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 18446744073709551592)).toNat = 312
      rw [h25]
      rfl
    have hPc : MemsetPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
      refine ⟨⟨rtPre_callee_stackOk_rt (Sr := 0) (pre_rt hpre) (by omega) hrsp hk0, ?_, ?_, ?_⟩,
        rtPre_callee_stackOk_rt (pre_rt hpre) hSr hrsp hk0, hm.df.trans hdf⟩
      · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
        rw [hrdi, hrdx]
        exact fun i hi => hk1 _ (hB.1 i (by omega))
      · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
        rw [hrdi, hrdx]
        unfold NoWrap
        omega
      · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
        rw [hrdi, hrdx, hrsp]
        refine apart_of_pt (by decide) (by decide) fun i hi j hj he => NewBlk.not_mine (S := S) hB
            (show i < 336 by omega) ?_
        rw [he]
        exact frame_mine hpre hS (by omega)
    refine Eventually.mono (At2.call hA hm hpc hset hPc rfl
      (σ := []) (res := []) (resM := []) (p := 7) (lim := [(0, 0, 2064)]) (clim := []) (cp := [])
      (Rc := fun a => InRange (g 23) 312 a ∨ scratch st1.data Sr a) hMal_call ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨⟨dm, ⟨_, hby, hso, hsav⟩, hsc⟩, hk2⟩, hdf2⟩
    simp only [hrdi, hrdx, hrsi] at hby hso
    -- the call's bytes: the block's first 312, the callee's stack
    have hblkB : ∀ {p}, InRange (g 23) 312 p → InRange (g 23) 336 p ∧ ∃ i < 336, p = g 23 + BitVec.ofNat 64 i :=
      fun {p} hp => by
        have hp' := (inRange_iff (by omega)).mp hp
        exact ⟨(inRange_iff (by omega)).mpr ⟨hp'.1, by omega⟩,
          (addr_of_range hp'.1 (by omega : p.toNat < (g 23).toNat + 336))⟩
    have hscB : ∀ {p}, scratch st1.data Sr p → scratchRet m0 S p := fun h =>
      (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
    have hRc : ∀ {p}, InRange (g 23) 312 p ∨ scratch st1.data Sr p →
        ¬Mine σ0 S m0 p ∧ ¬InRegions (hBlocks g s) p := fun {p} h => by
      rcases h with h | h
      · exact ⟨hnotB (x := (g 23, 336)) (by simp) (hblkB h).1,
          not_in_rest hpw (fun x hx => (hnb x hx).2.1) (hblkB h).1⟩
      · refine ⟨fun hm => (callee_out hpre hSr hrsp h).2 hm rfl, fun ⟨x, hx, hxp⟩ => ?_⟩
        have hbx := hnb x (List.mem_append_right _ hx)
        have hnwx := hbx.2.1
        unfold NoWrap at hnwx
        have hxp' := (inRange_iff hnwx).mp hxp
        obtain ⟨i, hi, rfl⟩ := addr_of_range hxp'.1 hxp'.2
        exact NewBlk.not_stack hpre hbx hi (hscB h)
    have hframe := hso.trans hsc
    refine ⟨⟨hframe.mono fun a h => .inr (.inl h), fun a h => ?_, fun r b n hr i hi h => ?_, Kept.toRel hk2, hsav.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      aligned_ok hpre hS (c := hSet) (by decide) (show g 17 = _ from h17),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)),
      h24, h25, hn0, h8, ⟨hdf2, ⟨h22, h22a⟩, σ, s, ?_, hperm, fun x hx => (hnb x hx).kept (hk1.trans hk2), ?_⟩,
      fun i hi => ?_⟩
    · -- the call's bytes are outer memory or were not data memory
      rcases h with h | h
      · obtain ⟨-, i, hi, rfl⟩ := hblkB h
        exact (hB.2.2 i hi).1.imp_left .inl
      · exact .inl (callee_out hpre hSr hrsp h).1
    · -- and miss the regions
      have hr7 : r < 7 := by
        have := regions_lt (B := hMal.toCut) (g' := g) hr
        have : hMal.rs.length = 7 := rfl
        omega
      rcases Nat.lt_or_ge r 6 with h6' | h6'
      · exact (hRc h).1 (reg_mine hpre hS hA hstd h6' hr i hi)
      · obtain rfl : r = 6 := by omega
        rw [show E0.regions[6]? = some (g 22, 624) from h6, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact (hRc h).2 ⟨(g 22, 624), List.mem_cons_self, inRange_add hi⟩
    · exact RtOk.write hrt1 hframe hk2 (HoleKept.of_sameOutside hframe fun a h => h.elim
          (fun h => hk1 _ (hB.1.isSome_of_inRange (hblkB h).1))
          fun h => hk0.getRt (rtPre_stack_ok (pre_rt hpre) (hscB h)).2
            (rtPre_stack_ok (pre_rt hpre) (hscB h)).1) fun a h => h.elim
        (fun h => safe_live hrt1 (hlive (g 23, 336) (by simp)) (hblkB h).1)
        (fun h => safe_stack hpre hrt1 (hscB h))
    · exact HTables.keep hpre hS ht1 (by decide) hframe fun a h =>
        ⟨(hRc h).1, fun ⟨x, hx, hxp⟩ => (hRc h).2 ⟨x, List.mem_cons_of_mem _ hx, hxp⟩⟩
    · rw [hsc _ fun h => ?_]
      · exact hby i hi
      · exact NewBlk.not_stack hpre hB (show i < 336 by rw [List.length_replicate] at hi; omega) (hscB h)

/-- **From `hSet` to `h347`**: the padding's last element, 312 bytes into the block, region 7. -/
theorem hSet_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 hSet (PSet rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 h347 (P347 rt σ0 m0) g' st') st := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨h24, h25, hn0, h8, ⟨hdf, ⟨h22, h22a⟩, σ, s, hrt, hperm, hnb, ht⟩, hby⟩ := hA.p
  have hstd : Std0 hSet = true := by decide
  have h17 := (base0 hA hstd).1
  set E0 := hSet.envAt k g st.data with hE0
  have hB := hnb (g 23, 336) (by simp)
  have hBnw : (g 23).toNat + 336 ≤ 2 ^ 64 := hB.2.1
  have hpw := live_pairwise hrt hperm
  have h312 : (g 23 + BitVec.ofNat 64 312).toNat = (g 23).toNat + 312 := toNat_add_ofNat _ _ (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wHSet ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hs := hm.sameOutside_within hA.wf hSet_within
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a => hs a fun ⟨q, hq, _⟩ => by cases hq
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have h26 : gOf [(26, lastElt)] E0 26 = g 23 + BitVec.ofNat 64 312 := lastElt_eval h25
  have hreq : ∀ r < 7, (h347.regions (gOf [(26, lastElt)] E0))[r]? = (hSet.regions g)[r]? := by
    intro r hr
    interval_cases r <;> rfl
  refine .done _ ⟨_, hA.next (B := h347) hm hpc (σ := [(26, lastElt)]) (p := 7) (lim := [(0, 0, 2064)]) hSet_edge
    (fresh2_new rfl (by decide) rfl (fun i hi => ?_) ?_ (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_)
    (fun q hq => by cases hq) (aligned_ok hpre hS (c := h347) (by decide) (show g 17 = _ from h17))
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨⟨h24, h25, hn0, h8, ⟨hm.df.trans hdf, ⟨h22, h22a⟩, σ, s,
      (RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ⟨q, hq, _⟩ => absurd hq List.not_mem_nil), hperm,
      fun x hx => (hnb x hx).kept hk,
      (HTables.keep hpre hS ht (by decide) hs fun a ⟨q, hq, _⟩ => absurd hq List.not_mem_nil)⟩,
      fun i hi => (hsame _).trans (hby i hi)⟩, h26⟩⟩
  · -- the last element is data memory
    rw [h26, addr_add]
    exact hk _ (hB.1 (312 + i) (by omega))
  · show NoWrap (gOf [(26, lastElt)] E0 26) 24
    unfold NoWrap
    rw [h26, h312]
    omega
  · -- apart from the other regions
    have hr8 : r2 < 8 := by
      have := regions_lt (B := h347.toCut) hb2
      have : h347.rs.length = 8 := rfl
      omega
    have hr7 : r2 < 7 := by omega
    rw [hreq r2 hr7] at hb2
    rcases Nat.lt_or_ge r2 6 with h6 | h6
    · have hpos : 0 < n2 := by
        rw [Cut.regions_get] at hb2
        obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb2
        have : ∀ q ∈ hSet.rs, 0 < q.2 := by decide
        cases hqe
        exact this q (List.mem_of_getElem? hq)
      have hmine := reg_mine (d := st.data) hpre hS hA hstd h6 hb2
      refine apart_of_pt (by decide) hpos fun i hi j hj he => NewBlk.not_mine (S := S) hB
          (show 312 + i < 336 by omega) ?_
      rw [← addr_add, ← h26, he]
      exact hmine j hj
    · obtain rfl : r2 = 6 := by omega
      rw [show (hSet.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      have hap : Apart (g 23) 336 (g 22) 624 :=
        List.rel_of_pairwise_cons (show ((g 23, 336) :: (g 22, 624) :: s.blocks).Pairwise _ from hpw)
          List.mem_cons_self
      unfold Apart at hap ⊢
      rw [h26, h312]
      omega
  · -- handed out of the runtime's memory or unmapped memory
    rw [h26, addr_add]
    rcases (hB.2.2 (312 + i) (by omega)).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
