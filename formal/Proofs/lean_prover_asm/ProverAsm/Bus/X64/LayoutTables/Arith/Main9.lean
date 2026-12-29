module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main4
public import ProverAsm.Bus.X64.LayoutTables.Arith.W10
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Memory

/-!
# `flushes_arith`: the tail

From `t0`, `memory`'s `values` `vs` at the frame's 40, 64 and 88, of height `0` (`rT`): the address
`prod(fp, o_c, 0)` inline (`t0_step` to `n17_step`), the result brought in as a region (`d17_step`), `memory`
(`m17_step`,
`Tables.g_memory` on `Recs.held_rows`), the `Flushes` copied to the result and the values dropped (`c9_step`), the
return with `FlushesArithPost` (`c10_step`).

The result is region 1 of the cuts from `m17` on (`mkR`): the function's own (`Mine`), which only `c9`'s leaf writes
(`Held.leafW`, `W = [1]`). The `Flushes` the result receives is the frame's at 424, word for word: at `c10` both are the
ghosts 70 to 75, the words `memory` wrote.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape usize_has minV maxV memVals memVals_get rowsBlocks
  live_pairwise)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-- The tail's records: the `Flushes` after the two `memory_cols`, `memory`'s `values` `vs` at the frame's 40, 64
and 88, of height `0`. -/
abbrev rT (op : Nat) (vs : Vector FormRs 3) : GRecs := { rC8 op with fs := memVals 40 vs, hz := [40, 64, 88] }

/-- With the address `prod(fp, o_c, 0)` at the frame's 216. -/
abbrev rTA (op : Nat) (vs : Vector FormRs 3) : GRecs :=
  { rC8 op with fs := memVals 40 vs ++ [(216, prod cFp cOc 0)], hz := [40, 64, 88] }

/-- The `Flushes` `flushes_arith` returns, `op` the opcode, `vs` `memory`'s `values`. -/
abbrev flT (op : Nat) (vs : Vector FormRs 3) : FlushesRs := (flM2 op).memory (prod cFp cOc 0) cCc vs

/-- After `memory`: its `Flushes` and the values. -/
abbrev rT9 (op : Nat) (vs : Vector FormRs 3) : GRecs :=
  { rA with fl := some (flT op vs), fs := memVals 40 vs, hz := [40, 64, 88] }

/-- After `drop_glue::<[Form]>`: the `Flushes` alone. -/
abbrev rT10 (op : Nat) (vs : Vector FormRs 3) : GRecs := { rA with fl := some (flT op vs), hz := [40, 64, 88] }

theorem rT_recs (op : Nat) (vs : Vector FormRs 3) : (rT op vs).recs = recsT := rfl

theorem rTA_recs (op : Nat) (vs : Vector FormRs 3) : (rTA op vs).recs = recsT ++ [(216, 24)] := rfl

theorem rT9_recs (op : Nat) (vs : Vector FormRs 3) : (rT9 op vs).recs = recsT := rfl

/-- The address's key: `[min(fp, o_c), max(fp, o_c)]`, the ghosts 55 and 56. -/
abbrev KT : (Nat → BitVec 64) → Prop := fun g => GA 15 g ∧ KA (min cFp cOc) (max cFp cOc) g

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-! ## The result -/

/-- The result's 48 bytes: data memory at the entry, off the stack, none of them the runtime's, apart from the GOT
slots. -/
theorem res_facts (h : FlushesArithPre rt S σ0 mul m0) :
    Mapped m0.dmem (reg m0 .rdi) 48 ∧ OffStack m0 S (reg m0 .rdi) 48 ∧
      (∀ i < 48, ¬σ0.own (off (reg m0 .rdi) i)) ∧ GotApart (reg m0 .rdi) 48 := by
  obtain ⟨hoff, hown, hgot⟩ := h.2.2.2.1.1 _ List.mem_cons_self
  exact ⟨h.2.2.1, hoff, hown, hgot⟩

/-- **A byte of the result is the function's** (`Mine`). -/
theorem res_mine (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) {j : Nat} (hj : j < 48) :
    Mine [] σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 j) := by
  obtain ⟨hmap, hoff, hown, -⟩ := res_facts h
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hj

/-- **A cut from `m17` on is standard**: region 0 the frame, region 1 the result, written (`W = [1]`). -/
theorem std_res (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c P g st) (hrs : c.rs = [(17, 696), (5, 48)]) : StdCut 688 2 [1] [] σ0 S m0 c g := by
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hb1 : (c.regions g)[1]? = some (reg m0 .rdi, 48) := by rw [Cut.regions_get, hrs, ← h5]; rfl
  obtain ⟨-, ⟨hnw, -⟩, -, hgot⟩ := res_facts h
  refine ⟨by rw [Cut.regions_get, hrs, ← base17 hA]; rfl, fun i b n hi0 hi hb => ?_, fun i hi b n hb => ?_,
    fun i hi => ?_⟩
  · obtain rfl : i = 1 := by omega
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by decide, hnw, fun j hj => res_mine h hC hj⟩
  · rw [List.mem_singleton] at hi
    subst hi
    rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hgot
  · rw [List.mem_singleton] at hi
    subst hi
    decide

/-! ## The address `prod(fp, o_c, 0)` -/

/-- **`malloc(16)`**, from `t0` to `p16`. -/
theorem t0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {vs : Vector FormRs 3} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 t0 (Held rt σ0 m0 688 (GA 15) (rT op vs) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 p16 (HMal rt σ0 m0 688 (GA 15) (rT op vs) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wT0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := t0_regs
  exact a_mal (padF := fun _ => []) (A := t0) (B := p16) (σs := []) (j := 50) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc t0_call (by decide) (by decide)
    hr1 hr2 (by decide) (by decide) (by rw [rT_recs]; exact t0_writes) (by unfold RecsIn; rw [rT_recs]; decide)
    (fun _ => rfl) (fun _ => rfl) (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p16` to `n16`: a null block stops at `handle_alloc_error`. -/
theorem p16_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {vs : Vector FormRs 3} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 p16 (HMal rt σ0 m0 688 (GA 15) (rT op vs) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n16
      (Held rt σ0 m0 688 (GA 15) (rT op vs) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wP16 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := p16) (B := n16) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := []) rfl (by decide) (by decide) fun x hx => hx) hm hpc p16_edge p16_within (by decide)
    (fun q hq => nomatch hq)

/-- **The key `[min(fp, o_c), max(fp, o_c)]` and `malloc(544)`**, from `n16` to `p17`: the key's columns the ghosts
55, 56. -/
theorem n16_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {vs : Vector FormRs 3} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 n16 (Held rt σ0 m0 688 (GA 15) (rT op vs) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p17
      (fun g d => HMal rt σ0 m0 688 KT (rT op vs) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wN16 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n16_regs
  have e32 : (n16.envAt k g st.data).vars 32 = BitVec.ofNat 64 cFp := hA.p.2.1 1 (by omega)
  have ex : (n16.envAt k g st.data).vars 35 = BitVec.ofNat 64 cOc := hA.p.2.1 4 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := n16) (B := p17) (σs := [(55, minV 35 32), (56, maxV 35 32)])
    (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc n16_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) (by rw [rT_recs]; exact n16_writes)
    (by unfold RecsIn; rw [rT_recs]; decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 35 32).eval (n16.envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, e32, ex]
      decide, by
      show (maxV 35 32).eval (n16.envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, e32, ex]
      decide⟩)

/-- **The block**, from `p17` to `n17`: a null block stops at `handle_alloc_error`. -/
theorem p17_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {vs : Vector FormRs 3} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 p17 (HMal rt σ0 m0 688 KT (rT op vs) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n17
      (Held rt σ0 m0 688 KT (rT op vs) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wP17 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := p17) (B := n17) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p17_edge p17_within
    (by decide) (fun q hq => nomatch hq)

/-- **The address `prod(fp, o_c, 0)` a record**, from `n17` to `d17`: the leaf writes the form at the frame's 216,
the edge drops regions 9 and 10. -/
theorem n17_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {vs : Vector FormRs 3} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n17 (Held rt σ0 m0 688 KT (rT op vs) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 d17 (Held rt σ0 m0 688 KT (rTA op vs) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wN17 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval (n17.envAt k g st.data)).toNat) =
      [min cFp cOc, max cFp cOc] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_inline (A := n17) (B := d17) (pad0 := []) h hS (by decide) (p := 9) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    n17_edge n17_within (by decide) (by decide) (by rw [rT_recs]; exact n17_writes)
    (by unfold RecsIn; rw [rT_recs]; decide) (o := 216) (rk := 9) (rl := 10) (n := 2)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 55, .var 56]) rfl n17_inline n17_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 16) [])
  rw [hks, term_prod] at this
  exact this

/-! ## The result -/

/-- **The result brought in**, from `d17` to `m17`: region 1 of `m17`, data memory, apart from the frame, not
outer memory. -/
theorem d17_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {vs : Vector FormRs 3} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 d17 (Held rt σ0 m0 688 KT (rTA op vs) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 m17 (Held rt σ0 m0 688 KT (rTA op vs) []) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wD17 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hstd := (std_cut h hC hA (by decide)).regsOk
  have hF := Held.leaf hC hA hA.p hstd (blkIn_short (by decide) (by decide)) hm d17_within (by decide)
    (by rw [rTA_recs]; exact d17_writes)
    (by unfold RecsIn; rw [rTA_recs]; decide)
  have hk : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  obtain ⟨hmap, hoff, -, -⟩ := res_facts h
  refine hA.next hm (by rw [show m17.i = 824 from rfl]; exact hpc) d17_edge (fun r hr b n hb => ?_)
      (fun q hq => nomatch hq) (fun q hq => nomatch hq)
    (fun a ha => ?_) hF
  · have h5' : gOf [] (d17.envAt k g st.data) 5 = reg m0 .rdi := h5
    have h17 : gOf [] (d17.envAt k g st.data) 17 = frB 688 m0 := base17 hA
    rw [Cut.regions_get, show m17.rs = [(17, 696), (5, 48)] from rfl] at hb
    obtain rfl : r = 1 := by
      rcases Nat.lt_or_ge r 2 with h2 | h2
      · omega
      · rw [List.getElem?_eq_none (by simp; omega)] at hb
        cases hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5']
    refine ⟨fun i hi => hk.getRt (res_mine h hC hi).2.1 (hmap i hi), hoff.1, fun r2 b2 n2 hr2 hb2 _ => ?_,
      fun _ i hi => (res_mine h hC hi).not_out hC, fun hb => absurd hb (by decide)⟩
    rw [Cut.regions_get, show m17.rs = [(17, 696), (5, 48)] from rfl] at hb2
    obtain rfl : r2 = 0 := by
      rcases Nat.lt_or_ge r2 2 with h2 | h2
      · omega
      · rw [List.getElem?_eq_none (by simp; omega)] at hb2
        cases hb2
    simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h17]
    have := apart_frame_off hC hoff (o := 0) (l := 696) (by decide) (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
    · have hq' : q = (0, 0, 688) := by
        rw [show d17.dirty ++ [] = [(0, 0, 688)] from rfl, List.mem_singleton] at hq
        exact hq
      subst hq'
      exact .inl ⟨(0, 0, 688), List.mem_singleton_self _, b, sz, hb, h1, h2⟩
    · exact .inr ha

/-! ## `memory` -/

/-- **`memory(prod(fp, o_c, 0), cnt_c, &values)`**, from `m17` to `c9` (`Tables.g_memory` for `Held`): the row
`memory` pushes to the `Flushes`, the address freed, the values kept; the `Flushes`' words the ghosts 70 to 75. -/
theorem m17_step (hp : Placed code k) (hmem : MemorySpec rt Sr) (hSr : memoryStack Sr 0 + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {vs : Vector FormRs 3} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 m17 (Held rt σ0 m0 688 KT (rTA op vs) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 c9
      (Held rt σ0 m0 688 (GA 15) (rT9 op vs) []) g' st') st := by
  have hS : 688 ≤ S := by have := hSr; unfold memoryStack at this; omega
  have hC := ctx h hS
  have hstdR := std_res h hC hA rfl
  have hstd := hstdR.regsOk
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wM17 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := m17_regs
  have hwi := callOk2_within m17_call
  have hF := Held.leaf hC hA hA.p hstd (blkIn_short (by decide) (by decide)) hm hwi (by decide)
    (by rw [rTA_recs]; exact m17_writes) (by unfold RecsIn; rw [rTA_recs]; decide)
  have hkm := keptMine_leaf hC hA (by decide) hm hwi (by decide)
  have hreg : ∀ (r : Reg64) (o : Nat), wM17.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 688 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi _ hr2
  have hrsi1 := hreg .rsi 216 hr3
  have hrcx1 := hreg .rcx 40 hr5
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hH : UsizeAt st1.data.dmem (off (frB 688 m0) (216 + 8)) 0 := by
    have := usize_has hA hm (List.all_eq_true.mp m17_words ⟨0, 224, 8, .lit 0⟩ List.mem_cons_self) hb0
      (by show 224 + 8 ≤ 696; omega)
    rw [off]
    exact this
  have hrdx : (reg st1.data .rdx).toNat = cCc := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 38).toNat = _
    rw [hA.p.2.1.1 7 (by omega)]
    decide
  -- the records' shape: the address last
  have hsplit : ∀ s, GAt (rTA op vs) st1.data.dmem (frB 688 m0) s →
      GAt (rT op vs) st1.data.dmem (frB 688 m0) { s with forms := s.forms.take 3 } ∧
        FormAt st1.data.dmem (off (frB 688 m0) 216) (prod cFp cOc 0) ((s.forms.drop 3).headD none) ∧
        s.blocks (rTA op vs) = GShape.blocks (rT op vs) { s with forms := s.forms.take 3 } ++
          formBlocks ((s.forms.drop 3).headD none) :=
    fun s hat => by
      obtain ⟨hat0, hl, hts, hbs⟩ := Tables.GAt.split (rk := rT op vs) hat
      simp only [show (rT op vs).fs.length = 3 from rfl] at hat0 hl hts hbs
      obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl
      have := hts 0 (by simp) (by simp [ht])
      simp only [ht] at this hbs ⊢
      exact ⟨hat0, this, by simpa only
          [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.headD_cons] using hbs⟩
  have hkeep : ∀ s, GAt (rT op vs) st1.data.dmem (frB 688 m0) s →
      GAt { rT op vs with fl := none } st1.data.dmem (frB 688 m0) s := fun s h =>
    ⟨h.1, h.2.1, fun _ h => by simp at h, h.2.2.2⟩
  refine held_rows (S' := memoryStack Sr 0) (l := memoryLabel)
    (Pc := fun σ s => MemoryPre rt (memoryStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf (flM2 op).push.length
      (flM2 op).pull.length (prod cFp cOc 0) ((s.forms.drop 3).headD none) vs (s.forms.take 3))
    (Qc := fun σ s => MemoryPost rt (memoryStack Sr 0) σ s.fl.push.buf s.fl.pull.buf (flM2 op).push.length
      (flM2 op).pull.length (prod cFp cOc 0) ((s.forms.drop 3).headD none) vs)
    (r := rTA op vs) (rk := { rT op vs with fl := none }) (f := flM2 op)
    (push := (rowOf (({} : FlushesRs).memory (prod cFp cOc 0) cCc vs)).1)
    (pull := (rowOf (({} : FlushesRs).memory (prod cFp cOc 0) cCc vs)).2)
    (X := fun s => formBlocks ((s.forms.drop 3).headD none))
    (sk := fun s => { s with forms := s.forms.take 3 }) (ws := [(216, 24)]) (resM := resM6)
    (fun σ s => hmem _ 0 σ _ _ _ _ _ _ _ _ le_rfl) hC hSr (p := 2)
    (by decide) rfl rfl rfl rfl hA hstd hm (by rw [show c9.i = 825 from rfl]; exact hpc) hF
    (fun s hat => ?_) (fun s _ => blkIn_short (by decide) (by decide))
    (show ∀ w ∈ [(424, 48), (216, 24)], w.1 + w.2 ≤ 688 + 8 by decide) m17_call m17_cov hr1
    (show ∀ q ∈ [(40, 24), (64, 24), (88, 24)], ∀ w ∈ [(424, 48), (216, 24)], q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1 by
      decide)
    (show ∀ q ∈ [(40, 24), (64, 24), (88, 24)], q.1 + q.2 ≤ 688 + 8 by decide) (fun d2 q hq => nomatch hq)
        (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun σ s d2 hq => ?_) (fun d2 => hA.p.2.1.1.gC fun i hi => ⟨by simp [exOf, resM6]; omega, rfl⟩)
  · -- the records the call keeps
    obtain ⟨hat0, -, hbs⟩ := hsplit s hat
    refine ⟨hkeep _ hat0, ?_⟩
    rw [hbs]
    refine List.perm_iff_count.mpr fun a => ?_
    simp [GShape.blocks, FlushesShape.blocks, FormssShape.blocks, List.count_append]
    omega
  · -- `memory`'s precondition
    obtain ⟨hat0, hfA, hbs⟩ := hsplit s hat
    obtain ⟨hfl, hcap⟩ := hat.2.2.1 (flM2 op) rfl
    let tA := (s.forms.drop 3).headD none
    let tv := s.forms.take 3
    let bl := s.fl.push.buf.block 24 ++ s.fl.pull.buf.block 24 ++ (formBlocks tA ++ tv.flatMap formBlocks)
    let rest := rowsBlocks s.fl ++ GShape.blocks { rT op vs with fl := none, fs := [] } { s with forms := [] }
    have hL : ([] ++ s.blocks (rTA op vs)).Perm (bl ++ rest) := by
      rw [List.nil_append, hbs]
      refine List.perm_iff_count.mpr fun a => ?_
      simp [bl, rest, tA, tv, GShape.blocks, FlushesShape.blocks, FormssShape.blocks, List.count_append]
      omega
    have hsub : ∀ x ∈ bl, x ∈ [] ++ s.blocks (rTA op vs) :=
      fun x hx => hL.mem_iff.mpr (List.mem_append_left _ hx)
    have hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((hL.pairwise_iff fun {a b} h => Tables.apart_symm h).mp (live_pairwise hrt hperm)).sublist
        (List.sublist_append_left _ _)
    obtain ⟨hE, hSelf, hArgs, hCon⟩ := flushesArgsA h hC hSr hrt hrsp1 hk0 hkm
      hdf (ws := [(424, 48), (216, 24), (40, 72)]) (by decide) (by decide) hfl hcap
      (bl := formBlocks tA ++ tv.flatMap formBlocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact Tables.formBlocks_pos hx
        · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
          exact Tables.formBlocks_pos ht) hbp
    -- the values: three records at 40, of height `0`
    obtain ⟨-, -, -, hl, h5⟩ := hat0
    have hl3 : tv.length = 3 := hl
    have hoff : ∀ x y, off (frB 688 m0 + BitVec.ofNat 64 x) y = off (frB 688 m0) (x + y) := fun x y => by
      rw [Term.off_add, off]
    have hslice : FormSliceAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) vs.toList tv := by
      refine ⟨by rw [hl3]; simp, fun i h h' => ?_⟩
      have hi : i < 3 := by simpa using h
      have := (h5 i (by simpa [memVals] using hi) h').1
      rw [memVals_get 40 vs i hi] at this
      rw [hoff]
      exact this
    have hhts : HeightsAt st1.data.dmem (frB 688 m0 + BitVec.ofNat 64 40) 3 0 := fun i hi => by
      have h' := (h5 i (by simpa [memVals] using hi) (by rw [hl3]; exact hi)).2
      rw [memVals_get 40 vs i hi] at h'
      obtain ⟨h0, hu, hle⟩ := h' (by interval_cases i <;> simp) 0 (by decide)
      refine ⟨h0, ?_, hle⟩
      rw [hoff, show 40 + (24 * i + 8) = 40 + 24 * i + (24 * 0 + 8) by omega, ← hoff, ← off]
      exact hu
    show MemoryPre rt (memoryStack Sr 0) 0 σ s.fl.push.buf s.fl.pull.buf (flM2 op).push.length
      (flM2 op).pull.length (prod cFp cOc 0) tA vs tv st1.data
    unfold MemoryPre
    rw [hrdi1, hrsi1, hrcx1]
    refine ⟨hE, hSelf, hfA, hslice, fun i hi => ⟨0, ?_, le_refl _⟩, hhts, hArgs,
      hCon.sub fun r hr => List.mem_append_left _ hr⟩
    obtain rfl : i = 0 := by omega
    rw [Term.off_add]
    exact hH
  · -- `memory`'s postcondition, its row
    simp only [MemoryPost, hrdx, hrdi1] at hq
    exact hq

/-! ## The copy, `drop_glue::<[Form]>` and the return -/

/-- **The `Flushes` copied to the result and `drop_glue::<[Form]>(values, 3)`**, from `c9` to `c10`: the leaf writes
the result alone (`Held.leafW`); the call frees the values' trees, the `Flushes` kept. -/
theorem c9_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {vs : Vector FormRs 3} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 c9 (Held rt σ0 m0 688 (GA 15) (rT9 op vs) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 c10
      (Held rt σ0 m0 688 (GA 15) (rT10 op vs) []) g' st') st := by
  have hS : 688 ≤ S := by omega
  have hC := ctx h hS
  have hstdR := std_res h hC hA rfl
  have hstd := hstdR.regsOk
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wC9 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := c9_regs
  have hwi := callOk2_within c9_call
  have hF := Held.leafW hC hA hA.p hstd (blkIn_short (by decide) (by decide)) (W := [1])
    (fun i hi => by rw [List.mem_singleton] at hi; subst hi; decide) hstdR.got hm hwi (by decide)
    (by rw [rT9_recs]; exact c9_writes) (by unfold RecsIn; rw [rT9_recs]; decide)
  have hrdi1 : reg st1.data .rdi = frB 688 m0 + BitVec.ofNat 64 40 := (hm.regs .rdi _ hr2).trans (hstd.ptr 40)
  have hr9 : rT9 op vs = { rT10 op vs with fs := (rT10 op vs).fs ++ memVals 40 vs } := rfl
  -- the records' shape: the values, then the `Flushes`
  have hsplit : ∀ s, GAt (rT9 op vs) st1.data.dmem (frB 688 m0) s →
      GAt (rT10 op vs) st1.data.dmem (frB 688 m0) { s with forms := [] } ∧ s.forms.length = 3 ∧
        (∀ i (h : i < 3) (h' : i < s.forms.length), FormAt st1.data.dmem (off (frB 688 m0) (40 + 24 * i))
          (vs.toList[i]'(by simpa using h)) s.forms[i]) ∧
        s.blocks (rT9 op vs) = GShape.blocks (rT10 op vs) { s with forms := [] } ++ s.forms.flatMap formBlocks :=
    fun s hat => by
      rw [hr9] at hat
      obtain ⟨hat0, hl, hts, hbs⟩ := Tables.GAt.split (rk := rT10 op vs) hat
      simp only [show (rT10 op vs).fs.length = 0 from rfl, List.take_zero, List.drop_zero] at hat0 hl hts hbs
      refine ⟨hat0, hl, fun i hi hi' => ?_, by rw [hr9]; exact hbs⟩
      have := hts i (by simp [memVals]; omega) hi'
      simp only [memVals_get 40 vs i hi] at this
      exact this
  refine held_call (l := dropFormsLabel) (B := c10) (p := 2) (σs := []) (res := []) (resM := [])
    (padF := fun _ => []) (r := rT9 op vs) (rk := rT10 op vs) (r' := rT10 op vs) (ws := [])
    (Pc := fun σ s => DropFormsPre rt Sr σ vs.toList s.forms) (Qc := fun σ s => DropFormsPost rt Sr σ s.forms)
    (fun σ s m hP => (hdrop σ _ s.forms m hP).mono fun _ h => .inl h) hC hSr (by decide) rfl hA hstd hm
    (by rw [show c10.i = 834 from rfl]; exact hpc) hF
    (fun w hw => nomatch hw) c9_call c9_cov hr1 (fun _ _ _ h => nomatch h)
    (show ∀ q ∈ [(424, 48)], q.1 + q.2 ≤ 688 + 8 by decide)
    (fun d2 q hq => nomatch hq) (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_)
    (fun d2 => hA.p.2.1.gC fun i hi => ⟨by simp [exOf], rfl⟩)
  · -- `drop_glue`'s precondition
    obtain ⟨-, hl, hts, hbs⟩ := hsplit s hat
    have hsub : ∀ x ∈ s.forms.flatMap formBlocks, x ∈ [] ++ s.blocks (rT9 op vs) := fun x hx => by
      rw [List.nil_append, hbs]
      exact List.mem_append_right _ hx
    have hbp : (s.forms.flatMap formBlocks).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
      have := live_pairwise hrt hperm
      rw [List.nil_append, hbs] at this
      exact (List.pairwise_append.mp this).2.1
    obtain ⟨-, hno, hlive, hdisj⟩ := callee_env hC hSr hrsp1 hrt hk0 (ws := [(40, 72)]) (by decide)
      (List.pairwise_singleton _ _) (bl := s.forms.flatMap formBlocks)
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx), by
        obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
        exact Tables.formBlocks_pos ht⟩) (Kept.refl _) hbp
    have hfa : frameAreas 688 m0 [(40, 72)] = [(reg st1.data .rdi, 24 * vs.toList.length)] := by
      simp [frameAreas, hrdi1]
    rw [hfa] at hno hdisj
    refine ⟨(frame_callee h hC hSr hrsp1 hk0 hrt).1, hdf, ?_, by rw [hl]; simp, fun i hi hi' => ?_, hlive, hno,
      hdisj⟩
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
      simp [Sym.eval]
    · have hi3 : i < 3 := by simpa using hi
      rw [hrdi1, Term.off_add]
      have := hts i hi3 hi'
      rwa [off] at this
  · -- the call: the trees freed, the `Flushes` kept
    obtain ⟨hat0, -, -, hbs⟩ := hsplit s hat
    refine ⟨{ s with forms := [] }, s.forms.flatMap formBlocks, [], hat0, ?_, blkIn_short (by decide) (by decide),
      fun σ d2 ⟨σ', hpost, hlv, hdf2⟩ => ⟨σ', [], _, hpost, fun a h => .inr h, fun a h hn => absurd h hn,
        ⟨_, [], [], ⟨σ'.live, hlv, by simp⟩, by simp, by simp⟩, (fun b hb => by cases hb), hdf2.1, hdf2.2,
        fun _ hsk => ⟨_, hsk, by simp⟩⟩⟩
    rw [hbs, List.nil_append]
    exact List.perm_append_comm

/-- Where a run of `flushes_arith` ends: the return with `FlushesArithPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (mul : Bool) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FlushesArithPost rt S σ0 mul m0 st.data) ∨ AtStop st

/-- **The return**, from `c10`: the result holds the frame's `Flushes`, `flushesArithRs opcode multiply` (`hres`); its
blocks the call's new live blocks; memory changed only in the result, the runtime's memory, the stack and what was
unmapped. -/
theorem c10_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {vs : Vector FormRs 3} (hres : flT op vs = flushesArithRs (reg m0 .rsi).toNat mul) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 c10 (Held rt σ0 m0 688 (GA 15) (rT10 op vs) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 mul m0) st := by
  have hC := ctx h hS
  have hstdR := std_res h hC hA rfl
  have hb0 := hstdR.regsOk.frame' (k := k) (d := st.data)
  have hb1 : (c10.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 48) := by
    show (c10.regions g)[1]? = _
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    rw [Cut.regions_get, show c10.rs = [(17, 696), (5, 48)] from rfl, ← h5]
    rfl
  obtain ⟨hdf, -, -, σ, s, hrt, hperm, hnb, hat⟩ := hA.p
  -- the shape: the `Flushes` alone
  obtain ⟨⟨⟨ht, -⟩, hv, -⟩, -, hfl, hfs, -⟩ := hat
  have hblk : s.blocks (rT10 op vs) = s.fl.blocks := by
    obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
    simp only at ht hv hfs
    rw [List.length_eq_zero_iff.mp ht, List.length_eq_zero_iff.mp hv, List.length_eq_zero_iff.mp hfs]
    simp [GShape.blocks, Tables.tabsBlocks]
  obtain ⟨hflA, hcap⟩ := hfl (flT op vs) rfl
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wC10 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) c10_exit
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf c10_within
  have hdd : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
    hs a fun ⟨_, hq, _⟩ => by cases hq
  have hrt' : RtOk rt σ0 m0 σ st'.data :=
    Tables.RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ⟨_, hq, _⟩ => by cases hq
  -- the result: the frame's `Flushes`, word for word (the ghosts 70 to 75)
  have hsame : Same st.data.dmem st'.data.dmem (off (frB 688 m0) 424) (reg m0 .rdi) 48 := fun i hi => by
    obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
    have hj : j < 6 := by omega
    have h1 := known_byte hA hm (w := ⟨1, 8 * j, 8, .var (70 + j)⟩)
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
      hb1 (by simp only; omega) (fun _ _ => by rw [c10_mem]; rfl) t ht
    have h0 := known_byte hA hm (w := ⟨0, 424 + 8 * j, 8, .var (70 + j)⟩)
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
      hb0 (by simp only; omega) (fun _ _ => by rw [c10_mem]; rfl) t ht
    rw [h1, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← hdd, show 424 + (8 * j + t) = 424 + 8 * j + t by omega, h0]
  have hres1 : FlushesAt st'.data.dmem (reg m0 .rdi) (flushesArithRs (reg m0 .rsi).toNat mul) s.fl := by
    rw [← hres]
    exact hflA.move hsame fun p _ => hdd p
  -- the memory of the entry, outside what the function may write
  have hfr := exit_frame (R := InRange (reg m0 .rdi) 48) hC hA hstdR (fun i hi b n hb j hj => by
      rw [List.mem_singleton] at hi
      subst hi
      have hb' : (c10.envAt k g st.data).regions[1]? = some (b, n) := hb
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact inRange_add hj) c10_ex e4
  have hlv : σ.live.Perm (s.fl.blocks ++ σ0.live) := by rw [List.nil_append, hblk] at hperm; exact hperm
  have hpw : s.fl.blocks.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
    have := live_pairwise hrt hperm
    rwa [List.nil_append, hblk] at this
  have hnb' : ∀ x ∈ s.fl.blocks, NewBlk σ0 m0 σ st'.data x.1 x.2 := fun x hx =>
    (hnb x (by rw [List.nil_append, hblk]; exact hx)).kept hk
  obtain ⟨-, ⟨hnw, -⟩, -, -⟩ := res_facts h
  refine .done _ (.inl ⟨e1, e2, σ, s.fl, ⟨rtPost_saved e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1, hfr.mono fun a h => ?_,
    fun a ha => ?_, hrt'.1.2.2, hrt'.threads⟩, hres1, hcap, ⟨fun x hx => ⟨(hnb' x hx).1, (hnb' x hx).2.1, fun i hi =>
      ⟨((hnb' x hx).2.2 i hi).1.imp_right .inl, ((hnb' x hx).2.2 i hi).2, newBlk_not_stack hC (hnb' x hx) hi⟩⟩,
      hpw, hlv⟩, fun p ⟨r, hr, hp⟩ ho => ?_, (df_leaf hm).trans hdf, hrt'.hole⟩)
  · rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact absurd h not_inRegions_nil
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [List.mem_singleton] at hr
    subst hr
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    exact mine_not_own hrt' (res_mine h hC hi) ho

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
