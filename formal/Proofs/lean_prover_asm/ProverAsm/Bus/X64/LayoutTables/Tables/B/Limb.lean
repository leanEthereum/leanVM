module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.ResS
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import ProverAsm.Bus.X64.LayoutTables.VcJt

/-!
# `tables`' phase B: the call of the closure `limb`

The message cells' loop calls `limb(e, o, high)` twice per cell, its result at the frame's 24 and then 280. The
closure is at the frame's 1032; its captures' pointers (1040 to 1064) point to the cell at 56, `val` (81) at 1280,
`in_odd` (79) at 1392 and `fill` at 1384; `high` is the byte at the frame's 8. `limbPre_of` builds `limb`'s
precondition; `g_limbL` is the walk to the call and the call, its result a record whose height word is a ghost of
the next cut, at most `1` (`FormPost`'s height clause), as `memory` needs it.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- Two ranges of the frame, apart as offsets, are apart. -/
theorem frameB_apart (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {a n b l : Nat} (ha : a < 2072) (hb : b < 2072)
    (h : a + n ≤ b ∨ b + l ≤ a) : Apart (fr0 m0 + BitVec.ofNat 64 a) n (fr0 m0 + BitVec.ofNat 64 b) l := by
  unfold Apart
  rw [frame_off hpre hS ha, frame_off hpre hS hb]
  omega

/-- **The constants a `Flushes` builder reads, for a callee** entered at the frame's base, apart from the frame's
ranges `ws`. -/
theorem fconsts_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a)
    {ws : List (Nat × Nat)} (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064) :
    FlushesConstsAt σ Sr (frameAreas m0 ws) d1 := by
  have hS : 2064 ≤ S := by omega
  have hT1 : Statement.TablesAt m0 S (clmulRodata ++ squareRodata) := hpre.2.2.2.2.2.2.2.1
  have hO1 := hpre.2.2.2.2.2.2.2.2.1
  have hT2 : Statement.TablesAt m0 S (stateDerivedRodata ++ flushesRodata) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  have hO2 : ∀ t ∈ stateDerivedRodata ++ flushesRodata, ∀ i < t.2.length,
      ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) := fun t ht =>
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t (List.mem_append_left _ ht)
  obtain ⟨hT1', hO1'⟩ := tables_callee hpre hSr hrt hrsp hrod hT1 hO1
  obtain ⟨hT2', hO2'⟩ := tables_callee hpre hSr hrt hrsp hrod hT2 hO2
  have hsub : ∀ ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata], ∀ t ∈ ts,
      t ∈ clmulRodata ++ squareRodata ∨ t ∈ stateDerivedRodata ++ flushesRodata := fun ts hts t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl
    · exact .inl (List.mem_append_left _ ht)
    · exact .inl (List.mem_append_right _ ht)
    · exact .inr (List.mem_append_left _ ht)
    · exact .inr (List.mem_append_right _ ht)
  have hapT : ∀ {L : List (Label × List UInt8)}, Statement.TablesAt m0 S L → ∀ t ∈ L,
      ∀ b ∈ frameAreas m0 ws, Apart b.1 b.2 (Kraken.label! t.1).toBitVec t.2.length := fun hT t ht b hb => by
    obtain ⟨-, -, hnw, hap⟩ := hT t ht
    unfold frameAreas at hb
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hb
    have := hw w hw'
    exact apart_symm (apart_frame_off hpre hS ⟨hnw, hap⟩ (by omega) (by omega))
  refine ⟨consts_callee hpre hSr hrt hrsp hrod (ws := ws) fun w hw' => by have := hw w hw'; omega,
    fun ts hts => ⟨fun t ht => (hsub ts hts t ht).elim (hT1' t) (hT2' t),
      fun b hb t ht => (hsub ts hts t ht).elim (fun h => hapT hT1 t h b hb) (fun h => hapT hT2 t h b hb),
      fun t ht => (hsub ts hts t ht).elim (hO1' t) (hO2' t)⟩⟩

/-- **`limb`'s precondition** at a callee entered at the frame's base: its result the frame's 24 bytes at `o` (24 or
280), the closure at 1032. -/
theorem limbPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : keccakLimbStack Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {o : Nat} (ho : o = 24 ∨ o = 280)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 o) (hrsi : reg d1 .rsi = fr0 m0 + BitVec.ofNat 64 1032)
    {cell fill : Nat} (hcell : cell < keccakStateCellsRs)
    (h1 : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 1040) (fr0 m0 + BitVec.ofNat 64 56).toNat)
    (h2 : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 1048) (fr0 m0 + BitVec.ofNat 64 1280).toNat)
    (h3 : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 1056) (fr0 m0 + BitVec.ofNat 64 1392).toNat)
    (h4 : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 1064) (fr0 m0 + BitVec.ofNat 64 1384).toNat)
    (hc : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 56) cell)
    (hv : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 1280) 81)
    (hi : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 1392) 79)
    (hf : UsizeAt d1.dmem (fr0 m0 + BitVec.ofNat 64 1384) fill)
    {e e' : Option Nat} (he : OptIs (reg d1 .rdx) (reg d1 .rcx) e) (he' : OptIs (reg d1 .r8) (reg d1 .r9) e')
    (hle : ∀ n ∈ e, keccakInRs + n < 2 ^ 64) (hle' : ∀ n ∈ e', keccakInRs + n < 2 ^ 64) {high : Bool}
        (hh : WordAt d1.dmem (fr0 m0 + BitVec.ofNat 64 8) 1 high.toNat) :
    KeccakLimbPre rt (keccakLimbStack Sr) σ cell 81 79 fill e e' high d1 := by
  have hS : 2064 ≤ S := by unfold keccakLimbStack layoutLimbStack at hSr; omega
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  have hoff : ∀ x y : Nat, off (fr0 m0 + BitVec.ofNat 64 x) y = fr0 m0 + BitVec.ofNat 64 (x + y) := fun x y => by
    rw [off, addr_add]
  have hq : ∀ a n : Nat, 8 ≤ a → a + n ≤ 2064 → (a + n ≤ o ∨ o + 24 ≤ a) →
      OffStack d1 (keccakLimbStack Sr) (fr0 m0 + BitVec.ofNat 64 a) n ∧
      Apart (fr0 m0 + BitVec.ofNat 64 a) n (fr0 m0 + BitVec.ofNat 64 o) 24 ∧
        ∀ i < n, ¬σ.own (off (fr0 m0 + BitVec.ofNat 64 a) i) := fun a n ha han hap =>
    ⟨((frame_regions hpre hSr hrt hrsp ha han).1 _ List.mem_cons_self).1,
      frameB_apart hpre hS (by omega) (by omega) hap, fun i hi => by
      rw [hoff]
      exact (frame_mine hpre hS (by omega)).not_own hrt⟩
  have hjr : ∀ i < 156, Rod σ0 S m0 ((Kraken.label! valueColumnJtLabel).toBitVec + BitVec.ofNat 64 i) := fun i hi =>
    rod_of_buf hpre (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
        (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hi
  have hjt : VcJtAt d1 (keccakLimbStack Sr) ∧ VcJtOwn σ :=
    ⟨vcJt_below hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (stack_facts hpre).1 hSr hrsp fun i hi => hrod _
        (hjr i hi),
      fun i hi => by
        rw [off]
        exact not_own_of hrt ((hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1.1 i hi)
            (by rw [← off]; exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi)⟩
  unfold KeccakLimbPre
  rw [hrsi, hrdi, hrsp]
  refine ⟨⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret⟩, hcell,
    ⟨fr0 m0 + BitVec.ofNat 64 56, fr0 m0 + BitVec.ofNat 64 1280, fr0 m0 + BitVec.ofNat 64 1392,
      fr0 m0 + BitVec.ofNat 64 1384, by rw [hoff]; exact h1, by rw [hoff]; exact h2, by rw [hoff]; exact h3,
      by rw [hoff]; exact h4, hc, hv, hi, hf, fun q hq' => ?_⟩, he, he', hle, hle', hh, fun i hi => ?_,
    frame_regions hpre hSr hrt hrsp (by omega) (by omega), fconsts_of hpre hSr hrt hrsp hrod (ws := [(o, 24)])
      fun w hw => by rw [List.mem_singleton.mp hw]; omega,
          hjt.1, hjt.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hoff]; exact hq 1040 32 (by omega) (by omega) (by omega)
    · exact hq 56 8 (by omega) (by omega) (by omega)
    · exact hq 1280 8 (by omega) (by omega) (by omega)
    · exact hq 1392 8 (by omega) (by omega) (by omega)
    · exact hq 1384 8 (by omega) (by omega) (by omega)
    · exact hq 8 1 (by omega) (by omega) (by omega)
  · rw [addr_add]
    exact hk0.getRt (frame_mine hpre hS (by omega)).not_own0 (frame_mine hpre hS (by omega)).1

/-- A byte a leaf wrote at the frame's 8, `0` or `1`, as a one-byte `WordAt`. -/
theorem highByte_wordAt {k : Nat}
    {c : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy d1)
    (hb0 : (c.envAt k g st.data).regions[0]? = some (fr0 m0, 2072)) {high : Bool}
    (hw : findWrite 0 8 Sy.mem = some (.lit high.toNat, 0)) :
    WordAt d1.dmem (fr0 m0 + BitVec.ofNat 64 8) 1 high.toNat := by
  have hb := bytes_at hm hb0 (off := 8) (w := 1) (v := .lit high.toNat) (by omega)
    (fun t ht => by obtain rfl : t = 0 := (by omega); exact hw) 0 (by decide)
  rw [BitVec.add_zero] at hb
  have h01 : ∀ b : Bool, (byteOf (BitVec.ofNat 64 b.toNat) 0).toNat = b.toNat := by decide
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
    rfl
  · simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      BitVec.add_zero, hb, Option.getD_some, pow_zero, Nat.mul_one, Nat.add_zero]
    exact h01 high

end

/-- A walk's leaf leaves the `Option<usize>` `e` in the registers `rt` (the tag) and `rv` (the value), as literals:
`None` a tag `0`, `Some n` a tag `1` and the value `n`. -/
def laneOk (Sy : SState) (rt rv : Reg64) : Option Nat → Bool
  | none => decide (Sy.reg rt = some (.lit 0))
  | some n => decide (Sy.reg rt = some (.lit 1)) && decide (Sy.reg rv = some (.lit n)) && decide (n < 2 ^ 64)

theorem optIs_of_laneOk [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {rt rv : Reg64}
    {e : Option Nat} (h : laneOk Sy rt rv e = true) : OptIs (reg d rt) (reg d rv) e := by
  cases e with
  | none =>
    have h1 : Sy.reg rt = some (.lit 0) := of_decide_eq_true h
    rw [show reg d rt = _ from hm.regs rt _ h1]
    rfl
  | some n =>
    simp only [laneOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [show reg d rt = _ from hm.regs rt _ h1, show reg d rv = _ from hm.regs rv _ h2]
    exact ⟨rfl, Nat.mod_eq_of_lt h3⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The words a walk to `limb` leaves: the captures' pointers, the cell, `val`, `in_odd` and `fill`. -/
def limbW (cell : Nat) : List Write :=
  [⟨0, 1040, 8, .ptr 0 56⟩, ⟨0, 1048, 8, .ptr 0 1280⟩, ⟨0, 1056, 8, .ptr 0 1392⟩, ⟨0, 1064, 8, .ptr 0 1384⟩,
    ⟨0, 56, 8, .lit cell⟩, ⟨0, 1280, 8, .lit 81⟩, ⟨0, 1392, 8, .lit 79⟩, ⟨0, 1384, 8, .var 34⟩]

/-- **`limb(e, o, high)`**, from a cut `A` of B (no blocks being filled) to `B`: the walk's call, its result the
frame's 24 bytes at `o`, a record of F's facts, its height word (the ghost `jh`, `B`'s word at `o + 8`) at most `1`.
The lanes' bounds (`keccakInRs` plus a lane below `2^64`) are a literal check on the literal lanes. -/
theorem g_limbL (hp : Placed code k) (hlimb : KeccakLimbSpec rt Sr) (hSr : keccakLimbStack Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {iA retA : Nat} {regsA : List (Reg64 × Sym)} {wA : List Write} {B : Cut2}
    {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState} {g : Nat → BitVec 64} {st : MachineState}
    (hw : run code jt cs iA (cutB iA regsA wA [] retA).S = some [⟨cnd, Sy, .call keccakLimbLabel B.i⟩])
    (hret : retA = B.i) (hA0 : Std0 (cutB iA regsA wA [] retA) = true) (hB0 : Std0 B = true)
    (hdg : DirtyG (cutB iA regsA wA [] retA) = true) (hlg : LimG (cutB iA regsA wA [] retA) [(0, 0, 2064)] = true)
    (hbn : BornG (cutB iA regsA wA [] retA) = true) (hAl : LabsOk (cutB iA regsA wA [] retA) = true)
    (hBr : B.rs = (cutB iA regsA wA [] retA).rs.take 50) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {o jh : Nat} (ho : o = 24 ∨ o = 280)
    (hok : callOk2 [] [] [(0, o + 8, jh)] (cutB iA regsA wA [] retA) B 50 Sy [(0, 0, 2064)] [(0, o, o + 24)] []
      = true)
    (hcv : ((cutB iA regsA wA [] retA).dirty ++ [(0, 0, 2064)] ++ [(0, o, o + 24)]).all
      (coveredP [] (exOf [] [(0, o + 8, jh)]) (cutB iA regsA wA [] retA) B 50) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : Sy.reg .rsi = some (.ptr 0 1032))
    {e e' : Option Nat} (he : laneOk Sy .rdx .rcx e = true) (he' : laneOk Sy .r8 .r9 e' = true)
    {cell : Nat} (hcell : cell < keccakStateCellsRs)
        (hlw : (limbW cell).all (hasWord (cutB iA regsA wA [] retA) Sy) = true)
    {high : Bool} (hhb : findWrite 0 8 Sy.mem = some (.lit high.toNat, 0))
    {r0 : GRecs} {fs : List (Nat × FormRs)} (hbuf : r0.buf = false) (hcl : r0.cl = clB)
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    (hz : o ∉ r0.hz)
    {Q : (Nat → BitVec 64) → Prop}
    (hA : AtT k S σ0 m0 (cutB iA regsA wA [] retA) (FS rt σ0 m0 r0 fs [] Q 12) g st)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + 12)) →
      gC [] [] [(0, o + 8, jh)] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 j = g j)
    (hQ : ∀ d2, Q g → Q (gC [] [] [(0, o + 8, jh)] ((cutB iA regsA wA [] retA).envAt k g st.data) d2))
    (hle : ∀ n ∈ e, keccakInRs + n < 2 ^ 64 := by decide +kernel)
    (hle' : ∀ n ∈ e', keccakInRs + n < 2 ^ 64 := by decide +kernel) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 B
      (FS rt σ0 m0 r0 (fs ++ [(o, keccakLimbRs cell 79 81 15 e e' high)]) []
        (fun g => Q g ∧ (g jh).toNat ≤ 1) 12) g' st') st := by
  have hS : 2064 ≤ S := by unfold keccakLimbStack layoutLimbStack at hSr; omega
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨by subst hret; rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 12 { r0 with fs := fs } (blksAt [] g)) hA.p.1
  have hb0 := frame_region (d := st.data) hA hA0
  have hwi := callOk2_within hok
  have hrod := rod_leaf hpre hS hA hA0 hdg hm hwi hlg
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => .inl h) hun hrec2
  have hreg : ∀ (r : Reg64) (x : Nat), Sy.reg r = some (.ptr 0 x) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 x := fun r x hr => by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show ((cutB iA regsA wA [] retA).envAt k g st.data).base 0 + BitVec.ofInt 64 ((x : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  -- the walk's words
  have hu : ∀ w ∈ limbW cell, UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 w.off)
      (w.v.eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat ∧ w.r = 0 := fun w hw' =>
    ⟨usize_has hA hm (List.all_eq_true.mp hlw w hw') (by
      have : w.r = 0 := by simp only [limbW, List.mem_cons, List.not_mem_nil, or_false] at hw'; rcases hw' with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [this]; exact hb0) (by simp only [limbW, List.mem_cons, List.not_mem_nil, or_false] at hw'; rcases hw' with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp), by
      simp only [limbW, List.mem_cons, List.not_mem_nil, or_false] at hw'; rcases hw' with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  have hptr : ∀ x : Nat, ((Sym.ptr 0 (x : Int)).eval ((cutB iA regsA wA [] retA).envAt k g st.data)) =
      fr0 m0 + BitVec.ofNat 64 x := fun x => by
    show ((cutB iA regsA wA [] retA).envAt k g st.data).base 0 + BitVec.ofInt 64 (x : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hfill : (g 34).toNat = 15 := gB_col (i := 3) (hcl ▸ hbuf ▸ hA.p.1.1.2.1) (by decide) (by decide)
  have u1 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1040) (fr0 m0 + BitVec.ofNat 64 56).toNat := by
    have h := (hu ⟨0, 1040, 8, .ptr 0 56⟩ (by simp [limbW])).1
    rw [← hptr 56]
    exact h
  have u2 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1048) (fr0 m0 + BitVec.ofNat 64 1280).toNat := by
    have h := (hu ⟨0, 1048, 8, .ptr 0 1280⟩ (by simp [limbW])).1
    rw [← hptr 1280]
    exact h
  have u3 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1056) (fr0 m0 + BitVec.ofNat 64 1392).toNat := by
    have h := (hu ⟨0, 1056, 8, .ptr 0 1392⟩ (by simp [limbW])).1
    rw [← hptr 1392]
    exact h
  have u4 : UsizeAt st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1064) (fr0 m0 + BitVec.ofNat 64 1384).toNat := by
    have h := (hu ⟨0, 1064, 8, .ptr 0 1384⟩ (by simp [limbW])).1
    rw [← hptr 1384]
    exact h
  have u5 := (hu ⟨0, 56, 8, .lit cell⟩ (by simp [limbW])).1
  have u6 := (hu ⟨0, 1280, 8, .lit 81⟩ (by simp [limbW])).1
  have u7 := (hu ⟨0, 1392, 8, .lit 79⟩ (by simp [limbW])).1
  have u8 := (hu ⟨0, 1384, 8, .var 34⟩ (by simp [limbW])).1
  have hcellN : ((Sym.lit cell).eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat = cell := by
    show (BitVec.ofNat 64 cell).toNat = cell
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold keccakStateCellsRs keccakReadsRs keccakCapCellsRs at hcell; omega)
  rw [hcellN] at u5
  have hfillE : ((Sym.var 34).eval ((cutB iA regsA wA [] retA).envAt k g st.data)).toNat = 15 := hfill
  rw [hfillE] at u8
  have hh := highByte_wordAt (m0 := m0) hm hb0 hhb
  have hjh : ∀ d2, gC [] [] [(0, o + 8, jh)] ((cutB iA regsA wA [] retA).envAt k g st.data) d2 jh =
      word d2.dmem (fr0 m0 + BitVec.ofNat 64 (o + 8)) := fun d2 => by
    simp only [gC, List.find?_nil, List.find?_cons, beq_self_eq_true]
    rw [Env.base_eq hb0]
  refine Eventually.mono (g_callM (Sr := keccakLimbStack Sr) (l := keccakLimbLabel) (B := B) (σs := [])
    (res := []) (resM := [(0, o + 8, jh)]) (padF := fun _ => []) (r := { r0 with fs := fs })
    (r' := { r0 with fs := fs ++ [(o, keccakLimbRs cell 79 81 15 e e' high)] })
    (Pc := fun σ => KeccakLimbPre rt (keccakLimbStack Sr) σ cell 81 79 15 e e' high)
    (Qc := fun σ => KeccakLimbPost rt (keccakLimbStack Sr) σ cell 81 79 15 e e' high)
    (fun σ => hlimb _ σ _ _ _ _ _ _ _ le_rfl) hSr hpre hA0 hB0 cutG_take10 (p := 50) (by decide) hBr hAl hBal hBb
    hbn hA hm hpc hF
    (fun s _ => cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => by simp [blksAt] at hx)
    (by omega) hok hcv hrsp hrdi hrec hrec2 hg (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp1 hk0 hdf hrdi1 => limbPre_of hpre hSr hrt hrsp1 hk0 hdf hrod ho hrdi1
      (hreg .rsi _ hrsi) hcell u1 u2 u3 u4 u5 u6 u7 u8
      (optIs_of_laneOk hm he) (optIs_of_laneOk hm he') hle hle' hh)
    (fun σ s d2 ⟨σ', n, hpost, hform, hNB, hht, hno, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := fun g' => Q g' ∧ (g' jh).toNat ≤ 1)
    (fun σ d2 ⟨σ', n, hpost, hform, hNB, hht, hno, hdf2⟩ => ⟨hQ d2 hA.p.2, ?_⟩) (hcG := rfl) (hbG := rfl))
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p⟩
  · -- the result a record at `o`
    rw [hreg .rdi _ hrdi] at hform
    obtain ⟨h1, h2⟩ := hat.push (o := o) (f := keccakLimbRs cell 79 81 15 e e' high) (by rw [off]; exact hform)
      (fun h => absurd h hz)
    exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm⟩
  · -- the height word: at most `1`
    rw [hjh d2]
    obtain ⟨h, hu', hle⟩ := hht 0 (by decide)
    rw [hreg .rdi _ hrdi, off, addr_add] at hu'
    rw [word_of_usizeAt hu', BitVec.toNat_ofNat]
    exact le_trans (Nat.mod_le _ _) hle

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
