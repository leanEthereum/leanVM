module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Hint
public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Start
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Lab

/-!
# `tables`' phase A: `"cnt_bc"` and the first `size_hint`

From `aB0` the leaf writes `"cnt_bc"` into its block (region 53) and its `String` at the frame's 432, which becomes a
record (`ARecs.pend`), builds the names' chain at the frame's 456 (from `.LCPI1172_0` to `.LCPI1172_2`) and calls
its `size_hint` (`aB0_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

sym_walk wAB0 := run code jt cutsA aB0.i (withRoA aB0 labWA).S

/-- From `aH1` on, `"cnt_bc"`'s block is its ghost 103, no longer a region. -/
abbrev σCb : List (Nat × Sym) := [(103, .ptr 53 0)]

theorem aB0_call :
    callOk2 σCb [] [] aB0 aH1 aH1.rs.length wAB0.S0 [(0, 0, 2064), (53, 0, 6)] [(0, 1416, 1440)] [] = true := by
  decide +kernel

theorem aB0_cov : (aB0.dirty ++ [(0, 0, 2064), (53, 0, 6)] ++ [(0, 1416, 1440)]).all
    (coveredP σCb (exOf [] []) aB0 aH1 aH1.rs.length) = true := by
  decide +kernel

theorem aB0_regs : wAB0.S0.reg .rsp = some (.ptr 0 0) ∧ wAB0.S0.reg .rdi = some (.ptr 0 1416) ∧
    wAB0.S0.reg .rsi = some (.ptr 0 456) := by
  decide +kernel

theorem aB0_iter : iterW.all (hasWord aB0 wAB0.S0) = true := by decide +kernel

/-- `"cnt_bc"`'s `String` at the frame's 432 and its six bytes in region 53. -/
theorem aB0_cb : wrote wAB0.S0 0 432 (.lit 6) = true ∧ wrote wAB0.S0 0 440 (.ptr 53 0) = true ∧
    wrote wAB0.S0 0 448 (.lit 6) = true ∧
    ((List.range 4).all fun t => findWrite 53 t wAB0.S0.mem == some (.lit 1601465955, t)) = true ∧
    ((List.range 2).all fun t => findWrite 53 (4 + t) wAB0.S0.mem == some (.lit 25442, t)) = true := by
  decide +kernel

theorem cntBc_bytes : "cnt_bc".utf8ByteSize = 6 ∧ "cnt_bc".toUTF8.toList =
    [byteOf (BitVec.ofNat 64 1601465955) 0, byteOf (BitVec.ofNat 64 1601465955) 1,
      byteOf (BitVec.ofNat 64 1601465955) 2, byteOf (BitVec.ofNat 64 1601465955) 3,
      byteOf (BitVec.ofNat 64 25442) 0, byteOf (BitVec.ofNat 64 25442) 1] := by
  decide +kernel

theorem aB0_std : Std0 aB0 = true ∧ Std0 aH1 = true ∧ DirtyG aB0 = true ∧ LabsA aB0 = true ∧ LabsOk aB0 = true ∧
    BornG aB0 = true ∧ aB0.rs.take 10 = rsGb false ∧ aH1.rs = aB0.rs.take aH1.rs.length ∧ aH1.aliases = [] ∧
    aH1.bounds = alignedG ∧ aB0.born = [6, 53] := by
  decide +kernel

theorem off_offA (a : BitVec 64) (o j : Nat) : off (off a o) j = off a (o + j) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The records after `"cnt_bc"`'s `String`. -/
abbrev rCb : ARecs := { vec := false, pend := [(432, "cnt_bc")] }

/-- **`"cnt_bc"` and the first `size_hint`**, from `aB0` to `aH1`. -/
theorem aB0_step (hp : Placed code k) (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 aB0 (fun g d => AFacts rt σ0 m0 { vec := false } [(g 103, 6)] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 aH1 (fun g d => AFacts rt σ0 m0 { rCb with ws := hintWs } [] g d ∧ True) g' st') st := by
  have hS : 2064 ≤ S := by unfold columnsHintStack at hSh; omega
  obtain ⟨hA0, hB0, hd, hlA, hlO, hbn, hr10, hBr, hBal, hBb, hborn⟩ := aB0_std
  refine walkA hp hpre hS hA hA0 hd hlA (ws := labWA) (fun w hw => .inr (.inl hw)) wAB0 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E0 := aB0.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hb53 : E0.regions[53]? = some (g 103, 6) := by
    show (aB0.regions g)[53]? = _
    rw [Cut.regions_get, show aB0.rs[53]? = some (103, 6) by decide +kernel]
    rfl
  have hw := callOk2_within aB0_call
  obtain ⟨c432, c440, c448, cb0, cb4⟩ := aB0_cb
  have hptr53 : (Sym.ptr 53 0).eval E0 = g 103 := by
    show E0.base 53 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb53]
    exact BitVec.add_zero _
  -- the leaf's words: `"cnt_bc"`'s `String` and bytes
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval E0).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have u432 : UsizeAt st1.data.dmem (off (fr0 m0) 432) 6 := by
    have := usize_leaf (off := 432) hm hb0 (by omega) (wrote_spec c432)
    rwa [hlit 6 (by norm_num)] at this
  have u440 : UsizeAt st1.data.dmem (off (off (fr0 m0) 432) 8) (g 103).toNat := by
    have := usize_leaf (off := 440) hm hb0 (by omega) (wrote_spec c440)
    rw [hptr53] at this
    rw [off_offA]
    exact this
  have u448 : UsizeAt st1.data.dmem (off (off (fr0 m0) 432) 16) 6 := by
    have := usize_leaf (off := 448) hm hb0 (by omega) (wrote_spec c448)
    rw [hlit 6 (by norm_num)] at this
    rw [off_offA]
    exact this
  have hbytes : BytesAt st1.data.dmem (g 103) "cnt_bc".toUTF8.toList := by
    have b0 := bytes_at (off := 0) (w := 4) hm hb53 (by omega) (fun t ht => by
      simpa using List.all_eq_true.mp cb0 t (List.mem_range.mpr ht))
    have b4 := bytes_at (off := 4) (w := 2) hm hb53 (by omega) (fun t ht => by
      simpa using List.all_eq_true.mp cb4 t (List.mem_range.mpr ht))
    rw [cntBc_bytes.2]
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have e : ∀ o t : Nat, g 103 + BitVec.ofNat 64 o + BitVec.ofNat 64 t = g 103 + BitVec.ofNat 64 (o + t) :=
      fun o t => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases i
    · have := b0 0 (by decide); rw [e] at this; exact this
    · have := b0 1 (by decide); rw [e] at this; exact this
    · have := b0 2 (by decide); rw [e] at this; exact this
    · have := b0 3 (by decide); rw [e] at this; exact this
    · have := b4 0 (by decide); rw [e] at this; exact this
    · have := b4 1 (by decide); rw [e] at this; exact this
  -- the leaf: `"cnt_bc"` a record
  obtain ⟨-, -, σ, s0, hrt, hperm, -, -⟩ := hA.p.1
  have hnz : g 103 ≠ 0 := by
    have hm' : (g 103, 6) ∈ σ.live := hperm.mem_iff.mpr (by simp)
    exact (hrt.1.2.1.2.2 _ hm').2.2.1
  have hstr : StringAt st1.data.dmem (off (fr0 m0) 432) ⟨6, g 103⟩ "cnt_bc" :=
    ⟨u432, u440, by rw [cntBc_bytes.1]; exact u448, by rw [cntBc_bytes.1], by norm_num, hnz, hbytes⟩
  have hF1 : AFacts rt σ0 m0 rCb [] g st1.data := by
    refine a_leaf (c := aB0) (r := { vec := false }) (r' := rCb) (pad := [(g 103, 6)]) (pad' := []) (Q := fun _ => True)
      hpre hS (hA.reP (P' := fun g' d => AFacts rt σ0 m0 { vec := false } [(g 103, 6)] g' d ∧ True) hA.p) hA0 hm hw
      (fun s _ a ha => ?_) (fun _ s _ _ _ hat _ =>
          ⟨⟨s.cols, s.names, [⟨6, g 103⟩]⟩, ⟨fun h => absurd h (by decide), rfl,
        fun i h _ => by
          obtain rfl : i = 0 := by simpa using h
          exact hstr, fun q h => absurd h (by simp)⟩, by
            have h0 : s.pend = [] := List.length_eq_zero_iff.mp hat.2.1
            simp [AShape.blocks, Buf.block, h0]⟩)
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
    · rw [hb53] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      refine .inr ⟨(g 103, 6), by simp, ?_⟩
      rw [inRange_iff (hA.wf.noWrap 53 _ _ hb53)]
      dsimp only at h1 h2 ⊢
      omega
  -- the call: `size_hint`
  refine a_hint (A := aB0) (B := aH1) (r := rCb) (pad := []) (σs := σCb) hhint hSh hpre hA0 hB0 hr10
      (by decide +kernel) hBr hlO
    hBal hBb hbn hA hm hpc hF1 aB0_call aB0_cov aB0_regs.1 aB0_regs.2.1 aB0_regs.2.2 aB0_iter
    (by decide) (by decide) (fun s hat j hj b sz hb i hi => ?_) (Q := fun _ => True) (fun _ => trivial)
    (fun d2 j h => by rcases h with rfl | rfl | rfl <;> rfl)
  rw [hborn] at hj
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
  rcases hj with rfl | rfl
  · rw [Cut.regions_get, show aB0.rs[6]? = some (22, 0) by decide +kernel] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    omega
  · have hb' : E0.regions[53]? = some (b, sz) := hb
    rw [hb53] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    -- the record's buffer is the block
    obtain ⟨-, hl, hstr', -⟩ := hat
    have h0 : 0 < s.pend.length := by rw [hl]; decide
    have hs0 := hstr' 0 (by decide) h0
    have hc : s.pend[0].cap = 6 := UsizeAt.unique hs0.1 u432
    have hp : s.pend[0].ptr = g 103 := BitVec.eq_of_toNat_eq (UsizeAt.unique hs0.2.1 u440)
    refine ⟨(g 103, 6), ?_, inRange_add hi⟩
    simp only [List.nil_append, AShape.blocks, List.mem_append, List.mem_flatMap]
    refine .inr ⟨s.pend[0], List.getElem_mem h0, ?_⟩
    simp [Buf.block, hc, hp]

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
