module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Loops
public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Cnt
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Recs
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Lab
import ProverAsm.Heavy

/-!
# `tables`' phase A: the last pushes, and the phase

From `aF4' 29` the leaf pushes `cnt_29` (pending at the frame's 1416) into slot 135 and `"cnt_bc"` (pending at 432)
into slot 136, writes the length 137 to the frame's 1192, and reaches `bA` (directive 258), phase B's entry: the
columns a `Vec<String>` at the frame's 1176 holding `keccakColumnsRs`, B's records `rB0` (`exit_step`). `phaseA`
chains phase A from `tables`' entry to `bA`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- At `bA` the columns' capacity (ghost 54) is 137 and their pointer (ghost 55) the buffer, region 53. -/
abbrev σX : List (Nat × Sym) := [(54, .lit 137), (55, .ptr 53 0)]

/-- The records at `aF4' 29`: 135 names, `"cnt_bc"` and `cnt_29` pending. -/
abbrev rX : ARecs := rA 135 (cbP ++ [(1416, "cnt_" ++ displayUsize 29)])

/-- The exit's leaf, from `aF4' 29`: the two pushes, the length, the edge to `bA`. -/
def chkExit : Bool :=
  (Std0 (aF4' 29) && Std0 bA && LabsOk (aF4' 29) && decide ((aF4' 29).rs.take 10 = rsGb false) &&
    decide (bA.rs.take 10 = rsGb false) && decide (bA.aliases = []) && decide (bA.bounds = alignedG) &&
    decide ((aF4' 29).born = [6, 53]) && decide ((aF4' 29).rs[53]? = some (104, 3288)) &&
    decide ((aF4' 29).rs.length ≤ 54) && (aF4' 29).words.contains ⟨0, 1176, 8, .lit 137⟩ &&
    (aF4' 29).words.contains ⟨0, 1184, 8, .ptr 53 0⟩ && cbW.all fun w => (aF4' 29).words.contains w) &&
  match run code jt cutsA (aF4' 29).i (aF4' 29).S with
  | some [⟨[], S0, .at 258⟩] =>
    edgeOk2 σX (aF4' 29) bA bA.rs.length S0 [(0, 0, 2064), (53, 3240, 3288)] &&
      ((aF4' 29).dirty ++ [(0, 0, 2064), (53, 3240, 3288)]).all (coveredP σX [] (aF4' 29) bA 10) &&
      copied S0 53 3240 0 1416 3 && wrote S0 53 3264 (.lit 6) && wrote S0 53 3272 (.var 103) &&
      wrote S0 53 3280 (.lit 6) && wrote S0 0 1192 (.lit 137) &&
      ((rA 137 []).recs.all fun q => untouched S0 0 q.1 q.2)
  | _ => false

theorem chkExit_ok : chkExit = true := by decide +kernel

theorem names_last : keccakColumnsRs.take 137 = keccakColumnsRs.take 135 ++ ["cnt_" ++ displayUsize 29, "cnt_bc"] ∧
    keccakColumnsRs.take 137 = keccakColumnsRs := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The columns as phase B has them**: A's records with all 137 names, the length 137 at the frame's 1192, are
B's at its entry (`rB0`), for ghosts with A's result's buffer (ghost 22). -/
theorem afacts_rB0 {g g' : Nat → BitVec 64} {d : MachineData} (h : AFacts rt σ0 m0 (rA 137 []) [] g d)
    (h22 : g' 22 = g 22) (hlen : UsizeAt d.dmem (off (fr0 m0) 1192) 137) : GFacts rt σ0 m0 0 rB0 [] g' d := by
  obtain ⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩ := h
  have hcs := hat.1 rfl
  dsimp only at hcs
  rw [names_last.2] at hcs
  obtain ⟨⟨h0, h8, hle, hcap, hnz, hal⟩, hnl, hn⟩ := hcs
  have hp0 : s.pend = [] := List.length_eq_zero_iff.mp hat.2.1
  let s' : GShape := ⟨[], s.cols, s.names, ⟨⟨⟨0, 0⟩, []⟩, ⟨⟨0, 0⟩, []⟩⟩, [], []⟩
  have hbl : s'.blocks rB0 = s.blocks (rA 137 []) := by
    simp [s', GShape.blocks, AShape.blocks, tabsBlocks, hp0]
  have hb' : (fun g s => rB0.rb g ++ GShape.blocks rB0 s) g' s' = s.blocks (rA 137 []) := by
    simp only [GRecs.rb, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact hbl
  have hl137 : keccakColumnsRs.length = 137 := by rw [keccakColumnsRs_length]
  have hcols : ColumnsAt d.dmem (off (fr0 m0) 1176) keccakColumnsRs s.cols s.names := by
    refine ⟨⟨h0, by rw [off_offA]; exact h8, by rw [off_offA, hl137]; exact hlen, hle, hcap, hnz, hal⟩, hnl, hn⟩
  have hgat : GAt rB0 d.dmem (fr0 m0) s' :=
    ⟨⟨⟨rfl, fun i h => absurd h (by simp)⟩, ⟨rfl, fun i h => absurd h (by simp)⟩⟩, fun _ => hcols,
      ⟨fun f hf => absurd hf (by simp), rfl, fun i h => absurd h (by simp)⟩⟩
  refine ⟨⟨hdf, ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; rw [h22]; exact hP, fun i hi => absurd hi (by omega)⟩,
    σ, s', hrt, by rw [hb']; exact hperm, by rw [hb']; exact hnb, hgat⟩, fun x hx => by cases hx⟩

/-- **The exit's leaf**, from `aF4' 29` to `bA`: `cnt_29` and `"cnt_bc"` pushed, the length 137 at the frame's 1192,
phase B's records `rB0`. -/
theorem exit_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 (aF4' 29) (fun g d =>
      AFacts rt σ0 m0 rX [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bA (GFacts rt σ0 m0 0 rB0 []) g' st') st := by
  have hc := chkExit_ok
  unfold chkExit at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true, and_assoc] at hc
  obtain ⟨hA0, hB0, hlO, hr10, hBr10, hBal, hBb, hborn, h53, h54, hw1, hw2, hcb, hc⟩ := hc
  split at hc
  case h_2 => cases hc
  rename_i S0 hw
  simp only [Bool.and_eq_true, and_assoc] at hc
  obtain ⟨hok, hcv, hcp, h3264, h3272, h3280, h1192, hun⟩ := hc
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) hw ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E0 := (aF4' 29).envAt k g st.data
  have h53e : E0.regions[53]? = some (g 104, 3288) := region_of h53
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hnw53 : NoWrap (g 104) 3288 := hA.wf.noWrap 53 _ _ h53e
  have hF := hA.p.1
  have hcol : ∀ s, AAt rX st.data.dmem (fr0 m0) s → s.cols = ⟨137, g 104⟩ := fun s hat =>
    cols_of hA hA0 h53e hw1 hw2 (fun _ _ => rfl) (fun _ _ => rfl) rfl hat
  have hlit : ∀ v : Nat, v < 2 ^ 64 → ((Sym.lit v).eval E0).toNat = v := fun v hv => by
    show (BitVec.ofNat 64 v).toNat = v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  -- the cut's words: `"cnt_bc"`'s `String` at 432
  have hcw : ∀ o v, (⟨0, o, 8, v⟩ : Write) ∈ cbW →
      UsizeAt st.data.dmem (fr0 m0 + BitVec.ofNat 64 o) (v.eval E0).toNat := fun o v h => by
    have := usizeAt_of_bytes (d := st.data.dmem) (a := E0.base 0 + BitVec.ofNat 64 o) (x := v.eval E0) fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA.m.known _ (hcb _ h) i hi
    rwa [Env.base_eq hb0] at this
  have c432 := hcw 432 (.lit 6) (by simp [cbW])
  have c440 := hcw 440 (.var 103) (by simp [cbW])
  rw [hlit 6 (by norm_num)] at c432
  -- the leaf's words
  have u3264 := usize_leaf (off := 3264) hm h53e (by omega) (wrote_spec h3264)
  have u3272 := usize_leaf (off := 3272) hm h53e (by omega) (wrote_spec h3272)
  have u3280 := usize_leaf (off := 3280) hm h53e (by omega) (wrote_spec h3280)
  have u1192 := usize_leaf (off := 1192) hm hb0 (by omega) (wrote_spec h1192)
  rw [hlit 6 (by norm_num)] at u3264 u3280
  rw [hlit 137 (by norm_num)] at u1192
  have hsame : Same st.data.dmem st1.data.dmem (fr0 m0 + BitVec.ofNat 64 1416) (g 104 + BitVec.ofNat 64 3240) 24 := by
    have := copy_same hm h53e (od := 3240) (w := 3) (by omega) hcp (fun i hi => by
      rw [Env.base_eq hb0, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA.kept.getRt (frame_mine hpre hS (by omega)).not_own0 (frame_mine hpre hS (by omega)).1)
    rwa [Env.base_eq hb0] at this
  have hw := edgeOk2_within hok
  have hF1 : AFacts rt σ0 m0 (rA (135 + 2) (rX.pend.take 0)) [] g st1.data := by
    refine a_pushN (r := rX) (n := 135) (m := 0) (pad' := []) (xs := ["cnt_" ++ displayUsize 29, "cnt_bc"]) hpre hS hA
      hF hA0 h53e hcol rfl rfl (by decide) names_last.1 hm hw hun (fun q hq => ?_) fun s hat hag => ?_
    · simp only [rA_recs, List.take_zero, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl <;> decide
    have hl : s.pend.length = 2 := hat.2.1
    rcases hps : s.pend with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, rest⟩⟩⟩
    · rw [hps] at hl; cases hl
    · rw [hps] at hl; cases hl
    rotate_left
    · rw [hps] at hl; simp at hl
    have hstr0 : StringAt st.data.dmem (off (fr0 m0) 432) p0 "cnt_bc" :=
      hat.pend_get (i := 0) (p := (432, "cnt_bc")) rfl (by rw [hps]; rfl)
    have hstr1 : StringAt st.data.dmem (off (fr0 m0) 1416) p1 ("cnt_" ++ displayUsize 29) :=
      hat.pend_get (i := 1) (p := (1416, "cnt_" ++ displayUsize 29)) rfl (by rw [hps]; rfl)
    have hc6 : p0.cap = 6 := UsizeAt.unique hstr0.1 c432
    have hp103 : p0.ptr.toNat = ((Sym.var 103).eval E0).toNat := by
      have h8 := hstr0.2.1
      rw [off_offA] at h8
      exact UsizeAt.unique h8 c440
    have hagp : ∀ p ∈ p0.block 1 ++ p1.block 1, Agree st.data.dmem st1.data.dmem [p] := fun p hp q hq =>
      hag q (by
        obtain ⟨y, hy, hyq⟩ := hq
        rw [List.mem_singleton.mp hy] at hyq
        refine ⟨p, ?_, hyq⟩
        rw [hps, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.mem_append_right _ hp)
    have hb0' : BytesAt st1.data.dmem p0.ptr "cnt_bc".toUTF8.toList := fun i hi => by
      have hl' := String.length_toList_toUTF8 "cnt_bc"
      obtain ⟨y, hy, hyq⟩ := Buf.inBytes (size := 1) hstr0.2.2.2.1 (i := i) (by rw [hl'] at hi; omega)
      exact (hagp y (List.mem_append_left _ hy) _ ⟨y, List.mem_singleton_self _, hyq⟩).trans (hstr0.2.2.2.2.2.2 i hi)
    refine ⟨[p1, p0], rfl, fun i h _ => ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil] at h
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · show StringAt _ (off (g 104) 3240) p1 ("cnt_" ++ displayUsize 29)
        refine hstr1.move hsame fun q hq => ?_
        obtain ⟨y, hy, hyq⟩ := hq
        exact hagp y (List.mem_append_right _ hy) _ ⟨y, List.mem_singleton_self _, hyq⟩
      · show StringAt _ (off (g 104) 3264) p0 "cnt_bc"
        refine ⟨by rw [hc6]; exact u3264, ?_, ?_, hstr0.2.2.2.1, hstr0.2.2.2.2.1, hstr0.2.2.2.2.2.1, hb0'⟩
        · show UsizeAt _ (off (off (g 104) 3264) 8) _
          rw [off_offA, hp103]
          exact u3272
        · show UsizeAt _ (off (off (g 104) 3264) 16) _
          rw [off_offA, cntBc_bytes.1]
          exact u3280
    · exact List.perm_iff_count.mpr fun a => by
        simp only [rX, rA_blocks, hps, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.take_zero, List.count_append, List.nil_append]
        omega
  have h17 := (base0 hA hA0).1
  have h46 := g46_label hA hlO hr10
  have hbd := alignedG_ok (k := k) (d := st1.data) (g := gOf σX E0) hpre hS hB0 hBr10 h17 h46
  exact .done _ ⟨_, a_edgeS (A := aF4' 29) (B := bA) (p := bA.rs.length) (le_refl _) hBal hA hF
    (fun s hat => born53 (by rw [hborn]; simp) hr10 h53 rfl (hcol s hat) (no54 h54)) hm hpc hok hcv
    (by rw [hBb]; exact hbd) (P := GFacts rt σ0 m0 0 rB0 []) (afacts_rB0 hF1 rfl u1192)⟩

/-- **Phase A**, from `tables`' entry to phase B's entry `bA`: `keccak_columns`' 137 names a `Vec<String>` at the
frame's 1176 (B's records `rB0`), or a stop entry (a failed allocation). The callees: `malloc` (`Sr` bytes of
stack), `memcpy` (`Sm`), `format_inner` (`Sf`) and the names' chain's `size_hint`. -/
theorem phaseA (hp : Placed code k) {Sm Sf : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hcpy : MemcpySpec Sm) (hSm : Sm + 2064 ≤ S) (hfmt : FormatSpecI rt Sf) (hSf : Sf + 2064 ≤ S)
    (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) :
    Eventually (step1 Host.exe)
      (fun st => AtStop st ∨ ∃ g, AtT k S σ0 m0 bA (GFacts rt σ0 m0 0 rB0 []) g st) ⟨m0, Host.addrOf k⟩ := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (entA_step hp hpre hS) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (aE_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (aM0_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (aB0_step hp hhint hSh hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (aH1_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (aM1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (aB1_step hp hhint hSh hpre hA) fun st h => ?_
  obtain h | ⟨g', hA⟩ := h
  · exact .done _ (.inl h)
  have e : g' 104 = g 104 := hA.p.2.1
  have hA := hA.reP (P' := fun g'' d => AFacts rt σ0 m0 { rCb with ws := [] ++ hintWs } [(g' 104, 3288)] g'' d ∧
    (g'' 104).toNat % 8 = 0) ⟨by rw [e]; exact hA.p.1, hA.p.2.2⟩
  refine Eventually.bind (aH2_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (names_from hp hmal hSr hcpy hSm hpre 18 0 rfl (by omega) hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (loop_in hp hfmt hSf hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (loop_out hp hfmt hSf hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (loop_inw hp hfmt hSf hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (loop_cnt hp hfmt hSf hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact Eventually.mono (exit_step hp hpre hS hA) fun st h => .inr h

end

end

#guard_axioms phaseA

end ProverAsm.Bus.X64.LayoutTables.Tables
