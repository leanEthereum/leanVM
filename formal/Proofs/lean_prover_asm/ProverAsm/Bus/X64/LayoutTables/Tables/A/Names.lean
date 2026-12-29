module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Push
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Lab

/-!
# `tables`' phase A: `KECCAK_HEAD`'s names

The loop over `KECCAK_HEAD`'s 18 names, name `j` from `aN j`: `malloc` of its length (`aN_step`), a null block to
`raw_vec::handle_error`, a stop entry, else the block region 54 (`aNM_step`), `memcpy` of the name's bytes from its
label into it (`aNB_step`), and the push (`aNC_step`), to `aN (j + 1)` or, after name 17, to the `in_` loop's head
`aF1 0`. Each cut kind has one check over all `j < 18` (`chkN_ok` to `chkNC_ok`, by `decide +kernel`): the walk
from the cut and the facts the step reads from its leaf and from the cuts. `names_loop` chains the steps from `aN 0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- Name `j`'s pair in `KECCAK_HEAD`'s table (region 10): its label and its length. -/
def khW (j : Nat) : List Write := [⟨10, 16 * j, 8, .label (nameLab j)⟩, ⟨10, 16 * j + 8, 8, .lit (nameLen j)⟩]

/-- Name `j`'s bytes. -/
def nameBytes (j : Nat) : List UInt8 := (keccakHeadNames.getD j ("", [])).2

/-- The cut after name `j`'s push: name `j + 1`'s loop head, or the `in_` loop's head after the last. -/
def nxt (j : Nat) : Cut2 := if j = 17 then aF1 0 else aN (j + 1)

theorem khW_sub : ∀ j < 18, ∀ w ∈ khW j, w ∈ labWB := by decide +kernel

/-- Name `j` as `keccak_columns` has it: `KECCAK_HEAD`'s name `j`, its bytes, its length. -/
theorem name_rs : ∀ j < 18, (keccakColumnsRs.getD j "").toUTF8.toList = nameBytes j ∧
    (keccakColumnsRs.getD j "").utf8ByteSize = nameLen j ∧ 0 < nameLen j ∧ nameLen j < 64 ∧
    j < keccakHeadNames.length ∧ (nameBytes j).length = nameLen j := by
  decide +kernel

/-! ## The checks -/

/-- The walk from `aN j`: `malloc` of name `j`'s length. -/
def chkN (j : Nat) : Bool :=
  (Std0 (aN j) && Std0 (aNM j) && DirtyG (aN j) && LabsA (aN j) && LabsOk (aN j) && BornG (aN j) &&
    decide ((aN j).rs.take 10 = rsGb false) && decide ((aNM j).rs = (aN j).rs) && decide ((aNM j).aliases = []) &&
    decide ((aNM j).bounds = alignedG) && decide ((aN j).born = [6, 53]) &&
    decide ((aN j).rs[53]? = some (104, 3288)) && decide ((aN j).rs.length ≤ 54) && (aN j).words.contains
        ⟨0, 1176, 8, .lit 137⟩ &&
    (aN j).words.contains ⟨0, 1184, 8, .ptr 53 0⟩) &&
  match run code jt cutsA (aN j).i (withRoA (aN j) (khW j)).S with
  | some [⟨[], S0, .call "malloc" 107⟩] =>
    callOk2 [] [(.rax, 105)] [] (aN j) (aNM j) (aN j).rs.length S0 [(0, 0, 2064)] [] [] &&
      ((aN j).dirty ++ [(0, 0, 2064)] ++ []).all
        (coveredP [] (exOf [(.rax, 105)] []) (aN j) (aNM j) (aN j).rs.length) &&
      decide (S0.reg .rsp = some (.ptr 0 0)) && decide (S0.reg .rdi = some (.lit (nameLen j))) &&
      ((rA j cbP).recs.all fun q => untouched S0 0 q.1 q.2)
  | _ => false

/-- The walk from `aNM j`: a null block to `handle_error`, else on to `aNB j`. -/
def chkNM (j : Nat) : Bool :=
  (Std0 (aNM j) && Std0 (aNB j) && LabsOk (aNM j) && BornG (aNM j) && decide ((aNM j).rs.take 10 = rsGb false) &&
    decide ((aNB j).rs = (aNM j).rs ++ [(105, nameLen j)]) && decide ((aNM j).rs.length ∈ (aNB j).born) &&
    decide ((aNB j).aliases = []) && decide ((aNB j).bounds = alignedG) &&
    decide (∀ q ∈ (aNM j).rs, 0 < q.2 ∨ q = (22, 0)) && decide (∀ q ∈ (aNM j).dirty, q ∈ (aNB j).dirty) &&
    decide ((aNM j).born = [6, 53]) && decide ((aNM j).rs[53]? = some (104, 3288)) &&
    decide ((aNM j).rs.length ≤ 54) &&
    (aNM j).words.contains ⟨0, 1176, 8, .lit 137⟩ && (aNM j).words.contains ⟨0, 1184, 8, .ptr 53 0⟩) &&
  match run code jt cutsA (aNM j).i (aNM j).S with
  | some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 105) (.var 105)) (.lit 0), true)], _,
      .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 4230⟩,
      ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 105) (.var 105)) (.lit 0), false)], S0, .at 109⟩] =>
    edgeOk2 [] (aNM j) (aNB j) (aNM j).rs.length S0 [] && writesWithin S0 []
  | _ => false

/-- The walk from `aNB j`: `memcpy` of name `j` into its block. -/
def chkNB (j : Nat) : Bool :=
  (Std0 (aNB j) && Std0 (aNC j) && DirtyG (aNB j) && LabsOk (aNB j) && BornG (aNB j) &&
    decide ((aNB j).rs.take 10 = rsGb false) && decide ((aNC j).rs = (aNB j).rs) && decide ((aNC j).aliases = []) &&
    decide ((aNC j).bounds = alignedG) && decide (∀ i ∈ (aNB j).born, i = 6 ∨ i = 53 ∨ i = 54) &&
    decide ((aNB j).rs[53]? = some (104, 3288)) && decide ((aNB j).rs[54]? = some (105, nameLen j)) &&
    (aNB j).words.contains ⟨0, 1176, 8, .lit 137⟩ && (aNB j).words.contains ⟨0, 1184, 8, .ptr 53 0⟩ &&
    LimG (aNB j) [(0, 0, 2064)]) &&
  match run code jt cutsA (aNB j).i (aNB j).S with
  | some [⟨[], S0, .call "memcpy" 114⟩] =>
    callOk2 [] [] [] (aNB j) (aNC j) (aNB j).rs.length S0 [(0, 0, 2064)] [(54, 0, nameLen j)] [] &&
      ((aNB j).dirty ++ [(0, 0, 2064)] ++ [(54, 0, nameLen j)]).all
        (coveredP [] (exOf [] []) (aNB j) (aNC j) (aNB j).rs.length) &&
      decide (S0.reg .rsp = some (.ptr 0 0)) && decide (S0.reg .rdi = some (.ptr 54 0)) &&
      decide (S0.reg .rsi = some (.label (nameLab j))) && decide (S0.reg .rdx = some (.lit (nameLen j))) &&
      ((rA j cbP).recs.all fun q => untouched S0 0 q.1 q.2)
  | _ => false

/-- The walk from `aNC j`: the push, then `nxt j`. -/
def chkNC (j : Nat) : Bool :=
  (Std0 (aNC j) && Std0 (nxt j) && LabsOk (aNC j) && decide ((aNC j).rs.take 10 = rsGb false) &&
    decide ((nxt j).rs.take 10 = rsGb false) && decide ((nxt j).aliases = []) && decide ((nxt j).bounds = alignedG) &&
    decide (∀ i ∈ (aNC j).born, i = 6 ∨ i = 53 ∨ i = 54) &&
    decide ((aNC j).rs[53]? = some (104, 3288)) && decide ((aNC j).rs[54]? = some (105, nameLen j)) &&
    (aNC j).words.contains ⟨0, 1176, 8, .lit 137⟩ && (aNC j).words.contains ⟨0, 1184, 8, .ptr 53 0⟩) &&
  match run code jt cutsA (aNC j).i (aNC j).S with
  | some [⟨[], S0, .at i⟩] =>
    decide (i = (nxt j).i) &&
      edgeOk2 [] (aNC j) (nxt j) (nxt j).rs.length S0 [(0, 0, 2064), (53, 24 * j, 24 * j + 24)] &&
      ((aNC j).dirty ++ [(0, 0, 2064), (53, 24 * j, 24 * j + 24)]).all (coveredP [] [] (aNC j) (nxt j) 10) &&
      wrote S0 53 (24 * j) (.lit (nameLen j)) && wrote S0 53 (24 * j + 8) (.ptr 54 0) &&
      wrote S0 53 (24 * j + 16) (.lit (nameLen j)) &&
      ((rA (j + 1) cbP).recs.all fun q => untouched S0 0 q.1 q.2)
  | _ => false

theorem chkN_ok : ∀ j < 18, chkN j = true := by decide +kernel

theorem chkNM_ok : ∀ j < 18, chkNM j = true := by decide +kernel

theorem chkNB_ok : ∀ j < 18, chkNB j = true := by decide +kernel

theorem chkNC_ok : ∀ j < 18, chkNC j = true := by decide +kernel

theorem cbP_recs : ∀ n, ∀ q ∈ (rA n cbP).recs, q.1 + q.2 ≤ 2072 := by
  intro n q hq
  simp only [rA_recs, cbP, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A region of a cut, from its entry in `rs`. -/
theorem region_of {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat} (h : c.rs[r]? = some (j, n)) :
    (c.envAt k g d).regions[r]? = some (g j, n) := by
  show (c.regions g)[r]? = _
  rw [Cut.regions_get, h]
  rfl

/-- **Name `j`'s `malloc`**, from `aN j` to `aNM j`. -/
theorem aN_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {j : Nat} (hj : j < 18) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aN j) (fun g d => AFacts rt σ0 m0 (rA j cbP) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (aNM j)
      (fun g d => AMal rt σ0 m0 (rA j cbP) [] 105 (nameLen j) g d ∧ True) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have hc := chkN_ok j hj
  unfold chkN at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc] at hc
  obtain ⟨hA0, hB0, hd, hlA, hlO, hbn, hr10, hBr, hBal, hBb, hborn, h53, h54, hw1, hw2, hc⟩ := hc
  split at hc
  case h_2 => cases hc
  rename_i S0 hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  obtain ⟨hok, hcv, hrsp, hrdi, hun⟩ := hc
  refine walkA hp hpre hS hA hA0 hd hlA (ws := khW j) (fun w hw => .inl (khW_sub j hj w hw)) hw ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have h53e := region_of (k := k) (g := g) (d := st.data) h53
  have hF : AFacts rt σ0 m0 (rA j cbP) [] g st1.data :=
    AFacts.leafKeep hpre hS hA hA0 hm (callOk2_within hok) (fun h => .inl h) hun (cbP_recs j)
  obtain ⟨hs1, hs2⟩ := cols_same hA hA0 hm hun
  exact a_malloc (A := aN j) (B := aNM j) (r := rA j cbP) (j := 105) (sz := nameLen j) (padF := fun _ => [])
    hmal hSr hpre hA0 hB0 hr10 hBr hlO hBal hBb hbn hA hm hpc hF
    (fun s hat => born53 (by rw [hborn]; simp) hr10 h53 rfl (cols_of hA hA0 h53e hw1 hw2 hs1 hs2 rfl hat)
      (no54 h54))
    hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
        show (BitVec.ofNat 64 (nameLen j)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (name_rs j hj).2.2.2.1; omega)])
    (name_rs j hj).2.2.1
    (cbP_recs j) (fun d2 j' h => by rcases h with rfl | rfl | rfl <;> rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => trivial)

/-- **After name `j`'s `malloc`**: a null block ends at `raw_vec::handle_error`, a stop entry; a block is region 54
of `aNB j`. -/
theorem aNM_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {j : Nat} (hj : j < 18)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aNM j) (fun g d => AMal rt σ0 m0 (rA j cbP) [] 105 (nameLen j) g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (aNB j)
      (fun g d => AFacts rt σ0 m0 (rA j cbP) [(g 105, nameLen j)] g d ∧ True) g' st') st := by
  have hc := chkNM_ok j hj
  unfold chkNM at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc] at hc
  obtain ⟨hA0, hB0, hlO, hbn, hr10, hBr, hbnB, hBal, hBb, hpos, hdMB, hborn, h53, h54, hw1, hw2, hc⟩ := hc
  split at hc
  case h_2 => cases hc
  rename_i S1 S0 hw
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hok, hw0⟩ := hc
  have hlen := (name_rs j hj).2.2.1
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) hw ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hnz : g 105 ≠ 0 := fun h0 => by
    have h1 := hc.1
    have h2 := (zero_test (.var 105) (env := (aNM j).envAt k g st.data) rfl).mpr h0
    simp only [SBool.eval] at h1 h2
    rw [h2] at h1
    cases h1
  have h53e := region_of (k := k) (g := g) (d := st.data) h53
  have h := a_blk (A := aNM j) (B := aNB j) (r := rA j cbP) (pad := []) (j := 105) (sz := nameLen j) hpre hS hA0 hB0
    (buf := false) hr10 hlO hbn hBr hbnB hBal hBb hpos hlen hdMB hA hnz
    (fun s hat => born53 (by rw [hborn]; simp) hr10 h53 rfl
      (cols_of hA hA0 h53e hw1 hw2 (fun _ _ => rfl) (fun _ _ => rfl) rfl hat) (no54 h54)) hm hpc hok hw0
  refine .done _ (.inr ⟨_, h.reP ?_⟩)
  have hp := h.p
  simp only [List.nil_append] at hp
  exact hp

/-- **Name `j`'s `memcpy`**, from `aNB j` to `aNC j`: its block then holds the name's bytes. -/
theorem aNB_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {j : Nat} (hj : j < 18) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aNB j) (fun g d => AFacts rt σ0 m0 (rA j cbP) [(g 105, nameLen j)] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (aNC j) (fun g d =>
      AFacts rt σ0 m0 (rA j cbP) [(g 105, nameLen j)] g d ∧ BytesAt d.dmem (g 105) (nameBytes j)) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have hc := chkNB_ok j hj
  unfold chkNB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc] at hc
  obtain ⟨hA0, hB0, hd, hlO, hbn, hr10, hBr, hBal, hBb, hborn, h53, h54, hw1, hw2, hl, hc⟩ := hc
  split at hc
  case h_2 => cases hc
  rename_i S0 hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  obtain ⟨hok, hcv, hrsp, hrdi, hrsi, hrdx, hun⟩ := hc
  obtain ⟨-, -, hpos, h64, hjl, hblen⟩ := name_rs j hj
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) hw ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E0 := (aNB j).envAt k g st.data
  have h53e : E0.regions[53]? = some (g 104, 3288) := region_of h53
  have h54e : E0.regions[54]? = some (g 105, nameLen j) := region_of h54
  have hA' := hA.reP (P' := fun g' d => AFacts rt σ0 m0 (rA j cbP) [(g 105, nameLen j)] g' d ∧ True) hA.p
  have hF : AFacts rt σ0 m0 (rA j cbP) [(g 105, nameLen j)] g st1.data :=
    AFacts.leafKeep hpre hS hA' hA0 hm (callOk2_within hok) (fun h => .inl h) hun (cbP_recs j)
  obtain ⟨hs1, hs2⟩ := cols_same hA hA0 hm hun
  -- the name's bytes: a table of `tablesRodataI`
  have hgd : keccakHeadNames.getD j ("", []) = keccakHeadNames[j] := by
    simp [List.getD_eq_getElem?_getD, hjl]
  have ht : keccakHeadNames[j] ∈ tablesRodataI := keccakHeadNames_rodata.1 _ (List.getElem_mem hjl)
  have hT := hpre.2.2.2.2.2.2.2.2.2.1 _ ht
  have hown := hpre.2.2.2.2.2.2.2.2.2.2.1 _ ht
  have hlab : nameLab j = keccakHeadNames[j].1 := by rw [nameLab, hgd]
  have hnb : nameBytes j = keccakHeadNames[j].2 := by rw [nameBytes, hgd]
  have hbl2 : keccakHeadNames[j].2.length = nameLen j := by rw [← hnb]; exact hblen
  have hnw : NoWrap (Kraken.label! keccakHeadNames[j].1).toBitVec (nameLen j) := by
    have := hT.2.2.1
    rwa [hbl2] at this
  have hrdi1 : reg st1.data .rdi = g 105 := (hm.regs .rdi _ hrdi).trans (by
    show E0.base 54 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h54e]
    exact BitVec.add_zero _)
  have hrdx1 : (reg st1.data .rdx).toNat = nameLen j := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show (BitVec.ofNat 64 (nameLen j)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrsi1 : reg st1.data .rsi = (Kraken.label! keccakHeadNames[j].1).toBitVec :=
    (hm.regs .rsi _ hrsi).trans (by show (Kraken.label! (nameLab j)).toBitVec = _; rw [hlab])
  refine Eventually.mono (a_memcpy (A := aNB j) (B := aNC j) (r := rA j cbP) (pad := [(g 105, nameLen j)]) (rd := 54)
    hcpy hSr hpre hA0 hB0 hr10 hBr hlO hBal hBb hbn hd hA hm hpc hF
    (fun s hat => born53 hborn hr10 h53 rfl (cols_of hA hA0 h53e hw1 hw2 hs1 hs2 rfl hat) fun b sz h => by
      rw [Cut.regions_get, h54] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact List.mem_singleton_self _)
    hl h54e (List.mem_singleton_self _) hpos hok hcv hrsp (cbP_recs j) hrdi1 hrdx1 hrsi1 hbl2 hT.1.1
    (fun i hi => rod_of_buf hpre hT.2 hown (by rw [hbl2]; exact hi)) hnw) fun st2 h =>
      ⟨g, h.reP ⟨h.p.1, by rw [hnb]; exact h.p.2⟩⟩

/-- **Name `j`'s push**, from `aNC j` to `nxt j`: slot `j` of the columns' buffer the name's `String`, its block
the name's buffer. -/
theorem aNC_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {j : Nat} (hj : j < 18)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aNC j) (fun g d =>
      AFacts rt σ0 m0 (rA j cbP) [(g 105, nameLen j)] g d ∧ BytesAt d.dmem (g 105) (nameBytes j)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (nxt j)
      (fun g d => AFacts rt σ0 m0 (rA (j + 1) cbP) [] g d ∧ True) g' st') st := by
  have hc := chkNC_ok j hj
  unfold chkNC at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, and_assoc] at hc
  obtain ⟨hA0, hB0, hlO, hr10, hBr10, hBal, hBb, hborn, h53, h54, hw1, hw2, hc⟩ := hc
  split at hc
  case h_2 => cases hc
  rename_i S0 i hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  obtain ⟨hi, hok, hcv, hc0, hc8, hc16, hun⟩ := hc
  obtain ⟨hbytes, hsize, hpos, h64, -, hblen⟩ := name_rs j hj
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) hw ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E0 := (aNC j).envAt k g st.data
  have h53e : E0.regions[53]? = some (g 104, 3288) := region_of h53
  have h54e : E0.regions[54]? = some (g 105, nameLen j) := region_of h54
  obtain ⟨hF, hby⟩ := hA.p
  have hnz : g 105 ≠ 0 := by
    obtain ⟨-, -, σ, s0, hrt, hperm, -, -⟩ := hF
    exact (hrt.1.2.1.2.2 (g 105, nameLen j) (hperm.mem_iff.mpr (by simp))).2.2.1
  have hlit : ((Sym.lit (nameLen j)).eval E0).toNat = nameLen j := by
    show (BitVec.ofNat 64 (nameLen j)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hptr : (Sym.ptr 54 0).eval E0 = g 105 := by
    show E0.base 54 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h54e]
    exact BitVec.add_zero _
  have u0 := usize_leaf (off := 24 * j) hm h53e (by omega) (wrote_spec hc0)
  have u8 := usize_leaf (off := 24 * j + 8) hm h53e (by omega) (wrote_spec hc8)
  have u16 := usize_leaf (off := 24 * j + 16) hm h53e (by omega) (wrote_spec hc16)
  rw [hlit] at u0 u16
  rw [hptr] at u8
  have hF1 : AFacts rt σ0 m0 (rA (j + 1) cbP) [] g st1.data := by
    refine a_push (r := rA j cbP) (n := j) (m := 1) (pad' := []) hpre hS hA hF hA0 h53e
      (fun s hat => cols_of hA hA0 h53e hw1 hw2 (fun _ _ => rfl) (fun _ _ => rfl) rfl hat) rfl rfl (by omega) hm
      (edgeOk2_within hok) hun (cbP_recs (j + 1)) fun s hat hag => ⟨⟨nameLen j, g 105⟩, ?_, ?_⟩
    · refine ⟨u0, by rw [off_offA]; exact u8, by rw [off_offA, hsize]; exact u16, by rw [hsize],
          show nameLen j < 2 ^ 63 by omega, hnz, ?_⟩
      rw [hbytes]
      refine BytesAt.move hby (Same.of_agree (hag.mono fun x hx => List.mem_append_left _
        (List.mem_append_left _ hx)) fun i hi => ⟨_, List.mem_singleton_self _, inRange_add (by omega)⟩)
    · have hnb : (⟨nameLen j, g 105⟩ : Buf).block 1 = [(g 105, nameLen j)] := by
        simp [Buf.block, show nameLen j ≠ 0 by omega]
      have hpt : s.pend.take 1 = s.pend := List.take_of_length_le (by rw [hat.2.1]; rfl)
      rw [rA_blocks, rA_blocks, List.flatMap_append, List.flatMap_singleton, hnb, hpt]
      exact List.perm_iff_count.mpr fun a => by
        simp only [List.count_append, List.nil_append, List.singleton_append, List.count_cons, List.count_nil]
        omega
  have hbd := alignedG_ok (k := k) (d := st1.data) (g := g) hpre hS hB0 hBr10 (base0 hA hA0).1
    (g46_label hA hlO hr10)
  exact .done _ ⟨g, a_edge (A := aNC j) (B := nxt j) (p := (nxt j).rs.length) (le_refl _) hBal hA hF
    (fun s hat => born53 hborn hr10 h53 rfl
      (cols_of hA hA0 h53e hw1 hw2 (fun _ _ => rfl) (fun _ _ => rfl) rfl hat) fun b sz h => by
        rw [Cut.regions_get, h54] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact List.mem_singleton_self _) hm (hi ▸ hpc) hok hcv (by rw [hBb]; exact hbd)
    (P := fun g' d => AFacts rt σ0 m0 (rA (j + 1) cbP) [] g' d ∧ True) ⟨hF1, trivial⟩⟩

/-- **`KECCAK_HEAD`'s names from name `j`**, `n` of them left: to the `in_` loop's head `aF1 0`, the 18 names
pushed, or a stop entry (a failed allocation). -/
theorem names_from (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) {Sm : Nat}
    (hcpy : MemcpySpec Sm) (hSm : Sm + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) :
    ∀ n j, 18 - j = n → j < 18 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtT k S σ0 m0 (aN j) (fun g d => AFacts rt σ0 m0 (rA j cbP) [] g d ∧ True) g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
        ∃ g', AtT k S σ0 m0 (aF1 0) (fun g d => AFacts rt σ0 m0 (rA 18 cbP) [] g d ∧ True) g' st') st
  | 0, j, hn, hj, _, _, _ => absurd hn (by omega)
  | n + 1, j, hn, hj, g, st, hA => by
    have hS : 2064 ≤ S := by omega
    refine Eventually.bind (aN_step hp hmal hSr hpre hj hA) fun st ⟨g, hA⟩ => ?_
    refine Eventually.bind (aNM_step hp hpre hS hj hA) fun st h => ?_
    obtain h | ⟨g, hA⟩ := h
    · exact .done _ (.inl h)
    refine Eventually.bind (aNB_step hp hcpy hSm hpre hj hA) fun st ⟨g, hA⟩ => ?_
    refine Eventually.bind (aNC_step hp hpre hS hj hA) fun st ⟨g, hA⟩ => ?_
    by_cases h17 : j = 17
    · subst h17
      exact .done _ (.inr ⟨g, hA⟩)
    · simp only [nxt, h17, ↓reduceIte] at hA
      exact names_from hp hmal hSr hcpy hSm hpre n (j + 1) (by omega) (by omega) hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
