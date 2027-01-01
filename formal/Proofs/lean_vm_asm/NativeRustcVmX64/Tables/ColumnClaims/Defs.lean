module

public import NativeRustcVmX64.Tables.ColumnClaims.Exec
public import NativeRustcVmX64.Spec.Tables
public import NativeRustcVm.Tables.Columns
public import NativeRustcVm.Tables.Same
import NativeVm.Equiv.LayoutBuild

/-!
# `table_column_claims`'s states (x86-64)

From the entry `m0` (the evaluations at RDI, the claims at RSI): table `t`'s values' count
(`cnt`) and point's length (`plen`), its values' address (`valAddr`), its point's (`ptAddr`), its
first column (`base`). `LoopAt R t j`: table `t`'s loop head after examining `j` values, with
the preceding tables' claims and the nonvirtual claims among those `j` values appended to `cs`.
`Goal` is the function's return contract.
-/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap pointCap Same)
open NativeRustcVm (wordOf ewOf ewsOf)

@[expose] public section

/-- The stack. -/
abbrev N : Nat := tableColumnClaimsStack

/-- Table `t`'s entry. -/
def ent (ev : Array (Array EW × Array EW)) (t : Nat) : Array EW × Array EW := ev.getD t (#[], #[])
/-- Table `t`'s values' count. -/
def cnt (ev : Array (Array EW × Array EW)) (t : Nat) : Nat := (ent ev t).2.size
/-- Table `t`'s point's length. -/
def plen (ev : Array (Array EW × Array EW)) (t : Nat) : Nat := (ent ev t).1.size
/-- Table `t`'s first column. -/
def base (t : Nat) : Nat := globalColumnBasesW.getD t 0

/-- Table `t`'s values' address. -/
def valAddr (m0 : MachineData) (t : Nat) : BitVec 64 := reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t + 736)
/-- Table `t`'s point's address. -/
def ptAddr (m0 : MachineData) (t : Nat) : BitVec 64 := reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t + 8)

/-- The frame's word at `o`. -/
def fw (m0 st : MachineData) (o : Nat) : BitVec 64 :=
  (wordOf st.dmem (stackBelow m0 F + BitVec.ofNat 64 o)).toBitVec

/-- A body. -/
abbrev Bd (m0 st : MachineData) : Prop := Body m0 F N slots (reg m0 .rsi) claimsBytes st

/-- The local words kept across loop iterations and calls. -/
structure FrameAt (m0 st : MachineData) : Prop where
  body : Bd m0 st
  evals : fw m0 st 16 = reg m0 .rdi
  claims : fw m0 st 24 = reg m0 .rsi

/-- The loop either retains the bitmap's address or, in the final table, the success byte. -/
def Extra [Labels] (R : Regs) (st : MachineData) : Prop :=
  match R with
  | .direct => True
  | .held | .heldAlt => reg st .rbx = rodataAddr .keccakVirtual
  | .last => (reg st .rbp).toNat % 256 = 1

/-- The value cursor and loop frame, shared by the read, push and advance blocks. -/
structure Cursor [Labels] (ev : Array (Array EW × Array EW)) (m0 : MachineData) (R : Regs)
    (t j : Nat) (st : MachineData) : Prop where
  frame : FrameAt m0 st
  a : reg st R.a = valAddr m0 t + BitVec.ofNat 64 (24 * j)
  remaining : reg st R.n = BitVec.ofNat 64 (24 * (cnt ev t - j))
  p : reg st R.p = ptAddr m0 t
  l : reg st R.l = BitVec.ofNat 64 (plen ev t)
  c : reg st R.c = BitVec.ofNat 64 j
  extra : Extra R st

/-- At the head, the claims in memory are exactly the filtered prefix. -/
structure LoopAt [Labels] (ev : Array (Array EW × Array EW)) (cs : Array ColumnClaimW)
    (m0 : MachineData) (R : Regs) (t j : Nat) (st : MachineData) : Prop
    extends Cursor ev m0 R t j st where
  claims : ClaimsWAt st.dmem (reg m0 .rsi) (cs ++ (pre ev t j).toArray)

/-- The contract, reached. -/
abbrev Goal [Labels] (ev : Array (Array EW × Array EW)) (cs : Array ColumnClaimW) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TableColumnClaimsPost ev cs m0 st.data

/-- The claims fit. -/
abbrev Fits (ev : Array (Array EW × Array EW)) (cs : Array ColumnClaimW) : Prop :=
  cs.size + (tableColumnClaims ev).size ≤ claimCap

end

public section

theorem evB_eq : tableEvalsBytes = 31920 := by
  rw [tableEvalsBytes, nTables_eq_six]
  rfl
theorem F_le : F ≤ N := by decide
theorem frame_push_le : F + pushClaimStack ≤ N := by decide

theorem Bd.congr_frame {m0 st st' : MachineData} (hb : Bd m0 st)
    (hsp : rspOf st' = rspOf st) (hd : st'.dmem = st.dmem) : Bd m0 st' := by
  refine ⟨hsp.trans hb.rsp, by rw [hd]; exact hb.frame, ?_, ?_, by rw [hd]; exact hb.kept⟩
  · intro r hc hn
    have h := free_mem hc hn
    rw [freeRegs_slots] at h
    cases h
  · intro p hp
    rw [hd]
    exact hb.same p hp

theorem FrameAt.congr {m0 st st' : MachineData} (h : FrameAt m0 st)
    (hsp : rspOf st' = rspOf st) (hd : st'.dmem = st.dmem) : FrameAt m0 st' :=
  ⟨h.body.congr_frame hsp hd, by unfold fw; rw [hd]; exact h.evals,
    by unfold fw; rw [hd]; exact h.claims⟩

theorem Extra.congr [Labels] {R : Regs} {st st' : MachineData} (h : Extra R st)
    (hk : ∀ r ∈ (match R with | .direct => [] | .held | .heldAlt => [Reg64.rbx] | .last => [Reg64.rbp]),
      reg st' r = reg st r) : Extra R st' := by
  cases R
  · trivial
  · simp only [Extra] at h ⊢
    rw [hk .rbx (by simp)]; exact h
  · simp only [Extra] at h ⊢
    rw [hk .rbx (by simp)]; exact h
  · simp only [Extra] at h ⊢
    rw [hk .rbp (by simp)]; exact h

theorem Cursor.congr [Labels] {ev m0 R t j st st'} (h : Cursor ev m0 R t j st)
    (hr : ∀ r, calleeSaved r = true → reg st' r = reg st r)
    (hf : FrameAt m0 st') : Cursor ev m0 R t j st' :=
  ⟨hf, (hr _ (by cases R <;> decide)).trans h.a, (hr _ (by cases R <;> decide)).trans h.remaining,
    (hr _ (by cases R <;> decide)).trans h.p, (hr _ (by cases R <;> decide)).trans h.l,
    (hr _ (by cases R <;> decide)).trans h.c,
    h.extra.congr fun r hm ↦ hr _ (by cases R <;> simp_all [calleeSaved])⟩

theorem LoopAt.congr [Labels] {ev cs m0 R t j st st'} (h : LoopAt ev cs m0 R t j st)
    (hr : ∀ r, calleeSaved r = true → reg st' r = reg st r)
    (hsp : rspOf st' = rspOf st) (hd : st'.dmem = st.dmem) : LoopAt ev cs m0 R t j st' :=
  ⟨h.toCursor.congr hr (h.frame.congr hsp hd), by rw [hd]; exact h.claims⟩

theorem base_lt {t : Nat} : base t < 100 := by
  unfold base; rw [NativeVm.Math.Tables.globalColumnBasesW_eq]
  match t with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => simp [Array.getD]

/-! ## The evaluations -/

variable [Labels] {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW} {m0 : MachineData}

theorem pre_parts (h : TableColumnClaimsPre ev cs m0) :
    StackOk m0 N ∧ ReadIn m0 (reg m0 .rdi) tableEvalsBytes N [⟨reg m0 .rsi, claimsBytes⟩] ∧
      TableEvalsAt m0.dmem (reg m0 .rdi) ev ∧ Readable m0 (reg m0 .rsi) claimsBytes ∧
      OffStack m0 (reg m0 .rsi) claimsBytes N ∧ ClaimsWAt m0.dmem (reg m0 .rsi) cs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem size_ev (h : TableColumnClaimsPre ev cs m0) : ev.size = 6 :=
  (pre_parts h).2.2.1.1.trans nTables_eq_six

theorem ent_eq (h : TableColumnClaimsPre ev cs m0) {t : Nat} (ht : t < 6) :
    ent ev t = ev[t]'(by rw [size_ev h]; exact ht) := by
  simp [ent, Array.getD, size_ev h, ht]

/-- Table `t`'s entry in memory. -/
theorem tableAt (h : TableColumnClaimsPre ev cs m0) {t : Nat} (ht : t < 6) :
    TableEvalAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (tableEvalBytes * t)) (ent ev t) := by
  rw [ent_eq h ht]
  exact (pre_parts h).2.2.1.2 t (by rw [size_ev h]; exact ht)

theorem plen_le (h : TableColumnClaimsPre ev cs m0) {t : Nat} (ht : t < 6) : plen ev t ≤ 30 :=
  (tableAt h ht).1.1

theorem cnt_le (h : TableColumnClaimsPre ev cs m0) {t : Nat} (ht : t < 6) : cnt ev t ≤ 191 :=
  (tableAt h ht).2.1

/-- The evaluations' bytes in a body: the entry's. -/
theorem same_ev (h : TableColumnClaimsPre ev cs m0) {st : MachineData} (hb : Bd m0 st) :
    Same m0.dmem st.dmem (reg m0 .rdi) tableEvalsBytes := by
  obtain ⟨hS, ⟨hR, hO, hW⟩, -, hCR, -, -⟩ := pre_parts h
  exact same_of_apart hb.same hS hR.2 hO (hW _ (List.mem_singleton.mpr rfl)) hCR.2

theorem ev_part (h : TableColumnClaimsPre ev cs m0) {o n : Nat} (ho : o < tableEvalsBytes)
    (hn : o + n ≤ tableEvalsBytes) :
    Readable m0 (reg m0 .rdi + BitVec.ofNat 64 o) n ∧
      OffStack m0 (reg m0 .rdi + BitVec.ofNat 64 o) n N ∧
      Apart (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rsi) claimsBytes := by
  obtain ⟨-, ⟨⟨hm, hnw⟩, hst, hws⟩, -⟩ := pre_parts h
  have hw := hws _ (List.mem_singleton.mpr rfl)
  unfold NoWrap at hnw
  have e : (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨fun i hi ↦ ?_, by unfold NoWrap; rw [e]; omega⟩, ?_, ?_⟩
  · rw [addr_add]; exact hm _ (by omega)
  · unfold OffStack Apart at hst ⊢; rw [e]; omega
  · unfold Apart at hw ⊢; rw [e]; simp only at hw; omega

theorem frame_keep {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (Env.ofMachine st ((stackBelow m0 F, F + 8) :: rs) vars ret).WF)
    (hm : Match (Env.ofMachine st ((stackBelow m0 F, F + 8) :: rs) vars ret) S st')
    {L : Nat} (hL : L ≤ F + 8) (hw : InFrame S L) {p : BitVec 64}
    (hp : ¬InRange (stackBelow m0 F) L p) : st'.dmem.get? p = st.dmem.get? p :=
  hm.get?_mem0 hwf fun h ↦ hp (written_region0 rfl hwf hL hw h)

omit [Labels] in
theorem fw_congr {st st' : MachineData} (o : Nat)
    (h : ∀ i < 8, st'.dmem.get? (stackBelow m0 F + BitVec.ofNat 64 (o + i)) =
      st.dmem.get? (stackBelow m0 F + BitVec.ofNat 64 (o + i))) :
    fw m0 st' o = fw m0 st o := by
  unfold fw
  rw [NativeRustcVm.wordOf_congr (d := st.dmem) fun i hi ↦ by rw [addr_add]; exact h i hi]

/-- **Table `t`'s values' count word.** -/
theorem cnt_word (h : TableColumnClaimsPre ev cs m0) {d : DataMem}
    (hsd : Same m0.dmem d (reg m0 .rdi) tableEvalsBytes) {t : Nat}
    (ht : t < 6) :
    (wordOf d (reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t + 728))).toBitVec =
      BitVec.ofNat 64 (cnt ev t) := by
  have hv := (tableAt h ht).2
  have hs := hsd.sub (o := lit% tableEvalBytes * t + 728) (k := 8)
    (by rw [evB_eq]; omega)
  have e : reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t + 728) = reg m0 .rdi +
      BitVec.ofNat 64 (tableEvalBytes * t) + BitVec.ofNat 64 valuesOff := by rw [addr_add]; rfl
  rw [e] at hs ⊢
  rw [NativeRustcVm.wordOf_of_wordAt (NativeRustcVm.Layout.WordAt.of_same hv.2.1 hs le_rfl)]
  simp only [cnt, Array.length_toList]; rfl

/-- **Table `t`'s point's length word.** -/
theorem plen_word (h : TableColumnClaimsPre ev cs m0) {d : DataMem}
    (hsd : Same m0.dmem d (reg m0 .rdi) tableEvalsBytes) {t : Nat}
    (ht : t < 6) :
    (wordOf d (reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t))).toBitVec =
      BitVec.ofNat 64 (plen ev t) := by
  have hv := (tableAt h ht).1
  have hs := hsd.sub (o := lit% tableEvalBytes * t) (k := 8)
    (by rw [evB_eq]; omega)
  have e : reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t) = reg m0 .rdi +
      BitVec.ofNat 64 (tableEvalBytes * t) := rfl
  rw [e] at hs ⊢
  rw [NativeRustcVm.wordOf_of_wordAt (NativeRustcVm.Layout.WordAt.of_same hv.2.1 hs le_rfl)]
  simp only [plen, Array.length_toList]; rfl

/-- **Table `t`'s value `j`.** -/
theorem val_eq (h : TableColumnClaimsPre ev cs m0) {d : DataMem}
    (hsd : Same m0.dmem d (reg m0 .rdi) tableEvalsBytes) {t j : Nat}
    (ht : t < 6) (hj : j < cnt ev t) :
    ewOf d (valAddr m0 t + BitVec.ofNat 64 (24 * j)) = (ent ev t).2[j]'hj := by
  have hv := (tableAt h ht).2.2.2
  have hj' : j < (ent ev t).2.toList.length := by simpa [cnt] using hj
  have he := NativeRustcVm.EWsAt.getElem hv hj'
  have hs := hsd.sub (o := lit% tableEvalBytes * t + 736 + 24 * j) (k := 24)
    (by have := cnt_le h ht; rw [evB_eq]; omega)
  have e1 : reg m0 .rdi + BitVec.ofNat 64 (tableEvalBytes * t) + BitVec.ofNat 64 valuesOff + 8#64 +
      BitVec.ofNat 64 (24 * j) = reg m0 .rdi + BitVec.ofNat 64 (lit% tableEvalBytes * t + 736 + 24 * j) := by
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add, addr_add]
    exact congrArg (reg m0 .rdi + BitVec.ofNat 64 ·) (by rw [show tableEvalBytes = lit% tableEvalBytes from rfl, show valuesOff = 728 from rfl]; omega)
  rw [e1] at he
  have := NativeRustcVm.Layout.EWAt.of_same he hs le_rfl
  rw [valAddr, addr_add, NativeRustcVm.ewOf_of_ewAt this]
  simp only [Array.getElem_toList]
  rfl

/-- **Table `t`'s point.** -/
theorem point_eq (h : TableColumnClaimsPre ev cs m0) {d : DataMem}
    (hsd : Same m0.dmem d (reg m0 .rdi) tableEvalsBytes) {t : Nat}
    (ht : t < 6) : (ewsOf d (ptAddr m0 t) (plen ev t)).toArray = (ent ev t).1 := by
  have hv := (tableAt h ht).1.2.2
  have hs := hsd.sub (o := lit% tableEvalBytes * t + 8) (k := 24 * plen ev t)
    (by have := plen_le h ht; rw [evB_eq]; omega)
  have e1 : reg m0 .rdi + BitVec.ofNat 64 (tableEvalBytes * t) + 8#64 = ptAddr m0 t := by
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, addr_add]; rfl
  rw [e1] at hv
  have := NativeRustcVm.Tables.EWsAt.of_same hv hs (by simp [plen])
  have h2 := NativeRustcVm.ewsOf_of_ewsAt this
  simp only [Array.length_toList] at h2
  rw [show plen ev t = (ent ev t).1.size from rfl, h2]

end

end NativeRustcVmX64.Tables.ColumnClaims
