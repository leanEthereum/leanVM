module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.WK2
public import ProverAsm.Bus.X64.LayoutTables.Tables.C.Keccak
public import ProverAsm.Bus.X64.LayoutTables.Tables.D.Table
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Lab
import ProverAsm.Heavy

/-!
# `tables`' phase C: KECCAK's `Table`

From `cK` (`keccak_f` done, the lanes those of `zeroState`) the output words' loop writes the permuted state's
output words on the frame (`cK1_step`, to `cKo`, the words ghosts 126 to 161 and `kOutW`'s); the last leaf copies
them into the padding's entries 43 to 78: the padding is then `keccakPaddingRs` (`cK_pad`, `padBytes_zero`), and with
the header, columns, `Flushes` and opcode at the frame's 1832 KECCAK's `Table` (`GAt.toTable`). The edge to D's entry
`arC` drops the label regions and the block (`cKo_step`). `phaseC` runs phase C from `bEnd` to `arC`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- KECCAK's padding as the walk builds it, `padOf` of the permuted zero state. -/
abbrev padK : List E := padOf zeroState lenC

theorem padK_length : padK.length = lenC := by decide +kernel

/-- **KECCAK's `Table`**, index 5 of `tablesRs`, its padding `padK`. -/
theorem tab5 : tab 5 = ⟨opKeccakRs, keccakColumnsRs, padK, flushesKeccakRs⟩ := by
  have h : tab 5 = ⟨opKeccakRs, keccakColumnsRs, keccakPaddingRs, flushesKeccakRs⟩ := rfl
  rw [h, keccakPadding_eq, keccakF_zero, lenB_eq]

/-- **C's facts after the output words' loop**: `KFacts`, and the output words (ghosts 126 to 161) `kOutW`'s. -/
def KFacts2 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  KFacts rt σ0 m0 g d ∧ ∀ i < 36, g (126 + i) = kOutW.getD i 0

theorem kOutW_length : kOutW.length = 36 := by decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The output words' loop**, from `cK` to `cKo`: the words on the frame, ghosts 126 to 161, `kOutW`'s. -/
theorem cK1_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 cK (KFacts rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 cKo (KFacts2 rt σ0 m0) g' st') st := by
  have hA0 : Std0 cK = true := std0_cutG
  have h17 := (base0 hA hA0).1
  have hb0 := frame_region (d := st.data) hA hA0
  obtain ⟨hF, hz, hcm, hfl, hlanes⟩ := hA.p
  have hb50 : (cK.envAt k g st.data).regions[50]? = some (g 48, 24 * lenC) := by
    show (cK.regions g)[50]? = _
    rw [Cut.regions_get, cK1_labs.2.2]
    rfl
  refine walkB (cs := cutsK) hp hpre hS hA hA0 (by decide +kernel) cutB_labs (fun w hw => (List.mem_filter.mp hw).1)
    wCK1 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set g' := gOf σKo (cK.envAt k g st.data) with hg'
  have hne : ∀ j < 126, g' j = g j := fun j hj => by
    have hl := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp σKo_keys j (List.mem_range.mpr hj))
    simp only [hg', gOf, sv, hl, Option.getD_none]
    rfl
  have hg48 : g' 48 = g 48 := hne 48 (by omega)
  -- the frame's records and the `Table`'s bytes at 1832, left alone
  have hrec2 : ∀ q ∈ rBEnd.recs, q.1 + q.2 ≤ 2072 := by decide
  have hUr : ∀ {o l}, (o, l) ∈ rBEnd.recs →
      Same st.data.dmem st1.data.dmem (off (fr0 m0) o) (off (fr0 m0) o) l := fun {o l} h =>
    untouched_same hm hb0 (hrec2 _ h) (List.all_eq_true.mp cK1_writes.1 (o, l) h)
  have hU : ∀ {o l}, 1832 ≤ o → o + l ≤ 1936 →
      Same st.data.dmem st1.data.dmem (off (fr0 m0) o) (off (fr0 m0) o) l := fun {o l} h1 h2 i hi => by
    rw [addr_add]
    refine (hm.mem 0 _ 2072 hb0 (o + i) (by omega)).trans ?_
    unfold memByte
    have hu := untouched_spec cK1_writes.2.1 (o - 1832 + i) (by omega)
    rw [show 1832 + (o - 1832 + i) = o + i by omega] at hu
    rw [hu]
    rfl
  have hF1 := GFacts.leaf hpre hS (hA.reP (P' := GFacts rt σ0 m0 0 rBEnd [(g 48, 24 * lenC)]) hF) hA0 hm
    cK1_within (fun h => cutG_lim hA cK1_labs.2.1 h) cK1_writes.1 (by decide +kernel)
  have hz1 : BytesAt st1.data.dmem (g 48) (List.replicate (24 * lenC - 24) 0) := fun j hj => by
    rw [List.length_replicate] at hj
    rw [hm.mem 50 _ _ hb50 j (by omega)]
    unfold memByte
    rw [show findWrite 50 j wCK1.S0.mem = none by simpa using untouched_spec cK1_writes.2.2 j (by omega)]
    exact hz j (by rw [List.length_replicate]; exact hj)
  have hP : KFacts2 rt σ0 m0 g' st1.data := by
    refine ⟨⟨by rw [hg48]; exact hF1.regh fun j hj => hne j (by omega), by rw [hg48]; exact hz1, ?_, ?_,
      fun i hi => (hne (101 + i) (by rw [zeroLanes_bytes.1] at hi; omega)).trans (hlanes i hi)⟩, fun i hi => ?_⟩
    · show Same _ _ _ _ 8 ∧ Same _ _ _ _ 8 ∧ UsizeAt _ _ _
      exact ⟨same_keep hcm.1 (hUr (o := 384) (l := 8) (by decide)) (hU (o := 1832) (l := 8) (by omega) (by omega)),
        same_keep hcm.2.1 (hUr (o := 376) (l := 8) (by decide)) (hU (o := 1832 + 8) (l := 8) (by omega) (by omega)),
        UsizeAt.move hcm.2.2 (hU (o := 1832 + 16) (l := 8) (by omega) (by omega))⟩
    · exact same_keep hfl (hUr (o := 88) (l := 48) (by decide)) (hU (o := 1880) (l := 48) (by omega) (by omega))
    · have hv : ∀ i (h : i < zeroLanes.length), (cK.envAt k g st.data).vars (101 + i) = zeroLanes[i] := hlanes
      have hc := List.all_eq_true.mp cK1_vals i (List.mem_range.mpr hi)
      simp only [beq_iff_eq] at hc
      exact evalV_eval hv hc
  -- `B`, `P'` and `H'` given: unifying them against the goal unfolds `σKo`, the walk's state
  exact .done _ ⟨_, hA.next hm hpc (σ := σKo) (p := cK.rs.length) (lim := [(0, 0, 2064)]) (B := cKo)
    (P' := KFacts2 rt σ0 m0) (H' := Hp σ0 m0) cK1_edge (fresh2_none (by decide +kernel)) (fun q hq => by cases hq)
    (alignedG_ok hpre hS std0_cutG cutG_take10 ((hne 17 (by omega)).trans h17)
      ((hne 46 (by omega)).trans (g46_label hA cK1_labs.1 cutG_take10)))
    (fun a h => h.elim (fun h => .inl (covered_all (fun _ _ => rfl) cK1_cov h)) .inr) hP⟩

/-- **KECCAK's padding and `Table`**, from `cKo` to D's entry `arC`: the padding's output words, the `Table` at the
frame's 1832 among the records, the label regions and the block dropped. -/
theorem cKo_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 cKo (KFacts2 rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 arC (GFacts rt σ0 m0 0 rAr0 []) g' st') st := by
  have hA0 : Std0 cKo = true := std0_cutG
  have hlenC : lenC = 137 := rfl
  have hb0 := frame_region (d := st.data) hA hA0
  obtain ⟨⟨hF, hz, hcm, hfl, hlanes⟩, hout⟩ := hA.p
  have hpk := hF.2 (g 48, 24 * lenC) (by simp)
  have hBnw : (g 48).toNat + 24 * lenC ≤ 2 ^ 64 := by
    obtain ⟨⟨_, _, σ, s, _, _, hnb, _⟩, _⟩ := hF
    beta_reduce at hnb
    exact (hnb (g 48, 24 * lenC) (by simp)).2.1
  have hb50 : (cKo.envAt k g st.data).regions[50]? = some (g 48, 24 * lenC) := by
    show (cKo.regions g)[50]? = _
    rw [Cut.regions_get, cK_labs.2.2]
    rfl
  refine At2.walk hp hA (cuts := cutsK) (jt := jt) wCK2 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  -- the frame's 104 bytes at 1832, left alone
  have hnoT : ∀ {o}, 1832 ≤ o → ∀ {l}, o + l ≤ 1936 → ∀ i < l, findWrite 0 (o + i) wCK2.S0.mem = none :=
    fun {o} h1 {l} h2 i hi => by
      have hu := untouched_spec cK_untouched (o - 1832 + i) (by omega)
      rwa [show 1832 + (o - 1832 + i) = o + i by omega] at hu
  have hU : ∀ {o l}, 1832 ≤ o → o + l ≤ 1936 →
      Same st.data.dmem st1.data.dmem (off (fr0 m0) o) (off (fr0 m0) o) l := fun {o l} h1 h2 i hi => by
    rw [addr_add]
    refine (hm.mem 0 _ 2072 hb0 (o + i) (by omega)).trans ?_
    unfold memByte
    rw [hnoT h1 h2 i hi]
    rfl
  have hknown : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ cKo.words → 1832 ≤ o → o + 8 ≤ 1936 →
      UsizeAt st1.data.dmem (off (fr0 m0) o) (v.eval (cKo.envAt k g st.data)).toNat := fun {o v} hw h1 h2 =>
    known_usize hA hm hw hb0 (by omega) (hnoT h1 h2)
  -- the padding
  have hv : ∀ i (h : i < (zeroLanes ++ kOutW).length), (cKo.envAt k g st.data).vars (101 + i) =
      (zeroLanes ++ kOutW)[i] := fun i h => by
    have hzl : zeroLanes.length = 25 := zeroLanes_bytes.1
    show g (101 + i) = _
    rcases Nat.lt_or_ge i 25 with hi | hi
    · rw [List.getElem_append_left (by omega)]
      exact hlanes i (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = 25 + j := ⟨i - 25, by omega⟩
      have hj : j < 36 := by simp only [List.length_append, hzl, kOutW_length] at h; omega
      have h2 : (zeroLanes ++ kOutW)[25 + j]? = kOutW[j]? := by
        rw [List.getElem?_append_right (by omega), hzl, Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem h] at h2
      rw [show 101 + (25 + j) = 126 + j by omega, hout j hj, List.getD_eq_getElem?_getD, ← h2]
      rfl
  have hpad : EsAt st1.data.dmem (g 48) padK := by
    refine ⟨by unfold NoWrap; rw [padK_length]; exact hBnw, ?_⟩
    intro j hj
    have hj' : j < 24 * lenC := lt_of_lt_of_eq hj padBytes_zero.1
    have hgd : (padK.flatMap E.toBytes)[j]'hj = (padRowBytes zeroState).getD j 0 := by
      show _ = (padK.flatMap E.toBytes).getD j 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    rw [hgd]
    by_cases hin : 1032 ≤ j ∧ j < 1896
    · have hmem : ((padRowBytes zeroState).getD j 0, j - 1032) ∈
          (((padRowBytes zeroState).drop 1032).take 864).zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by
        show _[j - 1032]? = some _
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 1032 + (j - 1032) = j by omega,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [padBytes_zero.1]; exact hj')]
        rfl)
      have hc := List.all_eq_true.mp cK_pad _ hmem
      dsimp only at hc
      rw [show 1032 + (j - 1032) = j by omega] at hc
      rw [hm.mem 50 _ _ hb50 j hj']
      unfold memByte
      revert hc
      cases hfw : findWrite 50 j wCK2.S0.mem with
      | none => simp
      | some p =>
        obtain ⟨v, i⟩ := p
        intro hc
        cases hev : evalV 101 (zeroLanes ++ kOutW) v with
        | none => simp [hev] at hc
        | some x =>
          dsimp only at hc
          simp only [hev, Option.map_some, beq_iff_eq, Option.some.injEq] at hc
          show some (byteOf (Sym.eval (cKo.envAt k g st.data) v) i) = _
          rw [evalV_eval hv hev, hc]
    · have h0 : (padRowBytes zeroState).getD j 0 = 0 := by
        have hmem : ((padRowBytes zeroState).getD j 0, j) ∈ (padRowBytes zeroState).zipIdx :=
          List.mem_zipIdx_iff_getElem?.mpr (by
            show _[j]? = some _
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [padBytes_zero.1]; exact hj')]
            rfl)
        have := List.all_eq_true.mp padBytes_zero.2 _ hmem
        dsimp only at this
        simpa [hin] using this
      rw [h0]
      by_cases hlo : j < 24 * lenC - 24
      · have hun := cK_untouched50
        rw [hm.mem 50 _ _ hb50 j hj']
        unfold memByte
        rw [show findWrite 50 j wCK2.S0.mem = none from by
          rcases Nat.lt_or_ge j 1032 with h | h
          · simpa using untouched_spec hun.1 j h
          · have := untouched_spec hun.2 (j - 1896) (by omega)
            rwa [show 1896 + (j - 1896) = j by omega] at this]
        exact (hz j (by rw [List.length_replicate]; exact hlo)).trans (by rw [List.getElem_replicate])
      · obtain ⟨q, t, ht, hjq⟩ : ∃ q t, t < 8 ∧ j = 24 * lenC - 24 + 8 * q + t :=
          ⟨(j - (24 * lenC - 24)) / 8, (j - (24 * lenC - 24)) % 8, by omega, by omega⟩
        have hq : q < 3 := by omega
        have hw : (⟨50, 24 * lenC - 24 + 8 * q, 8, .lit 0⟩ : Write) ∈ cKo.words := by
          interval_cases q <;> decide
        have := known_byte hA hm hw hb50 (show 24 * lenC - 24 + 8 * q + 8 ≤ 24 * lenC by omega)
          (fun i (hi : i < 8) => by
          have := untouched_spec cK_untouched50.2 (24 * lenC - 24 + 8 * q + i - 1896) (by omega)
          rwa [show 1896 + (24 * lenC - 24 + 8 * q + i - 1896) = 24 * lenC - 24 + 8 * q + i by omega] at this)
          t ht
        subst hjq
        rw [this]
        simp [byteOf, Sym.eval]
  -- the records: KECCAK's `Table` joins them
  have hF1 : GFacts rt σ0 m0 0 { rAr0 with cl := rBEnd.cl } [] g st1.data := by
    refine GFacts.leafWith hpre hS (hA.reP (P' := GFacts rt σ0 m0 0 rBEnd [(g 48, 24 * lenC)]) hF) hA0 hm
      cK_within (fun h => cutG_lim hA cK_labs.2.1 h) (fun x hx => by cases hx) rfl rfl fun s hat hag => ?_
    have hmv := hat.moveCF rfl rfl rfl rfl hag (fun q hq => by cases hq) (co := 1832) (fo := 1880)
      ⟨fun i hi => (hU (o := 1832) (l := 8) (by omega) (by omega) i hi).trans (hcm.1 i hi),
        fun i hi => (hU (o := 1840) (l := 8) (by omega) (by omega) i hi).trans (hcm.2.1 i hi),
        UsizeAt.move hcm.2.2 (hU (o := 1832 + 16) (l := 8) (by omega) (by omega))⟩
      (fun i hi => (hU (o := 1880) (l := 48) (by omega) (by omega) i hi).trans (hfl i hi))
    have hp50 : ((Sym.ptr 50 0).eval (cKo.envAt k g st.data)) = g 48 := by
      show (cKo.envAt k g st.data).base 50 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb50]
      exact BitVec.add_zero _
    have hlen : ∀ {o}, (⟨0, o, 8, .lit lenC⟩ : Write) ∈ cKo.words → 1832 ≤ o → o + 8 ≤ 1936 →
        UsizeAt st1.data.dmem (off (fr0 m0) o) padK.length := fun hw h1 h2 => by
      have := hknown hw h1 h2
      rw [padK_length]
      rwa [show ((Sym.lit lenC).eval (cKo.envAt k g st.data)).toNat = lenC from Nat.mod_eq_of_lt (by decide)] at this
    obtain ⟨s', hat', hp'⟩ := hmv.toTable (r' := { rAr0 with cl := rBEnd.cl }) (i := 5) (pad := padK) (b := g 48)
      rfl rfl rfl rfl rfl rfl rfl tab5 (by rw [padK_length]; decide) (by rw [padK_length]; decide) hpk.1 hpk.2
      ⟨hlen (o := 1832 + 24) (by decide) (by omega) (by omega),
        by have := hknown (o := 1832 + 32) (v := .ptr 50 0) (by decide) (by omega) (by omega); rwa [hp50] at this,
        hlen (o := 1832 + 40) (by decide) (by omega) (by omega)⟩ hpad
      (by
        have := hknown (o := 1832 + 96) (v := .lit opKeccakRs) (by decide) (by omega) (by omega)
        rwa [show ((Sym.lit opKeccakRs).eval (cKo.envAt k g st.data)).toNat = opKeccakRs from Nat.mod_eq_of_lt
            (by decide)] at this)
      (List.Perm.refl _) rfl rfl
      rfl rfl
    refine ⟨s', hat', ?_⟩
    rw [padK_length] at hp'
    exact List.perm_append_comm.trans hp'
  have hF2 : GFacts rt σ0 m0 0 rAr0 [] g st1.data := hF1.reset rAr0.cl
  refine .done _ ⟨g, g_drop (B := arC) (p := 10) hpre hS hA0 rfl cutG_take10 (le_refl _) (by decide) cK_labs.1
    rfl rfl hA hF (cutG_born (fun h => absurd h (by decide)) fun x hx => by
      simp only [blksAt, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      simp) hm hpc cK_edge cK_cov hF2⟩

/-- **Phase C**, from B's exit `bEnd` to D's entry `arC`: the padding's block, `keccak_f` of the zero state,
KECCAK's `Table` at the frame's 1832. -/
theorem phaseC (hp : Placed code k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hkf : VerifierKeccakFSpec) (hSk : verifierKeccakFStack + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 arC (GFacts rt σ0 m0 0 rAr0 []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (bEnd_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (cM_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (cZ_step hp hset hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (cS_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (cL_step hp hkf hSk hpre hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (cK1_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (cKo_step hp hpre hS hA) fun _ h => .inr h

end

end

#guard_axioms phaseC

end ProverAsm.Bus.X64.LayoutTables.Tables
