module

public import ProverAsm.Layout.FillJob.Keccak.StepKit
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksG0
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksG1
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksG2
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksG3
public import ProverAsm.Layout.FillJob.Lookups
public import Mathlib.Data.BitVec
public import Mathlib.Tactic.Ring

/-!
# `KECCAK`'s block closure: the gather's steps

`cM0`: past the lanes' `memset`, the block's rows `n ≥ 1` (`32 t` below the trace rows and the height), so the gather's
loop is entered at `cG 0` with its words (`GatherW`): the lane offsets `c · h + 32 t` are ring identities in the height
`h` (ghost 47) and `32 t` (ghost `1003`), the words the start holds (`Start.vals`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff FrameAt)

@[expose] public section

/-- A shift left by `n` is a product by `2 ^ n`. -/
theorem shl_ofNat (x : BitVec 64) (n : Nat) : x <<< n = x * BitVec.ofNat 64 (2 ^ n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

theorem shiftCount_4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide

/-- A word below `2 ^ 64` taken modulo `2 ^ 64`. -/
theorem ofNat_mod64 (x : Nat) : BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

/-- An address or count the code sums, as a ring identity in `BitVec 64`. -/
macro "lin_tac" : tactic => `(tactic| (
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_4, shl_ofNat] at *
  simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at *
  ring))

set_option hygiene false in
/-- `lin_tac` with `step_cM0`'s ghost words: the height `u47`, `32 t` (`u1003`) and `8 · 32 t` (`u1041`). -/
macro "lin_tac_u" : tactic => `(tactic| (
  try simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_4, shl_ofNat, u47, u1003, u1041, Job.st]
  try simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring))

theorem mem_gatherKeep {x : Nat} (h : x ∈ [1006, 1007, 1040, 1043, 1117, 104, 1096, 1123, 1124, 1042, 115, 1125]) :
    x ∈ gatherKeep :=
  List.mem_append_left _ (List.mem_append_right _ h)

/-- The `n` bytes' word from `a` reads bytes `[0, n)` from `a`. -/
theorem wordOf_congr {d : DataMem} {a b : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) : wordOf d a n = wordOf d b n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

section
variable [Host] {k : Nat} {J : Job}

/-- **The start's words the gather reads**: the lanes' length (ghost 41) and buffer (40, the lanes' `F64` words there),
the height (47), `32 t` (`24(%rsp)`, 1003) and `256 t` (`328(%rsp)`, 1041); `32 t` below the height, `25` lanes of the
height within the inputs (`FillInv`). -/
theorem Start.vals (hJ : Start J) :
    startG J.y J.m0 41 = BitVec.ofNat 64 J.a.inputs.size ∧ startG J.y J.m0 47 = BitVec.ofNat 64 J.a.height ∧
      startG J.y J.m0 1003 = BitVec.ofNat 64 J.st ∧ startG J.y J.m0 1041 = BitVec.ofNat 64 (8 * J.st) ∧
      KsAt J.m0.dmem (startG J.y J.m0 40) J.a.inputs.toList ∧ J.a.inputs.size < 2 ^ 64 ∧
      25 * J.a.height ≤ J.a.inputs.size ∧ J.st < J.a.height := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hinv := hpre.2.1
  obtain ⟨ib, hib, hsz, hks⟩ := hinv.2.1.2.2.2.2.2.1
  have hfr := hpre.1
  have h40 : startG J.y J.m0 40 = ib := by
    show BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 72) 8) = ib
    rw [wordOf_usizeAt hib, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcs : wordOf J.m0.dmem J.y.cs 8 = J.a.height := by
    rw [wordOf_congr (b := J.y.hp) hinv.1.2.2.2.2.2.2.2.2.1.2.2, wordOf_usizeAt hinv.1.2.2.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_, h40 ▸ hks, hsz.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl, hpre.2.2.2.1⟩
  · show BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 80) 8) = _
    rw [wordOf_usizeAt hsz]
  · show BitVec.ofNat 64 (wordOf J.m0.dmem J.y.cs 8) = _
    rw [hcs]
  · rw [startG_word J.y J.m0 (by decide), show 8 * (1003 - 1000) = 24 from rfl, hfr.2.2.2.2.2.2.2.2.1.2, Job.st,
      Nat.mul_comm]
  · rw [startG_word J.y J.m0 (by decide), show 8 * (1041 - 1000) = 328 from rfl, hfr.2.2.2.2.2.2.2.2.2.2.1.2,
      ofNat_mod64, Job.st, Nat.mul_comm J.t, Nat.mul_assoc]

/-- The block's rows: at least one, at most `32`, `32 t` plus each below the height. -/
theorem Job.n_bounds (hJ : Start J) (hlt : J.st < J.nR) : 1 ≤ J.n ∧ J.n ≤ runRows ∧ J.st + J.n ≤ J.a.height := by
  have := hJ.vals.2.2.2.2.2.2.2
  have hr : runRows = 32 := rfl
  unfold Job.n
  omega

/-- **A frame byte the leaf does not write** (it writes region 0's `[lo, hi)`): as before the walk. -/
theorem frame_same (hJ : Start J) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8)) {S : SState}
    {d : MachineData} (hm : Match (A.envAt k g st.data) S d) {lo hi : Nat} (hw : writesWithin S [(0, lo, hi)] = true)
    {o : Nat} (ho : o < frameSize) (hout : o + 8 < lo ∨ hi ≤ o + 8) :
    d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have hn : ¬ InLim (A.envAt k g st.data) [(0, lo, hi)] (rspOf J.m0 + BitVec.ofNat 64 o) := fun h => by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [Fragment.region0 hA h0 st.data, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [frame_off_toNat hJ ho, Fragment.fragBase_toNat h8] at h1 h2
    omega
  exact hm.sameOutside_within hA.wf hw _ hn

omit [Host] in
/-- **The buffer** at a state whose buffer bytes are another's. -/
theorem buf_keep {d d' : DataMem} {b : ProverAsm.Model.Witness.Tables.Buf 137}
    (hb : BufB d (rspOf J.m0 + BitVec.ofNat 64 bufOff) b)
    (hs : ∀ i < 8 * runRows * 137, d'.get? (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i)) =
      d.get? (rspOf J.m0 + BitVec.ofNat 64 (bufOff + i))) :
    BufB d' (rspOf J.m0 + BitVec.ofNat 64 bufOff) b := by
  intro c hc kk hkk u hu
  rw [add_off, hs _ (by
    have : kk < 32 := hkk
    have : c < 137 := hc
    simp only [runRows]
    omega), ← add_off]
  exact hb c hc kk hkk u hu

omit [Host] in
theorem lanesBytes_length (s : LeanVM.Semantics.KeccakState) :
    (ProverAsm.Statement.Transcript.lanesBytes s).length = 200 := by
  simp only [ProverAsm.Statement.Transcript.lanesBytes, List.length_flatMap, length_wordBytes8, List.map_const',
    Vector.length_toList, List.sum_replicate, smul_eq_mul]

omit [Host] in
/-- **The lanes** at a state whose lanes' bytes are another's. -/
theorem lanes_keep {d d' : MachineData} {j : Nat} (hL : J.Lanes j d)
    (hs : ∀ i < 6400, d'.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (3592 + i)) =
      d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (3592 + i))) : J.Lanes j d' := by
  intro r hr i hi
  have h := hL r hr i hi
  rw [lanesBytes_length] at hi
  have : r < 32 := hr
  rw [add_off] at h ⊢
  rw [show 3592 + 200 * r + i = 3592 + (200 * r + i) by omega] at h ⊢
  rw [hs _ (by omega)]
  exact h

/-- **`cM0`'s step**: the block's rows `n ≥ 1`, so to the gather's head `cG 0` with its words. -/
theorem step_cM0 (hJ : Start J) (hp : Placed code k)
    {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) : StepOk fact k J 1 := by
  intro g st hA
  rw [show node 1 = cM0 from rfl, hf J 1 (by decide)] at hA
  obtain ⟨⟨hC, hlt, ⟨h1006, h1007, h1040, h1043, h1117⟩, hbuf⟩, hL⟩ : Base J g st.data ∧ J.Lanes 0 st.data := hA.p
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨v41, v47, v1003, v1041, -, hsz, h25, hsth⟩ := hJ.vals
  obtain ⟨hn1, hn32, hnh⟩ := Job.n_bounds hJ hlt
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have hkg := hC.2.2
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  set E := cM0.envAt k g st.data with hE
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n = 0`: no run
    exfalso
    have h := hc.1
    dsimp only at h
    have e : (cM0.envAt k g st.data).vars 1006 = BitVec.ofNat 64 J.n := h1006
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_iff_eq] at h
    rw [e] at h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn32 (by decide)),
      Nat.zero_mod] at h'
    omega
  · -- to the gather's head
    obtain ⟨hkp, hsv, hwb⟩ := leaf_cM0_1
    have ek : ∀ x ∈ keepL ++ [1006, 1007, 1040, 1043, 1117], gOf (kσ cM0 (cG 0) wM0.S1) E x = g x :=
      fun x hx => gOf_svKeep hkp (env := E) hx
    have ev : ∀ q ∈ cM0sv, gOf (kσ cM0 (cG 0) wM0.S1) E q.1 = q.2.eval E :=
      fun q hq => gOf_of_sv (sv_of_svIs hsv hq)
    simp only [cM0sv, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ev
    obtain ⟨e104, e115, e1092, e1088, e1084, e1104, e1108, e1156, e1140, e1152, e1148, e1144, e1139, e1138, e1137,
      e1136, e1135, e1134, e1133, e1132, e1131, e1130, e1129, e1128, e1127, e1126, e1096, e1123, e1124, e1042,
      e1125⟩ := ev
    have u41 : E.vars 41 = BitVec.ofNat 64 J.a.inputs.size := (hkg 41 (by decide)).trans v41
    have u47 : E.vars 47 = BitVec.ofNat 64 J.a.height := (hkg 47 (by decide)).trans v47
    have u1003 : E.vars 1003 = BitVec.ofNat 64 J.st := (hkg 1003 (by decide)).trans v1003
    have u1041 : E.vars 1041 = BitVec.ofNat 64 (8 * J.st) := (hkg 1041 (by decide)).trans v1041
    have u1006 : E.vars 1006 = BitVec.ofNat 64 J.n := h1006
    have u40 : E.vars 40 = gOf (kσ cM0 (cG 0) wM0.S1) E 40 := (ek 40 (by decide)).symm
    have hb0 : E.base 0 = Fragment.fragBase J.m0 := Env.base_eq (Fragment.region0 hA (size := frameSize) rfl st.data)
    have hs : ∀ o, o < frameSize → 3592 ≤ o →
        st'.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
      fun o ho h3 => frame_same hJ hA rfl hm hwb ho (.inr (by omega))
    have hbase : ((cG 0).envAt k (gOf (kσ cM0 (cG 0) wM0.S1) E) st'.data).base 0 = Fragment.fragBase J.m0 := by
      rw [Env.base_eq (b := gOf (kσ cM0 (cG 0) wM0.S1) E 17) (n := frameSize + 8)
        (by show ((cG 0).regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
    refine .done _ (.inr ⟨2, _, hA.next (B := cG 0) (σ := kσ cM0 (cG 0) wM0.S1) (p := pOf edgeCap cM0 (cG 0))
      (lim := dirtyAll) hm hpc edge_cM0_cG0_1 (fresh2_none (by decide +kernel))
      (fun q hq => (List.not_mem_nil hq).elim) (align_ok h32 h8 hnw hbase)
      (fun a h => .inl (by
        rcases inLim_append.mp (h.resolve_right id) with h | h <;>
          exact inLim_keep (A := cM0) (B := cG 0) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h))
      ?_, by simp only [μ, preCuts_length, show (2 : Nat) < 100 by decide, show (1 : Nat) < 100 by decide,
        ↓reduceIte]; omega⟩)
    rw [hf J 2 (by decide)]
    show GAt J 0 _ _
    refine ⟨⟨common_leaf hJ hA rfl hC hm (writesWithin_widen hwb le_rfl (by decide)) fun x hx =>
        ek x (List.mem_append_left _ (List.mem_cons_of_mem 17 hx)), hlt,
      ⟨(ek 1006 (by decide)).trans h1006, (ek 1007 (by decide)).trans h1007, (ek 1040 (by decide)).trans h1040,
        (ek 1043 (by decide)).trans h1043, (ek 1117 (by decide)).trans h1117⟩,
      buf_keep hbuf fun i hi => hs _ (by simp only [bufOff, frameSize, runRows] at hi ⊢; omega)
        (by simp only [bufOff]; omega)⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hn1, lanes_keep hL fun i hi => hs _ (by simp only [frameSize]; omega)
        (by omega)⟩
    · rw [e104]
      exact u41
    · intro q hq
      simp only [laneIxG, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e1092]; lin_tac_u
      · rw [e1088]; lin_tac_u
      · rw [e1084]; lin_tac_u
      · rw [e1104]; lin_tac_u
      · rw [e1108]; lin_tac_u
      · rw [e1156]; lin_tac_u
      · rw [e1140]; lin_tac_u
      · rw [e1152]; lin_tac_u
      · rw [e1148]; lin_tac_u
      · rw [e1144]; lin_tac_u
      · rw [e1139]; lin_tac_u
      · rw [e1138]; lin_tac_u
      · rw [e1137]; lin_tac_u
      · rw [e1136]; lin_tac_u
      · rw [e1135]; lin_tac_u
      · rw [e1134]; lin_tac_u
      · rw [e1133]; lin_tac_u
      · rw [e1132]; lin_tac_u
      · rw [e1131]; lin_tac_u
      · rw [e1130]; lin_tac_u
      · rw [e1129]; lin_tac_u
      · rw [e1128]; lin_tac_u
      · rw [e1127]; lin_tac_u
      · rw [e1126]; lin_tac_u
    · -- lane 0's count past `32 t`: `32 t` below the length
      have hst : J.st < 2 ^ 64 := by omega
      have hle : J.st ≤ J.a.inputs.size := by omega
      rw [e1096]
      simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, u41, u1003, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hst, show decide (J.a.inputs.size < J.st) = false from
          decide_eq_false (by omega), BinOp.apply, ext_W64, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      have hle' : (BitVec.ofNat 64 J.st).toNat ≤ (BitVec.ofNat 64 J.a.inputs.size).toNat := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hst]
        exact hle
      rw [Sym.toNat_sub_of_le _ _ hle', BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt hst, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hsz)]
    · rw [e1124, ← u40]; lin_tac_u
    · rw [e1123, ← u40]; lin_tac_u
    · rw [e1042]; lin_tac_u
    · rw [e115]; lin_tac_u
    · rw [e1125]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb0, u1006, Fragment.fragBase,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
      simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring


/-! ## The gather's head -/

omit [Host] in
theorem allOf_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllOf P l → ∀ x ∈ l, P x
  | [], _, _, hx => absurd hx List.not_mem_nil
  | _ :: _, ⟨ha, hl⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact allOf_mem hl x hx

omit [Host] in
/-- `a + b < s` unsigned, no sum wrapping. -/
theorem ult_add_ofNat {a b s : Nat} (h : a + b < s) (hs : s < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).ult (BitVec.ofNat 64 s) = true := by
  have ha : a < 2 ^ 64 := Nat.lt_trans (by omega) hs
  have hb : b < 2 ^ 64 := Nat.lt_trans (by omega) hs
  have hab : a + b < 2 ^ 64 := Nat.lt_trans h hs
  rw [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hs]
  exact decide_eq_true h

omit [Host] in
theorem laneIxG_le : ∀ q ∈ laneIxG, q.2 ≤ 24 := by decide

omit [Host] in
/-- **A failed bounds check of row `j` does not hold** under the gather's words: each lane's index
`c · h + 32 t + j` is below `25 h ≤` the lanes' length. -/
theorem panic_false [Kraken.Labels] {E : Env} {ib : BitVec 64} {j : Nat} (hG : GatherW J E.vars ib)
    (hsz : J.a.inputs.size < 2 ^ 64) (h25 : 25 * J.a.height ≤ J.a.inputs.size) (hjh : J.st + j < J.a.height) :
    ∀ c ∈ panicConds j, c.eval E = false := by
  obtain ⟨h104, hlx, h1096, -⟩ := hG
  intro c hc
  simp only [panicConds, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨q, hq, hc⟩
  · simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, h1096, beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hsz),
      Nat.mod_eq_of_lt (Nat.lt_trans (show j < J.a.inputs.size by omega) hsz)] at this
    omega
  · have hv := hlx q hq
    have h24 := Nat.mul_le_mul_right J.a.height (laneIxG_le q hq)
    have hlt : q.2 * J.a.height + J.st + j < J.a.inputs.size := by omega
    rcases hc with rfl | rfl | rfl
    · simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hv, h104,
        ult_add_ofNat hlt hsz, Bool.not_true]
    · have h' := ult_add_ofNat hlt hsz
      rw [BitVec.add_comm] at h'
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hv, h104, h', Bool.not_true]
    · have h0 := ult_add_ofNat (a := q.2 * J.a.height + J.st) (b := 0) (by omega) hsz
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hv, h104, h0, Bool.not_true]

omit [Host] in
/-- The gather's words with every ghost kept. -/
theorem GatherW.keep [Kraken.Labels] {g g' : Nat → BitVec 64} {ib : BitVec 64} (h : GatherW J g ib)
    (hk : ∀ x ∈ gatherKeep, g' x = g x) : GatherW J g' ib := by
  obtain ⟨h104, hlx, h1096, h1124, h1123, h1042, h115, h1125⟩ := h
  have k : ∀ x, x ∈ gatherKeep → g' x = g x := hk
  refine ⟨(k 104 (by decide)).trans h104, fun q hq => (hk q.1 (List.mem_append_right _
      (List.mem_map.mpr ⟨q, hq, rfl⟩))).trans (hlx q hq), (k 1096 (by decide)).trans h1096,
    (k 1124 (by decide)).trans h1124, (k 1123 (by decide)).trans h1123, (k 1042 (by decide)).trans h1042,
    (k 115 (by decide)).trans h115, (k 1125 (by decide)).trans h1125⟩

/-- **The lanes in the context**: their buffer the start's ghost 40, their words bytes the claims read. -/
theorem inputs_ctx (hJ : Start J) :
    KsAt J.m0.dmem (startG J.y J.m0 40) J.a.inputs.toList ∧
      ∀ i < 8 * J.a.inputs.size, J.a.reads (startG J.y J.m0 40 + BitVec.ofNat 64 i) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨-, -, -, -, -, ⟨ib, hib, -, hks⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨hib', -⟩ := UsizeAt.of_restrictTo hib
  obtain ⟨hks', hR⟩ := KsAt.of_restrictTo hks
  have h40 : startG J.y J.m0 40 = ib := by
    show BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 72) 8) = ib
    rw [wordOf_usizeAt hib', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [h40]
  exact ⟨hks', fun i hi => hR i (by simpa using hi)⟩

omit [Host] in
/-- The running sum before lane `l + 3`: `ib + 8 ((l + 2) h + 32 t + j)`. -/
theorem laneSum_eval [Kraken.Labels] {env : Env} {ib : BitVec 64} {j : Nat}
    (h1124 : env.vars 1124 = ib + BitVec.ofNat 64 (8 * J.st))
    (h1042 : env.vars 1042 = BitVec.ofNat 64 (16 * J.a.height)) (h115 : env.vars 115 = BitVec.ofNat 64 (8 * J.a.height)) :
    ∀ l, (laneKey.laneSum j l).eval env = ib + BitVec.ofNat 64 (8 * ((l + 2) * J.a.height + J.st + j))
  | 0 => by
    simp only [laneKey.laneSum, ea, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64, h1124,
      h1042, Int.toNat_zero]
    simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
    ring
  | l + 1 => by
    simp only [laneKey.laneSum, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64, h115,
      laneSum_eval h1124 h1042 h115 l]
    simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

omit [Host] in
/-- **Lane `l`'s address** (`laneKey j l`), from the gather's words: `ib + 8 (l h + 32 t + j)`. -/
theorem laneKey_eval [Kraken.Labels] {env : Env} {ib : BitVec 64} {j l : Nat}
    (h1124 : env.vars 1124 = ib + BitVec.ofNat 64 (8 * J.st))
    (h1123 : env.vars 1123 = ib + BitVec.ofNat 64 (8 * (J.a.height + J.st)))
    (h1042 : env.vars 1042 = BitVec.ofNat 64 (16 * J.a.height)) (h115 : env.vars 115 = BitVec.ofNat 64 (8 * J.a.height)) :
    (laneKey j l).eval env = ib + BitVec.ofNat 64 (8 * (l * J.a.height + J.st + j)) := by
  match l with
  | 0 | 1 | 2 =>
    simp only [laneKey, ea, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64, h1124, h1123,
      h1042, Int.toNat_zero]
    simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
    ring
  | l + 3 =>
    have hs := laneSum_eval (j := j) h1124 h1042 h115 l
    simp only [laneKey]
    split <;>
    · simp only [ea, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64, h115, hs, Int.toNat_zero]
      simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
      ring

omit [Host] in
/-- `cL j`'s lane regions: region `21 + l` lane `l`'s 8 bytes, base ghost `60 + l`. -/
theorem cL_rs (j l : Nat) (hl : l < 25) : (cL j).rs[21 + l]? = some (60 + l, 8) := by
  have : ∀ l < 25, (cL 0).rs[21 + l]? = some (60 + l, 8) := by decide
  exact this l hl

omit [Host] in
theorem cL_len (j : Nat) : (cL j).rs.length = 46 := by
  show (baseRs ++ (List.range 25).map fun l => (60 + l, 8)).length = 46
  simp [baseRs]

omit [Host] in
theorem cL_ro (j r : Nat) (hr : r < 46) (h : r ∉ (cL j).ro) : r = 0 := by
  have : ∀ r < 46, r ∉ (cL 0).ro → r = 0 := by decide
  exact this r hr h

omit [Host] in
theorem cL_aliases (j : Nat) {q : Sym × Nat × Int} (hq : q ∈ (cL j).aliases) :
    ∃ l < 25, q = (laneKey j l, 21 + l, 0) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
  exact ⟨l, List.mem_range.mp hl, rfl⟩

/-- **The gather's head `cG j`, row `j`**: every failed bounds check refuted, to its loads `cL j` with the 25
lanes of row `32 t + j` in their regions. -/
theorem step_cG_of (hJ : Start J) (hp : Placed code k) {j : Nat} {lv : List Leaf}
    (hw : run code jt cuts (cG j).i (cG j).S = some lv) (hck : GOk j lv = true) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 (cG j) (GAt J j) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k J.m0 8 J.Out H0 (cL j) (LAt J j) g' st') st := by
  obtain ⟨⟨hC, hlt, ⟨h1006, h1007, h1040, h1043, h1117⟩, hbuf⟩, hGW, hjn, hL⟩ := hA.p
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨-, -, -, -, -, hsz, h25, -⟩ := hJ.vals
  obtain ⟨hn1, hn32, hnh⟩ := Job.n_bounds hJ hlt
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have hkg := hC.2.2
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h21 : g 21 = addrOf gPowTablesLabel := hkg 21 (by decide)
  have hck' := List.all_eq_true.mp hck
  refine At2.walk hp hA hw ?_ ?_
  · refine allOf_of_forall fun lf hlf => ?_
    rcases Bool.or_eq_true_iff.mp (hck' lf hlf) with h | h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]
      trivial
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1]
      trivial
  refine allOf_of_forall fun lf hlf st' hH => ?_
  obtain ⟨hm, hc, hpc⟩ := hH
  rcases Bool.or_eq_true_iff.mp (hck' lf hlf) with h | h
  · -- a failed bounds check: refuted
    exfalso
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, p, hpm, hp2, hpc'⟩ := h
    have hev := allOf_mem hc p hpm
    rw [panic_false hGW hsz h25 (by omega) p.1 hpc', hp2] at hev
    cases hev
  -- the edge to `cL j`
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, hok⟩, hkp⟩, hsv⟩, hwb⟩, hpo⟩ := h
  rw [hs] at hpc
  set E := (cG j).envAt k g st.data with hE
  set σ := kσ (cG j) (cL j) lf.S with hσ
  have ek : ∀ x ∈ gatherKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hkp (env := E) hx
  obtain ⟨h104, hlx, h1096, h1124, h1123, h1042, h115, h1125⟩ := hGW
  have e60 : ∀ l < 25, gOf σ E (60 + l) = g 40 + BitVec.ofNat 64 (8 * (l * J.a.height + J.st + j)) := fun l hl =>
    (gOf_of_sv (sv_of_svIs hsv (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))).trans
      (laneKey_eval h1124 h1123 h1042 h115)
  -- the lanes' words, bytes the claims read, the start's at the leaf
  obtain ⟨hks, hR⟩ := inputs_ctx hJ
  have hg40 : g 40 = startG J.y J.m0 40 := hkg 40 (by decide)
  have hksz : 8 * J.a.inputs.toList.length = 8 * J.a.inputs.size := by simp
  have hrd : ∀ p, J.a.reads p → st'.data.dmem.get? p = J.m0.dmem.get? p := fun p hp => by
    have hr : FillReads .keccak J.y J.a p := fillReads_of_reads hp
    rw [hm.sameOutside_within hA.wf (writesWithin_widen (lo' := 0) (hi' := frameSize + 8) hwb le_rfl (by decide)) _
      fun h => not_fillJ_of_frame hpre
      hJ.s8 (Fragment.inFrag_of_inLim (Fragment.region0 hA (size := frameSize) rfl st.data) hJ.frame_noWrap
        (by decide) h) (fillJ_of_reads hr)]
    exact reads_same hJ (frameCut_kcut _ _ _) hA h21 hr (hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 p (.inr hp))
  have hidx : ∀ l < 25, l * J.a.height + J.st + j < J.a.inputs.size := fun l hl => by
    have := Nat.mul_le_mul_right J.a.height (show l ≤ 24 by omega)
    omega
  have hlr : ∀ l < 25, ∀ i < 8, J.a.reads (g 40 + BitVec.ofNat 64 (8 * (l * J.a.height + J.st + j)) +
      BitVec.ofNat 64 i) := fun l hl i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hg40]
    exact hR _ (by have := hidx l hl; omega)
  have hlnw : ∀ l < 25, NoWrap (g 40 + BitVec.ofNat 64 (8 * (l * J.a.height + J.st + j))) 8 := fun l hl => by
    have h := hks.1
    rw [hksz, ← hg40] at h
    have := hidx l hl
    unfold NoWrap at h ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * _) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hs3 : ∀ o, o < frameSize → 3592 ≤ o →
      st'.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
    fun o ho h3 => frame_same hJ hA rfl hm hwb ho (.inr (by omega))
  have hbase : ((cL j).envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
    rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8)
      (by show ((cL j).regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
  have hlane : ∀ {env : Env}, env.vars 1124 = g 1124 → env.vars 1123 = g 1123 → env.vars 1042 = g 1042 →
      env.vars 115 = g 115 → ∀ l < 25, (laneKey j l).eval env =
        g 40 + BitVec.ofNat 64 (8 * (l * J.a.height + J.st + j)) := fun a b c d l hl =>
    laneKey_eval (a.trans h1124) (b.trans h1123) (c.trans h1042) (d.trans h115)
  refine .done _ ⟨gOf σ E, hA.next (B := cL j) (σ := σ) (p := pOf edgeCap (cG j) (cL j)) (lim := dirtyAll)
    (P' := LAt J j) hm hpc hok ?_ ?_ (align_ok h32 h8 hnw hbase)
    (fun a h => .inl (by
      rcases inLim_append.mp (h.resolve_right id) with h | h <;>
        exact inLim_keep (A := cG j) (B := cL j) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h)) ?_⟩
  · -- the 25 new regions: bytes the claims read
    rw [hpo]
    intro r hr b n hb
    have hrl : r < 46 := by
      rw [Cut.regions_get] at hb
      by_contra hc
      rw [List.getElem?_eq_none (by rw [cL_len]; omega)] at hb
      cases hb
    obtain ⟨l, hl, rfl⟩ : ∃ l < 25, r = 21 + l := ⟨r - 21, by omega, by omega⟩
    rw [Cut.regions_get, cL_rs j l hl, Option.map_some, Option.some.injEq, Prod.mk.injEq, e60 l hl] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi => hk' _ (FillInv.isSome hpre.2.1 (fillReads_of_reads (hlr l hl i hi))), hlnw l hl,
      fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => not_outB_of_fillReads hpre (fillReads_of_reads (hlr l hl i hi)),
      fun h => absurd h List.not_mem_nil⟩
    have hr2 : r2 < 46 := by
      rw [Cut.regions_get] at hb2
      by_contra hc
      rw [List.getElem?_eq_none (by rw [cL_len]; omega)] at hb2
      cases hb2
    have hro21 : 21 + l ∈ (cL j).ro := List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
    obtain rfl := cL_ro j r2 hr2 (hro.resolve_left (not_not.mpr hro21))
    rw [Cut.regions_get, show (cL j).rs[0]? = some (17, frameSize + 8) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, ek 17 (by decide), h17] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact apart_symm (frame_apart_reads hpre hJ.s8 (Nat.zero_lt_succ _) (hlnw l hl)
      fun i hi => fillReads_of_reads (hlr l hl i hi))
  · -- the lanes' addresses: their regions' bases
    intro q hq
    obtain ⟨l, hl, rfl⟩ := cL_aliases j hq
    have hreg : ((cL j).envAt k (gOf σ E) st'.data).regions[21 + l]? = some (gOf σ E (60 + l), 8) := by
      show ((cL j).regions _)[21 + l]? = _
      rw [Cut.regions_get, cL_rs j l hl]
      rfl
    rw [Env.base_eq hreg, e60 l hl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hv : ((cL j).envAt k (gOf σ E) st'.data).vars = gOf σ E := by
      generalize gOf σ E = G
      rfl
    have ev : ∀ x ∈ gatherKeep, ((cL j).envAt k (gOf σ E) st'.data).vars x = g x := fun x hx =>
      (congrFun hv x).trans (ek x hx)
    exact hlane (ev 1124 (mem_gatherKeep (by decide))) (ev 1123 (mem_gatherKeep (by decide)))
      (ev 1042 (mem_gatherKeep (by decide))) (ev 115 (mem_gatherKeep (by decide))) l hl
  · -- the facts
    refine ⟨⟨⟨common_leaf hJ hA rfl hC hm (writesWithin_widen hwb le_rfl (by decide)) fun x hx =>
        ek x (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem 17 hx))), hlt,
      ⟨(ek 1006 (by decide)).trans h1006, (ek 1007 (by decide)).trans h1007, (ek 1040 (by decide)).trans h1040,
        (ek 1043 (by decide)).trans h1043, (ek 1117 (by decide)).trans h1117⟩,
      buf_keep hbuf fun i hi => hs3 _ (by simp only [bufOff, frameSize, runRows] at hi ⊢; omega)
        (by simp only [bufOff]; omega)⟩,
      by rw [ek 40 (by decide)]; exact GatherW.keep ⟨h104, hlx, h1096, h1124, h1123, h1042, h115, h1125⟩ ek,
      hjn, lanes_keep hL fun i hi => hs3 _ (by simp only [frameSize]; omega) (by omega)⟩, fun l hl => ?_⟩
    rw [e60 l hl]
    intro u hu
    have hl8 : u < 8 := by rwa [length_wordBytes8] at hu
    have hb := gpow_word hks (i := l * J.a.height + J.st + j) (by simpa using hidx l hl) u
      (by rw [length_wordBytes8]; exact hl8)
    rw [show off (startG J.y J.m0 40) (8 * (l * J.a.height + J.st + j)) =
      g 40 + BitVec.ofNat 64 (8 * (l * J.a.height + J.st + j)) by rw [hg40]] at hb
    rw [hrd _ (hlr l hl u hl8), hb]
    have hgd : J.lane j l = J.a.inputs[l * J.a.height + J.st + j]'(hidx l hl) := by simp [Job.lane, hidx l hl]
    simp only [hgd]


omit [Host] in
theorem node_cG : ∀ j < 32, node (2 + 2 * j) = cG j := by
  intro j hj
  interval_cases j <;> rfl

omit [Host] in
theorem node_cL : ∀ j < 32, node (3 + 2 * j) = cL j := by
  intro j hj
  interval_cases j <;> rfl

omit [Host] in
theorem preFact_cG [Kraken.Labels] (J : Job) {j : Nat} (hj : j < 32) : preFact J (2 + 2 * j) = GAt J j := by
  unfold preFact
  simp only [show ¬ 2 + 2 * j = 0 by omega, show ¬ 2 + 2 * j = 1 by omega, show 2 + 2 * j < 66 by omega,
    show (2 + 2 * j) % 2 = 0 by omega, show (2 + 2 * j - 2) / 2 = j by omega, ↓reduceIte]

omit [Host] in
theorem preFact_cL [Kraken.Labels] (J : Job) {j : Nat} (hj : j < 32) : preFact J (3 + 2 * j) = LAt J j := by
  unfold preFact
  simp only [show ¬ 3 + 2 * j = 0 by omega, show ¬ 3 + 2 * j = 1 by omega, show 3 + 2 * j < 66 by omega,
    show ¬ (3 + 2 * j) % 2 = 0 by omega, show (3 + 2 * j - 3) / 2 = j by omega, ↓reduceIte]

/-- **`cG j`'s step**, from its walk. -/
theorem step_cG (hJ : Start J) (hp : Placed code k) {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop}
    (hf : FactOk fact) {j : Nat} (hj : j < 32) {lv : List Leaf} (hw : run code jt cuts (cG j).i (cG j).S = some lv)
    (hck : GOk j lv = true) : StepOk fact k J (2 + 2 * j) := by
  intro g st hA
  rw [node_cG j hj, hf J _ (by omega), preFact_cG J hj] at hA
  refine (step_cG_of hJ hp hw hck hA).mono fun st' ⟨g', h⟩ => .inr ⟨3 + 2 * j, g', ?_, ?_⟩
  · rw [node_cL j hj, hf J _ (by omega), preFact_cL J hj]
    exact h
  · simp only [μ, preCuts_length, show 3 + 2 * j < 100 by omega, show 2 + 2 * j < 100 by omega, ↓reduceIte]
    omega

/-- **The gather's heads' steps**, rows `0` to `31`. -/
theorem steps_cG (hJ : Start J) (hp : Placed code k) {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop}
    (hf : FactOk fact) : ∀ j < 32, StepOk fact k J (2 + 2 * j) := by
  intro j hj
  interval_cases j
  · exact step_cG hJ hp hf (by decide) wG0 (chk_cG0 _ wG0)
  · exact step_cG hJ hp hf (by decide) wG1 (chk_cG1 _ wG1)
  · exact step_cG hJ hp hf (by decide) wG2 (chk_cG2 _ wG2)
  · exact step_cG hJ hp hf (by decide) wG3 (chk_cG3 _ wG3)
  · exact step_cG hJ hp hf (by decide) wG4 (chk_cG4 _ wG4)
  · exact step_cG hJ hp hf (by decide) wG5 (chk_cG5 _ wG5)
  · exact step_cG hJ hp hf (by decide) wG6 (chk_cG6 _ wG6)
  · exact step_cG hJ hp hf (by decide) wG7 (chk_cG7 _ wG7)
  · exact step_cG hJ hp hf (by decide) wG8 (chk_cG8 _ wG8)
  · exact step_cG hJ hp hf (by decide) wG9 (chk_cG9 _ wG9)
  · exact step_cG hJ hp hf (by decide) wG10 (chk_cG10 _ wG10)
  · exact step_cG hJ hp hf (by decide) wG11 (chk_cG11 _ wG11)
  · exact step_cG hJ hp hf (by decide) wG12 (chk_cG12 _ wG12)
  · exact step_cG hJ hp hf (by decide) wG13 (chk_cG13 _ wG13)
  · exact step_cG hJ hp hf (by decide) wG14 (chk_cG14 _ wG14)
  · exact step_cG hJ hp hf (by decide) wG15 (chk_cG15 _ wG15)
  · exact step_cG hJ hp hf (by decide) wG16 (chk_cG16 _ wG16)
  · exact step_cG hJ hp hf (by decide) wG17 (chk_cG17 _ wG17)
  · exact step_cG hJ hp hf (by decide) wG18 (chk_cG18 _ wG18)
  · exact step_cG hJ hp hf (by decide) wG19 (chk_cG19 _ wG19)
  · exact step_cG hJ hp hf (by decide) wG20 (chk_cG20 _ wG20)
  · exact step_cG hJ hp hf (by decide) wG21 (chk_cG21 _ wG21)
  · exact step_cG hJ hp hf (by decide) wG22 (chk_cG22 _ wG22)
  · exact step_cG hJ hp hf (by decide) wG23 (chk_cG23 _ wG23)
  · exact step_cG hJ hp hf (by decide) wG24 (chk_cG24 _ wG24)
  · exact step_cG hJ hp hf (by decide) wG25 (chk_cG25 _ wG25)
  · exact step_cG hJ hp hf (by decide) wG26 (chk_cG26 _ wG26)
  · exact step_cG hJ hp hf (by decide) wG27 (chk_cG27 _ wG27)
  · exact step_cG hJ hp hf (by decide) wG28 (chk_cG28 _ wG28)
  · exact step_cG hJ hp hf (by decide) wG29 (chk_cG29 _ wG29)
  · exact step_cG hJ hp hf (by decide) wG30 (chk_cG30 _ wG30)
  · exact step_cG hJ hp hf (by decide) wG31 (chk_cG31 _ wG31)

end

end

end ProverAsm.Layout.FillJob.Keccak
