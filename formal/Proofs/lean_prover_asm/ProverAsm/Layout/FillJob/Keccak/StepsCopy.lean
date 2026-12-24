module

public import ProverAsm.Layout.FillJob.Keccak.StepsGather
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksL0
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksL1
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksL2
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksL3

/-!
# `KECCAK`'s block closure: the gather's loads and the copy

`cL j`: row `j`'s 25 lanes, loaded, stored at `3592 + 200 j` (`row_bytes`); then the next row's head `cG (j + 1)`
while R9 is not the rows' end, else (`j + 1 = n`) `memcpy` of the 32 states to `9992(%rsp)` and `cC1`.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff FrameAt)

@[expose] public section

/-- Byte `8 t + i` of the words' bytes: byte `i` of word `t`. -/
theorem getElem?_flatMap_wb : ∀ (ws : List UInt64) (t i : Nat), t < ws.length → i < 8 →
    (ws.flatMap LeanVM.Protocol.KeccakHash.wordBytes)[8 * t + i]? = some (Sym.byteOf (ws.getD t 0).toBitVec i)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | w :: ws, 0, i, _, hi => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [length_wordBytes8]; omega)]
    have := NativeRustcX64.Hasher.wordBytes_ofBitVec w.toBitVec
    rw [UInt64.ofBitVec_toBitVec] at this
    rw [this]
    simp [hi]
  | w :: ws, t + 1, i, h, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [length_wordBytes8]; omega), length_wordBytes8,
      show 8 * (t + 1) + i - 8 = 8 * t + i by omega, getElem?_flatMap_wb ws t i (by simp at h; omega) hi]
    rfl

/-- Byte `i` of a word's bytes. -/
theorem wb_getElem? (w : UInt64) {i : Nat} (hi : i < 8) :
    (LeanVM.Protocol.KeccakHash.wordBytes w)[i]? = some (Sym.byteOf w.toBitVec i) := by
  have := getElem?_flatMap_wb [w] 0 i (Nat.zero_lt_succ _) hi
  simpa using this

/-- Byte `8 l + u` of a state's bytes: byte `u` of lane `l`. -/
theorem lanesBytes_get? (s : LeanVM.Semantics.KeccakState) {l u : Nat} (hl : l < 25) (hu : u < 8) :
    (ProverAsm.Statement.Transcript.lanesBytes s)[8 * l + u]? = some (Sym.byteOf (s.toList.getD l 0).toBitVec u) :=
  getElem?_flatMap_wb s.toList l u (by simpa using hl) hu

section
variable [Host] {k : Nat} {J : Job}

/-- **A frame byte the leaf writes**, from its write: `findWrite`'s value's byte. -/
theorem leaf_frame_byte {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) (h0 : A.rs[0]? = some (17, frameSize + 8))
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d) {o : Nat} (ho : o < frameSize)
    {v : Sym} {t : Nat} (hf : findWrite 0 (o + 8) S.mem = some (v, t)) :
    d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = some (Sym.byteOf (v.eval (A.envAt k g st.data)) t) := by
  rw [← frag_off, hm.mem 0 _ _ (Fragment.region0 hA h0 st.data) (o + 8) (by omega)]
  simp only [memByte, hf]

/-- **Row `j`'s bytes after its loads' leaf**: the 25 lanes stored at `3592 + 200 j` are `inp j`'s. -/
theorem row_bytes (hJ : Start J) {j : Nat} (hjn : j < J.n) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 (cL j) (LAt J j) g st) {S : SState} {d : MachineData}
    (hm : Match ((cL j).envAt k g st.data) S d) (hrw : rowWs j S = true) :
    J.StAt d (3592 + 200 * j) (J.inp j) := by
  have hn32 := (Job.n_bounds hJ hA.p.1.1.2.1).2.1
  have hj : j < 32 := Nat.lt_of_lt_of_le hjn hn32
  intro i hi
  rw [lanesBytes_length] at hi
  obtain ⟨l, hl, u, hu, rfl⟩ : ∃ l < 25, ∃ u < 8, i = 8 * l + u :=
    ⟨i / 8, by omega, i % 8, Nat.mod_lt _ (by decide), by omega⟩
  have hf : findWrite 0 (3600 + 200 * j + 8 * l + u) S.mem = some (.load (21 + l) 0 8, u) := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hrw l (List.mem_range.mpr hl)) u (List.mem_range.mpr hu)
    exact beq_iff_eq.mp this
  have hb8 := leaf_frame_byte hA rfl hm (o := 3592 + 200 * j + (8 * l + u)) (by simp only [frameSize]; omega)
    (by rw [show 3592 + 200 * j + (8 * l + u) + 8 = 3600 + 200 * j + 8 * l + u by omega]; exact hf)
  rw [add_off, hb8, ← List.getElem?_eq_getElem, lanesBytes_get? _ hl hu]
  congr 2
  -- the loaded word: the lane's
  have hreg : ((cL j).envAt k g st.data).regions[21 + l]? = some (g (60 + l), 8) := by
    show ((cL j).regions g)[21 + l]? = _
    rw [Cut.regions_get, cL_rs j l hl]
    rfl
  have hb : ((cL j).envAt k g st.data).base (21 + l) = g (60 + l) := Env.base_eq hreg
  have hlane : (J.inp j).toList.getD l 0 = (J.lane j l).lane := by
    simp [Job.inp, hjn, hl]
  rw [hlane]
  show ((cL j).envAt k g st.data).load (21 + l) 0 8 = _
  refine ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun i hi => ?_
  rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  show st.data.dmem.get? _ = _
  rw [hA.p.2 l hl i (by rw [length_wordBytes8]; exact hi), ← List.getElem?_eq_getElem, wb_getElem? _ hi]

/-- **The lanes, row `j` stored**: rows below `j` kept, row `j` `inp j`'s, the rest zero. -/
theorem lanes_succ (hJ : Start J) {j : Nat} (hjn : j < J.n) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 (cL j) (LAt J j) g st) {S : SState} {d : MachineData}
    (hm : Match ((cL j).envAt k g st.data) S d) (hrw : rowWs j S = true)
    (hs : ∀ o, o < frameSize → ((816 ≤ o + 8 ∧ o + 8 < 3600 + 200 * j) ∨ 3800 + 200 * j ≤ o + 8) →
      d.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o)) :
    J.Lanes (j + 1) d := by
  have hL := hA.p.1.2.2.2
  intro r hr
  rcases Nat.lt_trichotomy r j with h | rfl | h
  · intro i hi
    have hi' : i < 200 := by rwa [lanesBytes_length] at hi
    have hr32 : r < 32 := hr
    have := hL r hr i (by rw [lanesBytes_length]; exact hi')
    simp only [show r < j + 1 by omega, h, ↓reduceIte] at this ⊢
    rw [add_off] at this ⊢
    rw [hs _ (by simp only [frameSize]; omega) (.inl (by omega))]
    exact this
  · simp only [Nat.lt_succ_self, ↓reduceIte]
    exact row_bytes hJ hjn hA hm hrw
  · intro i hi
    have hi' : i < 200 := by rwa [lanesBytes_length] at hi
    have := hL r hr i (by rw [lanesBytes_length]; exact hi')
    simp only [show ¬ r < j + 1 by omega, show ¬ r < j by omega, ↓reduceIte] at this ⊢
    have hr32 : r < 32 := hr
    rw [add_off] at this ⊢
    rw [hs _ (by simp only [frameSize]; omega) (.inr (by omega))]
    exact this


omit [Host] in
/-- A ghost no result names is `σ`'s after a call. -/
theorem gC_of_find [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {env : Env} {d : MachineData}
    {x : Nat} (h : res.find? (fun q => q.2 == x) = none) : gC σ res [] env d x = gOf σ env x := by
  simp only [gC, h]
  rfl

omit [Host] in
/-- `rsp + (3792 + 200 j)` is the rows' end `rsp + (3592 + 200 n)` only at `j + 1 = n`. -/
theorem lastCond_eval [Kraken.Labels] {env : Env} {j n : Nat} {r : BitVec 64} (hj : j < 32) (hn : n ≤ 32)
    (hb : env.base 0 = r - BitVec.ofNat 64 8)
    (h1125 : env.vars 1125 = r + BitVec.ofNat 64 (3592 + 200 * n)) :
    (lastCond j).eval env = !decide (j + 1 = n) := by
  have e : env.base 0 + BitVec.ofInt 64 (3800 + 200 * (j : Int)) = r + BitVec.ofNat 64 (3792 + 200 * j) := by
    rw [show (3800 + 200 * (j : Int)) = ((3792 + 200 * j + 8 : Nat) : Int) by push_cast; ring, hb,
      BitVec.ofInt_natCast]
    simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add]
    ring
  simp only [lastCond, SBool.eval, CmpOp.apply, low_W64, Sym.eval, e, h1125]
  congr 1
  by_cases hq : j + 1 = n
  · simp [hq, show 3792 + 200 * j = 3592 + 200 * n by omega]
  · simp only [hq, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h
    have ha : 3792 + 200 * j < 2 ^ 64 := by omega
    have hb' : 3592 + 200 * n < 2 ^ 64 := by omega
    have := congrArg BitVec.toNat (add_left_cancel h)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb'] at this
    clear ha hb'
    omega


omit [Host] in
/-- `cG j'` takes all its regions from `cL j`, whatever the rows. -/
theorem cG_rs_le_pOf (j j' : Nat) : (cG j').rs.length ≤ pOf edgeCap (cL j) (cG j') := by
  have h1 : (cL j).rs = (cL 0).rs := rfl
  have h2 : (cG j').rs = (cG 0).rs := rfl
  have h3 : (cG j').i = (cG 0).i := rfl
  simp only [pOf, edgeCap, regIdxOf, h1, h2, h3]
  decide +kernel

/-- **The gather's loads `cL j`, row `j`**: to the next row's head (`j + 1 < n`), or `memcpy` of the states and to
`cC1` (`j + 1 = n`). -/
theorem step_cL_of (hJ : Start J) (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 8 ≤ J.S)
    {j : Nat} {lv : List Leaf} (hw : run code jt cuts (cL j).i (cL j).S = some lv) (hck : LOk j lv = true)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 (cL j) (LAt J j) g st) :
    Eventually (step1 Host.exe) (fun st' => (j + 1 < J.n ∧ ∃ g', At2 k J.m0 8 J.Out H0 (cG (j + 1)) (GAt J (j + 1)) g' st') ∨
      ∃ g', At2 k J.m0 8 J.Out H0 cC1 (OAt J 0) g' st') st := by
  obtain ⟨⟨⟨hC, hlt, ⟨h1006, h1007, h1040, h1043, h1117⟩, hbuf⟩, hGW, hjn, hL⟩, hlanes⟩ := hA.p
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨hn1, hn32, hnh⟩ := Job.n_bounds hJ hlt
  have hrr : runRows = 32 := rfl
  have hn32' : J.n ≤ 32 := hrr ▸ hn32
  have hj32 : j < 32 := by omega
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have hkg := hC.2.2
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h21 : g 21 = addrOf gPowTablesLabel := hkg 21 (by decide)
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hb0 : ((cL j).envAt k g st.data).base 0 = rspOf J.m0 - BitVec.ofNat 64 8 := Env.base_eq hr0
  have hck' := List.all_eq_true.mp hck
  have hcond : ∀ {lf : Leaf}, lf ∈ lv → ∀ {b : Bool}, lf.conds.contains (lastCond j, b) = true →
      CondsOk ((cL j).envAt k g st.data) lf.conds → b = !decide (j + 1 = J.n) := fun hlf b hb hc => by
    have := allOf_mem hc _ (List.contains_iff_mem.mp hb)
    dsimp only at this
    rw [← this]
    exact lastCond_eval hj32 hn32' hb0 hGW.2.2.2.2.2.2.2
  refine At2.walk hp hA hw ?_ ?_
  · refine allOf_of_forall fun lf hlf => ?_
    rcases Bool.or_eq_true_iff.mp (hck' lf hlf) with h | h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1]
      trivial
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1.1.1.1.1.1.1]
      rfl
  refine allOf_of_forall fun lf hlf st' hH => ?_
  obtain ⟨hm, hc, hpc⟩ := hH
  set E := (cL j).envAt k g st.data with hE
  rcases Bool.or_eq_true_iff.mp (hck' lf hlf) with h | h
  · -- to the next row's head
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, hct⟩, h31 | ⟨⟨⟨⟨hok, hkp⟩, hrw⟩, hwb⟩, hwf⟩⟩ := h
    · exfalso
      have := hcond hlf hct hc
      subst h31
      simp only [Bool.true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
      omega
    have hne := hcond hlf hct hc
    simp only [Bool.true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hne
    rw [hs] at hpc
    set σ := kσ (cL j) (cG (j + 1)) lf.S
    have ek : ∀ x ∈ gatherKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hkp (env := E) hx
    have hs3 : ∀ o, o < frameSize → ((816 ≤ o + 8 ∧ o + 8 < 3600 + 200 * j) ∨ 3800 + 200 * j ≤ o + 8) →
        st'.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
      fun o ho hout => by
        have hn : ¬ InLim E [(0, 72, 816), (0, 3600 + 200 * j, 3800 + 200 * j)] (rspOf J.m0 + BitVec.ofNat 64 o) :=
          fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl <;>
            · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              simp only at h1 h2
              rw [frame_off_toNat hJ ho, Fragment.fragBase_toNat h8] at h1 h2
              omega
        exact hm.sameOutside_within hA.wf hwb _ hn
    have hbase : ((cG (j + 1)).envAt k (gOf σ E) st'.data).base 0 = Fragment.fragBase J.m0 := by
      rw [Env.base_eq (b := gOf σ E 17) (n := frameSize + 8)
        (by show ((cG (j + 1)).regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek 17 (by decide), h17]
    refine .done _ (.inl ⟨(by omega), gOf σ E, hA.next (B := cG (j + 1)) (σ := σ)
      (p := pOf edgeCap (cL j) (cG (j + 1))) (lim := dirtyAll) (P' := GAt J (j + 1)) hm hpc hok
      (fresh2_none (cG_rs_le_pOf j (j + 1))) (fun q hq => absurd hq List.not_mem_nil)
      (align_ok h32 h8 hnw hbase)
      (fun a h => .inl (by
        rcases inLim_append.mp (h.resolve_right id) with h | h <;>
          exact inLim_keep (A := cL j) (B := cG (j + 1)) rfl rfl rfl rfl (ek 17 (by decide)) (ek 21 (by decide)) h))
      ⟨⟨common_leaf hJ hA rfl hC hm hwf fun x hx =>
          ek x (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem 17 hx))), hlt,
        ⟨(ek 1006 (by decide)).trans h1006, (ek 1007 (by decide)).trans h1007, (ek 1040 (by decide)).trans h1040,
          (ek 1043 (by decide)).trans h1043, (ek 1117 (by decide)).trans h1117⟩,
        buf_keep hbuf fun i hi => hs3 _ (by simp only [bufOff, frameSize, runRows] at hi ⊢; omega)
          (.inr (by simp only [bufOff]; omega))⟩,
        by rw [ek 40 (by decide)]; exact GatherW.keep hGW ek, by omega,
        lanes_succ hJ hjn hA hm hrw hs3⟩⟩)
  · -- the copy, to `cC1`
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hct⟩, hok⟩, hpo⟩, hkp⟩, hrw⟩, hrdi⟩, hrsi⟩, hrdx⟩, hrsp⟩, hwb⟩, hwb'⟩ := h
    have hlast := hcond hlf hct hc
    simp only [Bool.false_eq, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hlast
    rw [hs] at hpc
    set σ := cσ cRes (cL j) cC1 lf.S
    have hfind : ∀ x ∈ keepL ++ [1006, 1007, 1040, 1043, 1117], cRes.find? (fun q => q.2 == x) = none := by
      decide
    have ek : ∀ (d : MachineData), ∀ x ∈ keepL ++ [1006, 1007, 1040, 1043, 1117], gC σ cRes [] E d x = g x :=
      fun d x hx => (gC_of_find (hfind x hx)).trans (gOf_svKeep hkp (env := E) hx)
    have hs1 : ∀ o, o < frameSize → ((816 ≤ o + 8 ∧ o + 8 < 3600 + 200 * j) ∨ 3800 + 200 * j ≤ o + 8) →
        st'.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
      fun o ho hout => by
        have hn : ¬ InLim E [(0, 0, 8), (0, 72, 816), (0, 3600 + 200 * j, 3800 + 200 * j)]
            (rspOf J.m0 + BitVec.ofNat 64 o) :=
          fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;>
            · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
              obtain ⟨rfl, rfl⟩ := hb
              simp only at h1 h2
              rw [frame_off_toNat hJ ho, Fragment.fragBase_toNat h8] at h1 h2
              omega
        exact hm.sameOutside_within hA.wf hwb _ hn
    have hC1 : Common J g st'.data := common_leaf hJ hA rfl hC hm hwb' fun _ _ => rfl
    have hL1 : J.Lanes J.n st'.data := hlast ▸ lanes_succ hJ hjn hA hm hrw hs1
    refine (memcpy_call hmc hSm hJ hA rfl rfl ((hkg 23 (by decide)).trans rfl) rfl
      (fun a h => (show KCut (cL j) from ⟨rfl, rfl, rfl, rfl, rfl⟩).dirty_cases hJ hA h21 h) hC.2.1 hm hpc (o := 9992) (os := 3592) (n := 6400)
      (P' := OAt J 0) (A := cL j) (B := cC1) (σ := σ) (res := cRes) (p := pOf edgeCap (cL j) cC1) (by rw [hrdi]; rfl) (by rw [hrsi]; rfl) hrdx hrsp (by decide) (by decide) (by decide)
      (.inl (by decide)) hok hpo ?_ (fun d q hq => absurd hq List.not_mem_nil) ?_ ?_).mono fun st2 h => .inr ⟨_, h⟩
    · intro d a h
      rcases inLim_append.mp h with h | h
      · rcases inLim_append.mp h with h | h <;>
          exact inLim_keep (A := cL j) (B := cC1) rfl rfl rfl rfl ((ek d 17 (by decide))) (ek d 21 (by decide)) h
      · exact inLim_keep (A := cL j) (B := cC1) rfl rfl rfl rfl (ek d 17 (by decide)) (ek d 21 (by decide))
          (inLim_dirty0 (l := []) (lo := 10000) (hi := 16400) (by decide) (inLim_append.mpr (.inr h))
            fun q hq => absurd hq List.not_mem_nil)
    · intro d
      refine align_ok h32 h8 hnw ?_
      rw [Env.base_eq (b := gC σ cRes [] E d 17) (n := frameSize + 8)
        (by show (cC1.regions _)[0]? = _; rw [Cut.regions_get]; rfl), ek d 17 (by decide), h17]
    · intro st2 hk2 hdf2 hcp hso2
      have hnot : ∀ o, o < frameSize → (o < 9992 ∨ 16392 ≤ o) →
          ¬ (InRange (rspOf J.m0 + BitVec.ofNat 64 9992) 6400 (rspOf J.m0 + BitVec.ofNat 64 o) ∨
            scratch st'.data Sm (rspOf J.m0 + BitVec.ofNat 64 o)) := fun o ho h => by
        rintro (h' | h')
        · unfold NoWrap at hnw
          have h9 := frame_off_toNat hJ (o := 9992) (by decide)
          have hb9 : (rspOf J.m0 + BitVec.ofNat 64 9992).toNat + 6400 ≤ 2 ^ 64 := by
            rw [h9]
            simp only [frameSize] at hnw
            omega
          rw [ProverX64V3Clmul.Runtime.inRange_iff hb9, h9, frame_off_toNat hJ ho] at h'
          omega
        · have hrsp1 : rspOf st'.data = Fragment.fragBase J.m0 := by
            rw [show rspOf st'.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
            show E.base 0 + BitVec.ofInt 64 0 = _
            rw [Env.base_eq hr0]
            exact BitVec.add_zero _
          exact frame_not_scratch hJ hSm hrsp1 ho h'
      have hs2 : ∀ o, o < frameSize → (o < 9992 ∨ 16392 ≤ o) →
          st2.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) = st'.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) :=
        fun o ho h => hso2 _ (hnot o ho h)
      refine ⟨⟨common_call hJ hSm ?_ hC1 hk2 (W := fun q => InRange (rspOf J.m0 + BitVec.ofNat 64 9992) 6400 q)
          (fun q hq => ?_) hso2 (hdf2.trans hC1.2.1.symm) fun x hx => ek _ x (List.mem_append_left _
            (List.mem_cons_of_mem 17 hx)), hlt,
        ⟨(ek _ 1006 (by decide)).trans h1006, (ek _ 1007 (by decide)).trans h1007,
          (ek _ 1040 (by decide)).trans h1040, (ek _ 1043 (by decide)).trans h1043,
          (ek _ 1117 (by decide)).trans h1117⟩,
        buf_keep hbuf fun i hi => (hs2 _ (by simp only [bufOff, frameSize, runRows] at hi ⊢; omega)
          (.inr (by simp only [bufOff]; omega))).trans (hs1 _ (by simp only [bufOff, frameSize, runRows] at hi ⊢; omega)
            (.inr (by simp only [bufOff]; omega)))⟩,
        lanes_keep hL1 fun i hi => hs2 _ (by simp only [frameSize]; omega) (.inl (by omega)), fun r hr => ?_,
        Nat.zero_le _⟩
      · rw [show rspOf st'.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
        show E.base 0 + BitVec.ofInt 64 0 = _
        rw [Env.base_eq hr0]
        exact BitVec.add_zero _
      · have hfnw := hJ.frame_noWrap
        unfold NoWrap at hfnw hnw
        unfold InFrameB
        have h9 := frame_off_toNat hJ (o := 9992) (by decide)
        have hb9 : (rspOf J.m0 + BitVec.ofNat 64 9992).toNat + 6400 ≤ 2 ^ 64 := by
          rw [h9]
          simp only [frameSize] at hnw
          omega
        rw [ProverX64V3Clmul.Runtime.inRange_iff hb9, h9] at hq
        rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw, Fragment.fragBase_toNat h8]
        simp only [frameSize] at hnw ⊢
        omega
      · -- state `r`: the copy of the lanes' `r`
        have hr32 : r < 32 := hr
        have hinp : (if r < J.n then J.inp r else zeroSt) = J.outp 0 r := by
          unfold Job.outp Job.inp
          by_cases h : r < J.n <;> simp [h]
        intro i hi
        have hi' : i < 200 := by rwa [lanesBytes_length] at hi
        have := hL1 r hr i (by rw [lanesBytes_length]; exact hi')
        rw [hinp] at this
        rw [add_off] at this ⊢
        rw [show 9992 + 200 * r + i = 9992 + (200 * r + i) by omega, hcp _ (by omega),
          show 3592 + (200 * r + i) = 3592 + 200 * r + i by omega]
        exact this


omit [Host] in
theorem preFact_cC1 [Kraken.Labels] (J : Job) : preFact J 66 = OAt J 0 := by
  simp [preFact]

/-- **`cL j`'s step**, from its walk. -/
theorem step_cL (hJ : Start J) (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 8 ≤ J.S)
    {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) {j : Nat} (hj : j < 32)
    {lv : List Leaf} (hw : run code jt cuts (cL j).i (cL j).S = some lv) (hck : LOk j lv = true) :
    StepOk fact k J (3 + 2 * j) := by
  intro g st hA
  rw [node_cL j hj, hf J _ (by omega), preFact_cL J hj] at hA
  have hn32 : J.n ≤ 32 := by
    have : runRows = 32 := rfl
    unfold Job.n
    omega
  refine (step_cL_of hJ hp hmc hSm hw hck hA).mono fun st' h => .inr ?_
  have hμ : ∀ n', n' < 100 → 3 + 2 * j < n' → ∀ g' (d : MachineData), μ n' g' d < μ (3 + 2 * j) g st.data :=
    fun n' hn' hlt g' d => by
      simp only [μ, preCuts_length, hn', show 3 + 2 * j < 100 by omega, ↓reduceIte]
      omega
  rcases h with ⟨hlt, g', h⟩ | ⟨g', h⟩
  · have hj1 : j + 1 < 32 := by omega
    refine ⟨2 + 2 * (j + 1), g', ?_, hμ _ (by omega) (by omega) _ _⟩
    rw [node_cG _ hj1, hf J _ (by omega), preFact_cG J hj1]
    exact h
  · refine ⟨66, g', ?_, hμ _ (by decide) (by omega) _ _⟩
    rw [show node 66 = cC1 from rfl, hf J 66 (by decide), preFact_cC1]
    exact h

/-- **The gather's loads' steps**, rows `0` to `31`. -/
theorem steps_cL (hJ : Start J) (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpec Sm) (hSm : Sm + 8 ≤ J.S)
    {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop} (hf : FactOk fact) :
    ∀ j < 32, StepOk fact k J (3 + 2 * j) := by
  intro j hj
  interval_cases j
  · exact step_cL hJ hp hmc hSm hf (by decide) wL0 (chk_cL0 _ wL0)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL1 (chk_cL1 _ wL1)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL2 (chk_cL2 _ wL2)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL3 (chk_cL3 _ wL3)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL4 (chk_cL4 _ wL4)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL5 (chk_cL5 _ wL5)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL6 (chk_cL6 _ wL6)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL7 (chk_cL7 _ wL7)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL8 (chk_cL8 _ wL8)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL9 (chk_cL9 _ wL9)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL10 (chk_cL10 _ wL10)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL11 (chk_cL11 _ wL11)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL12 (chk_cL12 _ wL12)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL13 (chk_cL13 _ wL13)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL14 (chk_cL14 _ wL14)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL15 (chk_cL15 _ wL15)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL16 (chk_cL16 _ wL16)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL17 (chk_cL17 _ wL17)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL18 (chk_cL18 _ wL18)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL19 (chk_cL19 _ wL19)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL20 (chk_cL20 _ wL20)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL21 (chk_cL21 _ wL21)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL22 (chk_cL22 _ wL22)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL23 (chk_cL23 _ wL23)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL24 (chk_cL24 _ wL24)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL25 (chk_cL25 _ wL25)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL26 (chk_cL26 _ wL26)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL27 (chk_cL27 _ wL27)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL28 (chk_cL28 _ wL28)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL29 (chk_cL29 _ wL29)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL30 (chk_cL30 _ wL30)
  · exact step_cL hJ hp hmc hSm hf (by decide) wL31 (chk_cL31 _ wL31)

end

end

end ProverAsm.Layout.FillJob.Keccak
