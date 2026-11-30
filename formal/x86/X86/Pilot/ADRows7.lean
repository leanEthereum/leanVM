module

public import X86.Pilot.ADRows6
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: to the division (360 to 377)

The walk `v360`: the slice's bounds check and the empty `low_eq` refuted; RAX and R12 `13 P 1024`, the closure's
`width` and `low_eq` slice stored: `B377`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- `eq_table_serial`'s table has `2^k` entries. -/
theorem eqT_len (g : V) (r : List V) : (eqT g r).length = 2 ^ r.length := by
  unfold eqT
  suffices h : ∀ t : List V, (r.foldl (fun t rk => t.map (fun l => l ^^^ mulF128 g l rk) ++
      t.map (fun l => mulF128 g l rk)) t).length = t.length * 2 ^ r.length by
    rw [h]; simp
  induction r with
  | nil => intro t; simp
  | cons a r ih =>
    intro t
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_map, List.length_cons]
    rw [Nat.add_mul, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
/-- The low `eq` table has 1024 entries. -/
theorem le_len {n : Nat} {d : DataMem} (h : vecV d (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1) :
    lenAt d (fa m 208) = 1024 := by
  rw [← vecV_len, h, eqT_len, (rlo_len gS (inOf m) n).2]

/-- **To the division** (360 to 377). -/
theorem step360 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B360 k K m n st) : Eventually stepX (B377 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, hM⟩ := per_facts hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 377)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 264 := hA.r14.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 112 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E T360 st.data := by match_with using [T360] [hrsp, h13, h14] []
  ok_split v360_ok with k2 ax2 r122 cx2 dx2 di2 sp2 r132 r142 r152 l88 l200 l192 ww2 rg2
  obtain ⟨eA, eS⟩ := e360 E eN p26 hM hA.r12 hA.rbp
  have hll := le_len hA.le
  have hl232 : E.load 0 232 8 = BitVec.ofNat 64 1024 := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 224) rfl]
    unfold lenAt at hll
    rw [fa_off] at hll
    exact BitVec.eq_of_toNat_eq (by rw [hll]; rfl)
  have hl224 : E.load 0 224 8 = ptrAt st.data.dmem (fa m 208) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 216) rfl]; unfold ptrAt; rw [fa_off]
  have hult : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (nW m)) (BitVec.ofNat 64 (3072 * per m)) = false := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  refine walk_then hp v360 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h := hc1.1
    change CmpOp.apply .ult .W64 (a360.eval E) (s360.eval E) = true at h
    rw [show a360.eval E = _ from eA, show s360.eval E = _ from eS, hult] at h
    exact absurd h (by decide)
  · exfalso
    have h := hc1.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 0 232 8) (E.load 0 232 8)) (BitVec.ofNat 64 0) =
      true at h
    rw [hl232] at h
    exact absurd h (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 88, 96), (0, 192, 208)]) :=
    frR hm1 hwf ww2 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 88, 96), (0, 192, 208)] q → ((R0 m).toNat + 88 ≤ q.toNat ∧
      q.toNat < (R0 m).toNat + 96) ∨ ((R0 m).toNat + 192 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 208) :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at x y <;> omega
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp2).trans ((eval_ptr rfl 8).trans (r0_8 m))
  have hB1 : Body K m st1 := body_lo hpre hA.rc.bd hf1 (lim_lo hpre (by decide)) hk1 hm1.df hsp1
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym v360.S2.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg2]; rfl) rfl ho
  -- Headers and elements apart from the walk's writes.
  have hhd : ∀ v ∈ hs6 m, ∀ i < 24, ¬InLim m [(0, 88, 96), (0, 192, 208)] (v + BitVec.ofNat 64 i) :=
    fun v hv i hi hx => by
    have hq := hlim _ hx
    rcases hs6_cases v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sv_win hpre (q := sv m + BitVec.ofNat 64 i) ⟨by omega, by omega⟩ i hi rfl
    all_goals rw [faI_nat hpre (by omega)] at hq; omega
  have hel : ∀ v ∈ hs6 m, ∀ i < 16 * lenAt st.data.dmem v,
      ¬InLim m [(0, 88, 96), (0, 192, 208)] (ptrAt st.data.dmem v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp hv hi
    have := hlim _ hx
    omega
  have hvk : ∀ v ∈ hs6 m, vecV st1.data.dmem v = vecV st.data.dmem v := fun v hv =>
    vecV_keep hf1 (hhd v hv) (hel v hv)
  have hH1 : Heap K m st1.data.dmem (hs6 m) [] := heap_lo hpre hA.hp hf1
    (fun q h => by have := hlim q h; omega) hhd hk1
  have hrc : RC K m n st1 := RC.keep hpre hA.rc hB1
    (fun v hv => hvk v (List.mem_append_left _ (List.mem_append_left _ hv))) fun q hq =>
    hf1 q fun hx => by unfold InFr at hq; have := hlim q hx; omega
  have hp208 : ptrAt st1.data.dmem (fa m 208) = ptrAt st.data.dmem (fa m 208) := by
    unfold ptrAt; rw [fa_off]
    exact hf1.word fun i hi hx => by have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega
  have hsub : (Sym.bin .sub .W64 a360 s360).eval E = BitVec.ofNat 64 (13312 * per m) := by
    show BinOp.apply .sub .W64 (a360.eval E) (s360.eval E) = _
    rw [show a360.eval E = _ from eA, show s360.eval E = _ from eS, subN (by omega)]
    congr 1
    omega
  refine .done _ ⟨hpc1, hrc, hH1, (hvk _ (by simp [hs6])).trans hA.le, (hvk _ (by simp [hs6])).trans hA.rw,
    (reg_of hm1 ax2).trans hsub, (reg_of hm1 cx2).trans hl232, (reg_of hm1 dx2).trans rfl,
    (reg_of hm1 di2).trans (hl224.trans hp208.symm), (reg_all hm1 k2 (by simp)).trans hA.rbp,
    (reg_of hm1 r122).trans hsub, (reg_of hm1 r152).trans (show s360.eval E = _ from eS), ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · show word st1.data.dmem (fa m 80) = _
    rw [← r0_add m 80, hw1 _ (by decide), l88]; exact hl232
  · show word st1.data.dmem (fa m 184) = _
    rw [← r0_add m 184, hw1 _ (by decide), l192, hp208]; exact hl224
  · show word st1.data.dmem (fa m 192) = _
    rw [← r0_add m 192, hw1 _ (by decide), l200]; exact hl232

end

end

end X86.Pilot.ADRows
