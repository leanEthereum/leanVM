module

public import ProverAsm.Bus.X64.Balance.Forms.StepB

/-!
# `prove_balance`'s forms: a table's `__rust_alloc`

From a side's forms' block (`cB s`, `PB s`) or after a table's `memset` (`cZ s t`, `PZ s t`), the walk calls
`__rust_alloc(24 n, 8)` for the next table's coefficients: the run is at `cA s t'` with `PA s t'` (`alloc_cA`).
After a `memset` the leaf first finishes the table: its coefficients' last element zero (`zeroOrKeep`), so the block
is a `CoefOk` (`step_cZ`); the leaf writes only the frame, the forms' block and that block, so the older blocks keep
their bytes (`leaf_keep`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- A ghost a call's results and `σ` do not set keeps its value. -/
theorem gC_keep [Kraken.Labels] {σ : List (Nat × Sym)} {j r : Nat} (hj : r ≠ j) (hσ : ∀ q ∈ σ, q.1 ≠ j)
    (env : Env) (d : MachineData) : gC σ [(.rax, r)] [] env d j = env.vars j := by
  have hnone : [((Reg64.rax : Reg64), r)].find? (fun q => q.2 == j) = none := by
    simp only [List.find?, beq_false_of_ne hj]
  unfold gC
  rw [hnone]
  exact sv_eval_of hσ env

/-- A ghost `σ` sets, not a result's: `σ`'s value. -/
theorem gC_set [Kraken.Labels] {σ : List (Nat × Sym)} {j r : Nat} (hj : r ≠ j) {v : Sym}
    (hσ : σ.lookup j = some v) (env : Env) (d : MachineData) : gC σ [(.rax, r)] [] env d j = v.eval env := by
  have hnone : [((Reg64.rax : Reg64), r)].find? (fun q => q.2 == j) = none := by
    simp only [List.find?, beq_false_of_ne hj]
  unfold gC sv
  rw [hnone, hσ]
  rfl

/-- A call check gives the leaf's writes and their ranges. -/
theorem callChk_parts {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} {args : List (Reg64 × Sym)} (h : callChk σ res A B p S lim args = true) :
    writesWithin S lim = true ∧ LimOk A entryRs lim = true := by
  simp only [callChk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, -⟩, hl⟩, -⟩, -⟩ := h
  unfold callOk2 at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.1.1.1.1.2, hl⟩

/-- **The blocks, reordered.** -/
theorem Blocks.perm {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData}
    {L L' : List (BitVec 64 × Nat)} (h : Blocks σ0 m0 σ d L) (hp : L.Perm L') : Blocks σ0 m0 σ d L' :=
  ⟨(hp.pairwise_iff fun h => Or.symm h).mp h.1, fun x hx => h.2 x (hp.mem_iff.mpr hx)⟩

/-- A coefficients' block, one of more blocks. -/
theorem CoefOk.cons {d : DataMem} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} (h : CoefOk d L p n)
    (x : BitVec 64 × Nat) : CoefOk d (x :: L) p n :=
  ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- A block of `L1`, one of `L2`'s when `L2` has `L1`'s. -/
theorem InBlk.mono {L1 L2 : List (BitVec 64 × Nat)} (h : ∀ y ∈ L1, y ∈ L2) {q : BitVec 64} (hq : InBlk L1 q) :
    InBlk L2 q :=
  let ⟨y, hy, h1, h2⟩ := hq
  ⟨y, h y hy, h1, h2⟩

/-- `rsSp`, `rsBlk`: their lengths, the spans and the forms' block. -/
theorem rsSp_length : rsSp.length = 8 := rfl
theorem rsBlk_length (s : Nat) : (rsBlk s).length = 9 := rfl
theorem rsBlk_7 (s : Nat) : (rsBlk s)[7]? = some (29, 96) := rfl
theorem rsBlk_8 (s : Nat) : (rsBlk s)[8]? = some (78 + s, 432) := rfl

/-- Table `t`'s width: positive, at most 137. -/
theorem wd_pos {t : Nat} (ht : t < 6) : 0 < wd t ∧ wd t ≤ 137 := by
  interval_cases t <;> decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A cut with side `s`'s forms' block** (region 8) and regions `ext` after it: `RegOk` with blocks `L` holding
them. -/
theorem regOk_blk {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {s : Nat}
    {ext : List (Nat × Nat)} (hrs : A.rs = rsBlk s ++ ext) (hlab : A.labels = c0.labels)
    (h29 : g 29 = spansAt m0) {L : List (BitVec 64 × Nat)} (h8 : (g (78 + s), 432) ∈ L)
    (hext : ∀ x ∈ ext, (g x.1, x.2) ∈ L) : RegOk σ0 S m0 A entryRs g L := by
  have hlen := rsBlk_length s
  have hrs' : A.rs = c0.rs ++ (29, 96) :: (78 + s, 432) :: ext := by
    rw [hrs, rsBlk, rsSp, List.append_assoc, List.append_assoc]
    rfl
  have hsp : ∀ x, ((29, 96) :: (78 + s, 432) :: ext)[0]? = some x → x = (29, 96) ∧ g 29 = spansAt m0 :=
    fun x hx => ⟨(Option.some.inj hx).symm, h29⟩
  refine regOk_of h hA hrs' hlab hsp fun r b n h8r hb => ⟨(b, n), ?_, Nat.le_refl _, Nat.le_refl _⟩
  rw [Cut.regions_get, hrs] at hb
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨rfl, rfl⟩ := hxe
  rcases Nat.lt_or_ge r 9 with hr | hr
  · obtain rfl : r = 8 := by omega
    rw [List.getElem?_append_left (by omega), rsBlk_8, Option.some.injEq] at hx
    subst hx
    exact h8
  · rw [List.getElem?_append_right (by omega)] at hx
    exact hext x (List.mem_of_getElem? hx)

/-- **The blocks `K` keep their bytes across a leaf** whose written regions lie in the blocks `Lw` (`RegOk`), apart
from `K`. -/
theorem leaf_keep {k : Nat} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st) {Lw K : List (BitVec 64 × Nat)} {σ : RtState}
    (hreg : RegOk σ0 S m0 A entryRs g Lw) (hB : Blocks σ0 m0 σ st.data (Lw ++ K)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk A entryRs lim = true) :
    ∀ q, InBlk K q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  intro q hq
  refine hm.sameOutside_within hA.wf hw q fun hq' => ?_
  rcases lim_byte h hS hreg hl hq' with ⟨-, hs⟩ | ⟨x, hx, h1, h2⟩
  · exact not_src (stack_entry h hs).1 (stack_entry h hs).2 (blk_byte hB (InBlk.of_append_right hq)).1
  · obtain ⟨y, hy, h3, h4⟩ := hq
    have := (List.pairwise_append.mp hB.1).2.2 x hx y hy
    unfold Apart at this
    omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

/-- **`__rust_alloc(24 n_t, 8)` to `cA s t`**, from a cut `A` with side `s`'s forms' block, the current side's
finished tables' blocks `Lt` and the older sides' `Lo`; the leaf keeps `Lo`'s bytes (`hLo`) and, with any memory
that keeps the blocks' bytes, `Lt`'s tables (`hcur`). -/
theorem alloc_cA (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    {s t : Nat} (hs3 : s < 3) (ht : t < 6) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st)
    (h0 : A.rs[0]? = some (17, fsz + 72)) (hdf : st.data.df = false) (hargs : ArgsG g m0)
    {Lt Lo : List (BitVec 64 × Nat)} {σ : RtState}
    (hreg : RegOk σ0 S m0 A entryRs g (Lt ++ [(g (78 + s), 432)] ++ Lo))
    (hs : StateOk rt S σ0 m0 a X σ (Lt ++ [(g (78 + s), 432)] ++ Lo) g st.data)
    (hside : SidesOk st.data.dmem Lo g s) (hb16 : (g (78 + s)).toNat % 16 = 0)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hl : l = rustAllocLabel)
    (hi : (cA s t).i = i) {σv : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callChk σv [(.rax, 200)] A (cA s t) 9 Sy lim [(.rdi, .lit (24 * wd t)), (.rsi, .lit 8)] = true)
    (hσv : ∀ q ∈ σv, 210 ≤ q.1)
    (hLo : ∀ q, InBlk Lo q → st1.data.dmem.get? q = st.data.dmem.get? q)
    (hcur : ∀ (d' : DataMem) (d2 : MachineData),
      (∀ q, InBlk (Lt ++ [(g (78 + s), 432)] ++ Lo) q → d'.get? q = st1.data.dmem.get? q) →
      CurOk d' Lt (gC σv [(.rax, 200)] [] (A.envAt k g st.data) d2) t) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA s t)
      (PA rt S σ0 m0 a X s t) (gC σv [(.rax, 200)] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  subst hl
  obtain ⟨hw0, hwt⟩ := wd_pos ht
  have h7 : (cA s t).rs[7]? = some (29, 96) := rsBlk_7 s
  have hlen : (cA s t).rs.length = 9 := rsBlk_length s
  have hrdi : (reg st1.data .rdi).toNat = 24 * wd t := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (callChk_arg hok List.mem_cons_self)]
    show (BitVec.ofNat 64 (24 * wd t)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _
      (callChk_arg hok (v := .lit 8) (List.mem_cons_of_mem _ List.mem_cons_self))]
    rfl
  refine alloc_step h hSr hA h0 hdf hreg hs hm hpc (hral σ)
    (fun h1 h2 => ⟨h1, by rw [hrdi]; omega, by rw [hrsi]; exact ⟨3, rfl⟩, h2⟩) (n := 24 * wd t) (by omega)
    (al := fun p => p.toNat % 8 = 0) (fun d2 hq => by rw [hrdi, hrsi] at hq; exact hq) hi hok
    (fun q hq => by have := hσv q hq; omega) (by decide) (fun _ => fresh2_none (by rw [hlen]))
    (fun _ => spA_ok h7) rfl ?_
  intro st2 σ1 hs2 hX2 hkeep hal hdf2
  have hg : ∀ j, j < 200 → gC σv [(.rax, 200)] [] (A.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_keep (by omega) (fun q hq he => by have := hσv q hq; omega) _ _
  have hr := gC_res σv 200 (A.envAt k g st.data) st2.data
  have h78 := hg (78 + s) (by omega)
  have hnw : ∀ x ∈ Lo, NoWrap x.1 x.2 := fun x hx => (hs.2.2.2.1.2 x (List.mem_append_right _ hx)).2.1.2.1
  refine ⟨hdf2, ArgsG.keepX hargs hX2, σ1,
    got (gC σv [(.rax, 200)] [] (A.envAt k g st.data) st2.data 200) (24 * wd t) ++ Lt ++
      [(gC σv [(.rax, 200)] [] (A.envAt k g st.data) st2.data (78 + s), 432)], Lo, ?_,
    hside.keep hnw (fun q hq => (hkeep q (InBlk.of_append_right hq)).trans (hLo q hq))
      (fun s' hs' => hg _ (by omega)), by rw [h78]; exact hb16, Lt, rfl, hcur _ _ hkeep, ?_⟩
  · rw [hr, h78]
    simpa only [List.append_assoc] using hs2
  · rw [hr]
    by_cases hz : reg st2.data .rax = 0
    · rw [hz]; rfl
    · exact hal hz

/-- **From a side's forms' block to its first `__rust_alloc`**: `cB s` with `PB s` to `cA s 0` with `PA s 0`. -/
theorem alloc_cB (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    {s : Nat} (hs3 : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB s) (PB rt S σ0 m0 a X s) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match ((cB s).envAt k g st.data) Sy st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok ((cB s).envAt k g st.data) k st1 (.call l i)) (hl : l = rustAllocLabel)
    (hi : (cA s 0).i = i)
    (hok : callChk [] [(.rax, 200)] (cB s) (cA s 0) 9 Sy limB [(.rdi, .lit (24 * wd 0)), (.rsi, .lit 8)] = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA s 0)
      (PA rt S σ0 m0 a X s 0) g st2) st1 := by
  obtain ⟨hdf, hargs, σ, Lc, Lo, hs, hside, hLc, hb16⟩ := hA.p
  subst hLc
  have h29 : g 29 = spansAt m0 := args_ofNat h hargs (k := 6) (by decide)
  have hrs : (cB s).rs = rsBlk s ++ [] := (List.append_nil _).symm
  obtain ⟨hw, hlo⟩ := callChk_parts hok
  have hLo := leaf_keep h (by omega) hA (Lw := [(g (78 + s), 432)]) (K := Lo)
    (regOk_blk h hA hrs rfl h29 List.mem_cons_self fun _ hx => by cases hx) hs.2.2.2.1 hm hw hlo
  exact (alloc_cA hral hSr h hs3 (t := 0) (by decide) (Lt := []) hA rfl hdf hargs
    (regOk_blk h hA hrs rfl h29 (by simp) fun _ hx => by cases hx) hs hside hb16 hm hpc hl hi hok
    (fun _ hq => by cases hq) hLo fun _ _ _ _ ht' => absurd ht' (Nat.not_lt_zero _)).mono fun _ h => ⟨_, h⟩

/-- **From a table's `memset` to the next table's `__rust_alloc`**: `cZ s t` with `PZ s t` (`t < 5`), the leaf
zeroing the coefficients' last element (`hz`), to `cA s (t + 1)` with `PA s (t + 1)`. -/
theorem alloc_cZ (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    {s t : Nat} (hs3 : s < 3) (ht : t < 5) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ s t) (PZ rt S σ0 m0 a X s t) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match ((cZ s t).envAt k g st.data) Sy st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok ((cZ s t).envAt k g st.data) k st1 (.call l i)) (hl : l = rustAllocLabel)
    (hi : (cA s (t + 1)).i = i)
    (hok : callChk [(210 + t, .ptr 9 0)] [(.rax, 200)] (cZ s t) (cA s (t + 1)) 9 Sy (limZ t)
      [(.rdi, .lit (24 * wd (t + 1))), (.rsi, .lit 8)] = true)
    (hz : zeroOrKeep Sy 9 (24 * wd t) (24 * wd t - 24) = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA s (t + 1))
      (PA rt S σ0 m0 a X s (t + 1)) g st2) st1 := by
  obtain ⟨hdf, hargs, σ, Lc, Lo, hs, hside, hb16, Lt, hLc, hcur, hal8, hnz, hby⟩ := hA.p
  subst hLc
  have h29 : g 29 = spansAt m0 := args_ofNat h hargs (k := 6) (by decide)
  have hrs : (cZ s t).rs = rsBlk s ++ [(200, 24 * wd t)] := rfl
  obtain ⟨hw, hlo⟩ := callChk_parts hok
  have hB := hs.2.2.2.1
  have hp2 : (Lt ++ [(g (78 + s), 432)] ++ Lo).Perm ((g (78 + s), 432) :: (Lt ++ Lo)) := by
    rw [List.append_assoc, List.singleton_append]
    exact List.perm_middle
  have hperm : ((g 200, 24 * wd t) :: Lt ++ [(g (78 + s), 432)]) ++ Lo |>.Perm
      ([(g 200, 24 * wd t), (g (78 + s), 432)] ++ (Lt ++ Lo)) := List.Perm.cons _ hp2
  have hK := leaf_keep h (by omega) hA (regOk_blk h hA hrs rfl h29 (by simp) (by simp)) (hB.perm hperm) hm hw hlo
  have hnw : ∀ x ∈ ((g 200, 24 * wd t) :: Lt ++ [(g (78 + s), 432)]) ++ Lo, NoWrap x.1 x.2 := fun x hx =>
    (hB.2 x hx).2.1.2.1
  have hb9 : ((cZ s t).envAt k g st.data).regions[9]? = some (g 200, 24 * wd t) := by
    show ((cZ s t).regions g)[9]? = _
    rw [Cut.regions_get, hrs, List.getElem?_append_right (by rw [rsBlk_length]), rsBlk_length]
    rfl
  refine (alloc_cA hral hSr h hs3 (t := t + 1) (by omega) (Lt := (g 200, 24 * wd t) :: Lt) hA rfl hdf hargs
    (regOk_blk h hA hrs rfl h29 (by simp) (by simp)) hs hside hb16 hm hpc hl hi hok
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact Nat.le_add_right _ _)
    (fun q hq => hK q (InBlk.of_append_right hq)) fun d' d2 hag t' ht' => ?_).mono fun _ h => ⟨_, h⟩
  rcases Nat.lt_or_ge t' t with hlt | hge
  · rw [gC_keep (by omega) (fun q hq he => by rw [List.mem_singleton.mp hq] at he; simp only at he; omega)]
    refine (CoefOk.keep (L := Lt) (fun x hx => hnw x (by simp [hx])) (fun q hq => ?_) (hcur t' hlt)).cons _
    exact (hag q (hq.mono fun y hy => by simp [hy])).trans (hK q (InBlk.of_append_left hq))
  · rw [show t' = t by omega]
    rw [gC_set (by omega) (v := .ptr 9 0) (by simp [List.lookup])]
    have hp : (Sym.ptr 9 0).eval ((cZ s t).envAt k g st.data) = g 200 := by
      show ((cZ s t).envAt k g st.data).base 9 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb9, BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [hp]
    exact ⟨List.mem_cons_self, hnz, hal8, bytes_keep (b := g 200) (n := 24 * wd t) hag (by simp)
      (hnw (g 200, 24 * wd t) (by simp)) (o := 0) (by simp) (by simp)
      (zero_bytes hm hb9 le_rfl hby hz)⟩


/-! ## Each walk -/

/-- Side 0's first `__rust_alloc`. -/
theorem step_cB0 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 0) (PB rt S σ0 m0 a X 0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 0)
      (PA rt S σ0 m0 a X 0 0) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wB0 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cB hral hSr h (by decide) hA hm hpc rfl rfl wB0_ok, trivial⟩

theorem step_cZ00 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 0) (PZ rt S σ0 m0 a X 0 0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 1)
      (PA rt S σ0 m0 a X 0 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ00 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 0) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ00_ok
      wZ00_z, trivial⟩

theorem step_cZ01 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 1) (PZ rt S σ0 m0 a X 0 1) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 2)
      (PA rt S σ0 m0 a X 0 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ01 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 1) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ01_ok
      wZ01_z, trivial⟩

theorem step_cZ02 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 2) (PZ rt S σ0 m0 a X 0 2) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 3)
      (PA rt S σ0 m0 a X 0 3) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ02 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 2) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ02_ok
      wZ02_z, trivial⟩

theorem step_cZ03 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 3) (PZ rt S σ0 m0 a X 0 3) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 4)
      (PA rt S σ0 m0 a X 0 4) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ03 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 3) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ03_ok
      wZ03_z, trivial⟩

theorem step_cZ04 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 0 4) (PZ rt S σ0 m0 a X 0 4) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 5)
      (PA rt S σ0 m0 a X 0 5) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ04 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 4) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ04_ok
      wZ04_z, trivial⟩

/-- Side 1's first `__rust_alloc`. -/
theorem step_cB1 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 1) (PB rt S σ0 m0 a X 1) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 0)
      (PA rt S σ0 m0 a X 1 0) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wB1 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cB hral hSr h (by decide) hA hm hpc rfl rfl wB1_ok, trivial⟩

theorem step_cZ10 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 0) (PZ rt S σ0 m0 a X 1 0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 1)
      (PA rt S σ0 m0 a X 1 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ10 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 0) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ10_ok
      wZ10_z, trivial⟩

theorem step_cZ11 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 1) (PZ rt S σ0 m0 a X 1 1) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 2)
      (PA rt S σ0 m0 a X 1 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ11 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 1) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ11_ok
      wZ11_z, trivial⟩

theorem step_cZ12 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 2) (PZ rt S σ0 m0 a X 1 2) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 3)
      (PA rt S σ0 m0 a X 1 3) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ12 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 2) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ12_ok
      wZ12_z, trivial⟩

theorem step_cZ13 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 3) (PZ rt S σ0 m0 a X 1 3) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 4)
      (PA rt S σ0 m0 a X 1 4) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ13 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 3) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ13_ok
      wZ13_z, trivial⟩

theorem step_cZ14 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 1 4) (PZ rt S σ0 m0 a X 1 4) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 5)
      (PA rt S σ0 m0 a X 1 5) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ14 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 4) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ14_ok
      wZ14_z, trivial⟩

/-- Side 2's first `__rust_alloc`. -/
theorem step_cB2 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cB 2) (PB rt S σ0 m0 a X 2) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 0)
      (PA rt S σ0 m0 a X 2 0) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wB2 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cB hral hSr h (by decide) hA hm hpc rfl rfl wB2_ok, trivial⟩

theorem step_cZ20 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 0) (PZ rt S σ0 m0 a X 2 0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 1)
      (PA rt S σ0 m0 a X 2 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ20 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 0) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ20_ok
      wZ20_z, trivial⟩

theorem step_cZ21 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 1) (PZ rt S σ0 m0 a X 2 1) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 2)
      (PA rt S σ0 m0 a X 2 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ21 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 1) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ21_ok
      wZ21_z, trivial⟩

theorem step_cZ22 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 2) (PZ rt S σ0 m0 a X 2 2) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 3)
      (PA rt S σ0 m0 a X 2 3) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ22 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 2) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ22_ok
      wZ22_z, trivial⟩

theorem step_cZ23 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 3) (PZ rt S σ0 m0 a X 2 3) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 4)
      (PA rt S σ0 m0 a X 2 4) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ23 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 3) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ23_ok
      wZ23_z, trivial⟩

theorem step_cZ24 (hp : Placed code k) (hral : RustAllocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ 2 4) (PZ rt S σ0 m0 a X 2 4) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 5)
      (PA rt S σ0 m0 a X 2 5) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wZ24 ⟨rfl, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ => alloc_cZ (t := 4) hral hSr h (by decide) (by decide) hA hm hpc rfl rfl wZ24_ok
      wZ24_z, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Forms
