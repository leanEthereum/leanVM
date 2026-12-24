module

public import ProverAsm.Bus.X64.Balance.Forms.StepA

/-!
# `prove_balance`'s forms: a table's `memset`

From after table `t`'s `__rust_alloc` (`cA s t`, `PA s t`), the walk tests the result: null, a panic's stop;
else `memset` of the block's first `n_t - 1` elements (`memset_cZ`). The run is then at `cZ s t` with `PZ s t`: the
block region 9, new (`fresh_cZ`), the newest block, all but its last element zero. `memset` writes only the block,
apart from every region of `cA` (`blk_apart_reg`), so it is a runtime call that gives the block (`RtPost`, for
`rt_call_eff`).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64.Absorb (and_self_apply eq_apply)

@[expose] public section

/-- A byte of a range is in none of the ranges apart from it. -/
theorem not_inRange_of_apart {p b q : BitVec 64} {n n2 : Nat} (hnw : NoWrap p n) (hap : Apart p n b n2)
    (h1 : b.toNat ≤ q.toNat) (h2 : q.toNat < b.toNat + n2) : ¬InRange p n q := fun hq => by
  rw [inRange_iff hnw] at hq
  unfold Apart at hap
  omega

/-- **A test's taken branch**: `test %r, %r` then `jne` taken, the register (ghost `j`) nonzero. -/
theorem nz_of_not_test [Kraken.Labels] {env : Env} {j : Nat}
    (hc : CondsOk env [((SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).not, true)]) :
    env.vars j ≠ 0 := fun h0 => by
  have h1 := hc.1
  simp only [SBool.eval, Sym.eval, and_self_apply, eq_apply, h0] at h1
  simp at h1

/-- `rsBlk`'s sizes are positive. -/
theorem rsBlk_pos (s : Nat) : ∀ x ∈ rsBlk s, 0 < x.2 := by
  simp [rsBlk, rsSp, c0_rs]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A new block apart from a cut's regions**: from the frame's and the entry's bytes, and from the blocks `Lw` the
others lie in. -/
theorem blk_apart_reg (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2}
    {g : Nat → BitVec 64} {Lw : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryRs g Lw) {p : BitVec 64}
    {n : Nat} (hn : 0 < n) (hnew : ∀ i < n, σ0.own (p + BitVec.ofNat 64 i) ∨ Unm m0 (p + BitVec.ofNat 64 i))
    (hap : ∀ y ∈ Lw, Apart p n y.1 y.2) {r : Nat} {b : BitVec 64} {n2 : Nat} (hn2 : 0 < n2)
    (hb : (A.regions g)[r]? = some (b, n2)) : Apart p n b n2 := by
  rcases Nat.lt_or_ge r 8 with hr | hr
  · exact LayoutTables.apart_of_new hn hnew hn2 fun i hi => reg_entry h hS hreg hr hb i hi
  · rcases hreg r b n2 hb with ⟨rfl, -⟩ | ⟨-, hE, -⟩ | ⟨-, -, y, hy, h1, h2⟩
    · omega
    · simp only [entryRs, List.mem_cons, List.not_mem_nil, or_false] at hE
      omega
    · have := hap y hy
      unfold Apart at this ⊢
      omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {X : XFacts}

/-- **Table `t`'s `memset`**: from `cA s t` with `PA s t`, the result nonnull (`hnz`), the leaf calling
`memset(block, 0, 24 n_t - 24)`, the run is at `cZ s t` with `PZ s t`. -/
theorem memset_cZ (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S) (h : BalancePre rt S σ0 T pool wp cell sc a m0)
    {s t : Nat} (ht : t < 6) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA s t) (PA rt S σ0 m0 a X s t) g st)
    (hnz : g 200 ≠ 0) {Sy : SState} {st1 : MachineState} (hm : Match ((cA s t).envAt k g st.data) Sy st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok ((cA s t).envAt k g st.data) k st1 (.call l i)) (hl : l = "memset")
    (hi : (cZ s t).i = i)
    (hok : callChk [] [] (cA s t) (cZ s t) 9 Sy limB
      [(.rdi, .var 200), (.rsi, .lit 0), (.rdx, .lit (24 * wd t - 24))] = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cZ s t)
      (PZ rt S σ0 m0 a X s t) g st2) st1 := by
  subst hl
  have hS : fsz ≤ S := by omega
  have hfz : fsz = 2464 := rfl
  obtain ⟨hw0, hwt⟩ := wd_pos ht
  have hw2 : 2 ≤ wd t := by interval_cases t <;> decide
  obtain ⟨hdf, hargs, σ, Lc, Lo, hs, hside, hb16, Lt, hLc, hcur, hal8⟩ := hA.p
  have hgot : got (g 200) (24 * wd t) = [(g 200, 24 * wd t)] := by
    unfold got; simp only [ite_eq_right_iff]; exact fun h => absurd h hnz
  rw [hgot] at hLc
  subst hLc
  set blk := (g (78 + s), 432)
  set cb := (g 200, 24 * wd t)
  have h29 : g 29 = spansAt m0 := args_ofNat h hargs (k := 6) (by decide)
  have hrs : (cA s t).rs = rsBlk s ++ [] := (List.append_nil _).symm
  obtain ⟨hw, hlo⟩ := callChk_parts hok
  have hB := hs.2.2.2.1
  have hcbL : cb ∈ [cb] ++ Lt ++ [blk] ++ Lo := by simp [cb]
  have hcb := (hB.2 cb hcbL).2.1
  have hcbnw : NoWrap (g 200) (24 * wd t) := hcb.2.1
  have hap : ∀ y ∈ Lt ++ [blk] ++ Lo, Apart (g 200) (24 * wd t) y.1 y.2 := by
    have := hB.1
    simp only [List.append_assoc, List.cons_append, List.pairwise_cons] at this
    exact fun y hy => this.1 y (by simpa using hy)
  have hnew : ∀ i < 24 * wd t, σ0.own (g 200 + BitVec.ofNat 64 i) ∨ Unm m0 (g 200 + BitVec.ofNat 64 i) :=
    fun i hi => (hcb.2.2 i hi).1
  have hregL : RegOk σ0 S m0 (cA s t) entryRs g ([cb] ++ Lt ++ [blk] ++ Lo) :=
    regOk_blk h hA hrs rfl h29 (by simp [blk]) fun _ hx => by cases hx
  have hregW : RegOk σ0 S m0 (cA s t) entryRs g [blk] :=
    regOk_blk h hA hrs rfl h29 List.mem_cons_self fun _ hx => by cases hx
  have hapR : ∀ r b n2, ((cA s t).regions g)[r]? = some (b, n2) → Apart (g 200) (24 * wd t) b n2 :=
    fun r b n2 hb => by
      have hn2 : 0 < n2 := by
        rw [Cut.regions_get] at hb
        obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb
        simp only [Prod.mk.injEq] at hxe
        rw [← hxe.2]
        exact rsBlk_pos s x (List.mem_of_getElem? hx)
      exact blk_apart_reg h hS hregW (by omega) hnew
        (fun y hy => hap y (by simp only [List.mem_singleton] at hy; simp [hy])) hn2 hb
  -- the leaf to the call
  have hs1 := StateOk.leaf h hS hA hregL hs hm hw hlo (g' := g) fun _ _ => rfl
  have hrsp1 := call_rsp hA rfl hm (by simp only [callChk, Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hc : callOk2 [] [] [] (cA s t) (cZ s t) 9 Sy limB [] [] = true := by
    simp only [callChk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
  have hcov : covOk [] (exOf [] []) (cA s t) (cZ s t) ((cA s t).dirty ++ limB) = true := by
    simp only [callChk, Bool.and_eq_true] at hok; exact hok.1.1.1.2
  have hrdi : reg st1.data .rdi = g 200 := hm.regs .rdi _ (callChk_arg hok List.mem_cons_self)
  have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi _ (callChk_arg hok (v := .lit 0) (by simp))
  have hrdx : (reg st1.data .rdx).toNat = 24 * wd t - 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (callChk_arg hok (v := .lit (24 * wd t - 24)) (by simp))]
    show (BitVec.ofNat 64 (24 * wd t - 24)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : ∀ q, InRange (g 200) (24 * wd t - 24) q → InRange (g 200) (24 * wd t) q := fun q hq => by
    unfold NoWrap at hcbnw
    rw [inRange_iff (by omega)] at hq
    rw [inRange_iff hcbnw]
    omega
  -- `memset`'s precondition
  have hPc : MemsetPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    refine ⟨⟨(callee_rtPre (Sr := 0) h (by omega) hrsp1 hs1.2.1 hs1.1).1, ?_, ?_, ?_⟩,
      (callee_rtPre h hSr hrsp1 hs1.2.1 hs1.1).1, hm.df.trans hdf⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      exact fun i hi => (hs1.2.2.2.1.2 cb hcbL).2.1.1 i (show i < 24 * wd t by omega)
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      unfold NoWrap at hcbnw ⊢
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx, hrsp1]
      exact LayoutTables.apart_of_new (by omega) (fun i hi => hnew i (by omega)) (by decide)
        fun i hi => ⟨(frame_entry h hS (i := i) (by omega)).1, (frame_entry h hS (i := i) (by omega)).2.1⟩
  refine (At2.call hA hm hpc hset hPc hi (σ := []) (res := []) (resM := []) (p := 9) (lim := limB) (clim := [])
    (cp := []) (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRange (g 200) (24 * wd t - 24) q ∨
      (st1.data.dmem.get? q).isNone) hc ?_).mono fun _ h => ⟨_, h⟩
  intro st2 ⟨hpost, hdf2⟩
  have hv : GOk [] (exOf [] []) ((cA s t).envAt k g st.data) g := gC_gok [] [] [] _ st2.data
  have hgC : gC [] [] [] ((cA s t).envAt k g st.data) st2.data = g := funext fun _ => rfl
  rw [hgC]
  have hinb : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q →
      InBlk ([cb] ++ Lt ++ [blk] ++ Lo) q := fun q hq => by
    rw [hrdi, hrdx] at hq
    have := (inRange_iff hcbnw).mp (hsub q hq)
    exact ⟨cb, hcbL, this.1, this.2⟩
  obtain ⟨hs2, hby, hkeep⟩ := StateOk.memset h hSr hrsp1 hs1 hpost
    (by rw [hrdi, hrdx]; unfold NoWrap at hcbnw ⊢; omega) hinb (g' := g) fun _ _ => rfl
  obtain ⟨⟨dm, ⟨-, -, hso, hsav⟩, hsc⟩, hk2⟩ := hpost
  -- `memset` as a runtime call that gives the block
  have hpost2 : RtPost rt Sr σ σ (InRange (g 200) (24 * wd t - 24)) st1.data st2.data := by
    refine ⟨⟨hsav.1, hk2⟩, hs2.1.1, hs2.1.2.1.1, fun q hq => ?_, fun _ h => .inl h, hs2.1.2.1.2⟩
    refine (hsc q fun h => hq (.inr (.inl h))).trans (hso q fun h => hq (.inr (.inr (.inl ?_))))
    rwa [hrdi, hrdx] at h
  have hG : ∀ q, InRange (g 200) (24 * wd t - 24) q → Out σ0 S pool wp T sc a m0 q ∨ Unm m0 q := fun q hq => by
    have := (inRange_iff hcbnw).mp (hsub q hq)
    obtain ⟨j, hj, rfl⟩ := addr_of_range this.1 this.2
    exact (hnew j hj).imp_left .inl
  have hGr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((cA s t).envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬InRange (g 200) (24 * wd t - 24) (b + BitVec.ofNat 64 i) := fun r b n hr i hi hq =>
    not_inRange_of_apart hcbnw (hapR r b n hr) (range_of_addr (hA.wf.noWrap r b n hr) hi).1
      (range_of_addr (hA.wf.noWrap r b n hr) hi).2 (hsub _ hq)
  -- the blocks the leaf and the call keep
  have hp2 : (Lt ++ [blk] ++ Lo).Perm (blk :: (Lt ++ Lo)) := by
    rw [List.append_assoc, List.singleton_append]
    exact List.perm_middle
  have hperm : (cb :: (Lt ++ [blk] ++ Lo)).Perm ([blk] ++ (cb :: (Lt ++ Lo))) :=
    (List.Perm.cons cb hp2).trans (List.Perm.swap blk cb _)
  have hK := leaf_keep h hS hA hregW (hB.perm hperm) hm hw hlo
  have hag : ∀ {K : List (BitVec 64 × Nat)}, (∀ y ∈ K, y ∈ Lt ++ Lo) →
      ∀ q, InBlk K q → st2.data.dmem.get? q = st.data.dmem.get? q := fun hK' q hq => by
    obtain ⟨y, hy, h1, h2⟩ := hq
    have hy' := hK' y hy
    refine (hkeep q ⟨y, by simp only [List.mem_append] at hy' ⊢; rcases hy' with h | h <;> simp [h], h1, h2⟩
      fun hr => ?_).trans (hK q ⟨y, List.mem_cons_of_mem _ hy', h1, h2⟩)
    rw [hrdi, hrdx] at hr
    exact not_inRange_of_apart hcbnw (hap y (by simp only [List.mem_append] at hy' ⊢; rcases hy' with h | h <;>
      simp [h])) h1 h2 (hsub q hr)
  have hnwL : ∀ {K : List (BitVec 64 × Nat)}, (∀ y ∈ K, y ∈ Lt ++ Lo) → ∀ x ∈ K, NoWrap x.1 x.2 := fun hK' x hx =>
    (hB.2 x (by have := hK' x hx; simp only [List.mem_append] at this ⊢; rcases this with h | h <;> simp [h])).2.1.2.1
  have hb9 : ((cZ s t).regions g)[9]? = some (g 200, 24 * wd t) := by
    rw [Cut.regions_get, show (cZ s t).rs = rsBlk s ++ [(200, 24 * wd t)] from rfl,
      List.getElem?_append_right (by rw [rsBlk_length]), rsBlk_length]
    rfl
  have hcb2 := (hs2.2.2.2.1.2 cb hcbL).2.1
  refine ⟨rt_call_eff h hSr hA rfl hrsp1 hk1 hs1.1 hpost2 hG hGr
      (fun r b n hr i hi => RegOk.bytes h hS hregL hs1.1 hs1.2.2.2.1 hr hi),
    fun c hc => (by cases hc),
    fresh2_new (p := 9) rfl (show 9 ∈ [8, 9] by decide) hb9 hcb2.1 hcbnw (fun r2 b2 n2 hne hb2 _ => ?_)
      fun i hi => (hnew i hi).imp .inl Option.isNone_iff_eq_none.mp,
    fun q hq => spA_ok (B := cZ s t) rfl q hq,
    fun q hq => (by rw [show (cZ s t).bounds = [] from rfl] at hq; cases hq),
    fun x hx => ?_, hdf2, hargs, σ, cb :: Lt ++ [blk], Lo, hs2,
    hside.keep (hnwL fun y hy => List.mem_append_right _ hy) (hag fun y hy => List.mem_append_right _ hy)
      fun _ _ => rfl, hb16, Lt, rfl,
    hcur.keep (hnwL fun y hy => List.mem_append_left _ hy) (hag fun y hy => List.mem_append_left _ hy)
      fun _ _ => rfl, hal8, hnz, ?_⟩
  · have hr2 : r2 < 9 := by
      have := regions_lt hb2
      have : (cZ s t).rs.length = 10 := rfl
      omega
    refine hapR r2 b2 n2 ?_
    rw [Cut.regions_get] at hb2 ⊢
    rw [show (cZ s t).rs = rsBlk s ++ [(200, 24 * wd t)] from rfl,
      List.getElem?_append_left (by rw [rsBlk_length]; exact hr2)] at hb2
    exact hb2
  · rw [List.append_nil] at hx
    rcases cov_blk hv hregL (fun q hq => (blk_byte hB hq).1) hcov x hx with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [hrdi, hrdx, hrsi] at hby
    exact hby

/-! ## Each walk -/

theorem step_cA00 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 0) (PA rt S σ0 m0 a X 0 0) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 0 0) (PZ rt S σ0 m0 a X 0 0) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA00 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 0) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA00_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA00_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA01 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 1) (PA rt S σ0 m0 a X 0 1) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 0 1) (PZ rt S σ0 m0 a X 0 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA01 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 1) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA01_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA01_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA02 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 2) (PA rt S σ0 m0 a X 0 2) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 0 2) (PZ rt S σ0 m0 a X 0 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA02 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 2) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA02_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA02_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA03 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 3) (PA rt S σ0 m0 a X 0 3) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 0 3) (PZ rt S σ0 m0 a X 0 3) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA03 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 3) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA03_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA03_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA04 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 4) (PA rt S σ0 m0 a X 0 4) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 0 4) (PZ rt S σ0 m0 a X 0 4) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA04 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 4) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA04_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA04_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA05 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 0 5) (PA rt S σ0 m0 a X 0 5) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 0 5) (PZ rt S σ0 m0 a X 0 5) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA05 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 5) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA05_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA05_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA10 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 0) (PA rt S σ0 m0 a X 1 0) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 1 0) (PZ rt S σ0 m0 a X 1 0) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA10 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 0) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA10_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA10_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA11 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 1) (PA rt S σ0 m0 a X 1 1) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 1 1) (PZ rt S σ0 m0 a X 1 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA11 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 1) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA11_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA11_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA12 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 2) (PA rt S σ0 m0 a X 1 2) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 1 2) (PZ rt S σ0 m0 a X 1 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA12 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 2) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA12_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA12_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA13 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 3) (PA rt S σ0 m0 a X 1 3) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 1 3) (PZ rt S σ0 m0 a X 1 3) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA13 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 3) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA13_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA13_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA14 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 4) (PA rt S σ0 m0 a X 1 4) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 1 4) (PZ rt S σ0 m0 a X 1 4) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA14 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 4) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA14_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA14_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA15 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 1 5) (PA rt S σ0 m0 a X 1 5) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 1 5) (PZ rt S σ0 m0 a X 1 5) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA15 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 5) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA15_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA15_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA20 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 0) (PA rt S σ0 m0 a X 2 0) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 2 0) (PZ rt S σ0 m0 a X 2 0) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA20 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 0) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA20_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA20_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA21 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 1) (PA rt S σ0 m0 a X 2 1) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 2 1) (PZ rt S σ0 m0 a X 2 1) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA21 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 1) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA21_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA21_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA22 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 2) (PA rt S σ0 m0 a X 2 2) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 2 2) (PZ rt S σ0 m0 a X 2 2) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA22 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 2) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA22_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA22_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA23 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 3) (PA rt S σ0 m0 a X 2 3) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 2 3) (PZ rt S σ0 m0 a X 2 3) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA23 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 3) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA23_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA23_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA24 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 4) (PA rt S σ0 m0 a X 2 4) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 2 4) (PZ rt S σ0 m0 a X 2 4) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA24 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 4) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA24_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA24_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

theorem step_cA25 (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + fsz ≤ S)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cA 2 5) (PA rt S σ0 m0 a X 2 5) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0)
      (cZ 2 5) (PZ rt S σ0 m0 a X 2 5) g st) st :=
  At2.walk hp hA (cuts := fcuts) (jt := jumpTargets) wA25 ⟨rfl, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => (memset_cZ (t := 5) hset hSr h (by decide) hA
      (nz_of_not_test (env := (cA _ _).envAt k g st.data) (j := 200) hc) hm hpc rfl rfl
      wA25_ok.1).mono fun _ h => .inr h,
     fun _ ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm (by simpa [stopChk] using wA25_ok.2) (by decide) hpc).mono
      fun _ h => .inl h, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Forms
