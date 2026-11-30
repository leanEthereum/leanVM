module

public import X86.Cfg.Sim3Kit
public import X86.Pilot.RustAlloc
public import X86.Pilot.Memcpy
public import X86.Pilot.Memset

/-!
# Symbolic cuts, phase 3: library calls as one application

Each bridge is a whole call from the frame's base (`frameCall`), its precondition built from `At3` and its effect
given to `At2.call`, the registry carried:

- `At3.malloc`, `At3.rustAlloc`: a fresh block, `B`'s new region `p` (`allocShape`); both by `At3.allocCall`.
- `At3.free`: a born region's block freed, the region dropped (`freeShape`, `callOk2`'s `drop`).
- `At3.memcpy`, `At3.memset`: bytes written into a range of a region (`clim`), a literal length; the callback reads
  the contents from the contract's `Post`.

`At2.argWin`: a range of a region apart from a callee's window and return address.
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit

@[expose] public section

/-- A range of a region as a range `(r, o, o + len)`. -/
theorem inLim_part {env : Env} {r : Nat} {b : BitVec 64} {n o len : Nat} (hb : env.regions[r]? = some (b, n))
    (hnw : b.toNat + o + len ≤ 2 ^ 64) {a : BitVec 64} (h : InRange (b + BitVec.ofNat 64 o) len a) :
    InLim env [(r, o, o + len)] a := by
  rw [inRange_add_iff hnw] at h
  exact ⟨_, List.mem_singleton_self _, b, n, hb, by simp only; omega, by simp only; omega⟩

/-- A range inside one apart from another. -/
theorem apart_in {b x : BitVec 64} {n m o len : Nat} (h : Apart b n x m) (hnw : NoWrap b n) (hol : o + len ≤ n)
    (hl : 0 < len) : Apart (b + BitVec.ofNat 64 o) len x m := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

section
variable {k : Nat} {m0 : MachineData} {fsz w : Nat} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- **A range of a region apart from a callee's window** (`K` bytes below its RSP) and its return address, for a call
from the frame's base: a region other than the frame, or the frame from offset 8. -/
theorem At2.argWin [Host] [AllocModel] {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 fsz (allocO m0 fsz w) A P g st) (hw : AllocWin m0 fsz w)
    (hm : Match (A.envAt k g st.data) S st1.data) (h : frameCall A.toCut S fsz = true) {K : Nat} (hK : K ≤ stack + w)
    {r : Nat} {b : BitVec 64} {n o len : Nat} (hb : (A.regions g)[r]? = some (b, n)) (hol : o + len ≤ n)
    (hl : 0 < len) (hr : r ≠ 0 ∨ 8 ≤ o) :
    Apart (b + BitVec.ofNat 64 o) len (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) := by
  have hr1 := hA.rsp_call hm h
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at h
  have hb0 : (A.regions g)[0]? = some (g 17, fsz + 8) := by rw [Cut.regions_get, h.1]; rfl
  have h17 : (g 17).toNat = (rspOf m0).toNat - fsz := by rw [hA.fixed.base_eq, hF]
  have hx : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (rspOf m0).toNat - fsz - K := by
    rw [hr1, toNat_below (by omega), hF]
  have hnw := hA.wf.noWrap r b n hb
  have hbo : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold Apart
  rw [hx, hbo]
  by_cases hr0 : r = 0
  · subst hr0
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have ho : 8 ≤ o := hr.resolve_left (fun h => h rfl)
    omega
  · have hout : Apart b n (winBase m0 fsz w) (stack + w) := hA.outer r b n hb _ (win_memO m0 fsz w)
    have hdis := hA.wf.disjoint r 0 b (g 17) n (fsz + 8) hr0 hb hb0
    unfold Apart at hout
    rw [hW] at hout
    omega

/-- The shape of an allocation's call: from the frame's base, its block `B`'s new region `p` (base ghost `j`, `n`
bytes), `B`'s regions not empty, no alias. -/
def allocShape (A B : Cut2) (S : SState) (fsz p j n : Nat) : Bool :=
  frameCall A.toCut S fsz && B.rs.length == p + 1 && B.rs[p]? == some (j, n) &&
    B.rs.all (fun q => decide (0 < q.2)) && B.aliases.isEmpty

/-- **An allocation's call**: a callee whose effect is a fresh nonnull block of `n` bytes at RAX, added to the registry,
writing only it, the registry and `K` bytes of its stack; `B` with the block its new region. -/
theorem At3.allocCall [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 0 < w)
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {p j n : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 [(.rax, j)] [] A B p S lim [] [] [] = true) (hsh : allocShape A B S fsz p j n = true)
    (heq : bornEq (infer σ0 (exOf [(.rax, j)] []) A.toCut B.toCut S) (exOf [(.rax, j)] []) A B p = true)
    (hfit : fits A.toCut lim = true) {K : Nat} (hK : K ≤ stack + w)
    (hQ : ∀ d2, Qc st1.data d2 → reg d2 .rax ≠ 0 ∧ Alloc.Fresh st1.data.dmem d2.dmem (reg d2 .rax) n ∧
      Adds st1.data.dmem d2.dmem (reg d2 .rax) n ∧
      SameOutside st1.data.dmem d2.dmem (fun q => InRange (reg d2 .rax) n q ∨ InRange base size q ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 K) K q) ∧ Saved st1.data d2)
    (hP : ∀ st2 : MachineState, Qc st1.data st2.data →
      P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At3 k m0 fsz w B P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [allocShape, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hsh
  obtain ⟨⟨⟨⟨hfc, hlen⟩, hrp⟩, hpos⟩, hal⟩ := hsh
  have hn : 0 < n := by
    have := List.all_eq_true.mp hpos (j, n) (List.mem_of_getElem? hrp)
    simpa using this
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hinh := hok'.1.1.1.1.1.1.2
  have hlim := hok'.1.1.1.1.1.2
  have hbo := hok'.1.1.2
  have hlv := live_leaf hA (reg_memO m0 fsz w) hm hlim hfit
  have hwin := hA.win hw hm hfc hK
  refine At2.call hA hm hpc hspec hPc hi hok fun st2 hq => ?_
  obtain ⟨h0, hF, hadd, hso, hsv⟩ := hQ st2.data hq
  let E := A.envAt k g st.data
  let g' := gC σ0 [(.rax, j)] [] A B S E st2.data
  have hj : g' j = reg st2.data .rax := gC_res
  have hbp : (B.regions g')[p]? = some (reg st2.data .rax, n) := by rw [base_of hrp g', hj]
  have hnw : NoWrap (reg st2.data .rax) n := hF.1
  have hv : GOk (infer σ0 (exOf [(.rax, j)] []) A.toCut B.toCut S) (exOf [(.rax, j)] []) E g' := gC_gok
  refine ⟨CallEff.of_saved (hso.mono fun a ha => ?_) hsv, fun cc hcc => (by cases hcc), ?_,
    fun q hq => (by rw [hal] at hq; cases hq), ?_, hP st2 hq⟩
  · rcases ha with ha | ha | ha
    · refine .inr (.inr ⟨p, _, n, Nat.le_refl _, hbp, ?_⟩)
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at ha
      exact ha
    · exact .inr (.inl ⟨_, reg_memO m0 fsz w, ha⟩)
    · exact .inr (.inl (hwin.2.2.2.2 a ha))
  · exact fresh2_alloc (drop := []) hA hm hv hinh (fun r hr => by cases hr) (by rfl) hlen hpos hbp hF.2.2.1 hnw
      (fun ii hii => .inl (hF.2.1 ii hii)) fun o ho => by
        simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact .inl ⟨by omega, hw.map⟩
        · exact .inr hF.2.2.2
  · refine Live.inherit hv hinh hbo heq (At3.lv hA) (fun r' hr' b nA hb => .inr ?_)
      (fun q hq => (adds_keep hn hF hadd (kept_leaf hA hm hq)).trans (hlv q)) (fun r _ hp b nn hb => ?_)
    · have hb1 := mapped_leaf hA hm hb 0 ((At3.lv hA).born r' hr' b nA hb).1
      rw [BitVec.add_zero] at hb1
      exact (adds_keep hn hF hadd hb1).trans (hlv b)
    · have hrp' : r = p := by
        rcases Nat.lt_or_ge r (p + 1) with h | h
        · omega
        · exact (none_from (by omega) hb).elim
      subst hrp'
      rw [hbp, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨hn, h0, hadd.1⟩

/-- **A call to `malloc(n)`** with a nonnull result: `B`, its new region `p` the block. -/
theorem At3.malloc [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 0 < w)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" i))
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {p j n : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ0 [(.rax, j)] [] A B p S lim [] [] [] = true)
    (hsh : allocShape A B S fsz p j n = true) (hdi : S.reg .rdi = some (.lit n)) (hn64 : n < 2 ^ 64)
    (heq : bornEq (infer σ0 (exOf [(.rax, j)] []) A.toCut B.toCut S) (exOf [(.rax, j)] []) A B p = true)
    (hfit : fits A.toCut lim = true)
    (hP : ∀ st2 : MachineState, NonNull MallocPost st1.data st2.data →
      P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At3 k m0 fsz w B P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  have hfc : frameCall A.toCut S fsz = true := by
    simp only [allocShape, Bool.and_eq_true] at hsh
    exact hsh.1.1.1.1
  obtain ⟨hK0, hWm, hWn, hWg, -⟩ := hA.win hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hrdi : (reg st1.data .rdi).toNat = n := by
    show (st1.data.regs.get64 .rdi).toNat = n
    rw [hm.regs .rdi _ hdi]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  refine At3.allocCall hA hw hc hm hpc hmal ⟨hK0, hWm, hWn, hWg, hdf⟩ hi hok hsh heq hfit (K := stack) (by omega)
    (fun d2 hq => ?_) hP
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok2 h0
  rw [hrdi] at hF hadd hfr
  exact ⟨h0, hF, hadd, hfr, hsv⟩

/-- **A call to `__rust_alloc(n, a)`** with a nonnull result (`a` a power of two): `B`, its new region `p` the block. -/
theorem At3.rustAlloc [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 32 ≤ w)
    (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    (hra : Spec (Labels.label l) RustAlloc.Pre (NonNull RustAlloc.Post)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {p j n a : Nat} {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ0 [(.rax, j)] [] A B p S lim [] [] [] = true)
    (hsh : allocShape A B S fsz p j n = true) (hdi : S.reg .rdi = some (.lit n)) (hsi : S.reg .rsi = some (.lit a))
    (hn64 : n < 2 ^ 64) (ha64 : a < 2 ^ 64) (ha : a = 2 ^ a.log2)
    (heq : bornEq (infer σ0 (exOf [(.rax, j)] []) A.toCut B.toCut S) (exOf [(.rax, j)] []) A B p = true)
    (hfit : fits A.toCut lim = true)
    (hP : ∀ st2 : MachineState, NonNull RustAlloc.Post st1.data st2.data →
      P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At3 k m0 fsz w B P' (gC σ0 [(.rax, j)] [] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  have hfc : frameCall A.toCut S fsz = true := by
    simp only [allocShape, Bool.and_eq_true] at hsh
    exact hsh.1.1.1.1
  obtain ⟨hK0, hWm, hWn, hWg, -⟩ := hA.win hw hm hfc (K := stack + 32) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have rv : ∀ {r : Reg64} {v : Nat}, S.reg r = some (.lit v) → v < 2 ^ 64 → (reg st1.data r).toNat = v :=
    fun h hv => by
      show (st1.data.regs.get64 _).toNat = _
      rw [hm.regs _ _ h]
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  have hn : RustAlloc.sizeOf st1.data = n := rv hdi hn64
  have hal : RustAlloc.alignOf st1.data = a := rv hsi ha64
  have e40 : stack + 40 = stack + 32 + 8 := by omega
  refine At3.allocCall hA hw (by omega) hm hpc hra
    ⟨by rw [hal]; exact ha, hK0, e40 ▸ hWm, e40 ▸ hWn, e40 ▸ hWg, hdf⟩ hi hok hsh heq hfit (K := stack + 32)
    (by omega) (fun d2 hq => ?_) hP
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok2 h0
  rw [hn] at hF hadd hfr
  exact ⟨h0, hF, hadd, hfr, hsv⟩

/-- The shape of a call to `free(p)`: from the frame's base, `p` the base of a born region `r` other than the frame. -/
def freeShape (A : Cut2) (S : SState) (fsz r : Nat) : Bool :=
  frameCall A.toCut S fsz && S.reg .rdi == some (.ptr r 0) && A.born.contains r && r != 0 &&
    decide (0 < sizeAt A.toCut r)

/-- **A call to `free(p)`** on a born region's block: `B` without the region (`drop`), the registry without the
block. -/
theorem At3.free [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hi : B.i = i) {σ0 : List (Nat × Sym)} {r : Nat}
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 [] [] A B B.rs.length S lim [(r, 0, sizeAt A.toCut r)] [r] [] = true)
    (hsh : freeShape A S fsz r = true)
    (heq : bornEq (infer σ0 (exOf [] []) A.toCut B.toCut S) (exOf [] []) A B B.rs.length = true)
    (hfit : fits A.toCut lim = true) (hal : B.aliases = [])
    (hP : ∀ st2 : MachineState, FreePost st1.data st2.data →
      P' (gC σ0 [] [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At3 k m0 fsz w B P' (gC σ0 [] [] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [freeShape, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hsh
  obtain ⟨⟨⟨⟨hfc, hdi⟩, hbr⟩, hr0⟩, hsz⟩ := hsh
  obtain ⟨b, n, hb⟩ := region_of (g := g) hsz
  have hn : sizeAt A.toCut r = n := sizeAt_of hb
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hinh := hok'.1.1.1.1.1.1.2
  have hlim := hok'.1.1.1.1.1.2
  have hbo := hok'.1.1.2
  obtain ⟨-, hdrop, -⟩ := callOk2_parts hok
  have hlv := live_leaf hA (reg_memO m0 fsz w) hm hlim hfit
  have hrb : r ∈ A.born := by simpa using hbr
  obtain ⟨hn0, hb0, hlb⟩ := At3.blk hA hm hlim hfit hrb hb
  have hnw : NoWrap b n := hA.wf.noWrap r b n hb
  have hrdi : reg st1.data .rdi = b := by
    show st1.data.regs.get64 .rdi = b
    rw [hm.regs .rdi _ hdi]
    show (A.envAt k g st.data).base r + BitVec.ofInt 64 0 = b
    rw [Env.base_eq (env := A.envAt k g st.data) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := hA.win hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hwap : Apart b n (rspOf st1.data - BitVec.ofNat 64 stack) (stack + 8) := by
    have := hA.argWin hw hm hfc (K := stack) (by omega) hb (o := 0) (len := n) (by omega) hn0 (.inl hr0)
    rwa [BitVec.add_zero] at this
  have hown : Owned st1.data b n := ⟨hlb, mapped_leaf hA hm hb, hnw, hA.outer r b n hb _ (reg_memO m0 fsz w), hwap⟩
  have hpre : FreePre st1.data := ⟨⟨hK0, hWm, hWn, hWg, hdf⟩, .inr ⟨n, by rw [hrdi]; exact hown⟩⟩
  have hk1 := hm.kept hA.wf
  have hin_drop : ∀ a, InRange b n a → InDrop (A.envAt k g st.data) [r] a := by
    intro a ha
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at ha
    exact ⟨r, List.mem_singleton_self _, b, n, hb, ha.1, ha.2⟩
  refine At2.call hA hm hpc hfree hpre hi hok fun st2 hq => ?_
  obtain ⟨-, hq2⟩ := id hq
  rw [hrdi] at hq2
  obtain ⟨hnone, -, hothers, hfr, hsv⟩ := hq2 n hlb hb0
  refine ⟨⟨hfr.mono fun a ha => ?_, fun a ha hnd => hsv.2.1 a (fun hin => hnd (hin_drop a hin)) ha,
    fun a ha => .inr ?_, hsv.1, hsv.2.2⟩, fun cc hcc => (by cases hcc), fresh2_none (Nat.le_refl _),
    fun q hq => (by rw [hal] at hq; cases hq), ?_, hP st2 hq⟩
  · rcases ha with ha | ha | ha
    · rw [hn]
      exact .inl (inLim_of_inRange hb hnw ha)
    · exact .inr (.inl ⟨_, reg_memO m0 fsz w, ha⟩)
    · exact .inr (.inl (hWo a ha))
  · obtain ⟨r', hr', b', n', hb', h1, h2⟩ := ha
    rw [List.mem_singleton] at hr'
    rw [hr', show (A.envAt k g st.data).regions = A.regions g from rfl, hb, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    obtain ⟨ii, hii, rfl⟩ := addr_of_range h1 h2
    exact hnone ii hii
  · -- the registry: every entry but the freed block's kept
    have hne : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ b → live st2.data.dmem q = live st.data.dmem q :=
      fun q _ hq => (hothers q hq).trans (hlv q)
    refine Live.inherit gC_gok hinh hbo heq (At3.lv hA) (fun r' hr' b' n' hb' => ?_) (fun q hq => ?_)
      (fun _ _ hp _ _ hb2 => (none_from hp hb2).elim)
    · by_cases hrr : r' = r
      · exact .inl (hdrop r' (List.mem_singleton.mpr hrr))
      · refine .inr (hne b' ?_ ?_)
        · have := mapped_leaf hA hm hb' 0 ((At3.lv hA).born r' hr' b' n' hb').1
          rwa [BitVec.add_zero] at this
        · intro he
          subst he
          have hd := hA.wf.disjoint r' r b' b' n' n hrr hb' hb
          have := ((At3.lv hA).born r' hr' b' n' hb').1
          omega
    · refine hne q (kept_leaf hA hm hq) fun he => ?_
      subst he
      have := hA.born r hrb _ _ hb 0 hn0
      rw [BitVec.add_zero] at this
      rw [this] at hq
      cases hq

/-- **A call to `memcpy(dst, src, n)`**, `dst` and `src` ranges of regions, `n` literal: the bytes of `dst` written
(`clim`), the contents from `Memcpy.Post`. -/
theorem At3.memcpy [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 40 ≤ w)
    (hal16 : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {rd od rs os n : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res [] A B B.rs.length S lim [(rd, od, od + n)] [] [] = true)
    (hfc : frameCall A.toCut S fsz = true) (hd : ptrAt A.toCut S .rdi rd od n = true)
    (hs : ptrAt A.toCut S .rsi rs os n = true) (hdx : S.reg .rdx = some (.lit n)) (hn64 : n < 2 ^ 64)
    (hds : (rd != rs || decide (od + n ≤ os) || decide (os + n ≤ od)) = true)
    (hr : (rd != 0 || decide (8 ≤ od)) = true)
    (hr' : (rs != 0 || decide (8 ≤ os)) = true)
    (heq : bornEq (infer σ0 (exOf res []) A.toCut B.toCut S) (exOf res []) A B B.rs.length = true)
    (hfit : fits A.toCut lim = true)
    (hB : ∀ st2 : MachineState, Memcpy.Post st1.data st2.data →
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At3 k m0 fsz w B P' (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hdv, hdM, hdN, hdO⟩ := hA.arg hm hd
  obtain ⟨hsv', hsM, hsN, hsO⟩ := hA.arg hm hs
  have hap := hA.argsApart hm hd hs hds
  obtain ⟨hK0, hZm, hZn, hZg, hZo⟩ := hA.win hw hm hfc (K := 40) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hr1 := hA.rsp_call hm hfc
  have hlen : Memcpy.len st1.data = n := by
    show (st1.data.regs.get64 .rdx).toNat = n
    rw [hm.regs .rdx _ hdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  -- the ranges against the callee's red zone
  have zap : ∀ {rr oo : Nat} {reg0 : Reg64}, ptrAt A.toCut S reg0 rr oo n = true →
      (rr != 0 || decide (8 ≤ oo)) = true →
      Apart (st1.data.regs.get64 reg0) n (rspOf st1.data - BitVec.ofNat 64 40) (40 + 8) := by
    intro rr oo reg0 h h'
    obtain ⟨hv, -, -, -⟩ := hA.arg hm h
    simp only [ptrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨-, hoo⟩, hn0⟩ := h
    obtain ⟨b, nb, hb⟩ := region_of (c := A.toCut) (g := g) (r := rr) (by omega)
    rw [hv, Env.base_eq (env := A.envAt k g st.data) hb]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h'
    exact hA.argWin hw hm hfc (by omega) hb (by rw [← sizeAt_of hb]; exact hoo) hn0 h'
  have hpre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hZm, hZn, ?_, ?_, ?_, hdf⟩ <;> (try rw [hlen]) <;> first
      | exact hdM | exact hdN | exact hsM | exact hsN | exact hap
      | exact zap hd hr | exact zap hs hr'
      | skip
    show (rspOf st1.data).toNat % 16 = 8
    obtain ⟨-, hF⟩ := hw.nat
    have := hw.sp
    rw [hr1, hF]
    omega
  have hreg : ∀ {d2 : MachineData}, Memcpy.Post st1.data d2 → ∀ q, live d2.dmem q = live st1.data.dmem q := by
    intro d2 hq q
    obtain ⟨-, -, hso, -⟩ := hq
    refine live_eq hso (fun ii hii hX => ?_) q
    rw [hlen] at hX
    rcases hX with hX | hX
    · exact (hdO _ (reg_memO m0 fsz w)).notIn0 hdN base_nw (Nat.le_refl _) hii hX
    · exact hZg.notIn0 hZn base_nw (by omega) hii hX
  refine At3.call hA hm hpc hmc hpre hi hok heq hfit fun st2 hq => ?_
  obtain ⟨hal, hP⟩ := hB st2 hq
  refine ⟨CallEff.of_saved (hq.2.2.1.mono fun a ha => ?_) hq.2.2.2, hreg hq, hal, hP⟩
  rw [hlen] at ha
  rcases ha with ha | ha
  · refine .inl ?_
    simp only [ptrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    obtain ⟨⟨-, hdo⟩, hdn⟩ := hd
    obtain ⟨b, nb, hb⟩ := region_of (c := A.toCut) (g := g) (r := rd) (by omega)
    have hnb := hA.wf.noWrap rd b nb hb
    have hsz := sizeAt_of hb
    rw [Memcpy.dst, show reg st1.data .rdi = _ from hdv, Env.base_eq (env := A.envAt k g st.data) hb] at ha
    exact inLim_part hb (by omega) ha
  · exact .inr (.inl (hZo a ha))


/-- **A call to `memset(dst, c, n)`**, `dst` a range of a region, `n` literal: the bytes of `dst` written (`clim`), the
contents from `Memset.Post`. -/
theorem At3.memset [Host] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hw : AllocWin m0 fsz w) (hc : 40 ≤ w)
    (hal16 : (rspOf m0).toNat % 16 = 8) (hf16 : fsz % 16 = 0)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memset" i))
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {rd od n : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res [] A B B.rs.length S lim [(rd, od, od + n)] [] [] = true)
    (hfc : frameCall A.toCut S fsz = true) (hd : ptrAt A.toCut S .rdi rd od n = true)
    (hdx : S.reg .rdx = some (.lit n)) (hn64 : n < 2 ^ 64) (hr : (rd != 0 || decide (8 ≤ od)) = true)
    (heq : bornEq (infer σ0 (exOf res []) A.toCut B.toCut S) (exOf res []) A B B.rs.length = true)
    (hfit : fits A.toCut lim = true)
    (hB : ∀ st2 : MachineState, Memset.Post st1.data st2.data →
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At3 k m0 fsz w B P' (gC σ0 res [] A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hdv, hdM, hdN, hdO⟩ := hA.arg hm hd
  obtain ⟨-, hZm, hZn, hZg, hZo⟩ := hA.win hw hm hfc (K := 40) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hr1 := hA.rsp_call hm hfc
  have hlen : Memset.len st1.data = n := by
    show (st1.data.regs.get64 .rdx).toNat = n
    rw [hm.regs .rdx _ hdx]
    show (BitVec.ofNat 64 n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hd' := hd
  simp only [ptrAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd'
  obtain ⟨⟨-, hdo⟩, hdn⟩ := hd'
  obtain ⟨b, nb, hb⟩ := region_of (c := A.toCut) (g := g) (r := rd) (by omega)
  have hnb := hA.wf.noWrap rd b nb hb
  have hsz := sizeAt_of hb
  have hdb : st1.data.regs.get64 .rdi = b + BitVec.ofNat 64 od := by
    rw [hdv, Env.base_eq (env := A.envAt k g st.data) hb]
  have hz : Apart (st1.data.regs.get64 .rdi) n (rspOf st1.data - BitVec.ofNat 64 40) (40 + 8) := by
    rw [hdb]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hr
    exact hA.argWin hw hm hfc (by omega) hb (by omega) hdn hr
  have hpre : Memset.Pre st1.data := by
    refine ⟨?_, ?_, hZm, hZn, ?_, ?_, hdf⟩ <;> (try rw [hlen])
    · exact hdM
    · exact hdN
    · exact hz
    · show (rspOf st1.data).toNat % 16 = 8
      obtain ⟨-, hF⟩ := hw.nat
      have := hw.sp
      rw [hr1, hF]
      omega
  have hreg : ∀ {d2 : MachineData}, Memset.Post st1.data d2 → ∀ q, live d2.dmem q = live st1.data.dmem q := by
    intro d2 hq q
    obtain ⟨-, -, hso, -⟩ := hq
    refine live_eq hso (fun ii hii hX => ?_) q
    rw [hlen] at hX
    rcases hX with hX | hX
    · exact (hdO _ (reg_memO m0 fsz w)).notIn0 hdN base_nw (Nat.le_refl _) hii hX
    · exact hZg.notIn0 hZn base_nw (by omega) hii hX
  refine At3.call hA hm hpc hms hpre hi hok heq hfit fun st2 hq => ?_
  obtain ⟨hal, hP⟩ := hB st2 hq
  refine ⟨CallEff.of_saved (hq.2.2.1.mono fun a ha => ?_) hq.2.2.2, hreg hq, hal, hP⟩
  rw [hlen] at ha
  rcases ha with ha | ha
  · rw [Memset.dst, show reg st1.data .rdi = _ from hdb] at ha
    exact .inl (inLim_part hb (by omega) ha)
  · exact .inr (.inl (hZo a ha))

end

end

end X86.Cfg
