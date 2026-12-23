module

public import ProverAsm.Layout.TableFill.Arith.Cuts
public import ProverAsm.Layout.TableFill.Facts

/-!
# `Arith::fill`: the entry and the head

`entry_at`: the entry state at `entry x` (`Layout.TableFill.Arith.Cuts`), `Facts.entry_at`'s with the byte at RDI
(`is_xor`, `SelfAt`) a read-only region off the stack (`hrd`, the byte one the fill reads). `head_at`: the head after
the entry's walk, `Facts.head_at`'s for these cuts.
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Bus.X64.LayoutTables (rsp_sub GotSlots.byte apart_of_pt bytes_of_usizeAt)
open ProverAsm.Commit.X64 (InRange.exists inRange_add inRange_sub not_inRange_of_apart')
open ProverAsm.Layout.TableFill.Deref (slots slotWords)

@[expose] public section

theorem n_eq {c : Call} {x : Bool} (hk : c.kind = .arith x) : c.n = 15 := by
  simp [Call.n, hk, ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns]

/-- The entry's regions: `c0`'s, the byte at RDI before the read-only data's. -/
theorem entry_regions [Kraken.Labels] (x : Bool) (m0 : MachineData) :
    (entry x).regions (entryG m0 (O x).fsz labs) =
      [(rspOf m0 - BitVec.ofNat 64 (O x).fsz, (O x).fsz + 8), (reg m0 .rsi, 96), (reg m0 .rdx, 16 * (O x).nCols),
        (reg m0 .rdi, 1), (addrOf topologyLabel, 20), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8),
        (gotAddr "syscall", 8), (gotAddr "memcpy", 8)] :=
  rfl

section
variable [Host] {k : Nat} {x : Bool} {c : Call} (he : Entry c) (hk : c.kind = .arith x) (hS : (O x).fsz ≤ c.S)
  (hrd : Off c (reg c.m0 .rdi))
include he hk hS hrd

/-- **The entry**, at `entry x`. -/
theorem entry_at {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P (entryG c.m0 (O x).fsz labs) c.m0) :
    At2 k c.m0 (O x).fsz (Out (O x) c) H (entry x) P (entryG c.m0 (O x).fsz labs) ⟨c.m0, Host.addrOf k⟩ := by
  have hnO : (O x).nCols = c.n := by rw [n_eq hk]; cases x <;> rfl
  have hR := entry_regions x c.m0
  let env := (entry x).envAt k (entryG c.m0 (O x).fsz labs) c.m0
  have hL : env.regions = (entry x).regions (entryG c.m0 (O x).fsz labs) := rfl
  have hpool := he.ready.2.1.pool
  have hgot := he.rtPre.2.2.2.2.1.1
  have hsy : "syscall" ∈ runtimeSyms := by decide
  have hmc : "memcpy" ∈ runtimeSyms := by decide
  have pool_mapped : Mapped c.m0.dmem (addrOf poolLabel) 12 := fun j hj => by
    by_cases h8 : j < 8
    · exact hpool.1.1 j h8
    · have := hpool.2.1.1 (j - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
  have offR := static_off (O := O x) he hnO (by cases x <;> decide)
  have hself : BytesAt c.m0.dmem (reg c.m0 .rdi) [boolByte x] := by have h := he.self; rw [hk] at h; exact h
  have offA : ∀ r ∈ [(reg c.m0 .rsi, 96), (reg c.m0 .rdx, 16 * (O x).nCols), (reg c.m0 .rdi, 1),
      (addrOf topologyLabel, 20), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8), (gotAddr "syscall", 8),
      (gotAddr "memcpy", 8)], 0 < r.2 ∧ ∀ i < r.2, Off c (r.1 + BitVec.ofNat 64 i) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact offR _ (by simp)
    · exact offR _ (by simp)
    · exact ⟨Nat.one_pos, fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [BitVec.add_zero]; exact hrd⟩
    all_goals exact offR _ (by simp)
  have base : ∀ r b n, ((entry x).regions (entryG c.m0 (O x).fsz labs))[r]? = some (b, n) → env.base r = b :=
    fun r b n h => Env.base_eq (env := env) (r := r) (n := n) (by rw [hL]; exact h)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ?_ ?_
    · show AllOf _ ((entry x).regions (entryG c.m0 (O x).fsz labs))
      rw [hR]
      exact ⟨⟨frame_mapped he hS, frame_nw he hS⟩, ⟨ctx_mapped he.ctxAt, he.ctxNw⟩,
        ⟨by rw [hnO, ← he.winLen]; exact windows_mapped he.winAt, by rw [hnO]; exact he.wslNw⟩,
        ⟨fun i hi => by
          obtain rfl : i = 0 := by omega
          exact Option.isSome_iff_exists.mpr ⟨_, hself 0 (by simp)⟩,
          by unfold NoWrap; have := (reg c.m0 .rdi).isLt; omega⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped he.ready.1, he.shared.2.1⟩, ⟨pool_mapped, he.shared.2.2.1⟩,
        ⟨hpool.2.2.2.2.2.2.2.2.2.2.2.2.1, he.panic.1.1⟩, ⟨(hgot _ hsy).1.1, (hgot _ hsy).2.1⟩,
        ⟨(hgot _ hmc).1.1, (hgot _ hmc).2.1⟩, trivial⟩
    · intro r r' b b' n n' hro hne hb hb'
      have hro' : env.roRegions = [1, 2, 3, 4, 5, 6, 7, 8] := rfl
      rw [hro'] at hro
      rw [hL, hR] at hb hb'
      match r, r', hb, hb' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, r'' + 1, hb, hb' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [List.getElem?_cons_succ] at hb'
        obtain ⟨hpos, hoff⟩ := offA _ (List.mem_of_getElem? hb')
        exact frame_apart he hS hpos hoff
      | r + 1, _, hb, _ =>
        exfalso
        have : 8 ≤ r := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hro; omega
        rw [List.getElem?_eq_none (by simp; omega)] at hb
        cases hb
  refine At2.entry2 hwf (fun w hw i hi => ?_) (fun r b n hr i hi => ?_) hP
  · show c.m0.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i)
    simp only [List.mem_append, labWordsA, selfWords, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hw
    rcases hw with ((rfl | rfl | rfl | rfl | rfl) | ⟨o, ho, rfl⟩) | rfl
    · obtain ⟨perf, eff, -, -, h16, -⟩ := he.ready.1
      rw [base 4 _ 20 (by rw [hR]; rfl), ← addr_add, WordAt.byte h16 hi]
      simp [Sym.byteOf, Sym.eval]
    · rw [base 5 _ 12 (by rw [hR]; rfl), ← addr_add, WordAt.byte hpool.2.1 hi]
      simp [Sym.byteOf, Sym.eval]
    · rw [base 6 _ 8 (by rw [hR]; rfl), Nat.zero_add, WordAt.byte hpool.2.2.2.2.2.2.2.2.2.2.2.2 hi]
      simp [Sym.byteOf, Sym.eval]
    · rw [base 7 _ 8 (by rw [hR]; rfl), Nat.zero_add, GotSlots.byte he.rtPre.2.2.2.2.1 hsy hi]
      rfl
    · rw [base 8 _ 8 (by rw [hR]; rfl), Nat.zero_add, GotSlots.byte he.rtPre.2.2.2.2.1 hmc hi]
      rfl
    · have hb0 := base 0 _ ((O x).fsz + 8) (by rw [hR]; rfl)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        (frame_mapped he hS (o + i) (by
          have hb : ∀ o ∈ slots, o + 8 ≤ 8184 := by decide
          have hf : (O x).fsz = 8176 := by cases x <;> rfl
          have := hb o ho; simp at hi; omega))
      show _ = some (Sym.byteOf (env.load 0 o 8) i)
      rw [byteOf_load (by simpa using hi) (by decide)]
      show _ = some ((c.m0.dmem.get? (env.base 0 + BitVec.ofNat 64 (o + i))).getD 0)
      rw [hb0, hv]
      rfl
    · obtain rfl : i = 0 := by simp at hi; omega
      rw [base 3 _ 1 (by rw [hR]; rfl), hself 0 (by simp)]
      cases x <;> simp [boolByte, Sym.byteOf, Sym.eval]
  · have hr' : ((entry x).regions (entryG c.m0 (O x).fsz labs))[r]? = some (b, n) := hr
    rw [hR] at hr'
    match r, hr' with
    | 0, hr' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact frame_not_out he hS (inRange_add _ hi)
    | r'' + 1, hr' =>
      rw [List.getElem?_cons_succ] at hr'
      exact ((offA _ (List.mem_of_getElem? hr')).2 i hi).not_out he hS

omit hk hrd in

/-- **The head**, from the entry's walk's leaf: the trace's rows' count's word, the padding row and `filled` new
regions (`σ1`), each apart from the outer memory and from the regions it must be apart from. -/
theorem head_at (hn : (O x).nCols = c.n) (hn0 : 0 < (O x).nCols) (hpad : c.kind.padding.size = (O x).nCols)
    (hrows : (O x).rowsLen = traceRowsOff c.kind + 24) {Pe : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 (O x).fsz (Out (O x) c) (fun _ _ => False) (entry x) Pe (entryG c.m0 (O x).fsz labs)
      ⟨c.m0, Host.addrOf k⟩)
    {S : SState} {st' : MachineState} (hm : Match ((entry x).envAt k (entryG c.m0 (O x).fsz labs) c.m0) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 11)) {ex : List (Nat × Sym)}
    (hex : ∀ q ∈ ex, 26 ≤ q.1)
    (hok : edgeOk2 (σ1 (O x) ++ ex) (entry x) (head x) 8 S [(0, 0, (O x).fsz)] = true)
    (hcov : [(0, 0, (O x).fsz)].all (covered (σ1 (O x) ++ ex) [] (entry x) (head x)) = true)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : FrameStep (O x) c c.m0 st'.data →
      P' (gOf (σ1 (O x) ++ ex) ((entry x).envAt k (entryG c.m0 (O x).fsz labs) c.m0))
      st'.data) :
    At2 k c.m0 (O x).fsz (Out (O x) c) (fun _ _ => False) (head x) P'
      (gOf (σ1 (O x) ++ ex) ((entry x).envAt k (entryG c.m0 (O x).fsz labs) c.m0)) st' := by
  let env := (entry x).envAt k (entryG c.m0 (O x).fsz labs) c.m0
  let g' := gOf (σ1 (O x) ++ ex) env
  have hlow : ∀ j < 23, g' j = entryG c.m0 (O x).fsz labs j := fun j hj => by
    show (sv (σ1 (O x) ++ ex) j).eval env = _
    rw [sv, lookup_none fun q hq => ?_]
    · rfl
    · rcases List.mem_append.mp hq with hq | hq
      · simp only [σ1, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp <;> omega
      · have := hex q hq; omega
  have hR := entry_regions x c.m0
  have hL : env.regions = (entry x).regions (entryG c.m0 (O x).fsz labs) := rfl
  have hbase1 : env.base 1 = reg c.m0 .rsi := Env.base_eq (n := 96) (by rw [hL, hR]; rfl)
  obtain ⟨⟨pp, ⟨cap, -, hpp, -⟩, hks⟩, ⟨ta, hta, htr⟩, -⟩ := he.ctxAt
  have hload : ∀ {o : Nat} {x : BitVec 64}, UsizeAt c.m0.dmem (off c.ctx o) x.toNat → env.load 1 o 8 = x :=
    fun {o x} h => ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun t ht => by
      rw [hbase1]
      have := bytes_of_usizeAt h t ht
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have g23 : g' 23 = ta + BitVec.ofNat 64 (O x).rowsLen := by
    show (sv (σ1 (O x) ++ ex) 23).eval env = _
    simp only [sv, σ1, List.cons_append, List.lookup, beq_self_eq_true, Option.getD_some, Sym.eval, BinOp.apply,
      low_W64, ext_W64]
    rw [hload hta]
  have g24 : g' 24 = pp := by
    show (sv (σ1 (O x) ++ ex) 24).eval env = _
    simp only [sv, σ1, List.cons_append, List.lookup]
    exact hload hpp
  have g25 : g' 25 = c.ctx + BitVec.ofNat 64 96 := by
    show (sv (σ1 (O x) ++ ex) 25).eval env = _
    simp only [sv, σ1, List.cons_append, List.lookup]
    rfl
  have hR' : (head x).regions g' = _ := c1_regions (O x) 11 slotWords c.m0 g' hlow
  have hfr := head_fresh he hS hn hn0 hpad hrows (i := 11) (fw := slotWords) hlow hta htr hpp hks g23 g24 g25
    (hm.kept_ro hA.wf)
  -- the context's bytes at the leaf are the entry's
  have hww : writesWithin S [(0, 0, (O x).fsz)] = true := by
    have h := hok
    simp only [edgeOk2, Bool.and_eq_true] at h
    exact h.1.1.2
  have hso := hm.sameOutside_within hA.wf hww
  have keepOff : ∀ q, Off c q → st'.data.dmem.get? q = c.m0.dmem.get? q := fun q hq => hso q fun hin => by
    obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hin
    rw [List.mem_singleton] at hp
    subst hp
    rw [hL, hR] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    change (fb (O x) c).toNat + 0 ≤ q.toNat at h1
    change q.toNat < (fb (O x) c).toNat + (O x).fsz at h2
    exact hq.not_frame he hS ((inRange_iff (frame_nw he hS)).mpr ⟨by omega, by omega⟩)
  let envB := (head x).envAt k g' st'.data
  have hLB : envB.regions = (head x).regions g' := rfl
  have bB : ∀ r b n, ((head x).regions g')[r]? = some (b, n) → envB.base r = b :=
    fun r b n h => Env.base_eq (env := envB) (n := n) (by rw [hLB]; exact h)
  have ldB : ∀ {o : Nat} {x : BitVec 64}, o + 8 ≤ 96 → UsizeAt c.m0.dmem (off c.ctx o) x.toNat → envB.load 1 o 8 = x :=
    fun {o x} ho h => ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun t ht => by
      rw [bB 1 _ 96 (by rw [hR']; rfl)]
      show st'.data.dmem.get? _ = _
      rw [keepOff _ (by rw [addr_add]; exact off_reads he (he.ctxReads _ (by omega)))]
      have := bytes_of_usizeAt h t ht
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hal : ∀ q ∈ (head x).aliases, q.1.eval envB = envB.base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    aliasH_ok (O := O x)
      (by rw [ldB (by decide) hta, bB 8 _ 8 (by rw [hR']; rfl), g23, BitVec.ofInt_neg, BitVec.ofInt_natCast,
        BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero])
      (by rw [ldB (by decide) hpp, bB 9 _ _ (by rw [hR']; rfl), g24]; exact (BitVec.add_zero _).symm)
      (by rw [bB 1 _ 96 (by rw [hR']; rfl), bB 10 _ 8 (by rw [hR']; rfl), g25,
        show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hcv : ∀ a, InLim env ((entry x).dirty ++ [(0, 0, (O x).fsz)]) a ∨ False → InLim envB (head x).dirty a ∨ False :=
    covered_cov (ex := []) (fun _ _ => rfl) hcov (fun _ h => h)
  exact At2.next (B := head x) (σ := σ1 (O x) ++ ex) (p := 8) (lim := [(0, 0, (O x).fsz)])
    (H' := fun _ _ => False) hA hm hpc hok hfr hal (fun q hq => by cases hq) (fun a h => hcv a h)
    (hP ⟨hm.df, hm.kept_ro hA.wf, fun q hq => hso q fun hin => hq (by
      obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hin
      rw [List.mem_singleton] at hp
      subst hp
      rw [hL, hR] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simpa using h1, h2⟩)⟩)

end

end

end ProverAsm.Layout.TableFill.Arith
