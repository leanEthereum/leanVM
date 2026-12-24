module

public import ProverX64V3Clmul.Ntt.Transform.Spec
public import ProverX64V3Clmul.Ntt.Transpose.TlsCall

/-!
# `transform`'s calls of `__tls_get_addr`

`Call.tlsLeaf`: at a walk's leaf at the call of `__tls_get_addr@PLT` on `IN_TASK`'s `tls_index`, from a cut `A`
laid out as `baseT`'s to the cut `B` after the call (an edge of `tlsEdges`), RSP the frame's base: the call's
contract (`TlsGetAddrSpec`, with `PMTls`'s precondition for the runtime) brings the machine to `B` with its fact,
RAX the dispatcher's block of thread-local storage (ghost `30`, `IN_TASK`'s `tls_index`'s offset word `0`), given
`B`'s base part. The runtime's bytes and `__tls_get_addr`'s stack are the outer memory (`Pre.regs_safe`,
`Pre.stack_out`).

Every edge of `tlsEdges` steps its `leaq …@TLSLD; call __tls_get_addr@PLT` pair through `Call.tlsLeaf` and
nowhere else, so the call's contract (`TlsGetAddrSpec` with `PltJmp`) is named in this one proof.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **A byte of the cuts' regions** is none of the runtime's at the entry and no worker's scratch, and is data
memory at the entry. -/
theorem Pre.regs_safe {c : Call} (h : Pre c) {q : BitVec 64} (hq : InRegions c.regs q) :
    ¬ c.σ.own q ∧ ¬ InRegions (c.sc.regions c.T) q ∧ (c.m0.dmem.get? q).isSome := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -,
    -, hmap8, -, -, hmapres, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨hall, -⟩ := h.entry_facts
  let rs := (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)
  have mem : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ rs := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  -- a byte of one of `rs`, data memory at the entry
  have ofRs : ∀ r ∈ rs, InRange r.1 r.2 q → (c.m0.dmem.get? q).isSome →
      ¬ c.σ.own q ∧ ¬ InRegions (c.sc.regions c.T) q ∧ (c.m0.dmem.get? q).isSome := fun r hr hin hm ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact ⟨(hR.1 r hr).2.1 i hi, fun hs ↦ hSP _ hs ⟨r, hr, hin⟩, hm⟩
  -- the entry's regions' bytes are data memory
  have hmap : ∀ x ∈ [(rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg c.m0 .rdx, 33),
      (reg c.m0 .rsi, 48), (reg c.m0 .r8, 32), (reg c.m0 .rdi, 48), (addrOf topologyLabel, 20)],
      InRange x.1 x.2 q → (c.m0.dmem.get? q).isSome := fun x hx hin ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact (hall x hx).2 i hi
  obtain ⟨r, hr, hin⟩ := hq
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the frame: the stack at the entry, or the stack argument above the return address
    have hS0 := hRt.1.1
    have hS := h.stack
    have hr8 := hRt.1.2.1
    have hnw := (hR.1 _ List.mem_cons_self).1.1
    unfold NoWrap at hnw
    simp only [off] at hnw hmap8
    unfold InRange at hin
    simp only [fsz] at hin hS
    by_cases hlo : (q - (rspOf c.m0 - BitVec.ofNat 64 624)).toNat < 632
    · have hsr : scratchRet c.m0 c.S q := by
        unfold scratchRet InRange
        have : c.S < 2 ^ 64 := by omega
        bv_omega
      have hs := h.safe_stack hsr
      exact ⟨hs.own, hs.scr, hs.mapped⟩
    · have hin' : InRange (off (rspOf c.m0) 8) 8 q := by
        unfold InRange off
        bv_omega
      obtain ⟨i, hi, rfl⟩ := inRange_off hin'
      exact ofRs _ List.mem_cons_self hin' (hmap8 i hi)
  · -- the window's header, inside its `windowBytes`
    refine ofRs (c.a.win, windowBytes) (mem _ (by simp [TransformArgs.regions])) ?_ (hmap (reg c.m0 .rdx, 33) (by simp) hin)
    rw [← hrdx]
    unfold InRange at hin ⊢
    simp only [windowBytes] at hin ⊢
    omega
  · exact ofRs (reg c.m0 .rsi, nttBytes) (mem _ (by simp [TransformArgs.regions, nttRegions])) hin
      (hmap (reg c.m0 .rsi, 48) (by simp) hin)
  · exact ofRs (c.a.src, 32) (mem _ (by simp [TransformArgs.regions])) (by rw [← hr8]; exact hin)
      (hmap (reg c.m0 .r8, 32) (by simp) hin)
  · exact ofRs (reg c.m0 .rdi, 48) (mem _ (by simp [TransformArgs.regions])) hin
      (hmap (reg c.m0 .rdi, 48) (by simp) hin)
  · have hd : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inr (.inl hin)
    obtain ⟨-, hown, -, hn⟩ := hSA.2.2.2 q hd
    exact ⟨hown, fun ⟨r, hr, hin⟩ ↦ hn ⟨r, List.mem_append_left _ hr, hin⟩,
      hmap (addrOf topologyLabel, 20) (by simp) hin⟩

end

/-- A worker's scratch line's block is among the scratches' bytes. -/
theorem blocks_regions {sc : Scratches} {T : Nat} {p : BitVec 64} (h : InRegions (sc.blocks T) p) :
    InRegions (sc.regions T) p := by
  obtain ⟨r, hr, hin⟩ := h
  simp only [Scratches.blocks, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  exact ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩, hin⟩

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- A byte of the stack at the entry below the frame is in the outer memory. -/
theorem Pre.stack_out (hp : Pre c) {a : BitVec 64} (hs : scratchRet c.m0 c.S a)
    (hlo : a.toNat < (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat) : c.Out a := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hR, -, -, -, -, -, -, -, hSA, -⟩ := hp.pre
  have hS0 := hRt.1.1
  have hnwS : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hS0
    unfold NoWrap
    omega
  let rs := (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)
  have mem : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ rs := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have ofRs : ∀ r ∈ rs, InRange r.1 r.2 a → False := fun r hr hin ↦
    not_both_of_apart (hR.1 r hr).1.2 (hR.1 r hr).1.1 hnwS hin hs
  rintro ⟨r, hr, hin⟩
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the frame and the stack argument: the stack argument is a region apart from the stack
    by_cases ha : InRange (off (rspOf c.m0) 8) 8 a
    · exact ofRs _ List.mem_cons_self ha
    have hS := hp.stack
    have hS1 := hRt.1.2.1
    unfold InRange at hin ha
    simp only [off, fsz] at hin hlo hS ha
    have := a.isLt
    have := (rspOf c.m0).isLt
    have e624 : (rspOf c.m0 - BitVec.ofNat 64 624).toNat = (rspOf c.m0).toNat - 624 :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    rw [e624] at hlo
    rw [BitVec.toNat_sub, e624] at hin
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
    omega
  · refine ofRs (c.a.win, windowBytes) (mem _ (by simp [TransformArgs.regions])) ?_
    rw [← hrdx]
    unfold InRange at hin ⊢
    simp only [windowBytes] at hin ⊢
    omega
  · exact ofRs (reg c.m0 .rsi, nttBytes) (mem _ (by simp [TransformArgs.regions, nttRegions])) hin
  · exact ofRs (c.a.src, 32) (mem _ (by simp [TransformArgs.regions])) (by rw [← hr8]; exact hin)
  · exact ofRs (reg c.m0 .rdi, 48) (mem _ (by simp [TransformArgs.regions])) hin
  · exact (hSA.2.2.2 a (.inr (.inl hin))).1 hs

omit [Host] in
/-- A smaller stack's bytes below RSP are a larger one's. -/
theorem scratch_mono {m : MachineData} {S S' : Nat} (hS : S ≤ (rspOf m).toNat) (hle : S' ≤ S)
    {p : BitVec 64} (hp : scratch m S' p) : scratch m S p := by
  unfold scratch InRange at *
  have := p.isLt
  have := (rspOf m).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
  rw [Nat.mod_eq_of_lt (show S' < 2 ^ 64 by omega)] at hp
  rw [Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)]
  omega

/-- **The stack argument's alias** at a leaf from a `BaseLike` cut `A` to a `BaseLike` cut `B`, the ghosts `17`
and `19` kept. -/
theorem leaf_alias {A B : Cut2} (hAl : BaseLike A) (hBl : BaseLike B) {i : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (h17 : g' 17 = g 17) (h19 : g' 19 = g 19) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hBl.aliases] at hq
  simp only [stkA, List.mem_singleton] at hq
  subst hq
  have hal := hA.m.aliases (.ptr 0 632) 6 0 (by unfold Cut2.S; rw [hAl.aliases, hAl.bounds]; rfl)
  have e0 : ∀ (C : Cut2) (g' : Nat → BitVec 64) (d : MachineData), C.rs = entry.rs ++ [stkR] →
      (C.envAt k g' d).base 0 = g' 17 ∧ (C.envAt k g' d).base 6 = g' 19 := fun C g' d h => by
    refine ⟨Env.base_eq (n := fsz + 8) ?_, Env.base_eq (n := 8) ?_⟩ <;>
      · show (C.regions g')[_]? = _
        rw [Cut.regions_get, h]
        rfl
  obtain ⟨a0, a6⟩ := e0 A g st.data hAl.rs
  obtain ⟨b0, b6⟩ := e0 B g' d hBl.rs
  show (B.envAt k g' d).base 0 + BitVec.ofInt 64 632 = _
  rw [b0, b6, h17, h19]
  have : (A.envAt k g st.data).base 0 + BitVec.ofInt 64 632 = (A.envAt k g st.data).base 6 + BitVec.ofInt 64 0 :=
    hal
  rwa [a0, a6] at this

/-- **The frame stays dirty** at a leaf from a `BaseLike` cut `A` to a `BaseLike` cut `B`, the ghost `17` kept: a
byte of `A`'s frame, of the walk's writes `lim` or of `A`'s heap part is in `B`'s frame or `B`'s heap part (the
source's bytes past `c291`). -/
theorem leaf_dirty {A B : Cut2} (hAl : BaseLike A) (hBl : BaseLike B) {i j : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) {lim : List (Nat × Nat × Nat)} (hlim : LimOk lim)
    (h3 : 291 < i ∨ (3, 0, 32) ∈ lim → 291 < j) (hheap : ∀ a, c.heap i g a → c.heap j g' a)
    (h17 : g' 17 = g 17) (a : BitVec 64)
    (h : InLim (A.envAt k g st.data) (A.dirty ++ lim ++ []) a ∨ c.heap i g a) :
    InLim (B.envAt k g' d) B.dirty a ∨ c.heap j g' a := by
  have hAp : Plain A := hAl.plain
  have hBp : Plain B := hBl.plain
  have h8 : g Reg64.r8.idx = reg c.m0 .r8 := hA.fixed.regs .r8
  have hfr : ∀ {b : BitVec 64} {sz : Nat}, (A.envAt k g st.data).regions[0]? = some (b, sz) →
      (b.toNat + 0 ≤ a.toNat ∧ a.toNat < b.toNat + 624) → InLim (B.envAt k g' d) B.dirty a := fun hb h12 => by
    rw [regions_at hAp.r0] at hb
    cases hb
    refine ⟨(0, 0, 624), by rw [hBl.dirty]; exact List.mem_singleton_self _, g 17, fsz + 8, ?_, h12.1, h12.2⟩
    rw [regions_at hBp.r0, h17]
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
  · simp only [List.append_nil] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain rfl := hAp.dirty q hq
      exact .inl (hfr hb ⟨h1, h2⟩)
    · rcases hlim q hq with rfl | rfl
      · exact .inl (hfr hb ⟨h1, h2⟩)
      · have hj := h3 (.inr hq)
        rw [regions_at hAp.r3, h8] at hb
        cases hb
        refine .inr ?_
        show InRange (reg c.m0 .r8) (if j ≤ 291 then 8 else 32) a
        rw [ite_eq_right (by omega)]
        have hnw := hA.wf.noWrap 3 _ _ (by rw [regions_at hAp.r3, h8])
        rw [inRange_iff hnw]
        simp only at h1 h2
        omega
  · exact .inr (hheap a h)

/-- **A call of `__tls_get_addr`** on `IN_TASK`'s `tls_index`, at a walk's leaf from `A` (laid out as `baseT`'s)
to `B` along an edge of `tlsEdges`, RSP the frame's base, the ghosts `σ` from `30` on, the call's result RAX the
ghost `30`, the heap part kept: at `B` with its fact, given its base part (from the ghosts below `30`, the ghost
`30` the dispatcher's block and the others `σ`'s). -/
theorem Call.tlsLeaf (hp : Pre c) (hPM : PMOk c PM) (hT : PMTls c PM) {Sr : Nat}
    (htls : TlsGetAddrSpec c.rt Sr (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr") (hSr : Sr ≤ c.S - fsz)
    {A B : Cut2} (hAl : BaseLike A) (hBl : BaseLike B) (hAb : A.born = []) {i j : Nat} (hij : (i, j) ∈ tlsEdges)
    (hheap : ∀ g g' a, c.heap i g a → c.heap j g' a)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A (fact c PM i) g st)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "__tls_get_addr@PLT" B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hlim : LimOk lim) (h3 : 291 < i ∨ (3, 0, 32) ∈ lim → 291 < j)
    (hok : callOk2 σ [(.rax, 30)] [] A B 7 S lim [] [] = true)
    (hσ : σ.all (fun q => decide (30 ≤ q.1)) = true)
    (hrdi : S.reg .rdi = some (.label inTaskTlsIndexLabel)) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hbase : ∀ (g' : Nat → BitVec 64) (d : MachineData), (∀ n < 30, g' n = g n) → g' 30 = c.sc.tbs 0 →
      (∀ n, n ≠ 30 → g' n = (sv σ n).eval (A.envAt k g st.data)) → d.df = false →
      (∀ p, InRange (reg c.m0 .r8) 32 p → d.dmem.get? p = st1.data.dmem.get? p) → baseF c j g' d) :
    Eventually (step1 Host.exe)
      (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap j) B (fact c PM j) g' s) st1 := by
  let E := A.envAt k g st.data
  have hAp : Plain A := hAl.plain
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept c.m0.dmem st1.data.dmem := fun p hp => hk1 p (hA.kept p hp)
  have hw : writesWithin S lim = true := by
    have := hok
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hw
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hPM1 : PM i g st1.data := hPM.frame i i g g st.data st1.data (.inl rfl) (fun _ _ => rfl)
    (hW.mono fun a h => walkW_of_lim hA hAp hlim h) hk1 hA.p.2
  have hb0 : E.base 0 = g 17 := Env.base_eq (n := fsz + 8) (by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hAl.rs]
    rfl)
  have hrsp1 : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨σr, hpre, hown, hword, hcont⟩ := hT.tls i j g st1.data hij hPM1 hrsp1
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs .rdi _ hrdi
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -, -, -, hIDP, -⟩ := hp.pre
  have hnwIT : NoWrap (addrOf inTaskTlsIndexLabel) 16 :=
    (hR.1 (addrOf inTaskTlsIndexLabel, 16) (by simp [inlineDispatchRegions, tlsIndexRegions])).1.1
  have hS0 := hRt.1.1
  have hS := hp.stack
  have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have hSS : c.S - fsz ≤ (rspOf st1.data).toNat := by rw [hrsp1, h17, e1]; omega
  -- a byte below RSP for `__tls_get_addr` is in the outer memory
  have hscrOut : ∀ p, scratch st1.data Sr p → c.Out p := fun p hp' => by
    have e2 : (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - fsz - Sr :=
      by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e1]
    have e3 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0
    unfold scratch InRange at hp'
    rw [hrsp1, h17, BitVec.toNat_sub, e2] at hp'
    have := p.isLt
    have := hRt.1.2.1
    refine hp.stack_out ?_ ?_
    · unfold scratchRet InRange
      rw [BitVec.toNat_sub, e3]
      omega
    · rw [e1]
      omega
  refine Eventually.mono (At2.call hA hm hpc (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σr)
      ⟨ProverX64V3Clmul.Ntt.Transpose.RtPre.mono hpre hSr, by rw [hrdi1]; exact fun i hi => hk0 _ (hIDP.2.2.1 i hi),
        by rw [hrdi1]; exact hnwIT, hm.df.trans hA.p.1.2.b0.df⟩ rfl
      (Rc := fun a ↦ σr.own a ∨ scratch st1.data Sr a ∨ (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone)
      hok ?_) fun s2 h => .inr ⟨_, h⟩
  intro st2 ⟨⟨σ', hpost, hlive, hrax, _⟩, hdf2⟩
  -- the ghosts at `B`
  have gσ : ∀ n, n ≠ 30 → gC σ [(.rax, 30)] [] E st2.data n = (sv σ n).eval E := fun n hn => by
    unfold gC
    simp only [List.find?, show ((30 : Nat) == n) = false from by simpa using (show (30 : Nat) ≠ n by omega)]
  have glow : ∀ n, n < 30 → gC σ [(.rax, 30)] [] E st2.data n = g n := fun n hn => by
    rw [gσ n (by omega)]
    have hl : σ.lookup n = none := by
      cases hl : σ.lookup n with
      | none => rfl
      | some v =>
        have := List.all_eq_true.mp hσ _ (mem_of_lookup hl)
        simp only [decide_eq_true_eq] at this
        omega
    simp only [sv, hl, Option.getD_none]
    rfl
  have g30 : gC σ [(.rax, 30)] [] E st2.data 30 = c.sc.tbs 0 := by
    simp only [gC, List.find?, beq_self_eq_true]
    rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi1, hword.2]
    exact BitVec.add_zero _
  refine ⟨CallEff.of_rtpost hpost hk0 (fun a ha => ?_) (fun a ha => .inl (hscrOut a ha)) (fun _ h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by rw [hBl.rs]; decide), fun q hq => ?_,
    fun q (hq : q ∈ B.bounds) => by rw [hBl.bounds] at hq; exact absurd hq List.not_mem_nil, fun a h => ?_, ?_⟩
  · -- the runtime's new bytes are the outer memory's, or not data memory at the entry
    rcases hown a ha with h | h | h
    · exact .inl fun hr => (hp.regs_safe hr).1 h
    · exact .inr h
    · exact .inl fun hr => (hp.regs_safe hr).2.1 (blocks_regions h)
  · -- the cut's regions are none of the runtime's and off `__tls_get_addr`'s stack
    have hno := hA.outer r b n hr (by rw [hAb]; exact List.not_mem_nil) i hi
    have hreg : InRegions c.regs (b + BitVec.ofNat 64 i) := Classical.not_not.mp hno
    obtain ⟨hown0, hscr0, hmap0⟩ := hp.regs_safe hreg
    rcases h with h | h | h
    · rcases hown _ h with h | h | h
      · exact hown0 h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmap0
        cases hmap0
      · exact hscr0 (blocks_regions h)
    · exact hno (hscrOut _ h)
    · exact h
  · -- the stack argument's alias
    exact leaf_alias hAl hBl hA (glow 17 (by decide)) (glow 19 (by decide)) q hq
  · -- the frame stays dirty, the source's bytes and the heap part `B`'s heap part
    exact (leaf_dirty hAl hBl hA hlim h3 (fun a h => hheap _ _ a h) (glow 17 (by decide)) a h).imp_right .inl
  · -- the fact at `B`
    have hpost' : RtPost c.rt (c.S - fsz) σr σ' (fun _ ↦ False) st1.data st2.data :=
      ⟨hpost.1, hpost.2.1, hpost.2.2.1,
        hpost.2.2.2.1.mono fun p h => h.imp_right (Or.imp_left (scratch_mono hSS hSr)), hpost.2.2.2.2⟩
    -- the source's bytes: the runtime owns none, they are off its stack and data memory
    have hsrc : ∀ p, InRange (reg c.m0 .r8) 32 p → st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hin => by
      have hreg : InRegions c.regs p := ⟨(reg c.m0 .r8, 32), by simp [Call.regs], hin⟩
      obtain ⟨hown0, hscr0, hmap0⟩ := hp.regs_safe hreg
      refine hpost.2.2.2.1 p fun h => ?_
      rcases h with h | h | h | h
      · rcases hown p h with h | h | h
        · exact hown0 h
        · unfold Unm at h
          rw [Option.isNone_iff_eq_none.mp h] at hmap0
          cases hmap0
        · exact hscr0 (blocks_regions h)
      · exact hscrOut p h hreg
      · exact h
      · have := hk0 p hmap0
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    exact ⟨hbase _ _ glow g30 gσ hdf2 hsrc, hcont _ σ' st2.data (fun n hn => glow n (by omega)) hpost' hlive⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
