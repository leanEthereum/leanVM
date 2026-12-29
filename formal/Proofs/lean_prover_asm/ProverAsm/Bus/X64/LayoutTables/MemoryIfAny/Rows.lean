module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Facts
public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.W3
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `Flushes::memory_if_any`: the rows, `pair` and the return

As `memory`: `constant(SEP_MEM)` at the frame's 496 and the address's copy (`q_step` to `q2_step`), the push row at 56
with the counter at 272, of height at most `1` (`q3_step`), `col(count, 0)` built inline at 328 (`r1_step` to
`r5_step`), the pull row at 104 (`r6_step`), `pair` (`t1_step`), the drop of the prefix (`t2_step`), the return
(`t3_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt col_term)
open ProverX64V3Clmul.Verifier.FlushesMemoryIfAny

set_option Elab.async false

@[expose] public section

/-- The records of a cut: the forms `fs` and the rows `vs`. -/
abbrev rI (fs : List (Nat × FormRs)) (vs : List (Nat × List FormRs) := []) : GRecs :=
  { ts := [], cl := [], buf := false, hz := hzI, fs := fs, vs := vs }

/-- The records' bytes on the frame, whatever the forms. -/
local macro "recsIn" : term => `(by simp [RecsIn, Tables.GRecs.recs])

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fl : List Nat}
  {fA : FormRs} {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData} {fc : FormRs}

/-- **`malloc(544)`**, from `q` to `q1`: the constant's leaf null or a new block. -/
theorem q_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 q (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI [(272, fc)]) [] g d ∧
      Occ 912 m0 272 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 q1
      (fun g d => HMal rt σ0 m0 912 (fun _ => True) (rF hzI [(272, fc)]) [] 54 544 g d ∧ Occ 912 m0 272 d) g' st')
        st := by
  have hS : 912 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := q_regs
  exact mv_mal (hz := hzI) (padF := fun _ => []) (A := q) (B := q1) (N := 6) (p := 6) hmal (ctxI h hS) hSr
    (by decide) rfl rfl (fs := [(272, fc)]) (List.mem_cons_self ..) hA (regsI h hS hA (by decide))
    (fun _ _ => blkIn_none (by decide) rfl) hm hpc q_call (by decide) (by decide) hr1 hr2 (by decide) (by decide)
    (by simp [movedRe, Tables.movedOk, q_writes]) (by simp) (fun _ => rfl) (fun _ => rfl) fun _ hg => hg

/-- **The constant's leaf**, from `q1` to `q2`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem q1_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 q1 (fun g d => HMal rt σ0 m0 912 (fun _ => True) (rF hzI [(272, fc)]) [] 54 544 g d ∧
      Occ 912 m0 272 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 q2
      (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI [(272, fc)]) [(g 54, 544)] g d ∧ Occ 912 m0 272 d) g' st')
        st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 54 ≠ 0 := fun h0 => by
    have := (zero_test (.var 54) hc.1).mpr h0
    cases this
  have hB := mv_blk (A := q1) (B := q2) (N := 6) (ctxI h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsI h hS hA (by decide)) hnz (blkIn_none (by decide) rfl) hm hpc q1_edge q1_within (by decide)
    (lcpi_ok h hA (by decide) rfl)
  exact ⟨_, hB.reP hB.p⟩

/-- **`constant(SEP_MEM)` and the address copied**, from `q2` to `q3`: the constant a record at the frame's 496, the
address's words the ghosts 22 to 24. -/
theorem q2_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 q2 (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI [(272, fc)]) [(g 54, 544)] g d ∧
      Occ 912 m0 272 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 q3
      (fun g d => Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rF hzI [(272, fc), (496, constant eGen)]) [] g d ∧
        Occ 912 m0 272 d) g' st') st := by
  have hC := ctxI h hS
  have hstd := regsI h hS hA (by decide)
  have hbl : BlkIn 6 q2 g [(g 54, 544)] :=
    mk_blkIn (rs0 := rs0) (bl := [(54, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨gOf addrLoads (q2.envAt k g st.data), ?_⟩, trivial⟩
  have hld : ∀ o, o + 8 ≤ 24 → (q2.envAt k g st.data).load 1 o 8 = word m0.dmem (off (reg m0 .rcx) o) := fun o ho =>
    addr_load hC (argsI h).addr hA (by decide) (ra := 1) (congrArg (fun b => some (b, 24)) (hA.fixed.regs .rcx)) ho
  obtain ⟨-, hX⟩ := leaf_mv (F := 912) (N := 6) hC hA hA.p.1 hstd hbl hm (edgeOk2_within q2_edge) (by decide)
    id (by simp [movedRe, Tables.movedOk, q2_writes]) (by simp) (fun _ _ h => h)
  have hB := a_const (A := q2) (B := q3) (N := 6) (p := 6) (P := fun _ => True) (r := rF hzI [(272, fc)])
    (pad := [(g 54, 544)]) (pad0 := []) hC (by decide) rfl rfl (hA.reP hA.p.1) hstd hbl hm hpc
    (σs := addrLoads) q2_edge q2_within (by decide) (by decide +kernel)
    (by simp [GRecs.recs, q2_writes]) recsIn (o := 496) (rl := 6)
    (by omega) rfl eGen (2, 0, 0) (by decide) (by decide) (by decide) q2_const q2_len (by simp)
    (Q := AddrG m0 (reg m0 .rcx)) (fun _ => ⟨hld 0 (by omega), hld 8 (by omega), hld 16 (by omega)⟩)
  exact hB.reP ⟨hB.p, hX (List.mem_singleton_self _) hA.p.2⟩

/-- **The first `counted`**, from `q3` to `r1`: the push row, with the counter, a record at the frame's 56. -/
theorem q3_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr)
    (hSc : countedClosureStack Sr (H + 1) + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hlen : fc.terms.length ≤ 70) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtF k 912 S σ0 m0 q3 (fun g d => Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rF hzI [(272, fc), (496, constant eGen)]) [] g d ∧ Occ 912 m0 272 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 r1
      (Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) [])
        g' st') st := by
  have hS : 912 ≤ S := by omega
  have hC := ctxI h hS
  have hA' : AtF k 912 S σ0 m0 q3 (Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rI ([(496, constant eGen)] ++ [(272, fc)])) []) g st := hA.reP (rot hA.p.1)
  have hstd := regsI h hS hA' (by decide)
  refine At2.walk hp hA' (cuts := cuts) (jt := jumpTable code) wQ3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := q3_regs
  have hun := q3_writes
  obtain ⟨hF, hX⟩ := leaf_mv (F := 912) (N := 6) (hz := hzI) (fs := [(496, constant eGen), (272, fc)]) hC hA' hA'.p
    hstd (blkIn_none (by decide) rfl) hm (callOk2_within q3_call) (by decide) id
    (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hun
        simp [movedRe, Tables.movedOk, hun.1, hun.2]) (by simp) (fun _ _ h => h)
  have hcH : HeightsAt st1.data.dmem (frB 912 m0 + BitVec.ofNat 64 272) 1 1 := by
    obtain ⟨-, -, -, σ, s, -, -, -, hat⟩ := hF
    exact Placed.RecOK.heights (hX (o := 272) (f0 := fc) (by simp) hA.p.2)
      (gat_last (rk := rI [(496, constant eGen)]) hat).2.1 hlen
  exact mem_counted (A := q3) (B := r1) (N := 6) (p := 6) (o := 56) (oe := 24) (oc := 272) (op := 496) (jV := 9)
    (argsI h) hcnt (Nat.le_succ H) hC hSc h.1.2.2.1 (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) hA' hstd (fun _ => blkIn_none (by decide) rfl) (by decide) hm hpc q3_call (by decide)
    (by decide) (by decide +kernel) hr1 hr2 hr3 hr4 q3_writes recsIn recsIn recsIn q3_words
    (hA.fixed.regs .r9) (HeightsAt.mono hcH (Nat.succ_le_succ (Nat.zero_le _)))

/-- **`malloc(8)`**, from `r1` to `r2`: `col(count, 0)`'s key's buffer null or a new block. -/
theorem r1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 r1 (Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 r2
      (HMal rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) [] 57 8)
        g' st') st := by
  have hS : 912 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := r1_regs
  exact a_mal (padF := fun _ => []) (A := r1) (B := r2) (σs := []) (j := 57) (N := 6) (p := 6) hmal (ctxI h hS) hSr
    (by decide) rfl rfl hA (regsI h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc r1_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) r1_writes recsIn (fun _ => rfl) (fun _ => rfl)
    (fun _ hg => hg)

/-- **The key's buffer**, from `r2` to `r3`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem r2_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 r2 (HMal rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) [] 57 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 r3
      (fun g d => Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)]))
        [(g 57, 8)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 57 ≠ 0 := fun h0 => by
    have := (zero_test (.var 57) hc.1).mpr h0
    cases this
  have hB := held_blk (A := r2) (B := r3) (ctxI h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsI h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc r2_edge r2_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **The key `[count]` and `malloc(544)`**, from `r3` to `r4`: the leaf null or a new block. -/
theorem r3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 r3 (fun g d => Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) [(g 57, 8)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 r4
      (fun g d => HMal rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)]))
        [(g 57, 8)] 58 544 g d) g' st') st := by
  have hS : 912 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := r3_regs
  exact a_mal (padF := fun g => [(g 57, 8)]) (A := r3) (B := r4) (σs := []) (j := 58) (N := 6) (p := 7)
    (P := AddrG m0 (reg m0 .rcx)) (r := rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) hmal (ctxI h hS) hSr
    (by decide) rfl rfl (hA.reP hA.p) (regsI h hS hA (by decide))
    (fun _ hL => mk_blkIn (rs0 := rs0) (bl := [(57, 8)]) rfl rfl (by decide) (by decide) hL) hm hpc r3_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) r3_writes recsIn (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The leaf**, from `r4` to `r5`: a null block stops at `handle_alloc_error`; a block is region 7. -/
theorem r4_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 r4 (fun g d => HMal rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) [(g 57, 8)] 58 544 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 r5
      (fun g d => Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)]))
        [(g 57, 8), (g 58, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR4 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 58 ≠ 0 := fun h0 => by
    have := (zero_test (.var 58) hc.1).mpr h0
    cases this
  have hB := held_blk (A := r4) (B := r5) (ctxI h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsI h hS hA (by decide)) hA.p hnz
    (mk_blkIn (rs0 := rs0) (bl := [(57, 8)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc r4_edge r4_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **`col(count, 0)` a record**, from `r5` to `r6`: at the frame's 328. -/
theorem r5_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 r5 (fun g d => Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) [(g 57, 8), (g 58, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 r6
      (Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI ([(496, constant eGen)] ++ [(328, col (reg m0 .r8).toNat 0)])
        ([] ++ [(56, rowI fA vs fc)])) []) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR5 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 8].map fun s => (s.eval (r5.envAt k g st.data)).toNat) = [(reg m0 .r8).toNat] := by
    show [(g Reg64.r8.idx).toNat] = _
    rw [hA.fixed.regs .r8]
  have := a_inline (A := r5) (B := r6) (N := 6) (p := 6) (P := AddrG m0 (reg m0 .rcx))
    (r := rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)]))
    (pad := [(g 57, 8), (g 58, 544)]) (pad0 := []) (ctxI h hS) (by decide) rfl rfl
    (hA.reP hA.p) (regsI h hS hA (by decide))
    (mk_blkIn (rs0 := rs0) (bl := [(57, 8), (58, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc
    r5_edge r5_within (by decide) (by decide +kernel) r5_writes recsIn (o := 328) (rk := 6) (rl := 7) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 8]) rfl r5_inline r5_len
    (by simpa using List.Perm.swap (g 58, 544) (g 57, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **The second `counted`**, from `r6` to `t1`: the pull row a record at the frame's 104. -/
theorem r6_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr)
    (hSc : countedClosureStack Sr (H + 1) + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 r6 (Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx))
      (rI ([(496, constant eGen)] ++ [(328, col (reg m0 .r8).toNat 0)]) ([] ++ [(56, rowI fA vs fc)])) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 t1
      (Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI [(496, constant eGen)]
        ([] ++ [(56, rowI fA vs fc)] ++ [(104, rowI fA vs (col (reg m0 .r8).toNat 0))])) []) g' st') st := by
  have hS : 912 ≤ S := by omega
  have hC := ctxI h hS
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wR6 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := r6_regs
  have hstd := regsI h hS hA (by decide)
  have hF := Held.leaf hC hA hA.p hstd (blkIn_none (by decide) rfl) hm (callOk2_within r6_call) (by decide)
    r6_writes recsIn
  exact mem_counted (A := r6) (B := t1) (N := 6) (p := 1) (o := 104) (oe := 24) (oc := 328) (op := 496) (jV := 9)
    (argsI h) hcnt (Nat.le_succ H) hC hSc h.1.2.2.1 (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) hA hstd (fun _ => blkIn_none (by decide) rfl) (by decide) hm hpc r6_call (by decide)
    (by decide) (by decide +kernel) hr1 hr2 hr3 hr4 r6_writes recsIn recsIn recsIn r6_words
    (hA.fixed.regs .r9)
    (HeightsAt.mono (counter_height (rk := rI [(496, constant eGen)] ([] ++ [(56, rowI fA vs fc)])) hF
      (by simp)) (Nat.zero_le _))

/-! ## `pair`, the drop and the return -/

/-- **`pair`**, from `t1` to `t2`. -/
theorem t1_step (hp : Placed code k) (hpair : PairSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 t1 (Held rt σ0 m0 912 (AddrG m0 (reg m0 .rcx)) (rI [(496, constant eGen)]
        ([] ++ [(56, rowI fA vs fc)] ++ [(104, rowI fA vs (col (reg m0 .r8).toNat 0))])) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ t0 g',
      AtTail k 912 S σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc) t2 (TailP rt σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc)
        ([t0, tA].flatMap formBlocks) fun d =>
          FormSliceAt d.dmem (frB 912 m0 + BitVec.ofNat 64 496) [constant eGen, fA] [t0, tA]) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT1 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := t1_regs
  exact mem_pair (A := t1) (B := t2) (oP := 56) (oL := 104) (op := 496) (f0 := constant eGen) hpair (argsI h)
    (rwI_ok h) rfl (ctxI h (by omega)) hSr ⟨.inl rfl, rfl, rfl, rfl⟩ ⟨.inl rfl, rfl, rfl, rfl⟩ (by decide)
    (by decide) hA hm hpc t1_call
    (by decide +kernel) (by decide) (by decide) (by decide) hr1 ((hm.regs .rdi _ hr2).trans (hA.fixed.regs .rdi)) hr3
    hr4 (by decide) (by decide) t1_writes t1_addr

/-- **`drop_glue::<[Form]>(&prefix, 2)`**, from `t2` to `t3`. -/
theorem t2_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {t0 : Option Node} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtTail k 912 S σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc) t2
      (TailP rt σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc) ([t0, tA].flatMap formBlocks) fun d =>
        FormSliceAt d.dmem (frB 912 m0 + BitVec.ofNat 64 496) [constant eGen, fA] [t0, tA]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtTail k 912 S σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc) t3
      (TailP rt σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc) [] fun _ => True) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT2 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := t2_regs
  exact slice_drop (A := t2) (B := t3) (op := 496) hdrop (rwI_ok h) (ctxI h (by omega)) hSr ⟨.inl rfl, rfl, rfl, rfl⟩
    ⟨.inl rfl, rfl, rfl, rfl⟩ (by decide) hA hm hpc t2_call (by decide +kernel) (by decide) (by simp) (by simp) hr1 hr2
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]; rfl) t2_writes

/-- **The return**, from `t3`. -/
theorem t3_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtTail k 912 S σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc) t3
      (TailP rt σ0 m0 (rwI m0 bP bL lP lL fA tA vs fc) [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      RowsPost rt S σ0 (reg m0 .rdi) bP bL lP lL (rowI fA vs fc) (rowI fA vs (col (reg m0 .r8).toNat 0))
        (formBlocks tA) m0 st'.data) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT3 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  exact tail_exit (A := t3) (rwI_ok h) (ctxI h hS) ⟨.inl rfl, rfl, rfl, rfl⟩ hA hm hpc t3_exit (by decide) t3_within

end

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
