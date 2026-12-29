module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Facts
public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Model
public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `Flushes::memory_if_any`: the counter's start

From the entry: `col(count, 0)` built inline at the frame's 504 (`entry_step` to `b2_step`), added to `Form::default()`
(`e1_step`); then to the loop's head before flag 0, or with no flag to `q` (`a1_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt col_term usize_has)
open ProverX64V3Clmul.Verifier.FlushesMemoryIfAny

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fl : List Nat}
  {fA : FormRs} {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- **`malloc(8)`**, from the entry to `m1`: the key's buffer null or a new block. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 m1
      (HMal rt σ0 m0 912 (fun _ => True) (rF hzI []) [] 50 8) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hS : 912 ≤ S := by omega
  have hC := ctxI h hS
  have hA : AtF k 912 S σ0 m0 entry (Held rt σ0 m0 912 (fun _ => True) (rF hzI []) []) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := (entry_at h hC).reP (held_entry h.1.1 h.1.2.1 trivial)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := entry_regs
  exact a_mal (padF := fun _ => []) (A := entry) (B := m1) (σs := []) (j := 50) (N := 6) (p := 6) hmal hC hSr
    (by decide) rfl rfl hA (regsI h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc entry_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) rfl (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => trivial)

/-- **The key's buffer**, from `m1` to `b1`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem m1_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 m1 (HMal rt σ0 m0 912 (fun _ => True) (rF hzI []) [] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 b1
      (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI []) [(g 50, 8)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  have hB := held_blk (A := m1) (B := b1) (ctxI h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsI h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc m1_edge m1_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **The key `[count]` and `malloc(544)`**, from `b1` to `m2`: the leaf null or a new block. -/
theorem b1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 b1
      (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI []) [(g 50, 8)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 m2
      (fun g d => HMal rt σ0 m0 912 (fun _ => True) (rF hzI []) [(g 50, 8)] 51 544 g d) g' st') st := by
  have hS : 912 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := b1_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := b1) (B := m2) (σs := []) (j := 51) (N := 6) (p := 7)
    (P := fun _ => True) (r := rF hzI []) hmal (ctxI h hS) hSr
    (by decide) rfl rfl (hA.reP hA.p) (regsI h hS hA (by decide))
    (fun _ hL => mk_blkIn (rs0 := rs0) (bl := [(50, 8)]) rfl rfl (by decide) (by decide) hL) hm hpc b1_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) rfl (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The leaf**, from `m2` to `b2`: a null block stops at `handle_alloc_error`; a block is region 7. -/
theorem m2_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 m2
      (fun g d => HMal rt σ0 m0 912 (fun _ => True) (rF hzI []) [(g 50, 8)] 51 544 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 b2
      (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI []) [(g 50, 8), (g 51, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  have hB := held_blk (A := m2) (B := b2) (ctxI h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsI h hS hA (by decide)) hA.p hnz
    (mk_blkIn (rs0 := rs0) (bl := [(50, 8)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc m2_edge m2_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **`col(count, 0)` a record**, from `b2` to `e1`: the leaf writes the form at the frame's 504, the edge drops its
two regions. -/
theorem b2_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 b2
      (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI []) [(g 50, 8), (g 51, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 e1
      (Held rt σ0 m0 912 (fun _ => True) (rF hzI [(504, col (reg m0 .r8).toNat 0)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 8].map fun s => (s.eval (b2.envAt k g st.data)).toNat) = [(reg m0 .r8).toNat] := by
    show [(g Reg64.r8.idx).toNat] = _
    rw [hA.fixed.regs .r8]
  have := a_inline (A := b2) (B := e1) (N := 6) (p := 6) (P := fun _ => True) (r := rF hzI [])
    (pad := [(g 50, 8), (g 51, 544)]) (pad0 := []) (ctxI h hS) (by decide) rfl rfl
    (hA.reP hA.p) (regsI h hS hA (by decide))
    (mk_blkIn (rs0 := rs0) (bl := [(50, 8), (51, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc
    b2_edge b2_within (by decide) (by decide +kernel) rfl (by decide) (o := 504) (rk := 6) (rl := 7) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 8]) rfl b2_inline b2_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **`add(Form::default(), col(count, 0))`**, from `e1` to `a1`: the counter before the flags at the frame's 56. -/
theorem e1_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 e1 (Held rt σ0 m0 912 (fun _ => True) (rF hzI [(504, col (reg m0 .r8).toNat 0)]) [])
      g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 a1
      (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI [(56, cnt (reg m0 .r8).toNat fl 0)]) [] g d ∧
        Occ 912 m0 56 d) g' st') st := by
  have hS : 912 ≤ S := by omega
  have hC := ctxI h hS
  obtain ⟨areas, hcs⟩ := constsI h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := e1_regs
  have hstd := regsI h hS hA (by decide)
  have hmv := e1_moved
  rw [Bool.and_eq_true] at hmv
  obtain ⟨hF, -⟩ := leaf_mv (F := 912) (N := 6) hC hA hA.p hstd (blkIn_none (by decide) rfl) hm
    (callOk2_within e1_call) (by decide) (fun _ => 352) (by simpa using hmv.2) (by simp) (by simp)
  have hu : ∀ {o : Nat}, (⟨0, o, 8, .lit 0⟩ : Write) ∈ [(⟨0, 328, 8, .lit 0⟩ : Write), ⟨0, 344, 8, .lit 0⟩] →
      o + 8 ≤ 920 → UsizeAt st1.data.dmem (frB 912 m0 + BitVec.ofNat 64 o) 0 := fun hw ho =>
    usize_has hA hm (List.all_eq_true.mp hmv.1 _ hw) (hstd.frame' (k := k) (d := st.data)) ho
  have he0 : FormAt st1.data.dmem (frB 912 m0 + BitVec.ofNat 64 328) {} none := ⟨hu (by simp) (by omega), by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hu (o := 344) (by simp) (by omega), rfl⟩
  exact mv_add0 (hz := hzI) (A := e1) (B := a1) (N := 6) (p := 6) (od := 56) (os := 328) (ox := 352) hadd hC hSr
    h.1.2.2.1 (by decide) hcs (by decide) (by decide) rfl rfl (cnt_ne _ fl 0) (by decide) hA hstd
    (fun _ => blkIn_none (by decide) rfl) hm hpc hF he0 (by decide) (by decide) e1_call (by decide)
    (by decide +kernel) hr1 hr2 hr3 hr4

/-! ## No flag, or the first -/

/-- The slice's end is its start when there is no flag, and only then. -/
theorem end_eq (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 A P g st) :
    endS.eval (A.envAt k g st.data) = reg m0 .rsi + BitVec.ofNat 64 (8 * fl.length) := by
  obtain ⟨h1, h2, -⟩ := flags_len h
  show BinOp.apply .add .W64 (g Reg64.rsi.idx) (BinOp.apply .mul .W64 (g Reg64.rdx.idx) (BitVec.ofNat 64 8)) = _
  rw [hA.fixed.regs .rsi, hA.fixed.regs .rdx]
  have : BinOp.apply .mul .W64 (reg m0 .rdx) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * fl.length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : (m0.regs.get64 Reg64.rdx).toNat = fl.length := h1
    rw [show (reg m0 .rdx).toNat = fl.length from h1]
    omega
  rw [show m0.regs.get64 Reg64.rdx = reg m0 .rdx from rfl, this]
  simp [BinOp.apply, low, ext]

/-- **After the first sum**, from `a1`: with no flag to `q`, the counter at the frame's 272; else to the loop's head
before flag 0. -/
theorem a1_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 a1 (fun g d => Held rt σ0 m0 912 (fun _ => True)
      (rF hzI [(56, cnt (reg m0 .r8).toNat fl 0)]) [] g d ∧ Occ 912 m0 56 d) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', AtF k 912 S σ0 m0 q (fun g d => Held rt σ0 m0 912 (fun _ => True)
        (rF hzI [(272, cnt (reg m0 .r8).toNat fl fl.length)]) [] g d ∧ Occ 912 m0 272 d) g' st') ∨
      (0 < fl.length ∧ ∃ g', AtF k 912 S σ0 m0 cL (fun g d => Held rt σ0 m0 912 (LG m0 fl.length 0)
        (rF hzI [(24, cnt (reg m0 .r8).toNat fl 0)]) [] g d ∧ Occ 912 m0 24 d) g' st')) st := by
  have hC := ctxI h hS
  obtain ⟨hl1, hl2, hl3⟩ := flags_len h
  have h4 : (Sym.var 4).eval (a1.envAt k g st.data) = reg m0 .rsi := hA.fixed.regs .rsi
  have hstd := regsI h hS hA (by decide)
  have toQ : ∀ {Sy : SState} {st' : MachineState}, fl.length = 0 → Match (a1.envAt k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (k + q.i) → edgeOk2 [] a1 q 6 Sy [(0, 0, 912)] = true → movedRe a1 Sy 56 272 = true →
      ∃ g', AtF k 912 S σ0 m0 q (fun g d => Held rt σ0 m0 912 (fun _ => True)
        (rF hzI [(272, cnt (reg m0 .r8).toNat fl fl.length)]) [] g d ∧ Occ 912 m0 272 d) g' st' :=
    fun h0 hm hpc hok hmv => by
      have := mv_edge (F := 912) (N := 6) (A := a1) (B := q) (p := 6) hC (by decide) rfl rfl (hz := hzI)
        (List.mem_singleton_self _) hA hstd (blkIn_none (by decide) rfl) hm hpc hok (edgeOk2_within hok) (by decide)
        (by decide +kernel) (fun _ => 272) (by simpa using hmv) (by simp) (by simp) (Q := fun _ => True)
        fun _ => trivial
      rw [h0]
      exact ⟨_, this⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wA1 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ?_),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · -- a null slice
    have h0 := (zero_test (.var 4) hc.1).mp rfl
    rw [h4] at h0
    have hnil : fl = [] := Classical.byContradiction fun hne => h.2.2.2.1 hne h0
    exact toQ (by rw [hnil]; rfl) hm hpc a1_q.1 a1_qmoved.1
  · -- an empty slice
    have he : CmpOp.apply .eq .W64 ((Sym.var 4).eval (a1.envAt k g st.data)) (endS.eval (a1.envAt k g st.data)) =
      true := hc.1
    rw [eq64, h4, end_eq h hA, beq_iff_eq] at he
    refine toQ ?_ hm hpc a1_q.2 a1_qmoved.2
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  · have he : CmpOp.apply .eq .W64 ((Sym.var 4).eval (a1.envAt k g st.data)) (endS.eval (a1.envAt k g st.data)) =
      false := hc.1
    rw [eq64, h4, end_eq h hA, beq_eq_false_iff_ne] at he
    have hpos : 0 < fl.length := Nat.pos_of_ne_zero fun h0 => he (by rw [h0]; simp)
    refine ⟨hpos, _, to_head h hS (A := a1) (by decide) (by decide) rfl hpos (o := 56) hA hm hpc a1_loop (by decide)
      (by decide) a1_lmoved (by omega) ⟨?_, ?_⟩⟩
    · show (Sym.var 4).eval (a1.envAt k g st.data) = _
      rw [h4]
      simp
    · show BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (endS.eval (a1.envAt k g st.data))
        ((Sym.var 4).eval (a1.envAt k g st.data))) (BitVec.ofNat 64 3) = _
      rw [h4, end_eq h hA]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat, Nat.sub_zero]
      rw [show reg m0 .rsi + BitVec.ofNat 64 (8 * fl.length) - reg m0 .rsi = BitVec.ofNat 64 (8 * fl.length) by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]]
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show shiftCount .W64 3#64 = 3 by decide]
      omega

end

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
