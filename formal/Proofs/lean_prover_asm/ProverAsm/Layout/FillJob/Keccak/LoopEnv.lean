module

public import ProverAsm.Layout.FillJob.Keccak.StepsGroups
public import ProverAsm.Layout.FillJob.Keccak.Perm

/-!
# `KECCAK`'s block closure: the 4-way Keccak-f's environment at the gather's end

At the end of `cM1 q`'s walk (`permOff`) the machine is what the loop's start (`Keccak.PermLayout.startA 0`)
describes over `lEnv m`: the machine's atoms, region 0 the frame from RSP, region 1 the round constants, regions 2 and 3
the byte masks (`match_lEnv`, `lEnv_wf`, `lEnv_rc`). The 4-way lanes there are the group's four states'
(`lanesV_lEnv`), and their column parities are in `parReg` (`parV_lEnv`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff FrameAt)

@[expose] public section

section
variable [Kraken.Labels]

/-- The regions of the loop's environment at `m`: the frame from RSP, the round constants, the two byte masks. -/
def lRegions (m : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m, frameSize), ((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec, 192),
    ((Kraken.label! maskLabel0).toBitVec, 32), ((Kraken.label! maskLabel1).toBitVec, 32)]

/-- **The loop's environment at `m`**: `m`'s atoms, the regions `lRegions m`, the tables read-only. -/
def lEnv (m : MachineData) : Env := { Env.ofMachine m (lRegions m) with roRegions := [1, 2, 3] }

end

/-- The byte masks' table entries (`keccakRunsTables`' first two). -/
def mask0T : Label × List UInt8 := ProverAsm.Statement.Build.X64.keccakRunsTables[0]'(by decide)
def mask1T : Label × List UInt8 := ProverAsm.Statement.Build.X64.keccakRunsTables[1]'(by decide)

theorem mask0T_label : mask0T.1 = maskLabel0 := by decide +kernel
theorem mask1T_label : mask1T.1 = maskLabel1 := by decide +kernel
theorem mask0T_len : mask0T.2.length = 32 := by decide +kernel
theorem mask1T_len : mask1T.2.length = 32 := by decide +kernel

/-- The tables the loop reads: the masks and the round constants. -/
def loopTables : List (Label × List UInt8) := [mask0T, mask1T, (ProverAsm.Statement.Keccak.rcLabel,
  ProverAsm.Statement.Keccak.rcBytes)]

theorem loopTables_mem : ∀ t ∈ loopTables, t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++
    ProverAsm.Statement.Build.X64.unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables := by
  intro t ht
  simp only [loopTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  have hk : ∀ t ∈ ProverAsm.Statement.Build.X64.keccakRunsTables, t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++
      ProverAsm.Statement.Build.X64.unwrittenCellTables ++ ProverAsm.Statement.Keccak.keccakFTables := fun t ht =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ ht)))))
  rcases ht with rfl | rfl | rfl
  · exact hk _ (List.getElem_mem _)
  · exact hk _ (List.getElem_mem _)
  · exact List.mem_append_right _ (List.mem_singleton_self _)

theorem loopTables_ne : ∀ t ∈ loopTables, t.2 ≠ [] := by decide +kernel

/-- The masks' words as the loop's start knows them (`Keccak.PermLayout.base`). -/
theorem mask0_words : ∀ o ∈ [(0, 0x0605040302010007), (8, 0x0e0d0c0b0a09080f), (16, 0x1615141312111017),
    (24, 0x1e1d1c1b1a19181f)], ∀ i < 8, mask0T.2[o.1 + i]? = some (Sym.byteOf (BitVec.ofNat 64 o.2) i) := by
  decide +kernel

theorem mask1_words : ∀ o ∈ [(0, 0x0007060504030201), (8, 0x080f0e0d0c0b0a09), (16, 0x1017161514131211),
    (24, 0x181f1e1d1c1b1a19)], ∀ i < 8, mask1T.2[o.1 + i]? = some (Sym.byteOf (BitVec.ofNat 64 o.2) i) := by
  decide +kernel

/-- The round constants' bytes: byte `u` of word `i` is byte `u` of `keccakRC[i]`. -/
theorem rc_bytes : ∀ i < 24, ∀ u < 8, ProverAsm.Statement.Keccak.rcBytes[8 * i + u]? =
    some (Sym.byteOf (LeanVM.Parameters.keccakRC.getD i 0).toBitVec u) := by
  decide +kernel

section
variable [Host] {k : Nat} {J : Job}

/-- The loop's tables at the start: their bytes at their labels, aligned, apart from the stack. -/
theorem Start.loopTables (hJ : Start J) : ProverAsm.Statement.TablesAt J.m0 J.S loopTables := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  exact tablesAt_of_pre hpre loopTables_mem loopTables_ne

/-- **The loop's start over `lEnv m`**, given RSP aligned, RAX `8`, RCX the round constants and the masks' bytes. -/
theorem match_lEnv {m : MachineData} (h32 : (rspOf m).toNat % 32 = 0) (hrax : m.regs.get64 .rax = BitVec.ofNat 64 8)
    (hrcx : m.regs.get64 .rcx = (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec)
    (hb0 : BytesAt m.dmem (Kraken.label! maskLabel0).toBitVec mask0T.2)
    (hb1 : BytesAt m.dmem (Kraken.label! maskLabel1).toBitVec mask1T.2)
    (ha0 : (Kraken.label! maskLabel0).toBitVec.toNat % 32 = 0)
    (ha1 : (Kraken.label! maskLabel1).toBitVec.toNat % 32 = 0) :
    Match (lEnv m) (startA 0) m := by
  have hal : ∀ (r : Nat) (a : BitVec 64), (lEnv m).base r = a → a.toNat % 32 = 0 →
      ((alignFact r 32).1.eval (lEnv m)).toNat < (alignFact r 32).2 := fun r a hb ha => by
    simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
      show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have kb : ∀ (r : Nat) (a : BitVec 64) (bs : List UInt8), (lEnv m).base r = a → BytesAt m.dmem a bs →
      ∀ (o v : Nat), (∀ i < 8, bs[o + i]? = some (Sym.byteOf (BitVec.ofNat 64 v) i)) → ∀ i < 8,
      (lEnv m).mem0.get? ((lEnv m).base r + BitVec.ofNat 64 (o + i)) =
        some (Sym.byteOf ((Sym.lit v).eval (lEnv m)) i) := by
    intro r a bs hb hB o v hv i hi
    rw [hb]
    have h := hv i hi
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
    show m.dmem.get? _ = _
    rw [hB (o + i) hlt, he]
    rfl
  have m0 := fun o v (h : (o, v) ∈ [(0, 0x0605040302010007), (8, 0x0e0d0c0b0a09080f), (16, 0x1615141312111017),
      (24, 0x1e1d1c1b1a19181f)]) => kb 2 _ _ rfl hb0 o v (mask0_words (o, v) h)
  have m1 := fun o v (h : (o, v) ∈ [(0, 0x0007060504030201), (8, 0x080f0e0d0c0b0a09), (16, 0x1017161514131211),
      (24, 0x181f1e1d1c1b1a19)]) => kb 3 _ _ rfl hb1 o v (mask1_words (o, v) h)
  have hm0 : Match (lEnv m) (initRo [1, 2, 3] [frameSize, 192, 32, 32]
      [(.rsp, .ptr 0 0), (.rax, .lit 8), (.rcx, .ptr 1 0)] (labels := [(maskLabel0, 2), (maskLabel1, 3)])) m :=
    match_ofMachine_ro (sregions := [frameSize, 192, 32, 32])
      (known := [(.rsp, .ptr 0 0), (.rax, .lit 8), (.rcx, .ptr 1 0)]) (labels := [(maskLabel0, 2), (maskLabel1, 3)])
      (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨by show rspOf m = rspOf m + BitVec.ofInt 64 0; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero],
        hrax,
        by
          show _ = (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec + BitVec.ofInt 64 0
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hrcx], trivial⟩
      ⟨rfl, rfl, trivial⟩ trivial trivial
  exact (hm0.withBound (hal 0 _ rfl h32) |>.withBound (hal 2 _ rfl ha0) |>.withBound (hal 3 _ rfl ha1)
    |>.withKnownBytes (m0 0 0x0605040302010007 (by decide)) |>.withKnownBytes (m0 8 0x0e0d0c0b0a09080f (by decide))
    |>.withKnownBytes (m0 16 0x1615141312111017 (by decide)) |>.withKnownBytes (m0 24 0x1e1d1c1b1a19181f (by decide))
    |>.withKnownBytes (m1 0 0x0007060504030201 (by decide)) |>.withKnownBytes (m1 8 0x080f0e0d0c0b0a09 (by decide))
    |>.withKnownBytes (m1 16 0x1017161514131211 (by decide)) |>.withKnownBytes (m1 24 0x181f1e1d1c1b1a19 (by decide))
    |>.withVReg .mm12 (vecOk_lane rfl) |>.withVReg .mm5 (vecOk_lane rfl) |>.withVReg .mm6 (vecOk_lane rfl)
    |>.withVReg .mm7 (vecOk_lane rfl) |>.withVReg .mm8 (vecOk_lane rfl) |>.withVReg .mm13 (vecOk_lane rfl)
    |>.withVReg .mm0 (vecOk_lane rfl) |>.withVReg .mm1 (vecOk_lane rfl) |>.withVReg .mm15 (vecOk_lane rfl)
    |>.withVReg .mm10 (vecOk_lane rfl))
where
  /-- A vector register's atoms are its lanes. -/
  vecOk_lane {env : Env} {r : RegMm} {x : BitVec 512} (h : env.zmms r = x) : VecOk env (mkLanes 8 (Sym.vreg r)) x := by
    intro j hj
    have hj : j < 8 := by have : 64 * j < 512 := hj; omega
    rw [vlaneAt_mkLanes]
    simp only [hj, ↓reduceIte]
    show _ = lane64 (env.zmms r) j
    rw [h]

/-- **The loop's environment is well formed**: the frame and the tables mapped, not wrapping, the frame apart from
the tables. -/
theorem lEnv_wf {m : MachineData} (hfm : Mapped m.dmem (rspOf m) frameSize) (hfw : NoWrap (rspOf m) frameSize)
    (htm : ∀ t ∈ loopTables, Mapped m.dmem (Kraken.label! t.1).toBitVec t.2.length ∧
      NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧
      Apart (rspOf m) frameSize (Kraken.label! t.1).toBitVec t.2.length) :
    (lEnv m).WFRo := by
  have T0 := htm mask0T (by simp [loopTables])
  have T1 := htm mask1T (by simp [loopTables])
  have T2 := htm _ (show (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ loopTables by
    simp [loopTables])
  rw [mask0T_label, mask0T_len] at T0
  rw [mask1T_label, mask1T_len] at T1
  have hrcl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel
  rw [hrcl] at T2
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hro hne h1 h2 => ?_⟩
  · rcases r with _ | _ | _ | _ | r <;>
      simp only [lEnv, Env.ofMachine, lRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at h
    · obtain ⟨rfl, rfl⟩ := h; exact hfw
    · obtain ⟨rfl, rfl⟩ := h; exact T2.2.1
    · obtain ⟨rfl, rfl⟩ := h; exact T0.2.1
    · obtain ⟨rfl, rfl⟩ := h; exact T1.2.1
  · rcases r with _ | _ | _ | _ | r <;>
      simp only [lEnv, Env.ofMachine, lRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at h
    · obtain ⟨rfl, rfl⟩ := h; exact hfm i hi
    · obtain ⟨rfl, rfl⟩ := h; exact T2.1 i hi
    · obtain ⟨rfl, rfl⟩ := h; exact T0.1 i hi
    · obtain ⟨rfl, rfl⟩ := h; exact T1.1 i hi
  · rcases r with _ | r
    · simp only [lEnv, Env.ofMachine, lRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rcases r' with _ | _ | _ | _ | r' <;>
        simp only [lEnv, Env.ofMachine, lRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at h2
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := h2; exact T2.2.2
      · obtain ⟨rfl, rfl⟩ := h2; exact T0.2.2
      · obtain ⟨rfl, rfl⟩ := h2; exact T1.2.2
    · rcases r with _ | _ | _ | r
      all_goals first
        | exact (hro (by show _ ∈ [1, 2, 3]; decide)).elim
        | simp only [lEnv, Env.ofMachine, lRegions, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h1

/-- **The round constants** at region 1 of `lEnv m`. -/
theorem lEnv_rc {m : MachineData}
    (hb : BytesAt m.dmem (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec ProverAsm.Statement.Keccak.rcBytes) :
    ProverAsm.Keccak.X64.RcOk 24 (lEnv m) := by
  intro i hi
  refine ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun u hu => ?_
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (rc_bytes i hi u hu)
  show m.dmem.get? ((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec + _ + _) = _
  rw [add_off, hb _ hlt, he]

/-! ## The 4-way lanes at the gather's end -/

/-- A register's lane over `lEnv m` is the walk's, given its lane in the walk's state. -/
theorem vreg_lEnv {E : Env} {S : SState} {m : MachineData} (hm : Match E S m) {r : RegMm} {j : Nat} (hj : j < 8)
    {v : Sym} (hv : ∀ n, v ≠ .lit n) (h : (vlaneAt ((S.vreg r).getD []) j == v) = true) :
    (Sym.vreg r j).eval (lEnv m) = v.eval E := by
  rw [beq_iff_eq] at h
  cases hs : S.vreg r with
  | none =>
    rw [hs] at h
    exact absurd h.symm (hv 0)
  | some ls =>
    rw [hs] at h
    show lane64 (m.zmms.get512 r) j = _
    rw [hm.vregs r ls hs j (show 64 * j < 512 by omega), Option.getD_some] at *
    rw [h]

/-- **Lane `j` at `L` over `lEnv m`** is the walk's value `v` (`locHas`), the walk's region 0 the frame from RSP − 8. -/
theorem inSym_lEnv {E : Env} {S : SState} {m : MachineData} (hm : Match E S m) {b : BitVec 64}
    (hr0 : E.regions[0]? = some (b, frameSize + 8)) (hrsp : rspOf m = b + BitVec.ofNat 64 8)
    {L : ProverAsm.Keccak.X64.Loc} {j : Nat} (hj : j < 4) {v : Sym} (hv : ∀ n, v ≠ .lit n)
    (hL : locHas S L j v = true) (hlo : ∀ o, L = .slot o → o + 32 ≤ frameSize) :
    (ProverAsm.Keccak.X64.inSym j L).eval (lEnv m) = v.eval E := by
  cases L with
  | reg r => exact vreg_lEnv hm (by omega) hv hL
  | slot o =>
    have ho := hlo o rfl
    show (lEnv m).load 0 (o + 8 * j) 8 = _
    refine ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun u hu => ?_
    have hf := List.all_eq_true.mp hL u (List.mem_range.mpr hu)
    rw [beq_iff_eq] at hf
    show m.dmem.get? (rspOf m + _ + _) = _
    rw [add_off, hrsp, add_off, hm.mem 0 b (frameSize + 8) hr0 (8 + (o + 8 * j + u)) (by omega)]
    simp only [memByte, show 8 + (o + 8 * j + u) = o + 8 + 8 * j + u by omega, hf]

omit [Host] in
/-- Every slot of `inLoc` is in the frame. -/
theorem inLoc_slot : ∀ i : Fin 25, ∀ o, inLoc[i] = .slot o → o + 32 ≤ frameSize := by
  intro i o h
  have : ∀ i : Fin 25, ∀ o ∈ (match inLoc[i] with | .slot o => [o] | .reg _ => []), o + 32 ≤ frameSize := by
    decide +kernel
  exact this i o (by rw [h]; exact List.mem_singleton_self _)

omit [Host] in
/-- A group's lane is a load, not a literal. -/
theorem grLane_ne (q j i : Nat) : ∀ n, grLane q j i ≠ .lit n := fun _ h => nomatch h

omit [Host] in
theorem grPar_ne (q j x : Nat) : ∀ n, grPar q j x ≠ .lit n := fun _ h => nomatch h

/-- **A group's lane at the cut**: word `i` of the state at frame offset `o`, from its bytes. -/
theorem grLane_eval {E : Env} {m : MachineData} {J : Job} (hb : E.base 0 = Fragment.fragBase J.m0)
    (hmem : E.mem0 = m.dmem) {q j i : Nat} (hi : i < 25) {s : LeanVM.Semantics.KeccakState}
    (hs : J.StAt m (9992 + 800 * q + 200 * j) s) :
    (grLane q j i).eval E = (s.toList.getD i 0).toBitVec := by
  show E.load 0 _ 8 = _
  refine ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun u hu => ?_
  have h := hs (8 * i + u) (by rw [lanesBytes_length]; omega)
  rw [add_off, ← List.getElem?_eq_getElem, lanesBytes_get? _ hi hu] at h
  rw [hmem, hb, add_off,
    show 10000 + 800 * q + 200 * j + 8 * i + u = (9992 + 800 * q + 200 * j + (8 * i + u)) + 8 by omega, frag_off]
  exact h

/-- **The 4-way lanes over `lEnv m`** from `M1Ok`'s lane check: lane `j` at `inLoc[i]` is group `q`'s lane. -/
theorem lanes_lEnv {E : Env} {S : SState} {m : MachineData} (hm : Match E S m) {b : BitVec 64}
    (hr0 : E.regions[0]? = some (b, frameSize + 8)) (hrsp : rspOf m = b + BitVec.ofNat 64 8) {q : Nat}
    (hL : (List.finRange 25).all (fun i => (List.range 4).all fun j => locHas S inLoc[i] j (grLane q j i)) = true)
    (i : Nat) (hi : i < 25) {j : Nat} (hj : j < 4) :
    (ProverAsm.Keccak.X64.inSym j inLoc[i]).eval (lEnv m) = (grLane q j i).eval E :=
  inSym_lEnv hm hr0 hrsp hj (grLane_ne q j i)
    (List.all_eq_true.mp (List.all_eq_true.mp hL ⟨i, hi⟩ (List.mem_finRange _)) j (List.mem_range.mpr hj))
    (inLoc_slot ⟨i, hi⟩)

/-- **The parities' lanes over `lEnv m`** from `M1Ok`'s parity check. -/
theorem pars_lEnv {E : Env} {S : SState} {m : MachineData} (hm : Match E S m) {q : Nat}
    (hP : (List.finRange 5).all (fun x => (List.range 4).all fun j =>
      vlaneAt ((S.vreg parReg[x]).getD []) j == grPar q j x) = true) (x : Nat) (hx : x < 5) {j : Nat}
    (hj : j < 4) : (Sym.vreg parReg[x] j).eval (lEnv m) = (grPar q j x).eval E :=
  vreg_lEnv hm (by omega) (grPar_ne q j x)
    (List.all_eq_true.mp (List.all_eq_true.mp hP ⟨x, hx⟩ (List.mem_finRange _)) j (List.mem_range.mpr hj))

/-- **The 4-way lanes are the group's states**: state `j` of the four is `inp (4 q + j)`. -/
theorem proj_lanesV {E : Env} {m : MachineData} {q : Nat}
    (hlane : ∀ i (hi : i < 25), ∀ j < 4, (ProverAsm.Keccak.X64.inSym j inLoc[i]).eval (lEnv m) = (grLane q j i).eval E)
    {st : Nat → LeanVM.Semantics.KeccakState}
    (hval : ∀ j < 4, ∀ i < 25, (grLane q j i).eval E = ((st j).toList.getD i 0).toBitVec) (j : Fin 4) :
    ProverAsm.Model.Keccak.proj j (ProverAsm.Keccak.X64.lanesV (lEnv m) inLoc) = st j := by
  apply Vector.ext
  intro i hi
  rw [ProverAsm.Model.Keccak.proj_getElem]
  simp only [ProverAsm.Keccak.X64.lanesV, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [hlane i hi j j.isLt, hval j j.isLt i hi]
  simp [hi]

/-- **The parities in `parReg` are the 4-way lanes' column parities.** -/
theorem parV_lEnv {E : Env} {m : MachineData} {q : Nat}
    (hlane : ∀ i (hi : i < 25), ∀ j < 4, (ProverAsm.Keccak.X64.inSym j inLoc[i]).eval (lEnv m) = (grLane q j i).eval E)
    (hpar : ∀ x (hx : x < 5), ∀ j < 4, (Sym.vreg parReg[x] j).eval (lEnv m) = (grPar q j x).eval E) :
    ProverAsm.Keccak.X64.parV (lEnv m) parReg =
      ProverAsm.Model.Keccak.parities ProverAsm.Model.Keccak.avx2Ops (ProverAsm.Keccak.X64.lanesV (lEnv m) inLoc) := by
  refine Vector.ext fun x hx => Vector.ext fun j hj => ?_
  simp only [ProverAsm.Keccak.X64.parV, ProverAsm.Model.Keccak.parities, ProverAsm.Model.Keccak.xor5,
    ProverAsm.Model.Keccak.vecOps, ProverAsm.Keccak.X64.lanesV, Vector.getElem_ofFn]
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [hpar x hx j hj, hlane x (by omega) j hj, hlane (x + 5) (by omega) j hj, hlane (x + 10) (by omega) j hj,
    hlane (x + 15) (by omega) j hj, hlane (x + 20) (by omega) j hj]
  apply UInt64.toBitVec_inj.mp
  simp only [grPar, Sym.eval, BinOp.apply, low_W64, ext_W64, UInt64.toBitVec_xor]
  ac_rfl

end

end

end ProverAsm.Layout.FillJob.Keccak
