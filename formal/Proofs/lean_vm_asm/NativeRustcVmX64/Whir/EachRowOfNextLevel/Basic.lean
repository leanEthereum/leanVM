module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Exec
public import NativeRustcVmX64.Whir.RowsMove
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVmX64.Bus.GkrCommon

/-! Model recurrence, live frame, and the inputs protected from both accumulator writes. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm.Whir (lanesBytes laneCap roundCap)
open NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

@[expose] public section

abbrev N := eachRowNextStack
abbrev fb (m : MachineData) := stackBelow m F
abbrev loc (m : MachineData) (o : Nat) := off (fb m) o
abbrev bat (m : MachineData) := rowEnv m 0
abbrev pow (m : MachineData) := rowEnv m 1
abbrev lam (m : MachineData) := rowEnv m 2
abbrev qsOf (m : MachineData) := (eachRowArgs m).1
abbrev alphasOf (m : MachineData) := (eachRowArgs m).2
abbrev count (m : MachineData) := (reg m .rdx).toNat
abbrev folded (m : MachineData) (ws : Array UInt64) := foldRow (lanesOf (reg m .rdi).toNat ws) (alphasOf m)
abbrev lambdaOf (m : MachineData) := NativeRustcVm.ewOf m.dmem (lam m)
abbrev outs (m : MachineData) (p : BitVec 64) : Prop := InRange (bat m) 24 p ∨ InRange (pow m) 24 p
abbrev FR (m0 : MachineData) (o : Nat) (d : MachineData) := EachRow.Fr m0 F N slots (outs m0) o d
abbrev envAt (m0 d : MachineData) (rest : List (BitVec 64 × Nat) := []) (ret : BitVec 64 := 0) :=
  EachRow.envE m0 d F 8 rest (fun _ ↦ 0) ret

def rowStep (m : MachineData) (acc : EW × EW) (words : Array UInt64) : EW × EW :=
  (acc.1 + acc.2 * folded m words, acc.2 * lambdaOf m)

def remaining (rows : RowsW) (m : MachineData) (j : Nat) (acc : EW × EW) : Option (EW × EW) :=
  (((qsOf m).toList.drop j).mapM rows.leaf).map (·.foldl (rowStep m) acc)

structure Locals (m0 d : MachineData) : Prop where
  index : WordAt d.dmem (loc m0 56) (UInt64.ofBitVec (reg m0 .rdi))
  alpha : WordAt d.dmem (loc m0 64) (UInt64.ofBitVec (reg m0 .r8))
  alphaLen : WordAt d.dmem (loc m0 72) (UInt64.ofBitVec (reg m0 .r9))
  queries : WordAt d.dmem (loc m0 80) (UInt64.ofBitVec (reg m0 .rsi))
  rows : WordAt d.dmem (loc m0 88) (UInt64.ofBitVec (reg m0 .rcx))

structure Fixed (m0 d : MachineData) : Prop where
  locals : Locals m0 d
  lamPtr : WordAt d.dmem (loc m0 40) (UInt64.ofBitVec (lam m0))
  endPtr : WordAt d.dmem (loc m0 48) (UInt64.ofNat (8 * count m0))

structure LoopRegs (m0 : MachineData) (j : Nat) (d : MachineData) : Prop where
  r12 : reg d .r12 = loc m0 1664
  r15 : reg d .r15 = BitVec.ofNat 64 (8 * count m0)
  rbp : reg d .rbp = bat m0
  r14 : reg d .r14 = pow m0
  r13 : reg d .r13 = BitVec.ofNat 64 (8 * j)

structure Acc (m0 d : MachineData) (acc : EW × EW) : Prop where
  batch : EWAt d.dmem (bat m0) acc.1
  power : EWAt d.dmem (pow m0) acc.2

structure Inv (rows : RowsW) (m0 : MachineData) (j : Nat) (d : MachineData) (acc : EW × EW) : Prop where
  fr : FR m0 8 d
  fixed : Fixed m0 d
  regs : LoopRegs m0 j d
  vals : Acc m0 d acc
  pos : j < (qsOf m0).size
  run : remaining rows m0 0 (0, 1) = remaining rows m0 j acc

abbrev Done (rows : RowsW) (m0 : MachineData) (st : MachineState) :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ EachRowNextPost rows m0 st.data

end

public section

variable {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 d : MachineData}

theorem qs_size : (qsOf m0).size = count m0 := by
  change (wordSlice m0 (reg m0 .rsi) (count m0)).size = _
  simp [wordSlice]

theorem remaining_succ {j : Nat} (h : j < (qsOf m0).size) (acc : EW × EW) :
    remaining rows m0 j acc = (rows.leaf (qsOf m0)[j]).bind
      (fun ws ↦ remaining rows m0 (j + 1) (rowStep m0 acc ws)) := by
  have hl : j < (qsOf m0).toList.length := by simpa using h
  unfold remaining
  rw [List.drop_eq_getElem_cons hl, List.mapM_cons, Array.getElem_toList]
  cases rows.leaf (qsOf m0)[j] <;> cases ((qsOf m0).toList.drop (j + 1)).mapM rows.leaf <;> rfl

theorem remaining_end (j : Nat) (h : (qsOf m0).size ≤ j) (acc : EW × EW) :
    remaining rows m0 j acc = some acc := by
  unfold remaining
  rw [List.drop_of_length_le (by simpa using h)]
  rfl

theorem remaining_start : remaining rows m0 0 (0, 1) =
    ((qsOf m0).mapM rows.leaf).map (fun words ↦ words.foldl (rowStep m0) (0, 1)) := by
  rw [Array.mapM_eq_mapM_toList, remaining, List.drop_zero]
  cases (qsOf m0).toList.mapM rows.leaf <;> simp

theorem remaining_tag : (remaining rows m0 0 (0, 1)).isSome = ((qsOf m0).mapM rows.leaf).isSome := by
  rw [remaining_start]; exact Option.isSome_map

theorem remaining_value {b w : EW} (h : remaining rows m0 0 (0, 1) = some (b, w))
    {words : Array (Array UInt64)} (hw : (qsOf m0).mapM rows.leaf = some words) :
    b = batchedOf (reg m0 .rdi).toNat (alphasOf m0) words (lambdaOf m0) := by
  rw [remaining_start, hw] at h
  exact (congrArg Prod.fst (Option.some.inj h)).symm

theorem lanes_bound {ws : Array UInt64} (h : ws.size ≤ maxLeafWords) (j : Nat) :
    (lanesOf j ws).size ≤ laneCap := by
  unfold lanesOf
  split
  · simpa only [Array.size_map, Array.size_reverse, show maxLeafWords = laneCap by native_decide] using h
  · simp only [extRow, Array.size_map, Array.size_range]
    change ws.size ≤ 64 at h
    change ws.size / 3 ≤ 64
    omega

theorem frame_le : F ≤ N := by native_decide

theorem slot_bounds : ∀ p ∈ slots, 2176 ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide

theorem lay [Labels] (h : EachRowNextPre a q rows m0) : EachRow.Lay m0 F 8 N :=
  ⟨h.1.1, frame_le, by native_decide, h.1.2.1.1, h.1.2.1.2⟩

/-- The projections used by all five call sites. -/
structure Ctx [Labels] (a : NativeRustcVm.Region) (q : BitVec 64) (rows : RowsW) (m0 : MachineData) : Prop where
  pre : EachRowNextPre a q rows m0
  geo : EachRow.Lay m0 F 8 N
  rin : WhirIn m0 (reg m0 .rcx) rowsBytes N
  ain : WhirIn m0 a.addr a.size N
  pin : WhirIn m0 q (8 * queryCap) N
  qin : WhirIn m0 (reg m0 .rsi) (8 * count m0) N
  alphaLen : (reg m0 .r9).toNat ≤ roundCap
  alpha : SliceOk m0 (reg m0 .r8) (reg m0 .r9) N
  clos : WhirIn m0 (stackArg m0 0) 24 N
  lin : WhirIn m0 (lam m0) 24 N
  bin : WhirIn m0 (bat m0) 24 N
  vin : WhirIn m0 (pow m0) 24 N
  apart : Apart (bat m0) 24 (pow m0) 24
  apartIns : ∀ r ∈ eachRowInputs a q m0 ++ [(lam m0, 24)], Apart (bat m0) 24 r.1 r.2 ∧ Apart (pow m0) 24 r.1 r.2

 theorem ctx [Labels] (h : EachRowNextPre a q rows m0) : Ctx a q rows m0 := by
  obtain ⟨⟨hs, args, rr, rin, ain, pin, qin, ln, alpha, clos⟩, lin, bin, vin, b0, v1, ha, hai, got⟩ := h
  exact ⟨⟨⟨hs, args, rr, rin, ain, pin, qin, ln, alpha, clos⟩, lin, bin, vin, b0, v1, ha, hai, got⟩,
    ⟨hs, frame_le, by native_decide, args.1, args.2⟩, rin, ain, pin, qin, ln, alpha, clos, lin, bin, vin, ha, hai⟩

 theorem read_frame [Labels] (c : Ctx a q rows m0) {o : Nat} (fr : FR m0 o d) (ret : BitVec 64) :
    (envAt m0 d [] ret).WF :=
  EachRow.envE_wf c.geo le_rfl fr.kept (by simp) (List.pairwise_singleton _ _)

 theorem match_body [Labels] (fr : FR m0 8 d) (ret : BitVec 64) : Match (envAt m0 d [] ret) bodyS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨fr.match_rsp, trivial⟩ trivial trivial trivial

 theorem rv [Labels] {env : Env} {S : SState} {r : Reg64} {v : Sym} (hm : Match env S d)
    (hr : S.reg r = some v) : reg d r = v.eval env := hm.regs _ _ hr

 theorem keeps_reg {S : SState} {rs : List Reg64} (h : keeps S rs = true) {r : Reg64} (hr : r ∈ rs) :
    S.reg r = some (.reg r) := of_decide_eq_true (by simpa [keeps, List.all_eq_true] using
      (List.all_eq_true.mp h r hr))

 theorem keep_reg [Labels] {m : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {rs : List Reg64} (hm : Match (envAt m0 m rest ret) S d)
    (hk : keeps S rs = true) {r : Reg64} (hr : r ∈ rs) : reg d r = reg m r := rv hm (keeps_reg hk hr)

 theorem fixedWord [Labels] {m : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {o : Nat} {w : UInt64} (hw : WordAt m.dmem (loc m0 o) w) :
    (Sym.load 0 o 8).eval (envAt m0 m rest ret) = w.toBitVec := load_ofMachine (r := 0) rfl hw

abbrev FrameKeep (m0 m d : MachineData) (lo hi : Nat) : Prop :=
  ∀ {o : Nat} {bs : List UInt8}, lo ≤ o → o + bs.length ≤ hi →
    NativeRustcVm.BytesAt m.dmem (loc m0 o) bs → NativeRustcVm.BytesAt d.dmem (loc m0 o) bs

theorem keepLocals {m d : MachineData} (hk : FrameKeep m0 m d 56 96) (hw : Locals m0 m) : Locals m0 d := by
  have k {o : Nat} {w : UInt64} (ho : 56 ≤ o) (hh : o + 8 ≤ 96)
      (hw : WordAt m.dmem (loc m0 o) w) : WordAt d.dmem (loc m0 o) w :=
    hk (bs := NativeRustcVm.wordBytes w) ho (by rwa [NativeRustcVm.length_wordBytes]) hw
  exact ⟨k (by native_decide) (by native_decide) hw.index, k (by native_decide) (by native_decide) hw.alpha,
    k (by native_decide) (by native_decide) hw.alphaLen, k (by native_decide) (by native_decide) hw.queries, k (by native_decide) (by native_decide) hw.rows⟩

theorem keepFixed {m d : MachineData} (hk : FrameKeep m0 m d 40 96) (hw : Fixed m0 m) : Fixed m0 d :=
  ⟨keepLocals (fun ho hn hb ↦ hk (by omega) hn hb) hw.locals,
    hk (bs := NativeRustcVm.wordBytes _) (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) hw.lamPtr,
    hk (bs := NativeRustcVm.wordBytes _) (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) hw.endPtr⟩

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
