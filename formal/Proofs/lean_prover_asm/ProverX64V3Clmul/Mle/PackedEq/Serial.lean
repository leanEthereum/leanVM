module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FillTab.Serial
public import ProverX64V3Clmul.Mle.FoldLadder.Contract
public import ProverX64V3Clmul.Mle.PackedEq.Proof
public import ProverX64V3Clmul.Mle.SerialRun
public import ProverX64V3Clmul.Shim.Spec

/-!
# `packed_eq` on a point of three to fifteen coordinates, on any thread (x86-64)

`packed_eq(r)` fills its `eq` table by `fill_eq_table`, which below `2^16` entries calls no runtime
function and does not dispatch (`FillTab.fill_serial_spec`). So on such a point `packed_eq` needs no
pool: `PackSerPre` asks for the runtime, the point, the result's `Vec` and `fill_eq_doubling`'s
constants, and nothing of the dispatch's shared memory that `PackedEqPre` holds. `mle_eval` calls it so,
with `min(|point|, 10)` coordinates, a pool's worker included.

`PackSerPost`: `out` holds `(W, p, W)` for `W = 2^n / 8`, the weights at `p` are `packedEq r`; memory
changed only on the stack, in `out` and where the runtime may write, and nothing is given to the runtime
(`Frame`, no gift: the block `buf` it frees was the runtime's or unmapped at the entry); `p` is
`64`-aligned, its block the only one newly live, its bytes the runtime's or unmapped at the entry.

The run (`SerialRun.Run`) is `packed_eq_spec`'s, on the same walks, cut at its calls:

- `ser_alloc`: the entry and `malloc(24 · 2^n)`, back at 14;
- `ser_fill`: `fill_eq_table` into the block, back at 24, or `handle_error`;
- `ser_memalign`: `posix_memalign(&slot, 64, 192 W)`, to the packing loop's head at 48, or `handle_error`;
- `ser_exit`: from the loop's end at 80, the `Vec`'s stores and the tail call of `free`.

`packed_serial_spec` joins them. Its stops are the two `handle_error`s, so the contract is a `SpecOrAlloc`.
-/

namespace ProverX64V3Clmul.Mle.PackedEq

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearPackedEq
open ProverAsm.Statement (allocFailureEntries AtAllocFailure)
open ProverX64V3Clmul.Shim (SpecOrAlloc)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word eAt_of_agree wordAt_of_find
  addr_ofNat_add)
open ProverX64V3Clmul.Mle.FillTab (FillSerPre Born)
open ProverX64V3Clmul.Mle.FoldLadder (Area)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_sub_of toNat_add eq_add_of_inRange apart_of_out inRange_add)
open ProverX64V3Clmul.Mle.EqTab (frame_of_rtAt rtAt_of_frame)
open ProverX64V3Clmul.Mle.SerialRun
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post free_call_off)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.Powers (apart_of_ne)

@[expose] public section

/-- **`packed_eq`'s precondition on any thread**, `3 ≤ n ≤ 15` coordinates: `64` bytes of frame, below it
`fill_eq_table`'s `240` and the `Sc` of `malloc` and `posix_memalign`. -/
structure PackSerPre [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ : RtState) (r : List E)
    (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  hS : 304 ≤ S
  hSc : 64 + Sc ≤ S
  len3 : 3 ≤ r.length
  len16 : r.length < 16
  rdx : reg m .rdx = BitVec.ofNat 64 r.length
  rAt : EsAt m.dmem (reg m .rsi) r
  rA : Area S σ m (reg m .rsi) (24 * r.length)
  out : Area S σ m (reg m .rdi) 24
  one : WordAt m.dmem (addrOf oneConst) 16 1
  oneA : Area S σ m (addrOf oneConst) 16
  s32 : WordAt m.dmem (addrOf spill32) 32 spill32Word
  s32Al : (addrOf spill32).toNat % 32 = 0
  s32A : Area S σ m (addrOf spill32) 32
  s16 : WordAt m.dmem (addrOf spill16) 16 spillWord
  s16Al : (addrOf spill16).toNat % 16 = 0
  s16A : Area S σ m (addrOf spill16) 16
  apR : Apart (reg m .rsi) (24 * r.length) (reg m .rdi) 24
  apOne : Apart (addrOf oneConst) 16 (reg m .rdi) 24
  ap32 : Apart (addrOf spill32) 32 (reg m .rdi) 24
  ap16 : Apart (addrOf spill16) 16 (reg m .rdi) 24

/-- **`packed_eq`'s postcondition on any thread.** -/
def PackSerPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (r : List E) (m m' : MachineData) :
    Prop :=
  SavedOff σ.own m m' ∧ m'.df = false ∧ ∃ (σ' : RtState) (p : BitVec 64),
    Frame rt σ σ' (fun q ↦ scratch m S q ∨ InRange (reg m .rdi) 24 q) (fun _ ↦ False) m m' ∧
    WordAt m'.dmem (reg m .rdi) 8 (2 ^ r.length / 8) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 p.toNat ∧
    WordAt m'.dmem (reg m .rdi + 16#64) 8 (2 ^ r.length / 8) ∧
    weightsAt m'.dmem p (2 ^ r.length / 8) = ProverAsm.Mle.packedEq 0 r ∧ p ≠ 0 ∧ p.toNat % 64 = 0 ∧
    σ'.live = (p, 192 * (2 ^ r.length / 8)) :: σ.live ∧
    ∀ i < 192 * (2 ^ r.length / 8), Born σ m (p + BitVec.ofNat 64 i)

/-- **`packed_eq`'s contract on any thread**, its runtime callees with `Sc` bytes of stack. -/
def PackSerSpec [Host] (rt : Runtime) (Sc : Nat) : Prop :=
  ∀ S σ r, SpecOrAlloc (Kraken.label! Field.MultilinearPackedEq.entryLabel) (PackSerPre rt S Sc σ r)
    (PackSerPost rt S σ r)

/-- The frame's base: `64` below the entry's RSP. -/
abbrev pb [Kraken.Labels] (m0 : MachineData) : BitVec 64 := stackBelow m0 64

/-- The addresses of the entry's stack and frame. -/
structure PGeo [Kraken.Labels] (S : Nat) (m0 : MachineData) : Prop where
  hS : S ≤ (rspOf m0).toNat
  hR : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  hF : 64 ≤ (rspOf m0).toNat
  fbN : (pb m0).toNat = (rspOf m0).toNat - 64
  fnw : NoWrap (pb m0) 72
  fbo : ∀ o < 72, (pb m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 64 + o
  sr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8
  s : ∀ {q : BitVec 64}, scratch m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat
  fin : ∀ {q : BitVec 64} {n : Nat}, n ≤ 72 → InRange (pb m0) n q →
    (rspOf m0).toNat - 64 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 64 + n
  fsr : ∀ {q : BitVec 64} {n : Nat}, n ≤ 72 → InRange (pb m0) n q → scratchRet m0 S q
  map : Mapped m0.dmem (pb m0) 72

/-- The frame's words that the exit reads: the pushes at `24 + 8 j` and the entry's return address. -/
def Frm [Kraken.Labels] (m0 : MachineData) (d : DataMem) : Prop :=
  (∀ j < 5, WordAt d (pb m0 + BitVec.ofNat 64 (24 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat) ∧
    ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **The run back from a call**, at directive `i`: RSP the frame's offset `8`, RBP the entry's, `out` in R14. -/
structure SerAt [Host] (k i : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (σc : RtState)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : reg st.data .rsp = pb m0 + 8#64
  rbp : reg st.data .rbp = reg m0 .rbp
  r14 : reg st.data .r14 = reg m0 .rdi
  df : st.data.df = false
  frm : Frm m0 st.data.dmem
  run : Run rt S σ m0 σc st.data

/-- The environment of a walk on the frame that reads the GOT slot of `l`. -/
def pgotEnv [Kraken.Labels] (m0 m : MachineData) (l : Label) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [(pb m0, 72), (gotAddr l, 8)] (fun _ ↦ 0) ret with roRegions := [1] }

end

public section

variable [Host] {k : Nat}

/-- **A walk to a call**, in any function `cd`, from a state with the call's return slot, reaches the callee's
entry. -/
theorem entry_of_walk {cd : List Directive} (hp : Placed cd k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run cd (jumpTable cd) [] i (init [8] [(.rsp, .ptr 0 8)]) = some [⟨[], S', .call l j⟩])
    {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st, st.pc = Kraken.label! l → R st) : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env (init [8] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  exact walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun _ h ↦ .done _ (hR _ h.2.2.1), trivial⟩

variable {rt : Runtime} {S Sc : Nat} {σ σc : RtState} {r : List E} {m0 m : MachineData}

theorem pgeo (hst : StackOk m0 S) (hS : 64 ≤ S) : PGeo S m0 := by
  have h1 := hst.1
  have h2 := hst.2.1
  have hN : (pb m0).toNat = (rspOf m0).toNat - 64 := toNat_sub_of (by omega)
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔
      (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := KeccakGkr.scratchRet_iff h1 h2
  have hfin : ∀ {q : BitVec 64} {n : Nat}, n ≤ 72 → InRange (pb m0) n q →
      (rspOf m0).toNat - 64 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 64 + n := fun {q n} hn h ↦ by
    rw [Runtime.inRange_iff (by rw [hN]; omega), hN] at h
    exact h
  have hnw : NoWrap (pb m0) 72 := by unfold NoWrap; omega
  have hfsr : ∀ {q : BitVec 64} {n : Nat}, n ≤ 72 → InRange (pb m0) n q → scratchRet m0 S q := fun hn h ↦ by
    have := hfin hn h
    exact hsr.mpr ⟨by omega, by omega⟩
  exact {
    hS := h1
    hR := h2
    hF := by omega
    fbN := hN
    fnw := hnw
    fbo := fun o ho ↦ by rw [toNat_add (by omega), hN]
    sr := hsr
    s := KeccakGkr.scratch_iff h1
    fin := hfin
    fsr := hfsr
    map := fun i hi ↦ mapped_of_scratchRet hst (hfsr (n := 72) le_rfl (inRange_add hnw hi)) }

/-- The frame's words are kept by a step that writes none of the bytes from its offset `24`. -/
theorem Frm.keep (g : PGeo S m0) {d d' : DataMem} (h : Frm m0 d)
    (hk : ∀ q : BitVec 64, (rspOf m0).toNat - 40 ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 → d'.get? q = d.get? q) :
    Frm m0 d' := by
  have hR := g.hR
  have hF := g.hF
  refine ⟨fun j hj ↦ (h.1 j hj).of_agree fun i hi ↦ ?_, fun j hj ↦ (hk _ ?_ ?_).trans (h.2 j hj)⟩
  · rw [addr_ofNat_add]
    have := g.fbo (24 + 8 * j + i) (by omega)
    exact hk _ (by omega) (by omega)
  · rw [toNat_add (by omega)]; omega
  · rw [toNat_add (by omega)]; omega

/-- The frame's words are off a block the runtime handed out. -/
theorem frame_not_born (g : PGeo S m0) (hrt : RtPre rt S σ m0) (hS : 64 ≤ S) {q : BitVec 64}
    (h1 : (rspOf m0).toNat - 40 ≤ q.toNat) (h2 : q.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S q ∧ ¬ Born σ m0 q := by
  have hq : scratchRet m0 S q := g.sr.mpr ⟨by omega, h2⟩
  exact ⟨hq, stack_not_born hrt hq⟩

/-- **The environment of a walk on the frame**, RSP its offset `8`. -/
theorem penv (g : PGeo S m0) (hk : ∀ q, scratchRet m0 S q → (m.dmem.get? q).isSome)
    (hr : reg m .rsp = pb m0 + 8#64) (ret : BitVec 64) :
    (Env.ofMachine m [(pb m0, 72)] (fun _ ↦ 0) ret).WFRo ∧
      Match (Env.ofMachine m [(pb m0, 72)] (fun _ ↦ 0) ret) allocS m := by
  refine ⟨Env.wf_of_ro ⟨⟨fun i hi ↦ hk _ (g.fsr le_rfl (inRange_add g.fnw hi)), g.fnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ ?_, ?_⟩
  · have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  · exact match_ofMachine (m := m) (regions := [(pb m0, 72)]) (vars := fun _ ↦ 0)
      (ret := ret) (sregions := [72]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg m .rsp = pb m0 + BitVec.ofInt 64 8; rw [hr]; rfl, trivial⟩ trivial trivial trivial

/-- **A walk on the frame that reads the GOT slot of `l`**, RSP the frame's offset `o`. -/
theorem penv_got (g : PGeo S m0) (hrt : RtPre rt S σ m0) (C : Run rt S σ m0 σc m) {o : Int}
    (hr : reg m .rsp = pb m0 + BitVec.ofInt 64 o) (ret : BitVec 64) {l s : Label} (hl : l ∈ runtimeSyms)
    (hs : s = gotLabel l) :
    (pgotEnv m0 m l ret).WFRo ∧ Match (pgotEnv m0 m l ret)
      ((initRo [1] [72, 8] [(.rsp, .ptr 0 o)] (aliases := [(.label s, 1, 0)])).withKnownBytes 1 0 8 (.label l)) m := by
  subst hs
  obtain ⟨hGw, hGnw, -⟩ := C.2.2.2.2.2.1.1 l hl
  have hGoff : ∀ i < 8, ¬ scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) := hrt.2.2.2.2.2 l hl
  refine ⟨?_, ?_⟩
  · refine Env.wf_of_ro ⟨⟨fun i hi ↦ Run.stack_kept C hrt _ (g.fsr le_rfl (inRange_add g.fnw hi)), g.fnw⟩,
      ⟨hGw.1, hGnw⟩, trivial⟩
      fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [pgotEnv, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [pgotEnv, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [pgotEnv, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact apart_of_out (by omega) (by omega) g.fnw fun j hj hin ↦ hGoff j hj (g.fsr le_rfl hin)
  · have h0 := match_ofMachine_ro (m := m) (regions := [(pb m0, 72), (gotAddr l, 8)])
      (vars := fun _ ↦ 0) (ret := ret) (ro := [1])
      (sregions := [72, 8]) (known := [(.rsp, .ptr 0 o)]) (labels := []) (bounds := [])
      (aliases := [(.label (gotLabel l), 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨hr, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l) fun i hi ↦ ?_
    show m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add, hGw.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]

/-- **A failed allocation**, from a state of the frame with RSP its offset `8`: `handle_error`'s entry. -/
theorem ser_err (hp : Placed code k) (g : PGeo S m0) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩]) (hl : l ∈ allocFailureEntries)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hrsp : reg st.data .rsp = pb m0 + 8#64)
    (hk : ∀ q, scratchRet m0 S q → (st.data.dmem.get? q).isSome) {R : MachineState → Prop}
    (hR : ∀ st, AtAllocFailure st → R st) :
    Eventually (step1 Host.exe) R st := by
  refine entry_of_walk hp hw hpc ?_ ?_ fun st h ↦ hR st ⟨l, hl, h⟩ <;> rw [hrsp, BitVec.add_sub_cancel]
  · exact fun t ht ↦ hk _ (g.fsr (n := 72) le_rfl (inRange_add g.fnw (by omega)))
  · exact FillDbl.noWrap_mono g.fnw (by omega)

omit [Host] in
/-- `2^n` for `3 ≤ n ≤ 15`: `W = 2^n / 8` blocks of weights. -/
theorem ser_pow {n : Nat} (h3 : 3 ≤ n) (h16 : n < 16) :
    2 ^ n = 8 * (2 ^ n / 8) ∧ 0 < 2 ^ n / 8 ∧ 2 ^ n ≤ 2 ^ 15 := by
  have h8 : 8 ∣ 2 ^ n := by have := pow_dvd_pow 2 h3; simpa using this
  have := Nat.two_pow_pos n
  exact ⟨by omega, by omega, Nat.pow_le_pow_right (by decide) (by omega)⟩

omit [Host] in
theorem calleeSaved_ser : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide

/-- **The entry and `malloc`**: back at 14 with `|r|` in R12, `r` in R13; RAX null, or a block of `24 · 2^n`
bytes, the only one newly live. -/
theorem ser_alloc (hp : Placed code k) (hmal : MallocSpec rt Sc) (hpre : PackSerPre rt S Sc σ r m0)
    {R : MachineState → Prop}
    (cont : ∀ σ1 st, SerAt k 14 rt S σ m0 σ1 st → reg st.data .r12 = BitVec.ofNat 64 r.length →
      reg st.data .r13 = reg m0 .rsi →
      (reg st.data .rax = 0 ∨ σ1.live = (reg st.data .rax, 24 * 2 ^ r.length) :: σ.live ∧
        ∀ i < 24 * 2 ^ r.length, Born σ m0 (reg st.data .rax + BitVec.ofNat 64 i)) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS := hpre.hS
  have hSc := hpre.hSc
  have hrt := hpre.rt
  have g := pgeo hrt.1 (by omega)
  have hRS := g.hS
  have hR8 := g.hR
  have hR64 := g.hF
  have hfbN := g.fbN
  obtain ⟨-, -, hpow⟩ := ser_pow hpre.len3 hpre.len16
  have hpos := Nat.two_pow_pos r.length
  have hn16 := hpre.len16
  have C0 : Run rt S σ m0 σ m0 := run_refl hrt
  let env0 : Env := pgotEnv m0 m0 "malloc" (Host.addrOf (k + 14)).toBitVec
  obtain ⟨hwf0, hm0⟩ : env0.WFRo ∧ Match env0 entryS m0 := penv_got g hrt C0 (o := 64) (by
    rw [show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl]
    exact (BitVec.sub_add_cancel _ _).symm) _ (by simp [runtimeSyms]) rfl
  refine walk_then hp wEntry hwf0 (by simp [AllOf, Stop.RetOk, env0, pgotEnv]) rfl hm0
    ⟨fun st1 h ↦ ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := h
  obtain ⟨hmem1, hsp1, hdi1, h121, h131, h141, hkeep1⟩ := entryMalloc
  set m1 := st1.data with hm1def
  have hrsp1 : rspOf m1 = pb m0 := (hm1.regs _ _ hsp1).trans (BitVec.add_zero _)
  have hrdi1 : (reg m1 .rdi).toNat = 24 * 2 ^ r.length := by
    rw [show reg m1 .rdi = BitVec.ofNat 64 (24 * 2 ^ r.length) from by
      refine (hm1.regs _ _ hdi1).trans ?_
      simp only [sizeS, Sym.eval]
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (reg m0 .rdx) = _
      rw [hpre.rdx]
      exact FillDbl.shl_ofNat (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have s01 : SameOutside m0.dmem m1.dmem (InRange (pb m0) 64) := fun p hp ↦
    hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hmem1] at hw
      obtain ⟨hr, hwn⟩ := entryWrites_in w hw
      rw [hr] at hb
      simp only [env0, pgotEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by omega)]
      omega)
  have C1 : Run rt S σ m0 σ m1 := Run.walk C0 hrt (hm1.kept_ro hwf0) s01 fun q hq ↦ by
    have := g.fin (n := 64) (by omega) hq
    exact g.s.mpr ⟨by omega, by omega⟩
  have hfrm1 : Frm m0 m1.dmem := by
    refine ⟨fun j hj ↦ wordAt_of_find (q := 0) (v := .reg (pushedAt j)) hm1 rfl (by omega) fun t ht ↦ by
      rw [hmem1]; exact entryWrites_pushed j hj t ht, fun j hj ↦ s01 _ fun h ↦ ?_⟩
    have := g.fin (n := 64) (by omega) h
    rw [toNat_add (by omega)] at this
    omega
  refine call_leaf hpc1 (hmal σ) ⟨Run.rtPre C1 hrt (d := 64) hrsp1 (by omega), by rw [hrdi1]; omega,
    hm1.df.trans hpre.df⟩ fun st2 hpc2 hrsp2 hpost2 ↦ ?_
  obtain ⟨⟨σ1, hal⟩, hdf2⟩ := hpost2
  set m2 := st2.data with hm2def
  have F12 : Frame rt σ σ1 (scratch m1 Sc) (fun _ ↦ False) m1 m2 := Frame.of_post hal.1
  have hsc1 : ∀ q, scratch m1 Sc q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 64 :=
    fun q hq ↦ by
      rw [KeccakGkr.scratch_iff (by rw [hrsp1, hfbN]; omega), hrsp1, hfbN] at hq
      omega
  have C2 : Run rt S σ m0 σ1 m2 := Run.step C1 F12 (fun q hq ↦ .inl (g.s.mpr (by have := hsc1 q hq; omega)))
    fun _ h ↦ h.elim
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m2 q = reg m1 q :=
    fun q hq ↦ hal.1.1.1 q (calleeSaved_ser q hq)
  refine cont σ1 st2 {
    pc := hpc2
    rsp := by show rspOf m2 = _; rw [hrsp2, hrsp1]
    rbp := (hreg .rbp (by simp)).trans (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 (by simp))
    r14 := (hreg .r14 (by simp)).trans (hm1.regs _ _ h141)
    df := hdf2
    frm := Frm.keep g hfrm1 fun q h1 h2 ↦ by
      obtain ⟨hq, -⟩ := frame_not_born g hrt (by omega) h1 h2
      exact KeccakGkr.Frame.get_eq F12 (Run.stack_own C1 hrt hq) (fun hs ↦ by have := hsc1 q hs; omega) id
        (Run.stack_kept C1 hrt _ hq)
    run := C2 } ((hreg .r12 (by simp)).trans ((hm1.regs _ _ h121).trans hpre.rdx))
    ((hreg .r13 (by simp)).trans (hm1.regs _ _ h131)) ?_
  have hal2 := hal.2.1
  rw [hrdi1] at hal2
  by_cases h0 : reg m2 .rax = 0
  · exact .inl h0
  · obtain ⟨-, hh, -, hl⟩ := hal2.resolve_left fun h ↦ h0 h.1
    refine .inr ⟨hl, fun i hi ↦ Run.born C1 ?_⟩
    rcases (hh.2.2 i hi).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim

/-- **`fill_eq_table` into the block**: from 14, back at 24 with the `eq` table of `r` at `buf`, or
`handle_error` on a null block. -/
theorem ser_fill (hp : Placed code k) {kt kf : Nat} (hpT : Placed Field.MultilinearFillEqTable.code kt)
    (hpF : Placed Field.MultilinearFillEqDoubling.code kf) (hpre : PackSerPre rt S Sc σ r m0)
    {σ1 : RtState} {st : MachineState} (H : SerAt k 14 rt S σ m0 σ1 st)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 r.length) (hr13 : reg st.data .r13 = reg m0 .rsi)
    (hblk : reg st.data .rax = 0 ∨ σ1.live = (reg st.data .rax, 24 * 2 ^ r.length) :: σ.live ∧
      ∀ i < 24 * 2 ^ r.length, Born σ m0 (reg st.data .rax + BitVec.ofNat 64 i))
    {R : MachineState → Prop} (hR : ∀ st, AtAllocFailure st → R st)
    (cont : ∀ buf st', SerAt k 24 rt S σ m0 σ1 st' → reg st'.data .rbx = buf →
      reg st'.data .r15 = BitVec.ofNat 64 (2 ^ r.length) → σ1.live = (buf, 24 * 2 ^ r.length) :: σ.live →
      (∀ i < 24 * 2 ^ r.length, Born σ m0 (buf + BitVec.ofNat 64 i)) →
      (∀ i < 2 ^ r.length, EAt st'.data.dmem (buf + BitVec.ofNat 64 (24 * i)) (ProverAsm.Mle.eqWeight r i)) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS := hpre.hS
  have hrt := hpre.rt
  have g := pgeo hrt.1 (by omega)
  have hRS := g.hS
  have hR64 := g.hF
  have hfbN := g.fbN
  obtain ⟨-, -, hpow⟩ := ser_pow hpre.len3 hpre.len16
  have hpos := Nat.two_pow_pos r.length
  have hn16 := hpre.len16
  set m2 := st.data with hm2def
  let env2 : Env := Env.ofMachine m2 [(pb m0, 72)] (fun _ ↦ 0) (Host.addrOf (k + 24)).toBitVec
  obtain ⟨hwf2, hm2⟩ : env2.WFRo ∧ Match env2 allocS m2 := penv g (Run.stack_kept H.run hrt) H.rsp _
  refine walk_then hp wAlloc hwf2 (by simp [AllOf, Stop.RetOk, env2]) H.pc hm2
    ⟨fun st3 h ↦ ?_, fun st3 h ↦ ?_, trivial⟩
  · -- `malloc` failed: `handle_error`.
    obtain ⟨hm3, -, hpc3⟩ := h
    exact ser_err hp g wErr (by simp [allocFailureEntries]) hpc3 (hm3.regs _ _ allocErr)
      (fun q hq ↦ hm3.kept_ro hwf2 q (Run.stack_kept H.run hrt q hq)) hR
  obtain ⟨hm3, hc3, hpc3⟩ := h
  obtain ⟨hmem3, hsp3, hdi3, hsi3, hdx3, hcx3, hbx3, h153, hkeep3⟩ := allocFill
  set m3 := st3.data with hm3def
  set buf := reg m2 .rax with hbufdef
  have hbuf0 : buf ≠ 0 := by
    simp only [CondsOk, AllOf, and_true] at hc3
    change (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 = false
      at hc3
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc3
    exact hc3
  obtain ⟨hlive, hborn⟩ := hblk.resolve_left hbuf0
  have hN : 0 < 24 * 2 ^ r.length := by omega
  have s23 : SameOutside m2.dmem m3.dmem (InRange (pb m0) 8) := fun p hp ↦
    hm3.get?_mem0_ro hwf2 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hmem3, List.mem_singleton] at hw
      subst hw
      simp only [env2, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have C3 : Run rt S σ m0 σ1 m3 := Run.walk H.run hrt (hm3.kept_ro hwf2) s23 fun q hq ↦ by
    have := g.fin (n := 8) (by omega) hq
    exact g.s.mpr ⟨by omega, by omega⟩
  have hrsp3 : rspOf m3 = pb m0 := (hm3.regs _ _ hsp3).trans (BitVec.add_zero _)
  obtain ⟨hbM, hbN, -⟩ := C3.2.2.1.2.2 (buf, 24 * 2 ^ r.length) (by rw [hlive]; exact List.mem_cons_self)
  have hrt3 : RtPre rt FillTab.levelBytes σ1 m3 :=
    Run.rtPre C3 hrt (d := 64) hrsp3 (by unfold FillTab.levelBytes; omega)
  have hstk3 : ∀ q, scratchRet m3 FillTab.levelBytes q → scratchRet m0 S q := fun q hq ↦ by
    rw [KeccakGkr.scratchRet_iff hrt3.1.1 hrt3.1.2.1, hrsp3, hfbN] at hq
    unfold FillTab.levelBytes at hq
    exact g.sr.mpr ⟨by omega, by omega⟩
  have hnO := hpre.out.2.1
  have off3 : ∀ {a : BitVec 64} {n : Nat}, Area S σ m0 a n → FillTab.OffSer m3 a n :=
    fun ha i hi hs ↦ area_off ha hrt.1 i hi (hstk3 _ hs)
  have ap : ∀ {a : BitVec 64} {n : Nat}, 0 < n → Area S σ m0 a n → Apart buf (24 * 2 ^ r.length) a n :=
    fun hn ha ↦ (apart_born hn hN ha.2.1 (fun i hi ↦ area_not_born ha hi) hborn).symm
  have ag : ∀ {a : BitVec 64} {n : Nat}, Area S σ m0 a n → Apart a n (reg m0 .rdi) 24 → ∀ i < n,
      m3.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun ha hap ↦ Run.agree C3 hrt hnO ha hap
  have hshl : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m2 .r12) = BitVec.ofNat 64 (2 ^ r.length) := by
    rw [hr12, FillDbl.shl_ofNat (by omega) (by omega), Nat.one_mul]
  have hrdi3 : reg m3 .rdi = reg m0 .rsi := (hm3.regs _ _ hdi3).trans hr13
  have hrdx3 : reg m3 .rdx = buf := hm3.regs _ _ hdx3
  have hgot3 := C3.2.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])
  have hFP : FillSerPre r m3 := {
    len16 := hn16
    rAt := fun i hi ↦ by
      rw [hrdi3]
      exact eAt_of_agree (hpre.rAt i hi) fun t ht ↦ by
        rw [addr_ofNat_add]
        exact ag hpre.rA hpre.apR _ (by omega)
    rsi := (hm3.regs _ _ hsi3).trans hr12
    nwR := by rw [hrdi3]; exact hpre.rA.2.1
    rcx := (hm3.regs _ _ hcx3).trans hshl
    out := by rw [hrdx3]; exact hbM
    nwO := by rw [hrdx3]; exact hbN
    one := hpre.one.of_agree (ag hpre.oneA hpre.apOne)
    nwOne := hpre.oneA.2.1
    s32 := hpre.s32.of_agree (ag hpre.s32A hpre.ap32)
    s32A := hpre.s32Al
    nwS32 := hpre.s32A.2.1
    s16 := hpre.s16.of_agree (ag hpre.s16A hpre.ap16)
    s16A := hpre.s16Al
    nwS16 := hpre.s16A.2.1
    got := hgot3.1
    nwGot := hgot3.2.1
    stack := hrt3.1
    offO := by rw [hrdx3]; exact fun i hi hs ↦ stack_not_born hrt (hstk3 _ hs) (hborn i hi)
    offR := by rw [hrdi3]; exact off3 hpre.rA
    offOne := off3 hpre.oneA
    offS32 := off3 hpre.s32A
    offS16 := off3 hpre.s16A
    offGot := fun i hi hs ↦ hrt.2.2.2.2.2 "malloc" (by simp [runtimeSyms]) i hi (hstk3 _ hs)
    apOR := fun hl ↦ by rw [hrdx3, hrdi3]; exact ap (by omega) hpre.rA
    apOOne := by rw [hrdx3]; exact ap (by decide) hpre.oneA
    apOS32 := by rw [hrdx3]; exact ap (by decide) hpre.s32A
    apOS16 := by rw [hrdx3]; exact ap (by decide) hpre.s16A }
  refine call_leaf hpc3 (FillTab.fill_serial_spec hpT hpF r) hFP fun st4 hpc4 hrsp4 hpost4 ↦ ?_
  obtain ⟨hvals4, s34, hsv34, hdf34⟩ := hpost4
  rw [hrdx3] at hvals4 s34
  set m4 := st4.data with hm4def
  have hsc3 : ∀ q, scratch m3 FillTab.levelBytes q →
      (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 64 := fun q hq ↦ by
    rw [KeccakGkr.scratch_iff hrt3.1.1, hrsp3, hfbN] at hq
    unfold FillTab.levelBytes at hq
    omega
  have hbL : (buf, 24 * 2 ^ r.length) ∈ σ1.live := by rw [hlive]; exact List.mem_cons_self
  have F34 : Frame rt σ1 σ1 (fun q ↦ scratch m3 FillTab.levelBytes q ∨ InRange buf (24 * 2 ^ r.length) q)
      (fun _ ↦ False) m3 m4 := by
    refine frame_of_rtAt (rtAt_of_frame C3) hsv34.2 s34 (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · rcases hq with hq | hq
      · have := hsc3 q hq
        exact Run.stack_own C3 hrt (g.sr.mpr ⟨by omega, by omega⟩)
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact C3.2.2.1.1 _ hbL j hj
    · rcases hq with hq | hq
      · have := hsc3 _ hq
        exact hrt.2.2.2.2.2 l hl i hi (g.sr.mpr ⟨by omega, by omega⟩)
      · exact C3.2.2.2.2.2.1.2.1 _ hbL l hl i hi hq
  have C4 : Run rt S σ m0 σ1 m4 := Run.step C3 F34 (fun q hq ↦ by
      rcases hq with hq | hq
      · have := hsc3 q hq
        exact .inl (g.s.mpr ⟨by omega, by omega⟩)
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact .inr (.inr (hborn j hj))) fun _ h ↦ h.elim
  have hreg34 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m4 q = reg m3 q :=
    fun q hq ↦ hsv34.1 q (calleeSaved_ser q hq)
  have hkeep23 : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14], reg m3 q = reg m2 q := fun q hq ↦
    reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 hq
  refine cont buf st4 {
    pc := hpc4
    rsp := by show rspOf m4 = _; rw [hrsp4, hrsp3]
    rbp := (hreg34 .rbp (by simp)).trans ((hkeep23 .rbp (by simp)).trans H.rbp)
    r14 := (hreg34 .r14 (by simp)).trans ((hkeep23 .r14 (by simp)).trans H.r14)
    df := hdf34.trans (hm3.df.trans H.df)
    frm := Frm.keep g H.frm fun q h1 h2 ↦ by
      obtain ⟨-, hnb⟩ := frame_not_born g hrt (by omega) h1 h2
      rw [s34 q fun hw ↦ ?_]
      · exact s23 q fun h ↦ by have := g.fin (n := 8) (by omega) h; omega
      rcases hw with hw | hw
      · have := hsc3 q hw
        omega
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hw
        exact hnb (hborn j hj)
    run := C4 } ((hreg34 .rbx (by simp)).trans (hm3.regs _ _ hbx3))
    ((hreg34 .r15 (by simp)).trans ((hm3.regs _ _ h153).trans hshl)) hlive hborn hvals4

/-- **`posix_memalign`**: from 24, to the packing loop's head at 48 with no block packed, or `handle_error`. -/
theorem ser_memalign (hp : Placed code k) (hpm : PosixMemalignSpec rt Sc) (hpre : PackSerPre rt S Sc σ r m0)
    {σ1 : RtState} {buf : BitVec 64} {st : MachineState} (H : SerAt k 24 rt S σ m0 σ1 st)
    (hrbx : reg st.data .rbx = buf) (hr15 : reg st.data .r15 = BitVec.ofNat 64 (2 ^ r.length))
    (hlive : σ1.live = (buf, 24 * 2 ^ r.length) :: σ.live)
    (hborn : ∀ i < 24 * 2 ^ r.length, Born σ m0 (buf + BitVec.ofNat 64 i))
    (hvals : ∀ i < 2 ^ r.length, EAt st.data.dmem (buf + BitVec.ofNat 64 (24 * i)) (ProverAsm.Mle.eqWeight r i))
    {R : MachineState → Prop} (hR : ∀ st, AtAllocFailure st → R st)
    (cont : ∀ σ3 p st', SerAt k 48 rt S σ m0 σ3 st' → LoopOk buf p (2 ^ r.length / 8) r st'.data →
      LoopAt buf p (reg m0 .rdi) (pb m0) (reg m0 .rbp) (2 ^ r.length / 8) r st'.data 0 st'.data → p ≠ 0 →
      σ3.live = (p, 192 * (2 ^ r.length / 8)) :: (buf, 24 * 2 ^ r.length) :: σ.live →
      (∀ i < 192 * (2 ^ r.length / 8), Born σ m0 (p + BitVec.ofNat 64 i)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS := hpre.hS
  have hSc := hpre.hSc
  have hrt := hpre.rt
  have g := pgeo hrt.1 (by omega)
  have hRS := g.hS
  have hR8 := g.hR
  have hR64 := g.hF
  have hfbN := g.fbN
  obtain ⟨hlen, hWpos, hpow⟩ := ser_pow hpre.len3 hpre.len16
  set Wn := 2 ^ r.length / 8 with hWn
  have hWnat : (BitVec.ofNat 64 Wn).toNat = Wn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hN8 : 24 * 2 ^ r.length = 192 * Wn := by omega
  set m4 := st.data with hm4def
  let env4 : Env := pgotEnv m0 m4 "posix_memalign" (Host.addrOf (k + 34)).toBitVec
  obtain ⟨hwf4, hm4⟩ : env4.WFRo ∧ Match env4 fillS m4 := penv_got g hrt H.run (o := 8) (by
    rw [H.rsp]; rfl) _ (by simp [runtimeSyms]) rfl
  have hWS : wS.eval env4 = BitVec.ofNat 64 Wn := by
    show BinOp.apply .shr .W64 (reg m4 .r15) (BitVec.ofNat 64 3) = _
    rw [hr15, shr3_ofNat (by omega), hWn]
  refine walk_then hp wFill hwf4 (by simp [AllOf, Stop.RetOk, env4, pgotEnv]) H.pc hm4
    ⟨fun st5 h ↦ ?_, fun st5 h ↦ ?_, trivial⟩
  · -- `W = 0`: never, with three coordinates.
    obtain ⟨-, hc5, -⟩ := h
    have hc : (SBool.cmp .eq .W64 wS (.lit 0)).eval env4 = true := hc5.1
    simp only [SBool.eval, CmpOp.apply, low_W64, hWS, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    rw [hWnat] at this
    simp only [Sym.eval, BitVec.toNat_ofNat] at this
    omega
  obtain ⟨hm5, -, hpc5⟩ := h
  obtain ⟨hmem5, hsp5, hdi5, hsi5, hdx5, hr125, hr155, hkeep5⟩ := fillCall
  set m5 := st5.data with hm5def
  have hk5 : ∀ q ∈ [Reg64.rbx, .rbp, .r14], reg m5 q = reg m4 q := fun q hq ↦
    reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hkeep5 hq
  have hBytes : bytesS.eval env4 = BitVec.ofNat 64 (192 * Wn) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (wS.eval env4) (BitVec.ofNat 64 6))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (wS.eval env4) (BitVec.ofNat 64 6))
        (BitVec.ofNat 64 2)) = _
    rw [hWS, FillDbl.shl_ofNat (by omega) (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    ring
  have hrdx5 : (reg m5 .rdx).toNat = 192 * Wn := by
    rw [show reg m5 .rdx = bytesS.eval env4 from hm5.regs _ _ hdx5, hBytes, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 192 * Wn < 2 ^ 64 by omega)]
  have hrsi5 : (reg m5 .rsi).toNat = 64 := by
    rw [show reg m5 .rsi = (Sym.lit 64).eval env4 from hm5.regs _ _ hsi5]; rfl
  set slot := pb m0 + BitVec.ofNat 64 16 with hslot
  have hrdi5 : reg m5 .rdi = slot := hm5.regs _ _ hdi5
  have hslotN : slot.toNat = (rspOf m0).toNat - 48 := by
    have h16 := g.fbo 16 (by omega)
    have hF := g.hF
    rw [hslot, h16]
    omega
  have hslotF : ∀ q, InRange slot 8 q → (rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 40 :=
    fun q hq ↦ by
      rw [Runtime.inRange_iff (by omega)] at hq
      omega
  have s45 : SameOutside m4.dmem m5.dmem (InRange (pb m0) 24) := fun q hq ↦
    hm5.get?_mem0_ro hwf4 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmem5] at hw
      obtain ⟨hr, hoff, hwn⟩ := fillWrites_in w hw
      rw [hr] at hb
      simp only [env4, pgotEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by omega)]
      omega)
  have C5 : Run rt S σ m0 σ1 m5 := Run.walk H.run hrt (hm5.kept_ro hwf4) s45 fun q hq ↦ by
    have := g.fin (n := 24) (by omega) hq
    exact g.s.mpr ⟨by omega, by omega⟩
  have hrsp5 : rspOf m5 = pb m0 := (hm5.regs _ _ hsp5).trans (BitVec.add_zero _)
  have hslotS : ∀ q, InRange slot 8 q → scratchRet m0 S q := fun q hq ↦ by
    have := hslotF q hq
    exact g.sr.mpr ⟨by omega, by omega⟩
  have hslotNW : NoWrap slot 8 := by unfold NoWrap; omega
  refine call_leaf hpc5 (hpm σ1) ⟨⟨Run.rtPre C5 hrt (d := 64) hrsp5 (by omega),
    ⟨6, by omega, by rw [hrsi5]⟩, ?_, by rw [hrdi5]; exact hslotNW, ?_, ?_,
    by rw [hrdx5]; omega⟩, hm5.df.trans H.df⟩ fun st6 hpc6 hrsp6 hpost6 ↦ ?_
  · rw [hrdi5]
    exact fun i hi ↦ Run.stack_kept C5 hrt _ (hslotS _ (inRange_add hslotNW hi))
  · rw [hrdi5]
    intro i hi
    have hq := inRange_add hslotNW hi
    refine ⟨Run.stack_own C5 hrt (hslotS _ hq), fun hs ↦ ?_⟩
    have := hslotF _ hq
    rw [KeccakGkr.scratchRet_iff (by rw [hrsp5, hfbN]; omega) (by rw [hrsp5, hfbN]; omega), hrsp5, hfbN] at hs
    omega
  · rw [hrdi5]
    exact fun l hl i hi hin ↦ hrt.2.2.2.2.2 l hl i hi (hslotS _ hin)
  obtain ⟨⟨σ3, hpost⟩, hdf6⟩ := hpost6
  set m6 := st6.data with hm6def
  rw [hrdi5, hrdx5, hrsi5] at hpost
  have k56 : KeptOff σ1.own m5.dmem m6.dmem := by
    rcases hpost with ⟨⟨-, q, hrt, -⟩ | ⟨-, hrt, -⟩, -⟩ <;> exact hrt.keepOff
  have hrsp6 : reg m6 .rsp = pb m0 + 8#64 := by show rspOf m6 = _; rw [hrsp6, hrsp5]
  have k06 : ∀ q, scratchRet m0 S q → (m6.dmem.get? q).isSome := fun q hq ↦
    k56 _ (Run.stack_own C5 hrt hq) (Run.stack_kept C5 hrt q hq)
  let env6 : Env := Env.ofMachine m6 [(pb m0, 72)] (fun _ ↦ 0) 0
  obtain ⟨hwf6, hm6⟩ : env6.WFRo ∧ Match env6 allocS m6 := penv g k06 hrsp6 _
  refine walk_then hp wPost hwf6 (by simp [AllOf, Stop.RetOk]) hpc6 hm6
    ⟨fun st h ↦ ser_err hp g wErr2 (by simp [allocFailureEntries]) h.2.2 (h.1.regs _ _ postErr.1)
        (fun q hq ↦ h.1.kept_ro hwf6 q (k06 q hq)) hR,
      fun st h ↦ ser_err hp g wErr2 (by simp [allocFailureEntries]) h.2.2 (h.1.regs _ _ postErr.2)
        (fun q hq ↦ h.1.kept_ro hwf6 q (k06 q hq)) hR,
      fun st7 h ↦ ?_, trivial⟩
  -- `p` nonzero: the loop's head.
  obtain ⟨hm7, hc7, hpc7⟩ := h
  obtain ⟨hmem7, hsp7, hax7, hcx7, hkeep7⟩ := postLoop
  set m7 := st7.data with hm7def
  have hcq := hc7.1
  have hceax := hc7.2.1
  have heax : (reg m6 .rax).setWidth 32 = 0 := by
    simp only [SBool.eval, Bool.not_eq_false', CmpOp.apply, BinOp.apply, Sym.eval, low, ext,
      Width.bits, BitVec.and_self, beq_iff_eq] at hceax
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at hceax
    exact hceax.trans (by decide)
  rcases hpost with ⟨⟨-, p, hrt3, hng3, hwq, hhq, hal3, hlive3⟩ | ⟨hne, -⟩, -⟩
  swap
  · exact absurd heax hne
  rw [hlive] at hlive3
  have hl6 : env6.load 0 16 8 = p := by
    rw [load_of_wordAt' (show WordAt env6.mem0 (env6.base 0 + BitVec.ofNat 64 16) 8 p.toNat from hwq),
      ofNat_toNat_eq]
  have hp0 : p ≠ 0 := by
    intro h
    have := hcq
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hl6, h,
      BitVec.and_self] at this
    revert this
    decide
  have hd7 : m7.dmem = m6.dmem := hm7.dmem_eq_ro hwf6 hmem7
  have hk7 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg m7 q = reg m6 q := fun q hq ↦
    reg_of_keepsAll (fun r v h ↦ hm7.regs r v h) hkeep7 hq
  have hreg56 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m6 q = reg m5 q :=
    fun q hq ↦ hrt3.1.1 q (calleeSaved_ser q hq)
  have F56 : Frame rt σ1 σ3 (fun q ↦ scratch m5 Sc q ∨ InRange slot 8 q) (fun _ ↦ False) m5 m6 :=
    Frame.of_noGift hrt3 hng3
  have hsc5 : ∀ q, scratch m5 Sc q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 64 :=
    fun q hq ↦ by
      rw [KeccakGkr.scratch_iff (by rw [hrsp5, hfbN]; omega), hrsp5, hfbN] at hq
      omega
  have hW56 : ∀ q, scratch m5 Sc q ∨ InRange slot 8 q → scratch m0 S q := fun q hq ↦ by
    rcases hq with hq | hq
    · have := hsc5 q hq
      exact g.s.mpr ⟨by omega, by omega⟩
    · have := hslotF q hq
      exact g.s.mpr ⟨by omega, by omega⟩
  have C6 : Run rt S σ m0 σ3 m6 := Run.step C5 F56 (fun q hq ↦ .inl (hW56 q hq)) fun _ h ↦ h.elim
  have C7 : Run rt S σ m0 σ3 m7 := KeccakGkr.Frame.congr C6 hd7
  have hpborn : ∀ i < 192 * Wn, Born σ m0 (p + BitVec.ofNat 64 i) := fun i hi ↦ Run.born C5 (by
    rcases (hhq.2.2 i hi).1 with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim)
  have hbL1 : (buf, 24 * 2 ^ r.length) ∈ σ1.live := by rw [hlive]; exact List.mem_cons_self
  have hbL3 : (buf, 24 * 2 ^ r.length) ∈ σ3.live := by
    rw [hlive3]; exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨hbM, hbN, -⟩ := C7.2.2.1.2.2 _ hbL3
  -- `buf` at `m7`, as `fill_eq_table` left it.
  have hbuf7 : ∀ i < 24 * 2 ^ r.length,
      m7.dmem.get? (buf + BitVec.ofNat 64 i) = m4.dmem.get? (buf + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hns : ¬ scratchRet m0 S (buf + BitVec.ofNat 64 i) := fun hs ↦ stack_not_born hrt hs (hborn i hi)
    have hbm5 : (m5.dmem.get? (buf + BitVec.ofNat 64 i)).isSome := (C5.2.2.1.2.2 _ hbL1).1 i hi
    rw [hd7, KeccakGkr.Frame.get_eq F56 (C5.2.2.1.1 _ hbL1 i hi)
      (fun hw ↦ hns (FillTab.scratchRet_of_scratch (hW56 _ hw))) id hbm5]
    exact s45 _ fun h ↦ hns (g.fsr (by omega) h)
  have hpairs : (σ3.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := C7.2.2.1.2.1
  rw [hlive3] at hpairs
  have hpb : Apart p (192 * Wn) buf (24 * 2 ^ r.length) :=
    (List.pairwise_cons.mp hpairs).1 (buf, 24 * 2 ^ r.length) List.mem_cons_self
  have ok : LoopOk buf p Wn r m7 := {
    pos := hWpos
    len := hlen
    al := hal3
    pm := by rw [hd7]; exact hhq.1
    pnw := hhq.2.1
    bm := by rw [← hN8]; exact hbM
    bnw := by rw [← hN8]; exact hbN
    ap := by
      have h : Apart buf (24 * 2 ^ r.length) p (192 * Wn) := hpb.symm
      rwa [hN8] at h
    eq := fun x hx ↦ eAt_of_agree (hvals x (by omega)) fun t ht ↦ by
      rw [addr_ofNat_add]
      exact hbuf7 _ (by omega) }
  have hrsp7 : reg m7 .rsp = pb m0 + 8#64 := by
    rw [show reg m7 .rsp = _ from hm7.regs _ _ hsp7]; rfl
  have hrbp7 : reg m7 .rbp = reg m0 .rbp :=
    (hk7 .rbp (by simp)).trans ((hreg56 .rbp (by simp)).trans ((hk5 .rbp (by simp)).trans H.rbp))
  have hr147 : reg m7 .r14 = reg m0 .rdi :=
    (hk7 .r14 (by simp)).trans ((hreg56 .r14 (by simp)).trans ((hk5 .r14 (by simp)).trans H.r14))
  have hdf7 : m7.df = false := hm7.df.trans hdf6
  refine cont σ3 p st7 {
    pc := hpc7
    rsp := hrsp7
    rbp := hrbp7
    r14 := hr147
    df := hdf7
    frm := Frm.keep g H.frm fun q h1 h2 ↦ by
      obtain ⟨hq, -⟩ := frame_not_born g hrt (by omega) h1 h2
      rw [hd7, KeccakGkr.Frame.get_eq F56 (Run.stack_own C5 hrt hq) (fun hw ↦ ?_) id
        (Run.stack_kept C5 hrt _ hq)]
      · exact s45 q fun h ↦ by have := g.fin (n := 24) (by omega) h; omega
      rcases hw with hw | hw
      · have := hsc5 q hw
        omega
      · have := hslotF q hw
        omega
    run := C7 } ok {
    rax := (hm7.regs _ _ hax7).trans hl6
    rbx := (hk7 .rbx (by simp)).trans ((hreg56 .rbx (by simp)).trans ((hk5 .rbx (by simp)).trans hrbx))
    rcx := hm7.regs _ _ hcx7
    r12 := (hk7 .r12 (by simp)).trans ((hreg56 .r12 (by simp)).trans ((hm5.regs _ _ hr125).trans hBytes))
    r14 := hr147
    r15 := (hk7 .r15 (by simp)).trans ((hreg56 .r15 (by simp)).trans ((hm5.regs _ _ hr155).trans hWS))
    rbp := hrbp7
    rsp := hrsp7
    df := hdf7
    kept := fun _ h ↦ h
    same := fun _ _ ↦ rfl
    done := fun c hc ↦ absurd hc (Nat.not_lt_zero _) } hp0 hlive3 hpborn

/-- **The exit's walk**: from 80, the `Vec`'s stores, the pops and the jump to `free` with `buf` in RDI. -/
theorem ser_vec (hp : Placed code k) (hpre : PackSerPre rt S Sc σ r m0) {σ3 : RtState} {p buf : BitVec 64}
    {st : MachineState} (H : SerAt k 80 rt S σ m0 σ3 st) (hrax : reg st.data .rax = p)
    (hrbx : reg st.data .rbx = buf) (hr15 : reg st.data .r15 = BitVec.ofNat 64 (2 ^ r.length / 8))
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Kraken.label! "free" → rspOf st'.data = rspOf m0 → reg st'.data .rdi = buf →
      st'.data.df = false → (∀ q, calleeSaved q = true → reg st'.data q = reg m0 q) →
      (∀ j < 8, st'.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) →
      Frame rt σ3 σ3 (InRange (reg m0 .rdi) 24) (fun _ ↦ False) st.data st'.data →
      (WordAt st'.data.dmem (reg m0 .rdi) 8 (2 ^ r.length / 8) ∧
        WordAt st'.data.dmem (reg m0 .rdi + 8#64) 8 p.toNat ∧
        WordAt st'.data.dmem (reg m0 .rdi + 16#64) 8 (2 ^ r.length / 8)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS := hpre.hS
  have hrt := hpre.rt
  have g := pgeo hrt.1 (by omega)
  have hR8 := g.hR
  have hR64 := g.hF
  have hfbN := g.fbN
  obtain ⟨-, -, hpow⟩ := ser_pow hpre.len3 hpre.len16
  have hout := hpre.out
  set out := reg m0 .rdi with houtdef
  have hoS := area_off hout hrt.1
  have hWnat : (BitVec.ofNat 64 (2 ^ r.length / 8)).toNat = 2 ^ r.length / 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hown : ∀ q, InRange out 24 q → ¬ σ3.own q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact FillTab.Frame.not_own H.run (hout.1 j hj) (hout.2.2.2.2 j hj) id
  set m8 := st.data with hm8def
  have hfl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hFw, hFgnw, -⟩ := H.run.2.2.2.2.2.1.1 "free" hfl
  have hFgout : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "free" + BitVec.ofNat 64 i) := hrt.2.2.2.2.2 "free" hfl
  let envx : Env := { Env.ofMachine m8 [(pb m0, 72), (out, 24), (gotAddr "free", 8)] (fun _ ↦ 0) 0 with
    roRegions := [2] }
  have hwfx : envx.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ Run.stack_kept H.run hrt _ (g.fsr le_rfl (inRange_add g.fnw hi)), g.fnw⟩,
      ⟨Run.area_kept H.run hout, hout.2.1⟩, ⟨hFw.1, hFgnw⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [envx, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq01 : q = 0 ∨ q = 1 := by simp only [envx, List.mem_singleton] at hq; omega
    have hFo : Apart (pb m0) 72 out 24 :=
      apart_of_out (by omega) (by omega) g.fnw fun j hj hin ↦ hoS j hj (g.fsr le_rfl hin)
    have hFG : Apart (pb m0) 72 (gotAddr "free") 8 :=
      apart_of_out (by omega) (by omega) g.fnw fun j hj hin ↦ hFgout j hj (g.fsr le_rfl hin)
    have hoG : Apart out 24 (gotAddr "free") 8 :=
      apart_of_ne (by omega) (by omega) hout.2.1 fun i hi j hj he ↦
        hout.2.2.2.1 "free" hfl j hj (by rw [← he]; exact inRange_add hout.2.1 hi)
    rcases hq01 with rfl | rfl <;>
      rcases (by omega : q' = 0 ∨ q' = 1 ∨ q' = 2) with rfl | rfl | rfl <;>
      simp only [envx, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 hne <;>
      (try omega) <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact hFo
    · exact hFG
    · exact hFo.symm
    · exact hoG
  have hmx : Match envx exitS m8 := by
    have h0 := match_ofMachine_ro (m := m8) (regions := [(pb m0, 72), (out, 24), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [2])
      (sregions := [72, 24, 8]) (known := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]) (labels := [])
      (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg m8 .rsp = pb m0 + BitVec.ofInt 64 8; rw [H.rsp]; rfl,
        by show reg m8 .r14 = out + BitVec.ofInt 64 0; rw [H.r14]; exact (BitVec.add_zero _).symm,
        trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ ?_
    rw [show envx.mem0 = m8.dmem from rfl, show envx.base 2 = gotAddr "free" from rfl,
      Nat.zero_add, hFw.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  refine walk_then hp wExit hwfx (by simp [AllOf, Stop.RetOk]) H.pc hmx ⟨fun st' h ↦ ?_, trivial⟩
  obtain ⟨hm', -, hpc'⟩ := h
  obtain ⟨hmem', hsp', hdi', hkeep', hpop'⟩ := exitFree
  set m' := st'.data with hm'def
  have hrsp' : rspOf m' = rspOf m0 := by
    refine (hm'.regs _ _ hsp').trans ?_
    show pb m0 + BitVec.ofInt 64 64 = _
    rw [show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl]
    exact BitVec.sub_add_cancel _ _
  have c' : SameOutside m8.dmem m'.dmem (InRange out 24) := fun q hq ↦
    hm'.get?_mem0_ro hwfx fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmem'] at hw
      obtain ⟨hr, hwn⟩ := vecWrites_in w hw
      rw [hr] at hb
      simp only [envx, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := hout.2.1
      unfold NoWrap at this
      rw [Runtime.inRange_iff (by omega)]
      omega)
  have Fw : Frame rt σ3 σ3 (InRange out 24) (fun _ ↦ False) m8 m' :=
    frame_of_rtAt (rtAt_of_frame H.run) (hm'.kept_ro hwfx) c' hown fun l hl i hi hq ↦
      hout.2.2.2.1 l hl i hi hq
  -- The pops.
  have popVal : ∀ j < 5, reg m' (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
    refine (hm'.regs _ _ (hpop' j hj)).trans ?_
    show envx.load 0 (24 + 8 * j) 8 = _
    rw [load_of_wordAt' (env := envx) (r := 0) (H.frm.1 j hj), ofNat_toNat_eq]
  have hrbp' : reg m' .rbp = reg m0 .rbp :=
    (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep' (by simp)).trans H.rbp
  have hword : ∀ o (v : Reg64), o + 8 ≤ 24 →
      (∀ t < 8, findWrite 1 (o + t) vecWrites = some (.reg v, t)) →
      WordAt m'.dmem (out + BitVec.ofNat 64 o) 8 (reg m8 v).toNat := fun o v ho hf ↦
    wordAt_of_find (q := 1) (v := .reg v) hm' rfl ho fun t ht ↦ by rw [hmem']; exact hf t ht
  refine cont st' hpc' hrsp' ((hm'.regs _ _ hdi').trans hrbx) (hm'.df.trans H.df) (fun q hq ↦ ?_)
    (fun j hj ↦ ?_) Fw ⟨?_, ?_, ?_⟩
  · cases q <;> simp [calleeSaved] at hq
    · exact popVal 0 (by omega)
    · exact hrbp'
    · exact popVal 1 (by omega)
    · exact popVal 2 (by omega)
    · exact popVal 3 (by omega)
    · exact popVal 4 (by omega)
  · have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j := toNat_add (by omega)
    rw [c' _ fun h ↦ ?_]
    · exact H.frm.2 j hj
    obtain ⟨i, hi, he⟩ := eq_add_of_inRange h
    exact hoS i hi (he ▸ g.sr.mpr ⟨by omega, by omega⟩)
  · have := hword 0 .r15 (by omega) fun t ht ↦ (vecWrites_find t ht).1
    rwa [hr15, hWnat, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · have := hword 8 .rax (by omega) fun t ht ↦ (vecWrites_find t ht).2.1
    rwa [hrax] at this
  · have := hword 16 .r15 (by omega) fun t ht ↦ (vecWrites_find t ht).2.2
    rwa [hr15, hWnat] at this

/-- **From the packing loop's end**: the `Vec`'s stores and `free(buf)`, whose return is `packed_eq`'s. -/
theorem ser_exit (hp : Placed code k) (hfree : FreeSpec rt Sc) (hpre : PackSerPre rt S Sc σ r m0)
    {σ3 : RtState} {p buf : BitVec 64} {m7 : MachineData} {st : MachineState} (H : SerAt k 80 rt S σ m0 σ3 st)
    (ok : LoopOk buf p (2 ^ r.length / 8) r m7)
    (L : LoopAt buf p (reg m0 .rdi) (pb m0) (reg m0 .rbp) (2 ^ r.length / 8) r m7 (2 ^ r.length / 8) st.data)
    (hp0 : p ≠ 0) (hlive : σ3.live = (p, 192 * (2 ^ r.length / 8)) :: (buf, 24 * 2 ^ r.length) :: σ.live)
    (hborn : ∀ i < 24 * 2 ^ r.length, Born σ m0 (buf + BitVec.ofNat 64 i))
    (hpborn : ∀ i < 192 * (2 ^ r.length / 8), Born σ m0 (p + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      PackSerPost rt S σ r m0 st'.data) st := by
  refine ser_vec hp hpre H L.rax L.rbx L.r15 fun st' hpc' hrsp' hrdi' hdf' hregs' hret' Fw hvec ↦ ?_
  have hS := hpre.hS
  have hSc := hpre.hSc
  have hrt := hpre.rt
  have g := pgeo hrt.1 (by omega)
  have hRS := g.hS
  have hout := hpre.out
  obtain ⟨-, hWpos, -⟩ := ser_pow hpre.len3 hpre.len16
  have hpos := Nat.two_pow_pos r.length
  set out := reg m0 .rdi with houtdef
  set W := 2 ^ r.length / 8 with hW
  set m' := st'.data with hm'def
  have C' : Run rt S σ m0 σ3 m' := Run.step H.run Fw (fun q hq ↦ .inr (.inl hq)) fun _ h ↦ h.elim
  have hbL : (buf, 24 * 2 ^ r.length) ∈ σ3.live := by
    rw [hlive]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hpL : (p, 192 * W) ∈ σ3.live := by rw [hlive]; exact List.mem_cons_self
  have hbufOff : ∀ i < 24 * 2 ^ r.length, ¬ scratchRet m' Sc (buf + BitVec.ofNat 64 i) := fun i hi hs ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hrsp']; omega) (by rw [hrsp']; exact g.hR), hrsp'] at hs
    exact stack_not_born hrt (g.sr.mpr ⟨by omega, hs.2⟩) (hborn i hi)
  refine free_call_off (n := 24 * 2 ^ r.length) hfree hpc' (Run.rtPre C' hrt (d := 0) (by
      rw [hrsp', show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]) (by omega)) hdf'
    (by rw [hrdi']; exact hbL) (by rw [hrdi']; exact hbufOff) fun st'' σf hpc'' hrsp'' hsv'' hdf'' Ff hlf _ ↦ ?_
  rw [hrdi'] at Ff hlf
  set m'' := st''.data with hm''def
  have hscr : ∀ q, scratch m' Sc q → scratch m0 S q := fun q hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrsp']; omega), hrsp'] at hq
    exact g.s.mpr ⟨by omega, by omega⟩
  have hbufB : ∀ q, InRange buf (24 * 2 ^ r.length) q → Born σ m0 q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hborn j hj
  have C'' : Run rt S σ m0 σf m'' := Run.step C' Ff (fun q hq ↦ .inl (hscr q hq)) hbufB
  have hoS := area_off hout hrt.1
  -- The `Vec`'s bytes, kept by `free`.
  have keepOut : ∀ i < 24, m''.dmem.get? (out + BitVec.ofNat 64 i) = m'.dmem.get? (out + BitVec.ofNat 64 i) :=
    fun i hi ↦ KeccakGkr.Frame.get_eq Ff
      (FillTab.Frame.not_own C' (hout.1 i hi) (hout.2.2.2.2 i hi) id)
      (fun h ↦ hoS i hi (FillTab.scratchRet_of_scratch (hscr _ h)))
      (fun h ↦ area_not_born hout hi (hbufB _ h)) (Run.area_kept C' hout i hi)
  have hdj : (σ3.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := C'.2.2.1.2.1
  rw [hlive] at hdj
  have hpb : Apart p (192 * W) buf (24 * 2 ^ r.length) :=
    (List.pairwise_cons.mp hdj).1 (buf, 24 * 2 ^ r.length) List.mem_cons_self
  -- The weights' bytes, kept by the stores and by `free`.
  have keepP : ∀ q, InRange p (192 * W) q → m''.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    have hq' := hq
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    have hB := hpborn j hj
    have hown := H.run.2.2.1.1 _ hpL j hj
    have hm := (H.run.2.2.1.2.2 _ hpL).1 j hj
    rw [KeccakGkr.Frame.get_eq Ff hown (fun h ↦ stack_not_born hrt (FillTab.scratchRet_of_scratch (hscr _ h)) hB)
      (fun h ↦ not_both_of_apart hpb ok.pnw (C'.2.2.1.2.2 _ hbL).2.1 hq' h) (KeccakGkr.Frame.kept_at Fw hm hown id)]
    refine KeccakGkr.Frame.get_eq Fw hown (fun h ↦ ?_) id hm
    obtain ⟨i, hi, he⟩ := eq_add_of_inRange h
    exact area_not_born hout hi (he ▸ hB)
  have hblk : ∀ c < W, blockAt m''.dmem p c = blockOf r c := fun c hc ↦ by
    have hpnw := ok.pnw
    rw [← L.done c hc]
    refine blockAt_congr (by unfold NoWrap at hpnw ⊢; omega) fun x hx ↦ keepP x ?_
    unfold NoWrap at hpnw
    rw [Runtime.inRange_iff (by omega)] at hx ⊢
    omega
  have hne : ¬ (p, 192 * W) = (buf, 24 * 2 ^ r.length) := fun he ↦ by
    have he1 : p = buf := congrArg Prod.fst he
    rw [he1] at hpb
    unfold Apart at hpb
    omega
  refine .done _ ⟨?_, by rw [hrsp'', hrsp'], SavedOff.of (fun q hq ↦ (hsv'' q hq).trans (hregs' q hq)) (Run.keep C''), hdf'',
    σf, p, ?_, ?_, ?_, ?_, weightsAt_done hblk hW.symm 0, hp0, ok.al, ?_, hpborn⟩
  · rw [hpc'']
    exact retOf_congr hrsp' hret'
  · exact FillTab.Frame.drop_born (KeccakGkr.Frame.mono C''
      (W' := fun q ↦ (scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) ∨ Born σ m0 q)
      (G' := fun q ↦ False ∨ Born σ m0 q)
      (fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inl (.inr hq)
        · exact .inr hq) fun _ h ↦ h.elim)
  · exact hvec.1.of_agree fun i hi ↦ keepOut i (by omega)
  · refine hvec.2.1.of_agree fun i hi ↦ ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_ofNat_add]
    exact keepOut _ (by omega)
  · refine hvec.2.2.of_agree fun i hi ↦ ?_
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_ofNat_add]
    exact keepOut _ (by omega)
  · rw [hlf, hlive, List.erase_cons_tail (by simpa using hne), List.erase_cons_head]

/-- **`packed_eq` meets its contract on any thread**, or stops at an allocation failure. -/
theorem packed_serial_spec (hp : Placed code k) {kt kf : Nat}
    (hpT : Placed Field.MultilinearFillEqTable.code kt)
    (hpF : Placed Field.MultilinearFillEqDoubling.code kf) (hmal : MallocSpec rt Sc)
    (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc) : PackSerSpec rt Sc := by
  intro S σ r m0 hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  refine ser_alloc hp hmal hpre fun σ1 st1 H1 h12 h13 hblk ↦ ?_
  refine ser_fill hp hpT hpF hpre H1 h12 h13 hblk (fun _ h ↦ .inr h) fun buf st2 H2 hbx h15 hl hb hv ↦ ?_
  refine ser_memalign hp hpm hpre H2 hbx h15 hl hb hv (fun _ h ↦ .inr h) fun σ3 p st3 H3 ok L0 hp0 hl3 hpb ↦ ?_
  have hS := hpre.hS
  have hrt := hpre.rt
  have g := pgeo hrt.1 (by omega)
  obtain ⟨-, hWpos, -⟩ := ser_pow hpre.len3 hpre.len16
  have hpL : (p, 192 * (2 ^ r.length / 8)) ∈ σ3.live := by rw [hl3]; exact List.mem_cons_self
  refine loop_run hp ok (fun st4 hpc4 L4 ↦ ?_) _ 0 st3 rfl hWpos H3.pc L0
  have F34 : Frame rt σ3 σ3 (InRange p (192 * (2 ^ r.length / 8))) (fun _ ↦ False) st3.data st4.data :=
    frame_of_rtAt (rtAt_of_frame H3.run) L4.kept L4.same (fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact H3.run.2.2.1.1 _ hpL j hj) fun l hl i hi hq ↦ H3.run.2.2.2.2.2.1.2.1 _ hpL l hl i hi hq
  have hpB : ∀ q, InRange p (192 * (2 ^ r.length / 8)) q → Born σ m0 q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hpb j hj
  refine (ser_exit hp hfree hpre {
    pc := hpc4
    rsp := L4.rsp
    rbp := L4.rbp
    r14 := L4.r14
    df := L4.df
    frm := Frm.keep g H3.frm fun q h1 h2 ↦ L4.same q fun hq ↦
      (frame_not_born g hrt (by omega) h1 h2).2 (hpB q hq)
    run := Run.step H3.run F34 (fun q hq ↦ .inr (.inr (hpB q hq))) fun _ h ↦ h.elim }
    ok L4 hp0 hl3 hb hpb).mono fun _ h ↦ .inl h

end

#guard_axioms ProverX64V3Clmul.Mle.PackedEq.packed_serial_spec

end ProverX64V3Clmul.Mle.PackedEq
