module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FillTab.Head

/-!
# `fill_eq_table` below its parallel length (x86-64)

Below `EQ_PAR_LEN = 2^16` entries `fill_eq_table(r, out)` is `fill_eq_doubling` by a tail jump: it calls
no runtime function, reads no pool and writes only `out` and its stack. `fill_serial_spec` states that
for a caller on any thread, without the dispatch's shared memory that `FillTabSpec` asks for
(`FillTab.DispAt`), which a pool's worker inside a dispatch does not have.

`FillSerPre r m`: `r` at RDI with its length `n < 16` in RSI, `out` at RDX with its length `2^n` in RCX;
`fill_eq_doubling`'s constants; `240` bytes of stack; `out` apart from the rest; all of it, and
`malloc`'s GOT slot (which the entry's walk reads on the path that this precondition rules out), off the
stack and the return address.

`FillSerPost`: `out[x] = eq(r, x)`, memory changed only in `out` and on the stack, the callee-saved
registers, the mapped memory and the direction flag kept.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre oneConst spill32 spill16 spill32Word eAt_of_agree)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add apart_of_out toNat_sub_of Mapped.sub)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- `n` bytes at `a` off the `240` bytes of stack below `m`'s RSP and its return address. -/
def OffSer (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, ¬ scratchRet m levelBytes (a + BitVec.ofNat 64 i)

/-- **`fill_eq_table`'s precondition below `2^16` entries.** -/
structure FillSerPre [Kraken.Labels] (r : List E) (m : MachineData) : Prop where
  len16 : r.length < 16
  rAt : EsAt m.dmem (reg m .rdi) r
  rsi : reg m .rsi = BitVec.ofNat 64 r.length
  nwR : NoWrap (reg m .rdi) (24 * r.length)
  rcx : reg m .rcx = BitVec.ofNat 64 (2 ^ r.length)
  out : Mapped m.dmem (reg m .rdx) (24 * 2 ^ r.length)
  nwO : NoWrap (reg m .rdx) (24 * 2 ^ r.length)
  one : WordAt m.dmem (addrOf oneConst) 16 1
  nwOne : NoWrap (addrOf oneConst) 16
  s32 : WordAt m.dmem (addrOf spill32) 32 spill32Word
  s32A : (addrOf spill32).toNat % 32 = 0
  nwS32 : NoWrap (addrOf spill32) 32
  s16 : WordAt m.dmem (addrOf spill16) 16 spillWord
  s16A : (addrOf spill16).toNat % 16 = 0
  nwS16 : NoWrap (addrOf spill16) 16
  got : WordAt m.dmem (gotAddr "malloc") 8 (Kraken.label! "malloc").toBitVec.toNat
  nwGot : NoWrap (gotAddr "malloc") 8
  stack : StackOk m levelBytes
  offO : OffSer m (reg m .rdx) (24 * 2 ^ r.length)
  offR : OffSer m (reg m .rdi) (24 * r.length)
  offOne : OffSer m (addrOf oneConst) 16
  offS32 : OffSer m (addrOf spill32) 32
  offS16 : OffSer m (addrOf spill16) 16
  offGot : OffSer m (gotAddr "malloc") 8
  apOR : 0 < r.length → Apart (reg m .rdx) (24 * 2 ^ r.length) (reg m .rdi) (24 * r.length)
  apOOne : Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf oneConst) 16
  apOS32 : Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf spill32) 32
  apOS16 : Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf spill16) 16

/-- **`fill_eq_table`'s postcondition below `2^16` entries.** -/
def FillSerPost (r : List E) (m m' : MachineData) : Prop :=
  (∀ x < 2 ^ r.length,
    EAt m'.dmem (reg m .rdx + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) ∧
    SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m levelBytes q ∨ InRange (reg m .rdx) (24 * 2 ^ r.length) q) ∧
    Saved m m' ∧ m'.df = m.df

end

public section

variable [Host] {k kf : Nat}

/-- **`fill_eq_table` below `2^16` entries**, on any thread: it returns with the table. -/
theorem fill_serial_spec (hp : Placed code k) (hpF : Placed Field.MultilinearFillEqDoubling.code kf)
    (r : List E) : Spec (Kraken.label! entryLabel) (FillSerPre r) (FillSerPost r) := by
  intro m0 hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  have hst := hpre.stack
  unfold levelBytes at hst
  obtain ⟨hR, hR8, hmap⟩ := id hst
  have hn16 := hpre.len16
  have hpow : 2 ^ r.length ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have hfb : (fb m0).toNat = (rspOf m0).toNat - 240 := toNat_sub_of hR
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hFmap : Mapped m0.dmem (fb m0) 248 := hmap
  have hsr : ∀ {q : BitVec 64}, InRange (fb m0) 248 q → scratchRet m0 levelBytes q := fun h ↦ h
  have hscr : ∀ {q : BitVec 64}, InRange (fb m0) 240 q → scratch m0 levelBytes q := fun h ↦ h
  let env0 : Env := { Env.ofMachine m0 [(fb m0, 248), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 36)).toBitVec with roRegions := [1] }
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFmap, hFnw⟩, ⟨hpre.got.1, hpre.nwGot⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env0, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env0, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env0, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦ hpre.offGot j hj (hsr hin)
  have hm0 : Match env0 entryS m0 := by
    have h0 := match_ofMachine_ro (m := m0) (regions := [(fb m0, 248), (gotAddr "malloc", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 36)).toBitVec) (ro := [1])
      (sregions := [248, 8]) (known := [(.rsp, .ptr 0 240)]) (labels := []) (bounds := [])
      (aliases := [(.label "malloc@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by
        show reg m0 .rsp = (rspOf m0 - BitVec.ofNat 64 240) + BitVec.ofInt 64 240
        rw [show BitVec.ofInt 64 240 = BitVec.ofNat 64 240 from rfl, BitVec.sub_add_cancel]
        rfl, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "malloc") fun i hi ↦ ?_
    rw [show env0.mem0 = m0.dmem from rfl, show env0.base 1 = gotAddr "malloc" from rfl,
      Nat.zero_add, hpre.got.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  -- Past the assert, `2^16 ≤ 2^n`: never.
  have big : (!CmpOp.apply .ult .W64 (reg m0 .rcx) (BitVec.ofNat 64 65536)) = true → False := fun h ↦ by
    rw [hpre.rcx, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide),
      decide_eq_true (show 2 ^ r.length < 65536 by omega)] at h
    cases h
  refine walk_then hp wEntry hwf0 (by simp [AllOf, Stop.RetOk, env0]) rfl hm0
    ⟨fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, trivial⟩
  · -- `|out| ≠ 2^n`: never.
    obtain ⟨-, hc, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    change (!CmpOp.apply .eq .W64 (reg m0 .rcx) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m0 .rsi))) =
      true at hc
    rw [hpre.rsi, hpre.rcx, ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by omega) (by omega), Nat.one_mul] at hc
    simp [CmpOp.apply] at hc
  · -- `n ≤ 9` with `2^16` entries: never.
    obtain ⟨-, hc, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    exact (big hc.2.1).elim
  · -- `2^16` entries or more: never.
    obtain ⟨-, hc, -⟩ := h
    simp only [CondsOk, AllOf, and_true] at hc
    exact (big hc.2.1).elim
  · -- `fill_eq_doubling`, by a tail jump.
    obtain ⟨hm, -, hpc⟩ := h
    obtain ⟨-, hsp, hkeep⟩ := entryTail
    have hk := hm.kept_ro hwf0
    have hsame : SameOutside m0.dmem st.data.dmem (InRange (fb m0) 240) := fun q hq ↦
      hm.get?_mem0_ro hwf0 (not_written rfl entry_writes.2 (by rw [hfb]; omega) hq)
    have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15, .rdi, .rsi, .rdx, .rcx],
        reg st.data q = reg m0 q := fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq
    have hrsp : rspOf st.data = rspOf m0 := by
      show st.data.regs.get64 .rsp = _
      rw [hm.regs _ _ hsp]
      show (rspOf m0 - BitVec.ofNat 64 240) + BitVec.ofInt 64 240 = rspOf m0
      rw [show BitVec.ofInt 64 240 = BitVec.ofNat 64 240 from rfl, BitVec.sub_add_cancel]
    have hsbs : stackBelow st.data 152 = rspOf m0 - BitVec.ofNat 64 152 := by
      unfold stackBelow; rw [hrsp]
    have h152 : (rspOf m0 - BitVec.ofNat 64 152).toNat = (rspOf m0).toNat - 152 :=
      toNat_sub_of (by omega)
    -- A byte off the stack is as at the entry.
    have keep : ∀ {a : BitVec 64} {n : Nat}, OffSer m0 a n → ∀ i < n,
        st.data.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
      fun ho i hi ↦ hsame _ fun hin ↦ ho i hi (hsr (by unfold InRange at hin ⊢; omega))
    -- Bytes off the stack are apart from the `152` bytes below RSP and the return address.
    have ap152 : ∀ {a : BitVec 64} {n : Nat}, 0 < n → OffSer m0 a n →
        Apart (rspOf m0 - BitVec.ofNat 64 152) 160 a n := fun hn ho ↦
      apart_of_out (by decide) hn (by unfold NoWrap; rw [h152]; omega) fun j hj hin ↦ ho j hj (hsr (by
        rw [Runtime.inRange_iff (by rw [h152]; omega), h152] at hin
        rw [Runtime.inRange_iff (by rw [hfb]; omega), hfb]
        omega))
    have hNpos : 0 < 24 * 2 ^ r.length := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have hfill : FillDblPre r st.data := {
      rAt := by
        rw [hreg .rdi (by simp)]
        exact fun i hi ↦ eAt_of_agree (hpre.rAt i hi) fun t ht ↦ by
          rw [FillDbl.addr_ofNat_add]
          exact keep hpre.offR _ (by omega)
      rsi := (hreg .rsi (by simp)).trans hpre.rsi
      nwR := by rw [hreg .rdi (by simp)]; exact hpre.nwR
      rcx := (hreg .rcx (by simp)).trans hpre.rcx
      out := by rw [hreg .rdx (by simp)]; exact NativeRustcX64.Mapped.of_kept hpre.out hk
      nwO := by rw [hreg .rdx (by simp)]; exact hpre.nwO
      one := hpre.one.of_agree fun i hi ↦ keep hpre.offOne i hi
      nwOne := hpre.nwOne
      s32 := hpre.s32.of_agree fun i hi ↦ keep hpre.offS32 i hi
      s32A := hpre.s32A
      nwS32 := hpre.nwS32
      s16 := hpre.s16.of_agree fun i hi ↦ keep hpre.offS16 i hi
      s16A := hpre.s16A
      nwS16 := hpre.nwS16
      stack := by
        refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, ?_⟩
        rw [hrsp]
        exact NativeRustcX64.Mapped.of_kept (Mapped.sub hFmap (by rw [h152, hfb]; omega)
          (by rw [h152, hfb]; omega) (by rw [hfb]; omega)) hk
      apOF := by
        rw [hreg .rdx (by simp), hsbs]
        exact (ap152 hNpos hpre.offO).symm
      apOR := fun h ↦ by rw [hreg .rdx (by simp), hreg .rdi (by simp)]; exact hpre.apOR h
      apFR := fun hl ↦ by
        rw [hsbs, hreg .rdi (by simp)]; exact ap152 (by omega) hpre.offR
      apOOne := by rw [hreg .rdx (by simp)]; exact hpre.apOOne
      apOS32 := by rw [hreg .rdx (by simp)]; exact hpre.apOS32
      apOS16 := by rw [hreg .rdx (by simp)]; exact hpre.apOS16
      apFOne := by rw [hsbs]; exact ap152 (by decide) hpre.offOne
      apFS32 := by rw [hsbs]; exact ap152 (by decide) hpre.offS32
      apFS16 := by rw [hsbs]; exact ap152 (by decide) hpre.offS16 }
    obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    refine Eventually.bind (FillDbl.fill_eq_doubling_df hpF r d hfill)
      fun st' ⟨hpc', hrsp', hpost, hdf'⟩ ↦ .done _ ⟨?_, ?_, ?_⟩
    · rw [hpc']
      exact retOf_congr hrsp fun j hj ↦ hsame _ fun hin ↦ by
        rw [Runtime.inRange_iff (by rw [hfb]; omega), hfb, toNat_add (by omega)] at hin
        omega
    · rw [hrsp', hrsp]
    · obtain ⟨hval, hs, hsv⟩ := hpost
      refine ⟨fun x hx ↦ ?_, fun q hq ↦ ?_, ⟨fun q hq ↦ (hsv.1 q hq).trans ?_, fun q h ↦ hsv.2 q (hk q h)⟩,
        hdf'.trans hm.df⟩
      · have := hval x hx
        rwa [hreg .rdx (by simp)] at this
      · rw [hs q fun h' ↦ h'.elim (fun ho ↦ hq (.inr (by rwa [hreg .rdx (by simp)] at ho)))
          fun hs' ↦ hq (.inl (hscr (by
            rw [hsbs, Runtime.inRange_iff (by rw [h152]; omega), h152] at hs'
            rw [Runtime.inRange_iff (by rw [hfb]; omega), hfb]
            omega)))]
        exact hsame q fun hin ↦ hq (.inl (hscr hin))
      · cases q <;> simp [calleeSaved] at hq <;> exact hreg _ (by simp)

end

#guard_axioms ProverX64V3Clmul.Mle.FillTab.fill_serial_spec

end ProverX64V3Clmul.Mle.FillTab
