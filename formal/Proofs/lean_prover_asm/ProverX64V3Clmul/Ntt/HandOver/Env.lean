module

public import ProverX64V3Clmul.Ntt.HandOver.Site
public import ProverX64V3Clmul.Pool.Basic

/-!
# `hand_over`'s task loop: the walks' environments

- `headEnv k d`: the head's, at the machine `d`: the frame (`F`, `fsz` bytes) and the job's words
  the loop reads (the environment's two words, the view, the captures' word, the captures,
  `first_row`, `log_rows`, the sink's `call` slot), read only; the division's quotient and remainder
  its variables `0` and `1`; the return address the sink's call's (`ret`);
- `retEnv d`: after the sink's call, the frame; `stEnv k d`: at the panic's site, the frame.

`Head`: the machine at the loop's head for task `t`. `headEnv_wf`, `match_head`: the head's machine
is `headS`'s; `head_loads`: the values of the job's words.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

namespace Ctx

variable (x : Ctx)

/-- The sink's vtable's `call` slot. -/
def vtSlot : BitVec 64 := x.s.vtable + BitVec.ofNat 64 vtableCall

/-- The head's regions. -/
def regionsH : List (BitVec 64 × Nat) :=
  [(x.F, x.L.fsz), (x.e, 16), (x.view, 24), (x.clp, 8), (x.hs, 32), (x.pf, 8), (x.pl, 1), (x.vtSlot, 8)]

/-- The division's quotient and remainder. -/
def divVars (i : Nat) : BitVec 64 :=
  if i = 0 then BitVec.ofNat 64 (x.len / x.chunk) else BitVec.ofNat 64 (x.len % x.chunk)

/-- The head's environment at `d`. -/
def headEnv [Host] (k : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d x.regionsH x.divVars (Host.addrOf (k + x.L.ret)).toBitVec with
    roRegions := [1, 2, 3, 4, 5, 6, 7] }

/-- After the sink's call. -/
def retEnv (d : MachineData) : Env := Env.ofMachine d [(x.F, x.L.fsz)]

/-- At the panic's site. -/
def stEnv [Host] (k : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(x.F, x.L.fsz)] (fun _ ↦ 0) (Host.addrOf (k + x.L.panicRet)).toBitVec

/-- The frame's bytes from `F + 8` as at the start (`mf`). -/
def FrameAt (d : DataMem) : Prop :=
  ∀ i, 8 ≤ i → i < x.L.fsz → d.get? (x.F + BitVec.ofNat 64 i) = x.mf.get? (x.F + BitVec.ofNat 64 i)

/-- The registers the loop keeps, as at the start (`r0`). -/
def Saved3 (d : MachineData) : Prop := ∀ r ∈ [Reg64.rbp, .r12, .r13], reg d r = x.r0 r

end Ctx

/-- **The loop's head**, task `t`, the calls so far leaving `G` unstated and the runtime at `σ`. -/
structure Head [Kraken.Labels] (x : Ctx) (G : BitVec 64 → Prop) (σ : RtState) (t : Nat) (d : MachineData) :
    Prop where
  lo : x.c.start ≤ t
  hi : t < x.c.stop
  rc : reg d x.L.cR = BitVec.ofNat 64 t
  rb : reg d x.L.bR = BitVec.ofNat 64 x.c.stop
  re : reg d x.L.eR = x.e
  rsp : reg d .rsp = x.F + 8#64
  saved : x.Saved3 d
  frame : x.FrameAt d.dmem
  keep : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p
  wr : SameOutside x.m0.dmem d.dmem x.Wr
  acc : Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ d.dmem (x.E t)
  df : d.df = false

/-! ## Words -/

theorem load_usize [Kraken.Labels] {env : Env} {r o n : Nat}
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) n) : env.load r o 8 = BitVec.ofNat 64 n := by
  rw [NativeRustcProverX64.Transcript.load_word h.2]
  rfl

theorem add_ofNat_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

theorem ofNat_toNat' (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem load_byte [Kraken.Labels] {env : Env} {r : Nat} {v : Nat}
    (h : BytesAt env.mem0 (env.base r) [UInt8.ofNat v]) (hv : v < 256) : env.load r 0 1 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  have h0 : env.mem0.get? (env.base r) = some (UInt8.ofNat v) := by
    have := h 0 (by simp)
    rwa [add_ofNat_zero] at this
  have hw : wordOf env.mem0 (env.base r + BitVec.ofNat 64 0) 1 = v := by
    simp only [wordOf, List.range_one, List.map_singleton, List.sum_singleton, add_ofNat_zero, h0,
      Option.getD_some, Nat.pow_zero, Nat.mul_one]
    rw [UInt8.toNat_ofNat']
    omega
  rw [hw]

/-- A word of a region the claim keeps, at `d`. -/
theorem usize_keep {d d' : DataMem} {r : BitVec 64 × Nat} {o n : Nat} (hu : UsizeAt d (r.1 + BitVec.ofNat 64 o) n)
    (ho : o + 8 ≤ r.2) (he : ∀ p, InRange r.1 r.2 p → d'.get? p = d.get? p) :
    UsizeAt d' (r.1 + BitVec.ofNat 64 o) n :=
  ⟨hu.1, fun i hi ↦ by
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    rw [he _ (by rw [Sym.addr_add]; exact inRange_add' (by omega))]
    exact hu.2 i hi⟩

/-- Two intervals of positive length with no common byte are apart. -/
theorem apart_of_ne {a b : BitVec 64} {n m : Nat} (ha : a.toNat + n ≤ 2 ^ 64)
    (hn : 0 < n) (hm : 0 < m) (h : ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat := by
  by_contra hc
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) 0 hm ?_
    rw [add_ofNat_zero]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 hn (a.toNat - b.toNat) (by omega) ?_
    rw [add_ofNat_zero]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of_forall fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

theorem regionsH_tail {x : Ctx} : ∀ q ∈ x.regionsH.tail, q ∈ x.rs.tail ∧ 0 < q.2 := by
  intro q hq
  simp only [Ctx.regionsH, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [HoArgs.rs, Ctx.vtSlot]

theorem regionsH_eq (x : Ctx) : x.regionsH = (x.F, x.L.fsz) :: x.regionsH.tail := rfl

section
variable [Host] {x : Ctx}

namespace Ctx.Ok

variable (h : x.Ok)
include h

/-- A frame byte's address. -/
theorem frame_toNat {i : Nat} (hi : i < x.L.fsz) : (x.F + BitVec.ofNat 64 i).toNat = x.F.toNat + i := by
  have := h.frNw
  rw [toNat_add_ofNat _ _ (by omega)]

/-- A region of the job's is data memory at `d`, which keeps the entry's mapped memory. -/
theorem rs_mapped_at {d : DataMem} (hk : KeptOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0.dmem d) {q : BitVec 64 × Nat} (hq : q ∈ x.rs) :
    Mapped d q.1 q.2 := fun _ hi ↦
  hk _ (h.keep_safe (.inl ⟨q, hq, inRange_add' hi⟩)).not_rtMem (rs_mapped h.inv ⟨q, hq, inRange_add' hi⟩)

/-- **The head's environment is well formed.** -/
theorem headEnv_wf {k : Nat} {d : MachineData} (hk : KeptOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0.dmem d.dmem) : (x.headEnv k d).WFRo := by
  have hF := h.frNw
  have h8 := h.fsz8
  refine Env.wf_of_ro (allOf_of_forall fun q hq ↦ ?_) ?_
  · change q ∈ x.regionsH at hq
    rw [regionsH_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fun i hi ↦ hk _ (h.frSafe i hi).not_rtMem (h.frSafe i hi).2.2.1, by unfold NoWrap; omega⟩
    · obtain ⟨hmem, -⟩ := regionsH_tail q hq
      exact ⟨h.rs_mapped_at hk (List.mem_of_mem_tail hmem), h.nw q (List.mem_of_mem_tail hmem)⟩
  · intro r r' b b' n n' hr hne h1 h2
    change x.regionsH[r]? = some (b, n) at h1
    change x.regionsH[r']? = some (b', n') at h2
    have hl : x.regionsH.length = 8 := rfl
    have hr8 := (List.getElem?_eq_some_iff.mp h1).1
    change r ∉ [1, 2, 3, 4, 5, 6, 7] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain rfl : r = 0 := by omega
    obtain ⟨r'', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
    rw [regionsH_eq, List.getElem?_cons_zero, Option.some.injEq] at h1
    rw [regionsH_eq, List.getElem?_cons_succ] at h2
    obtain ⟨hmem, hpos⟩ := regionsH_tail _ (List.mem_of_getElem? h2)
    cases h1
    exact apart_of_ne hF (by omega) hpos fun i hi j hj he ↦
      h.frRs i hi ⟨(b', n'), hmem, he ▸ inRange_add' hj⟩

/-- **The job's words at the head**, read where the claim keeps the entry's bytes. -/
theorem head_loads {k : Nat} {d : MachineData} (hkp : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p) :
    (x.headEnv k d).load 1 0 8 = x.clp ∧ (x.headEnv k d).load 1 8 8 = x.view ∧
    (x.headEnv k d).load 2 0 8 = x.w ∧ (x.headEnv k d).load 2 8 8 = BitVec.ofNat 64 x.chunk ∧
    (x.headEnv k d).load 2 16 8 = BitVec.ofNat 64 x.len ∧ (x.headEnv k d).load 3 0 8 = x.hs ∧
    (x.headEnv k d).load 4 0 8 = x.s.data ∧ (x.headEnv k d).load 4 8 8 = x.s.vtable ∧
    (x.headEnv k d).load 4 16 8 = x.pf ∧ (x.headEnv k d).load 4 24 8 = x.pl ∧
    (x.headEnv k d).load 5 0 8 = BitVec.ofNat 64 x.firstRow ∧ (x.headEnv k d).load 6 0 1 = BitVec.ofNat 64 x.lr ∧
    (x.headEnv k d).load 7 0 8 = x.s.entry.toBitVec := by
  obtain ⟨⟨-, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, -, hvt, -, -⟩ := h.inv
  have hk : ∀ {q : BitVec 64 × Nat}, q ∈ x.rs → ∀ p, InRange q.1 q.2 p → d.dmem.get? p = x.m0.dmem.get? p :=
    fun hq p hp ↦ hkp p (.inl ⟨_, hq, hp⟩)
  have hU : ∀ {r o n : Nat} {q : BitVec 64 × Nat}, q ∈ x.rs → (x.headEnv k d).base r = q.1 → o + 8 ≤ q.2 →
      UsizeAt x.m0.dmem (q.1 + BitVec.ofNat 64 o) n → (x.headEnv k d).load r o 8 = BitVec.ofNat 64 n :=
    fun hq hb ho hu ↦ load_usize (by rw [hb]; exact usize_keep hu ho (hk hq))
  have z : ∀ {a : BitVec 64} {n : Nat}, UsizeAt x.m0.dmem a n → UsizeAt x.m0.dmem (a + BitVec.ofNat 64 0) n :=
    fun hu ↦ by rw [add_ofNat_zero]; exact hu
  have hw' : ∀ q ∈ [(0, x.s.data.toNat), (8, x.s.vtable.toNat), (16, x.pf.toNat), (24, x.pl.toNat)],
      UsizeAt x.m0.dmem (x.hs + BitVec.ofNat 64 q.1) q.2 := hw
  have mem : ∀ {q : BitVec 64 × Nat}, q ∈ [(x.env, 8), (x.e, 16), (x.clp, 8), (x.view, 24), (x.hs, 32), (x.pf, 8),
      (x.pl, 1), (x.s.vtable + BitVec.ofNat 64 vtableCall, 8), winRegion x.w x.numNtts x.held] → q ∈ x.rs :=
    fun hq ↦ hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU (r := 1) (o := 0) (q := (x.e, 16)) (mem (by simp)) rfl (by simp) (z he0), ofNat_toNat']
  · rw [hU (r := 1) (o := 8) (q := (x.e, 16)) (mem (by simp)) rfl (by simp) he8, ofNat_toNat']
  · rw [hU (r := 2) (o := 0) (q := (x.view, 24)) (mem (by simp)) rfl (by simp) (z hv0), ofNat_toNat']
  · rw [hU (r := 2) (o := 8) (q := (x.view, 24)) (mem (by simp)) rfl (by simp) hv8]; rfl
  · rw [hU (r := 2) (o := 16) (q := (x.view, 24)) (mem (by simp)) rfl (by simp) hv16]; rfl
  · rw [hU (r := 3) (o := 0) (q := (x.clp, 8)) (mem (by simp)) rfl (by simp) (z hc), ofNat_toNat']
  · rw [hU (r := 4) (o := 0) (q := (x.hs, 32)) (mem (by simp)) rfl (by simp)
      (hw' (0, x.s.data.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 8) (q := (x.hs, 32)) (mem (by simp)) rfl (by simp)
      (hw' (8, x.s.vtable.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 16) (q := (x.hs, 32)) (mem (by simp)) rfl (by simp)
      (hw' (16, x.pf.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 24) (q := (x.hs, 32)) (mem (by simp)) rfl (by simp)
      (hw' (24, x.pl.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 5) (o := 0) (q := (x.pf, 8)) (mem (by simp)) rfl (by simp) (z hpf)]
  · refine load_byte (fun i hi ↦ ?_) (by have := h.lr; omega)
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    show d.dmem.get? (x.pl + BitVec.ofNat 64 0) = _
    rw [hk (q := (x.pl, 1)) (mem (by simp)) _ (inRange_add' (by simp))]
    exact hpl 0 hi
  · rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf d.dmem (x.vtSlot + BitVec.ofNat 64 0) 8) = _
    rw [add_ofNat_zero, wordOf_congr (d' := x.m0.dmem) fun i hi ↦
      hk (q := (x.vtSlot, 8)) (mem (by simp [Ctx.vtSlot])) _ (inRange_add' hi)]
    rw [show wordOf x.m0.dmem x.vtSlot 8 = x.s.entry.toBitVec.toNat from hvt.1.2, ofNat_toNat']

/-- **The head's machine is `headS`'s.** -/
theorem match_head {k : Nat} {G : BitVec 64 → Prop} {σ : RtState} {t : Nat} {d : MachineData}
    (hd : Head x G σ t d) : Match (x.headEnv k d) x.L.headS d := by
  obtain ⟨l1, l2, -, -, -, l3, -, l4, l5, l6, -, -, -⟩ := h.head_loads (k := k) hd.keep
  have z : ∀ a : BitVec 64, a = a + BitVec.ofInt 64 0 := fun a ↦ (BitVec.add_zero a).symm
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · show reg d .rsp = x.F + BitVec.ofInt 64 8
    rw [hd.rsp]; rfl
  · show reg d x.L.eR = x.e + BitVec.ofInt 64 0
    rw [hd.re]; exact z _
  · show (x.headEnv k d).load 1 8 8 = x.view + BitVec.ofInt 64 0
    rw [l2]; exact z _
  · show (x.headEnv k d).load 1 0 8 = x.clp + BitVec.ofInt 64 0
    rw [l1]; exact z _
  · show (x.headEnv k d).load 3 0 8 = x.hs + BitVec.ofInt 64 0
    rw [l3]; exact z _
  · show (x.headEnv k d).load 4 16 8 = x.pf + BitVec.ofInt 64 0
    rw [l5]; exact z _
  · show (x.headEnv k d).load 4 24 8 = x.pl + BitVec.ofInt 64 0
    rw [l6]; exact z _
  · show (x.headEnv k d).load 4 8 8 = x.s.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40)
    rw [l4, BitVec.add_assoc, show BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40) = 0#64 by decide,
      BitVec.add_zero]

end Ctx.Ok

end

end

end ProverX64V3Clmul.Ntt.HandOver
