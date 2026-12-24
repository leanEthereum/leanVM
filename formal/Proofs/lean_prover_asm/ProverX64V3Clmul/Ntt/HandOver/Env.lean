module

public import ProverX64V3Clmul.Ntt.HandOver.Rows
public import ProverX64V3Clmul.Ntt.HandOver.Walks
public import ProverX64V3Clmul.Pool.Basic

/-!
# `hand_over`'s closure: the walks' environments

- `entryEnv`: the entry's, the frame (40 bytes, `F` 32 below the entry's RSP) and the word at RDI;
- `headEnv k d`: the head's, at the machine `d`: the frame and the job's words the closure reads (the
  environment's two words, the view, the captures' word, the captures, `first_row`, `log_rows`, the
  sink's `call` slot), read only; the division's quotient and remainder its variables `0` and `1`;
  the return address the sink's call's, directive `30`;
- `retEnv d`: after the sink's call, the frame; `stEnv k d`: at the panic's site, the word below RSP.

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
  [(x.F, 40), (x.e, 16), (x.view, 24), (x.clp, 8), (x.hs, 32), (x.pf, 8), (x.pl, 1), (x.vtSlot, 8)]

/-- The division's quotient and remainder. -/
def divVars (i : Nat) : BitVec 64 :=
  if i = 0 then BitVec.ofNat 64 (x.len / x.chunk) else BitVec.ofNat 64 (x.len % x.chunk)

/-- The head's environment at `d`. -/
def headEnv [Host] (k : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d x.regionsH x.divVars (Host.addrOf (k + 30)).toBitVec with roRegions := [1, 2, 3, 4, 5, 6, 7] }

/-- The entry's environment. -/
def entryEnv : Env := { Env.ofMachine x.m0 [(x.F, 40), (x.env, 8)] with roRegions := [1] }

/-- After the sink's call. -/
def retEnv (d : MachineData) : Env := Env.ofMachine d [(x.F, 40)]

/-- At the panic's site. -/
def stEnv [Host] (k : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(x.F, 8)] (fun _ ↦ 0) (Host.addrOf (k + 72)).toBitVec

/-- The pushed registers in the frame: RBX, R14, R15 at `F + 8` to `F + 24`. -/
def Pushed (d : DataMem) : Prop :=
  KeccakF.WordAt d (x.F + 8#64) (reg x.m0 .rbx) ∧ KeccakF.WordAt d (x.F + 16#64) (reg x.m0 .r14) ∧
    KeccakF.WordAt d (x.F + 24#64) (reg x.m0 .r15)

end Ctx

/-- **The loop's head**, task `t`, the calls so far leaving `G` unstated and the runtime at `σ`. -/
structure Head [Kraken.Labels] (x : Ctx) (G : BitVec 64 → Prop) (σ : RtState) (t : Nat) (d : MachineData) :
    Prop where
  lo : x.c.start ≤ t
  hi : t < x.c.stop
  r14 : reg d .r14 = BitVec.ofNat 64 t
  rbx : reg d .rbx = BitVec.ofNat 64 x.c.stop
  r15 : reg d .r15 = x.e
  rsp : reg d .rsp = x.F + 8#64
  saved : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg d r = reg x.m0 r
  pushed : x.Pushed d.dmem
  keep : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p
  acc : Acc x.rt x.S x.σ0 x.T x.lines x.m0 x.j x.J x.H G σ d.dmem (x.E t)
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

theorem regionsH_tail {x : Ctx} : ∀ q ∈ x.regionsH.tail, q ∈ x.rs ∧ 0 < q.2 := by
  intro q hq
  simp only [Ctx.regionsH, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Ctx.rs, Ctx.vtSlot]

theorem regionsH_eq (x : Ctx) : x.regionsH = (x.F, 40) :: x.regionsH.tail := rfl

section
variable [Host] {x : Ctx}

namespace Ctx.Ok

variable (h : x.Ok)
include h

theorem F_nw : x.F.toNat + 40 ≤ 2 ^ 64 := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss; omega

/-- The frame is on the claim's stack. -/
theorem frame_stack {i : Nat} (hi : i < 40) : scratchRet x.m0 x.S (x.F + BitVec.ofNat 64 i) := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [h.scratchRet_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame's bytes below `32` are the claim's scratch stack. -/
theorem frame_scratch {i : Nat} (hi : i < 32) : scratch x.m0 x.S (x.F + BitVec.ofNat 64 i) := by
  have := h.F_toNat; have := h.rsp_lt; have := h.S_le; have := h.ss
  rw [h.scratch_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A region of the job's is data memory at `d`, which keeps the entry's mapped memory. -/
theorem rs_mapped_at {d : DataMem} (hk : Kept x.m0.dmem d) {q : BitVec 64 × Nat} (hq : q ∈ x.rs) :
    Mapped d q.1 q.2 := fun _ hi ↦ hk _ (rs_mapped h.inv ⟨q, hq, inRange_add' hi⟩)

/-- **The head's environment is well formed.** -/
theorem headEnv_wf {k : Nat} {d : MachineData} (hk : Kept x.m0.dmem d.dmem) : (x.headEnv k d).WFRo := by
  have hF := h.F_nw
  refine Env.wf_of_ro (allOf_of_forall fun q hq ↦ ?_) ?_
  · change q ∈ x.regionsH at hq
    rw [regionsH_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fun i hi ↦ hk _ (h.stack_safe (h.frame_stack hi)).2.2.1, by unfold NoWrap; omega⟩
    · obtain ⟨hmem, -⟩ := regionsH_tail q hq
      exact ⟨h.rs_mapped_at hk hmem, h.nw q hmem⟩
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
    exact apart_of_ne hF (by decide) hpos fun i hi j hj he ↦
      h.stackJ _ (h.frame_stack hi) (.inl ⟨(b', n'), hmem, he ▸ inRange_add' hj⟩)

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
    (hd : Head x G σ t d) : Match (x.headEnv k d) headS d := by
  obtain ⟨l1, l2, -, -, -, l3, -, l4, l5, l6, -, -, -⟩ := h.head_loads (k := k) hd.keep
  have z : ∀ a : BitVec 64, a = a + BitVec.ofInt 64 0 := fun a ↦ (BitVec.add_zero a).symm
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · show reg d .rsp = x.F + BitVec.ofInt 64 8
    rw [hd.rsp]; rfl
  · show reg d .r15 = x.e + BitVec.ofInt 64 0
    rw [hd.r15]; exact z _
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

/-- **The entry's environment is well formed.** -/
theorem entryEnv_wf : x.entryEnv.WFRo := by
  have hF := h.F_nw
  have hmem : (x.env, 8) ∈ x.rs := by simp [Ctx.rs]
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ (h.stack_safe (h.frame_stack hi)).2.2.1, by unfold NoWrap; omega⟩,
    ⟨rs_mapped_at h (fun _ hp ↦ hp) hmem, h.nw _ hmem⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  change [(x.F, 40), (x.env, 8)][r]? = some (b, n) at h1
  change [(x.F, 40), (x.env, 8)][r']? = some (b', n') at h2
  change r ∉ [1] at hr
  have hr2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2' := (List.getElem?_eq_some_iff.mp h2).1
  simp only [List.mem_singleton, List.length_cons, List.length_nil] at hr hr2 hr2'
  obtain rfl : r = 0 := by omega
  obtain rfl : r' = 1 := by omega
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  exact apart_of_ne hF (by decide) (by decide) fun i hi j hj he ↦
    h.stackJ _ (h.frame_stack hi) (.inl ⟨(x.env, 8), hmem, he ▸ inRange_add' hj⟩)

omit [Host] h in
theorem F_add32 : x.F + BitVec.ofInt 64 32 = rspOf x.m0 := by
  show rspOf x.m0 - 32#64 + BitVec.ofInt 64 32 = _
  rw [show BitVec.ofInt 64 32 = 32#64 by decide, BitVec.sub_add_cancel]

/-- **The entry's machine is `entryS`'s.** -/
theorem match_entry : Match x.entryEnv entryS x.m0 :=
  match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨F_add32.symm, by
    show reg x.m0 .rdi = x.env + BitVec.ofInt 64 0
    rw [h.pre.1]; exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial

end Ctx.Ok

end

end

end ProverX64V3Clmul.Ntt.HandOver
