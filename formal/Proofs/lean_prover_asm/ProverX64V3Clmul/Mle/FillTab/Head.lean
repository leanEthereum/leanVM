module

public import ProverX64V3Clmul.Mle.FillTab.Disp
public import ProverX64V3Clmul.Mle.FillDbl.Proof
public import ProverX64V3Clmul.Mle.EqTabSer.Proof
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Pool.GPowers.Fill
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s entry (x86-64)

The entry's walk (`wEntry`): the six pushes, `184` bytes of locals, `len` saved at `F + 96`, the
assert `len = 2^n` (else `assert_failed`, a stop), then

- below `2^16` entries, the epilogue and a tail jump to `fill_eq_doubling`, which meets
  `FillTabPost` from there (`tail_spec`: no runtime call, memory changed only on the stack and in
  `out`);
- else `n ≤ 9` to `panic_fmt` (a stop), or `malloc(24 · 2^10)` for `low` (`AtLow`).

The frame's region (`fb m0`, `248` bytes) is the `240` bytes below the entry's RSP and its return
address; `F = fb m0 + 8` is RSP between the entry and the epilogue.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre FillDblPost oneConst spill32 spill16 eAt_of_agree
  not_inRange_of_apart)
open ProverX64V3Clmul.Calib (frame_noWrap frame_add load_ret stackBelow_toNat)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll keepsAll)
open ProverX64V3Clmul.KeccakGkr (Frame)

@[expose] public section

/-- The frame's region: `240` below the entry's RSP. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 levelBytes

/-- The callee-saved register pushed at the frame's offset `192 + 8 j`. -/
def pushedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

/-- **The entry's words the frame keeps**: the return address and the pushed registers. -/
structure Saves (m0 : MachineData) (d : DataMem) : Prop where
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  push : ∀ j < 6, WordAt d (fb m0 + BitVec.ofNat 64 (192 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat

/-- The end of a run of `fill_eq_table` from `m0`: back with `FillTabPost`, or at a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (r : List E) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ FillTabPost rt S σ X lines r m0 st.data) ∨
    AtStop st

end

/-! ## The entry's facts -/

theorem entryTail : wEntry.S3.mem = [⟨0, 128, 8, .bin .shl .W64 (.lit 1) (.reg .rsi)⟩,
      ⟨0, 104, 8, .reg .rcx⟩, ⟨0, 192, 8, .reg .rbx⟩, ⟨0, 200, 8, .reg .r12⟩,
      ⟨0, 208, 8, .reg .r13⟩, ⟨0, 216, 8, .reg .r14⟩, ⟨0, 224, 8, .reg .r15⟩,
      ⟨0, 232, 8, .reg .rbp⟩] ∧
    wEntry.S3.reg .rsp = some (.ptr 0 240) ∧
    keepsAll wEntry.S3 [.rbx, .rbp, .r12, .r13, .r14, .r15, .rdi, .rsi, .rdx, .rcx] = true := by
  heavy_decide

theorem entryMalloc : wEntry.S2.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .reg .rdx⟩,
      ⟨0, 128, 8, .bin .shl .W64 (.lit 1) (.reg .rsi)⟩, ⟨0, 104, 8, .reg .rcx⟩,
      ⟨0, 192, 8, .reg .rbx⟩, ⟨0, 200, 8, .reg .r12⟩, ⟨0, 208, 8, .reg .r13⟩,
      ⟨0, 216, 8, .reg .r14⟩, ⟨0, 224, 8, .reg .r15⟩, ⟨0, 232, 8, .reg .rbp⟩] ∧
    wEntry.S2.reg .rsp = some (.ptr 0 0) ∧ wEntry.S2.reg .rdi = some (.lit 24576) ∧
    wEntry.S2.reg .rbx = some (.reg .rcx) ∧ wEntry.S2.reg .rbp = some (.reg .rsi) ∧
    wEntry.S2.reg .r12 = some (.reg .rdi) ∧ keepsAll wEntry.S2 [.r13, .r14, .r15] = true := by
  heavy_decide

theorem pushes_find : ∀ j < 6, ∀ t < 8, findWrite 0 (192 + 8 * j + t) wEntry.S2.mem =
    some (.reg (pushedAt j), t) := by
  heavy_decide

theorem out_find : ∀ t < 8, findWrite 0 (16 + t) wEntry.S2.mem = some (.reg .rdx, t) := by
  heavy_decide

theorem entry_writes : (∀ w ∈ wEntry.S2.mem, w.r = 0 ∧ w.off + w.n ≤ 240) ∧
    ∀ w ∈ wEntry.S3.mem, w.r = 0 ∧ w.off + w.n ≤ 240 := by
  heavy_decide

theorem entry_stops : wEntry.S0.reg .rsp = some (.ptr 0 8) ∧ wEntry.S1.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-! ## Geometry -/

open ProverX64V3Clmul.Mle.EqTabSer (toNat_add apart_of_out toNat_sub_of Mapped.sub
  eq_add_of_inRange)

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- The entry's geometry: the stack, the frame's region. -/
theorem FillTabPre.geo (h : FillTabPre rt S Sc σ X lines r m0) :
    levelBytes * (r.length / 10 + 1) + Sc ≤ S ∧ 160 ≤ Sc ∧ S ≤ (rspOf m0).toNat ∧
      (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ (fb m0).toNat = (rspOf m0).toNat - 240 ∧
      (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rt
  have hS := h.hS
  have hSc := h.hSc
  unfold stackFor levelBytes at hS
  have h240 : 240 ≤ (rspOf m0).toNat := by
    have : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  exact ⟨hS, hSc, h1, h2, stackBelow_toNat h240, toNat_sub_of h1⟩

/-- A byte of the stack, by `toNat`. -/
theorem FillTabPre.scratchRet_iff (h : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64} :
    scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨-, -, h1, h2, -, h6⟩ := h.geo
  unfold scratchRet
  rw [Runtime.inRange_iff (by rw [h6]; omega), h6]
  omega

/-- **An area's byte** is off the stack. -/
theorem Area.byte {a : BitVec 64} {n : Nat} (ha : Area S σ X lines m0 a n)
    (h : FillTabPre rt S Sc σ X lines r m0) {i : Nat} (hi : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i ∧ ¬ scratchRet m0 S (a + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, h1, h2, -, h6⟩ := h.geo
  have hnw := ha.2.1
  have hap := ha.2.2.1
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [h6] at hap
  have ht : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add (by omega)
  refine ⟨ht, fun hs ↦ ?_⟩
  rw [h.scratchRet_iff, ht] at hs
  omega

/-- The frame's region is the stack's. -/
theorem FillTabPre.fb_scratch (h : FillTabPre rt S Sc σ X lines r m0) {q : BitVec 64}
    (hq : InRange (fb m0) 248 q) : scratchRet m0 S q := by
  obtain ⟨hS, -, h1, h2, h5, -⟩ := h.geo
  rw [Runtime.inRange_iff (by rw [h5]; omega), h5] at hq
  rw [h.scratchRet_iff]
  unfold levelBytes at hS
  have : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The frame's region is data memory. -/
theorem FillTabPre.fb_mapped (h : FillTabPre rt S Sc σ X lines r m0) : Mapped m0.dmem (fb m0) 248 := by
  obtain ⟨hS, -, h1, h2, h5, h6⟩ := h.geo
  unfold levelBytes at hS
  have : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact Mapped.sub h.rt.1.2.2 (by rw [h5, h6]; omega) (by rw [h5, h6]; omega) (by rw [h6]; omega)

/-- A byte of a run apart from the GOT is apart from it. -/
theorem gotApart_byte {a : BitVec 64} {n j : Nat} (h : GotApart a n) (hnw : NoWrap a n)
    (hj : j < n) : GotApart (a + BitVec.ofNat 64 j) 1 := fun l hl i hi hin ↦
  h l hl i hi (by rw [eq_of_inRange_one hin]; exact EqTabSer.inRange_add hnw hj)

omit [Kraken.Labels] in
theorem inRange_self (x : BitVec 64) : InRange x 1 x := by
  unfold InRange
  simp

/-- **A run that only writes bytes the runtime does not own, off its GOT** keeps the runtime's
state: a `Frame` to the same `σ`. -/
theorem frame_of_same {T : Nat} {m m' : MachineData} {W G : BitVec 64 → Prop} (h : RtPre rt T σ m)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W G m m' := by
  obtain ⟨-, hinv, hla, -, hgs, -⟩ := h
  exact ⟨hk, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp, LiveApart.of_kept hla hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun p hp ↦ .inl hp,
    GotSlots.of_sameOutside hgs hw hgot⟩

/-- **The end without a runtime call**: from the entry to `m'`, the callee-saved registers and
mapped memory kept, the direction flag clear, `out[x] = eq(r, x)`, memory changed only on the stack
and in `out`: `FillTabPost`. -/
theorem post_of_same (h : FillTabPre rt S Sc σ X lines r m0) {m' : MachineData}
    (hsv : Saved m0 m') (hdf : m'.df = false)
    (hval : ∀ x < 2 ^ r.length,
      EAt m'.dmem (reg m0 .rdx + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x))
    (hs : SameOutside m0.dmem m'.dmem
      (fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdx) (24 * 2 ^ r.length) q)) :
    FillTabPost rt S σ X lines r m0 m' := by
  have hout : ∀ q, InRange (reg m0 .rdx) (24 * 2 ^ r.length) q →
      ¬ σ.own q ∧ ¬ X.Shared lines m0.dmem q ∧ GotApart q 1 := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ⟨(h.out.2.2.2.2 j hj).1, (h.out.2.2.2.2 j hj).2, gotApart_byte h.out.2.2.2.1 h.out.2.1 hj⟩
  have hscr : ∀ q, scratch m0 S q → scratchRet m0 S q := fun q hq ↦ by
    unfold scratch at hq
    unfold scratchRet
    unfold InRange at hq ⊢
    omega
  refine ⟨hsv, hdf, hval, σ, lines, frame_of_same h.rt hsv.2 (fun q hq ↦ hs q fun h' ↦ hq (h'.elim .inl fun h ↦ .inr (.inl h)))
    (fun q hq ↦ ?_) (fun l hl i hi hq ↦ ?_), fun b hb _ _ ↦ hb,
    fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩), ?_⟩
  · rcases hq with hq | hq | hq
    · exact h.rt.2.2.2.1 q (hscr q hq)
    · exact (hout q hq).1
    · exact (h.disp.own q (.inl hq)).1
  · rcases hq with hq | hq | hq
    · exact h.rt.2.2.2.2.2 l hl i hi (hscr _ hq)
    · exact h.out.2.2.2.1 l hl i hi hq
    · exact (h.disp.own _ (.inl hq)).2 l hl i hi (inRange_self _)
  · have hag : ∀ q, X.Shared lines m0.dmem q → m'.dmem.get? q = m0.dmem.get? q := fun q hq ↦
      hs q fun h' ↦ h'.elim (fun hs' ↦ h.stack q (hscr q hs') hq) fun ho ↦ (hout q ho).2.1 hq
    exact ⟨DispAt.of_agree h.disp hsv.2 hag (fun q hq ↦ (h.disp.own q hq).1)
      fun i hi ↦ (h.disp.tls i hi).2.1, fun hT q hq ↦ hag q (Disp.shared_of_array hT hq)⟩

end

/-! ## A call of a stop entry -/

public section

variable [Host] {k : Nat}

/-- **A walk to a call of a stop entry** ends at the stop. -/
theorem stop_of_walk (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env stopS st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  exact walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun st' h ↦ .done _ (hR _ (h.2.2.call_stop fun st hpc ↦ ⟨l, hl, hpc⟩)), trivial⟩

end

/-! ## The entry -/

public section

variable [Host] {k kf : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **At `malloc(24 · 2^10)` for `low`**: RSP the frame's base `F - 8`, `len = 2^n` in RBX, `n` in
RBP, `r` in R12, `out` at `F + 8`; memory the entry's but the frame. -/
structure AtLow (k : Nat) (r : List E) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "malloc"
  ret : retOf st.data = Host.addrOf (k + 36)
  rsp : rspOf st.data = fb m0
  rdi : reg st.data .rdi = BitVec.ofNat 64 24576
  rbx : reg st.data .rbx = BitVec.ofNat 64 (2 ^ r.length)
  rbp : reg st.data .rbp = BitVec.ofNat 64 r.length
  r12 : reg st.data .r12 = reg m0 .rdi
  keep : ∀ q ∈ [Reg64.r13, .r14, .r15], reg st.data q = reg m0 q
  df : st.data.df = false
  n16 : 16 ≤ r.length
  out : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (reg m0 .rdx).toNat
  saves : Saves m0 st.data.dmem
  same : SameOutside m0.dmem st.data.dmem (InRange (fb m0) 240)
  kept : Kept m0.dmem st.data.dmem

theorem FillTabPre.len_lt (hpre : FillTabPre rt S Sc σ X lines r m0) : r.length < 60 := by
  have h := hpre.out.2.1
  unfold NoWrap at h
  by_contra hc
  have : 2 ^ 60 ≤ 2 ^ r.length := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- An area's bytes outside the frame are the entry's in a memory that agrees off the frame. -/
theorem Area.keep {a : BitVec 64} {n : Nat} (ha : Area S σ X lines m0 a n)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {d : DataMem}
    (hs : SameOutside m0.dmem d (InRange (fb m0) 240)) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := fun i hi ↦
  hs _ fun hin ↦ (ha.byte hpre hi).2 (hpre.fb_scratch (by unfold InRange at hin ⊢; omega))

/-- An area is apart from the `j + 8` bytes below the entry's RSP and its return address. -/
theorem Area.apart_below {a : BitVec 64} {n : Nat} (ha : Area S σ X lines m0 a n)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {j : Nat} (hj : j ≤ S) :
    Apart (rspOf m0 - BitVec.ofNat 64 j) (j + 8) a n := by
  obtain ⟨-, -, h1, h2, -, h6⟩ := hpre.geo
  have hap := ha.2.2.1
  unfold Apart at hap ⊢
  rw [h6] at hap
  rw [toNat_sub_of (by omega)]
  omega

/-- A run below the entry's RSP is on the stack. -/
theorem FillTabPre.scratch_of (hpre : FillTabPre rt S Sc σ X lines r m0) {b q : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat)
    (hq : InRange b n q) : scratch m0 S q := by
  obtain ⟨-, -, hR, hR8, -, hsb⟩ := hpre.geo
  rw [Runtime.inRange_iff (by omega)] at hq
  unfold scratch
  rw [Runtime.inRange_iff (by rw [hsb]; omega), hsb]
  omega

omit [Host] in
/-- A walk whose writes are in the frame's `240` bytes below the entry's RSP writes nothing else. -/
theorem not_written {env : Env} {S' : SState} (hb : env.regions[0]? = some (fb m0, 248))
    (hwr : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 240) (hfb : (fb m0).toNat + 248 ≤ 2 ^ 64)
    {a : BitVec 64} (ha : ¬ InRange (fb m0) 240 a) : ¬ Written env S' a := by
  rintro ⟨w, hw, b, sz, hb', h1, h2⟩
  obtain ⟨hr, hn⟩ := hwr w hw
  rw [hr, hb] at hb'
  cases hb'
  exact ha ((Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)

/-- **The entry**: `n < 16` meets the contract through `fill_eq_doubling`, the asserts stop, and
`n ≥ 16` reaches `malloc` for `low` (`AtLow`). -/
theorem head (hp : Placed code k) (hpF : Placed Field.MultilinearFillEqDoubling.code kf)
    (hdk : DfKept) (hpre : FillTabPre rt S Sc σ X lines r m0)
    (cont : ∀ st, AtLow k r m0 st → Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st) :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) ⟨m0, Kraken.label! entryLabel⟩ := by
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hn60 := hpre.len_lt
  have hFmap := hpre.fb_mapped
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  obtain ⟨hst0, hinv, hlive, -, hgot, hgoff⟩ := hpre.rt
  obtain ⟨hGw, hGnw, -⟩ := hgot.1 "malloc" (by simp [runtimeSyms])
  let env0 : Env := { Env.ofMachine m0 [(fb m0, 248), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 36)).toBitVec with roRegions := [1] }
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFmap, hFnw⟩, ⟨hGw.1, hGnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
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
    exact apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦
      hgoff "malloc" (by simp [runtimeSyms]) j hj (hpre.fb_scratch hin)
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
      Nat.zero_add, hGw.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  have hrsp8 : ∀ {S' : SState} {d : MachineData}, Match env0 S' d → S'.reg .rsp = some (.ptr 0 8) →
      reg d .rsp - 8#64 = fb m0 := fun {S' d} hm h ↦ by
    show d.regs.get64 .rsp - 8#64 = fb m0
    rw [hm.regs _ _ h]
    show fb m0 + BitVec.ofInt 64 8 - 8#64 = fb m0
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
  have hfb8 : ∀ d : MachineData, Kept m0.dmem d.dmem → reg d .rsp - 8#64 = fb m0 →
      Mapped d.dmem (reg d .rsp - 8#64) 8 ∧ NoWrap (reg d .rsp - 8#64) 8 := fun d hk he ↦ by
    rw [he]
    exact ⟨Mapped.of_kept (Mapped.sub hFmap le_rfl (by omega) (by omega)) hk,
      by unfold NoWrap; rw [hfb]; omega⟩
  refine walk_then hp wEntry hwf0 (by simp [AllOf, Stop.RetOk, env0]) rfl hm0
    ⟨fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, trivial⟩
  · -- The assert fails: `assert_failed`.
    obtain ⟨hm, -, hpc⟩ := h
    have := hfb8 st.data (hm.kept_ro hwf0) (hrsp8 hm entry_stops.1)
    exact stop_of_walk hp wStop328 (by simp [stopEntries]) hpc this.1 this.2 fun st h ↦ .inr h
  · -- `n ≤ 9`: `panic_fmt`.
    obtain ⟨hm, -, hpc⟩ := h
    have := hfb8 st.data (hm.kept_ro hwf0) (hrsp8 hm entry_stops.2)
    exact stop_of_walk hp wStop335 (by simp [stopEntries]) hpc this.1 this.2 fun st h ↦ .inr h
  · -- `malloc` for `low`.
    obtain ⟨hm, hc, hpc⟩ := h
    obtain ⟨hmem, hsp, hdi, hbx, hbp, h12, hkeep⟩ := entryMalloc
    have hk := hm.kept_ro hwf0
    have hsame : SameOutside m0.dmem st.data.dmem (InRange (fb m0) 240) := fun q hq ↦
      hm.get?_mem0_ro hwf0 (not_written rfl entry_writes.1 (by rw [hfb]; omega) hq)
    have hpow : 2 ^ r.length < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hn16 : 16 ≤ r.length := by
      simp only [CondsOk, AllOf, and_true] at hc
      obtain ⟨-, hc2, -⟩ := hc
      change (!CmpOp.apply .ult .W64 (reg m0 .rcx) (BitVec.ofNat 64 65536)) = true at hc2
      rw [hpre.rcx, ProverX64V3Clmul.Trace.ult_apply hpow (by decide)] at hc2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc2
      by_contra hlt
      have : 2 ^ r.length ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact cont st {
      pc := hpc.1
      ret := hpc.2
      rsp := by
        show st.data.regs.get64 .rsp = _
        rw [hm.regs _ _ hsp]
        show fb m0 + BitVec.ofInt 64 0 = fb m0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rdi := hm.regs _ _ hdi
      rbx := (hm.regs _ _ hbx).trans hpre.rcx
      rbp := (hm.regs _ _ hbp).trans hpre.rsi
      r12 := hm.regs _ _ h12
      keep := fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq
      df := hm.df.trans hpre.df
      n16 := hn16
      out := FillDbl.wordAt_of_find hm rfl (by omega) out_find
      saves := ⟨fun j hj ↦ hsame _ fun hin ↦ by
          rw [Runtime.inRange_iff (by rw [hfb]; omega), hfb, toNat_add (by omega)] at hin
          omega,
        fun j hj ↦ FillDbl.wordAt_of_find hm rfl (by omega) (pushes_find j hj)⟩
      same := hsame
      kept := hk }
  · -- Below `2^16` entries: `fill_eq_doubling`.
    obtain ⟨hm, hc, hpc⟩ := h
    obtain ⟨hmem, hsp, hkeep⟩ := entryTail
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
    have hfill : FillDblPre r st.data := {
      rAt := by
        rw [hreg .rdi (by simp)]
        exact fun i hi ↦ eAt_of_agree (hpre.rAt i hi) fun t ht ↦ by
          rw [FillDbl.addr_ofNat_add]
          exact hpre.rA.keep hpre hsame _ (by omega)
      rsi := (hreg .rsi (by simp)).trans hpre.rsi
      nwR := by rw [hreg .rdi (by simp)]; exact hpre.rA.2.1
      rcx := (hreg .rcx (by simp)).trans hpre.rcx
      out := by rw [hreg .rdx (by simp)]; exact NativeRustcX64.Mapped.of_kept hpre.out.1 hk
      nwO := by rw [hreg .rdx (by simp)]; exact hpre.out.2.1
      one := hpre.one.of_agree fun i hi ↦ hpre.oneA.keep hpre hsame i hi
      nwOne := hpre.oneA.2.1
      s32 := hpre.s32.of_agree fun i hi ↦ hpre.s32A.keep hpre hsame i hi
      s32A := hpre.s32Al
      nwS32 := hpre.s32A.2.1
      s16 := hpre.s16.of_agree fun i hi ↦ hpre.s16A.keep hpre hsame i hi
      s16A := hpre.s16Al
      nwS16 := hpre.s16A.2.1
      stack := by
        refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, ?_⟩
        rw [hrsp]
        exact NativeRustcX64.Mapped.of_kept (Mapped.sub hst0.2.2 (by rw [h152, hsb]; omega)
          (by rw [h152, hsb]; omega) (by rw [hsb]; omega)) hk
      apOF := by rw [hreg .rdx (by simp), hsbs]; exact (hpre.out.apart_below hpre (by omega)).symm
      apOR := fun h ↦ by rw [hreg .rdx (by simp), hreg .rdi (by simp)]; exact hpre.apOR h
      apFR := by rw [hsbs, hreg .rdi (by simp)]; exact hpre.rA.apart_below hpre (by omega)
      apOOne := by rw [hreg .rdx (by simp)]; exact hpre.apOConst.1
      apOS32 := by rw [hreg .rdx (by simp)]; exact hpre.apOConst.2.1
      apOS16 := by rw [hreg .rdx (by simp)]; exact hpre.apOConst.2.2
      apFOne := by rw [hsbs]; exact hpre.oneA.apart_below hpre (by omega)
      apFS32 := by rw [hsbs]; exact hpre.s32A.apart_below hpre (by omega)
      apFS16 := by rw [hsbs]; exact hpre.s16A.apart_below hpre (by omega) }
    obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    refine df_then hdk (FillDbl.fill_eq_doubling_spec hpF r d hfill) fun st' ⟨hpc', hrsp', hpost⟩
      hdf' ↦ .done _ (.inl ⟨?_, ?_, ?_⟩)
    · rw [hpc']
      exact retOf_congr hrsp fun j hj ↦ hsame _ fun hin ↦ by
        rw [Runtime.inRange_iff (by rw [hfb]; omega), hfb, toNat_add (by omega)] at hin
        omega
    · rw [hrsp', hrsp]
    · obtain ⟨hval, hs, hsv⟩ := hpost
      refine post_of_same hpre ⟨fun q hq ↦ (hsv.1 q hq).trans ?_, fun q h ↦ hsv.2 q (hk q h)⟩
        (hdf'.trans (hm.df.trans hpre.df)) (fun x hx ↦ by
          have := hval x hx
          rwa [hreg .rdx (by simp)] at this) fun q hq ↦ ?_
      · cases q <;> simp [calleeSaved] at hq <;> exact hreg _ (by simp)
      · rw [hs q fun h' ↦ h'.elim (fun ho ↦ hq (.inr (by rwa [hreg .rdx (by simp)] at ho)))
          fun hst ↦ by
            rw [hsbs] at hst
            exact hq (.inl (hpre.scratch_of (by rw [h152]; omega) (by rw [h152]; omega) hst))]
        exact hsame q fun hin ↦ hq (.inl (hpre.scratch_of (by rw [hfb]; omega)
          (by rw [hfb]; omega) hin))

end

end ProverX64V3Clmul.Mle.FillTab
