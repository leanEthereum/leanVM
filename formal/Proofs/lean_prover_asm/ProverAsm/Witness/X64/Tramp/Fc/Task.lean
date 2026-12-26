module

public import ProverAsm.Witness.X64.Tramp.Fc.Calls
public import ProverAsm.Witness.X64.Tramp.Fc.Stops
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: a task's allocations

`head_c49`: from the task loop's head, the call of `calloc` for the task's inputs reaches `c49`,
with the inputs' block (ghost `32`) the trampoline's newest, or `0` (a failed allocation, which the
walk from `c49` takes to `handle_error`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A block of `102400` bytes the trampoline allocated at `p` (`0` for a failure), the runtime now
with it on top of the blocks `bs`. -/
def Alloc [Kraken.Labels] (x : Ctx) (p : BitVec 64) (bs : List (BitVec 64 × Nat)) (d : DataMem) :
    Prop :=
  (p = 0 ∧ x.RtNow bs d) ∨
    (p ≠ 0 ∧ Mapped d p 102400 ∧ NoWrap p 102400 ∧ x.RtNow ((p, 102400) :: bs) d)

/-- At `c52`, the gather's start: the head's facts, the slots' array (ghost `30`), the inputs'
block, allocated. -/
def P52 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start (g 25).toNat d.dmem ∧ d.df = false ∧ g 30 = x.arr ∧
    g 32 ≠ 0 ∧ Mapped d.dmem (g 32) 102400 ∧ NoWrap (g 32) 102400 ∧
    x.RtNow [(g 32, 102400)] d.dmem

/-- At `c49`: the head's facts, the inputs' allocation. -/
def P49 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start (g 25).toNat d.dmem ∧ d.df = false ∧
    Alloc x (g 32) [] d.dmem

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte the cut's walk wrote in the frame region is on the claim's stack. -/
theorem Ok.frameLim (hx : Ok x) {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64}
    (h20 : g 20 = x.fr - 8#64) {d : MachineData} {lo hi : Nat} (hhi : hi ≤ 1416) {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(4, lo, hi)] a) : scratchRet x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  have : (c.regions g)[4]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs] at this
  simp only [rs9, rs6, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  exact hx.frameIn (b := b) (by rw [← this.1, h20]) (lo := lo) (hi := hi) hhi h1 h2

/-- The ghosts after a call with the result `(.rax, j)` and no other: the others as before. -/
theorem gC_other {env : Env} {d : MachineData} {j i : Nat} (h : i ≠ j) :
    gC [] [(.rax, j)] [] env d i = env.vars i := by
  simp only [gC_rax, h, ↓reduceIte, sv, List.lookup, Option.getD_none]
  rfl

/-- **The inputs' allocation**: from the head, the call of `calloc` reaches `c49`. -/
theorem head_c49 (hp : Placed code k) (hx : Ok x) (hcal : CallocSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hh x) c49 (P49 x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨hb, ht, hrt, hext, hdf⟩ := hA.p
  have f20 := hb.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := head.envAt k g st.data
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ wHead_regs.1]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 20) (n := 1416) rfl, f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8)]) wHead_within
  have hWs : ∀ a, InLim env [(4, 0, 8)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.frameLim (c := head) rfl f20 (by decide) h
  have hwr : (g 25).toNat ≤ x.written := by have := ht.2.1; have := hx.inside; omega
  have hrt1 := hrt.frame (hm.kept_ro hA.wf) hW fun a h ↦ hx.stackOff (hWs a h)
  have hext1 := hext.frame hwr hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h)
  have eg : ∀ d i, i ≠ 32 → gC [] [(.rax, 32)] [] env d i = g i := fun d i h ↦ gC_other h
  have hrdi : NativeRustcX64.reg st1.data .rdi = 102400#64 := hm.regs .rdi _ wHead_regs.2.1
  have hrsi : NativeRustcX64.reg st1.data .rsi = 1#64 := hm.regs .rsi _ wHead_regs.2.2
  have hpc' : Stop.Ok env k st1 (.call "calloc" c49.i) := hpc
  refine (calloc_call (A := head) (B := c49) (σc := []) (j := 32) (lim := [(4, 0, 8)])
    (S := wHead.S0) (H' := Hh x) (P' := P49 x) hx hcal hA rfl rfl hb hm hpc' hrsp hrdi hrsi hrt1
    (hm.df.trans hdf) wHead_call rfl rfl rfl (by decide) (fun _ _ ↦ rfl) (fun d a h ↦ ?_)
    fun st2 hres ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) wHead_cov h)
    · refine .inr (.inl ?_)
      show x.Exts x.start (gC [] [(.rax, 32)] [] env d 25).toNat a
      rw [eg d 25 (by decide)]
      exact h
  · obtain ⟨halloc, hs2, -, hdf2⟩ := hres
    obtain ⟨⟨f20', f21⟩, f26, f22, f23, f24, f28⟩ := hb
    have e := eg st2.data
    refine ⟨⟨⟨(e 20 (by decide)).trans f20', (e 21 (by decide)).trans f21⟩,
      (e 26 (by decide)).trans f26, (e 22 (by decide)).trans f22, (e 23 (by decide)).trans f23,
      (e 24 (by decide)).trans f24, (e 28 (by decide)).trans f28⟩, ?_, ?_, hdf2, ?_⟩
    · rw [TaskG, e 25 (by decide), e 29 (by decide)]
      exact ht
    · rw [e 25 (by decide)]
      refine hext1.frame hwr hs2 fun a h hin ↦ ?_
      have ho := hx.extOff a hin
      rcases h with h | h | h
      · exact ho.2.1 h
      · have := hx.extMapped
        obtain ⟨i, hi, rfl⟩ := Tramp.eq_add_of_inRange hin
        unfold Unm at h
        have hm0 := this i hi
        rw [Option.isNone_iff_eq_none.mp h] at hm0
        cases hm0
      · exact ho.1 (hx.callee_out hrsp h).1
    · have e32 : gC [] [(.rax, 32)] [] env st2.data 32 = NativeRustcX64.reg st2.data .rax := by
        simp [gC_rax, NativeRustcX64.reg]
      rw [Alloc, e32]
      rcases halloc with ⟨h0, hr⟩ | ⟨hne, hm', hnw, -, hr⟩
      · exact .inl ⟨h0, hr⟩
      · exact .inr ⟨hne, hm', hnw, hr⟩

/-- The extent's blocks of the claim's tasks are in the extent. -/
theorem Ok.exts_in (hx : Ok x) {a b : Nat} {p : BitVec 64}
    (h : x.Exts a b p) : InRange x.ext (8 * (25 * (12800 * x.written))) p := by
  obtain ⟨t, -, -, hp⟩ := h
  exact Buf.inRange_of (b := extBuf x.ext x.written) (by have := hx.extNoWrap; exact this) hp

omit [Host] in
/-- The slot of task `t`: its two words are the environment's. -/
theorem slot_mem {t : Nat} (ht : t < x.written) :
    (x.arr + BitVec.ofNat 64 (16 * t), (x.ext + BitVec.ofNat 64 (8 * 12800 * t)).toNat) ∈ x.ws ∧
      (x.arr + BitVec.ofNat 64 (16 * t + 8), x.written * 12800) ∈ x.ws := by
  have hm : ∀ q, q ∈ ((List.range x.written).flatMap fun g ↦
      [(x.arr + BitVec.ofNat 64 (16 * g), (x.ext + BitVec.ofNat 64 (8 * 12800 * g)).toNat),
        (x.arr + BitVec.ofNat 64 (16 * g + 8), x.written * 12800)]) → q ∈ x.ws := fun q h ↦ by
    simp only [Ctx.ws, fromCommittedWords, slotsWords, List.mem_append]
    exact .inr (.inr h)
  constructor <;> refine hm _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, by simp⟩)

omit [Host] in
/-- **A byte of task `t`'s slot** is a byte of an environment word. -/
theorem slotByte {t : Nat} (ht : t < x.written) {j : Nat} (hj : j < 16) :
    ∃ q ∈ x.ws, ∃ i < 8,
      x.arr + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i := by
  by_cases h8 : j < 8
  · exact ⟨_, (slot_mem ht).1, j, h8, rfl⟩
  · refine ⟨_, (slot_mem ht).2, j - 8, by omega, ?_⟩
    simp only
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega

/-- **The environment's words at a cut from the head on**: its dirty ranges on the claim's stack,
its heap part in the extent. -/
theorem Ok.wordsAt (hx : Ok x) {c : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs.take 9 = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1416)]) (h20 : g 20 = x.fr - 8#64)
    (hH : ∀ a, H g a → InRange x.ext (8 * (25 * (12800 * x.written))) a) :
    ∀ q ∈ x.ws, WordAt st.data.dmem q.1 8 q.2 := by
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  have reg : ∀ r < 9, ∀ b sz, (c.regions g)[r]? = some (b, sz) → b = g (rs9[r]!).1 := fun r hr b sz h ↦ by
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 9) hr, hrs] at h
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
      simp [rs9, rs6] at h
      exact h.1.symm
  intro q hq
  refine WordAt.of_sameOutside (hx.words q hq) hA.frame fun i hi _ h ↦ ?_
  rcases h with ⟨r, hr, b, sz, hb, h1, h2⟩ | h | h | h
  · rw [hd] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have e := reg 0 (by decide) b sz hb
      rw [e, show (rs9[0]!).1 = 17 from rfl, g17] at h1 h2
      exact (hx.wordByte hq hi).2.1 (hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2)
    · have e := reg 4 (by decide) b sz hb
      exact (hx.wordByte hq hi).2.1 (hx.frameIn (b := b) (by rw [e]; exact h20) (lo := 0)
        (hi := 1416) (by decide) h1 h2)
  · exact hx.wordsExt q hq i hi (hH _ h)
  · exact (hx.wordByte hq hi).2.2.2 h
  · have := (hx.wordByte hq hi).1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Host] in
/-- The regions of the gather's cuts. -/
theorem regions_rs10 {c : Cut2} (hc : c.rs = rs10) {g : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r < 9 ∧ (c49.regions g)[r]? = some (b, n)) ∨ (r = 9 ∧ b = g 39 ∧ n = 16) := by
  by_cases hr : r < 9
  · refine .inl ⟨hr, ?_⟩
    rw [Cut.regions_get, hc] at h
    rw [Cut.regions_get, show c49.rs = rs9 from rfl]
    rwa [rs10, List.getElem?_append_left (by simpa [rs9, rs6] using hr)] at h
  · refine .inr ?_
    rw [Cut.regions_get, hc] at h
    match r, hr with
    | 9, _ => simp [rs10, rs9, rs6] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
    | r + 10, _ => simp [rs10, rs9, rs6] at h

omit [Host] in
theorem shl4 (a : BitVec 64) : a <<< 4 = BitVec.ofNat 64 (16 * a.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **To the gather**: from `c49`, a failed allocation reaches `handle_error`, else the walk
reaches `c52`. -/
theorem c49_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c49 (P49 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 48 x.Out (Hh x) c52 (P52 x) g' st' (rtRel x.σ0.own)) ∨ AtStop st') st := by
  obtain ⟨hb, ht, hext, hdf, halloc⟩ := hA.p
  have f20 := hb.1.1
  have hwr : (g 25).toNat ≤ x.written := by have := ht.2.1; have := hx.inside; omega
  have htw : (g 25).toNat < x.written := by have := ht.2.1; have := hx.inside; omega
  have hws := hx.wordsAt hA rfl rfl f20 fun a h ↦ hx.exts_in h
  have hk0 := hA.kept.off
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w49 ⟨trivial, trivial, trivial⟩ ?_
  let env := c49.envAt k g st.data
  have frm : ∀ i < 1416, (st.data.dmem.get? (x.fr - 8#64 + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    hk0 _ (hx.stackOff (hx.frameByte hi).2.1).1 (hx.stackMapped (hx.frameByte hi).2.1)
  refine ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `handle_error`
    have hrsp : rspOf st1.data = x.fr := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ w49_rsp]
      show env.base 4 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq (env := env) (b := g 20) (n := 1416) rfl, f20,
        show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc hrsp
    subst hpc
    have hnw := hx.frameNoWrap
    refine (stop_at hp (by decide : 949 ∈ stopSites) (m := d1) ?_ ?_).mono fun _ h ↦ .inr h
    · rw [hrsp]
      exact fun i hi ↦ hm.kept_ro hA.wf _ (frm i (by omega))
    · rw [hrsp]
      unfold NoWrap at hnw ⊢
      omega
  · -- the gather's start
    simp only [CondsOk, AllOf] at hc
    have hW := hm.sameOutside_within hA.wf (lim := [(4, 40, 48)]) w49_within
    have hWs : ∀ a, InLim env [(4, 40, 48)] a → scratchRet x.m0 x.S a :=
      fun a h ↦ hx.frameLim (c := c49) rfl f20 (by decide) h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have g24 : g 24 = x.sl := hb.2.2.2.2.1
    have harr : (x.sl + 8#64, x.arr.toNat) ∈ x.ws := by
      simp [Ctx.ws, fromCommittedWords, slotsWords]
    have el : env.load 8 8 8 = x.arr := by
      have hw : WordAt env.mem0 (env.base 8 + BitVec.ofNat 64 8) 8 x.arr.toNat := by
        rw [show env.base 8 = g 24 from rfl, g24]; exact hws _ harr
      rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e30 : gOf σ52 env 30 = x.arr := el
    have e39 : gOf σ52 env 39 = x.arr + BitVec.ofNat 64 (16 * (g 25).toNat) := by
      show Sym.eval env (.bin .add .W64 (.load 8 8 8) (.bin .shl .W64 (.var 25) (.lit 4))) = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [el, ← shl4]
      rfl
    have h32 : g 32 ≠ 0 := by
      have h := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, Width.bits,
        BitVec.setWidth_eq, BitVec.and_self] at h
      intro h0
      rw [show env.vars 32 = g 32 from rfl, h0] at h
      exact absurd h (by decide)
    obtain ⟨hne, hmap, hnw, hrt⟩ : g 32 ≠ 0 ∧ Mapped st.data.dmem (g 32) 102400 ∧
        NoWrap (g 32) 102400 ∧ x.RtNow [(g 32, 102400)] st.data.dmem := by
      rcases halloc with ⟨h0, -⟩ | h
      · exact absurd h0 h32
      · exact h
    have eg : ∀ i ∈ [20, 21, 22, 23, 24, 25, 26, 28, 29, 32, 17, 5, 18, 19], (gOf σ52 env) i = g i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> rfl
    obtain ⟨g17, -, -, -⟩ := base_ghosts hx hA (by rfl) rfl
    have slotB : ∀ j < 16, ∃ q ∈ x.ws, ∃ i < 8,
        gOf σ52 env 39 + BitVec.ofNat 64 j = q.1 + BitVec.ofNat 64 i := fun j hj ↦ by
      rw [e39]; exact slotByte htw hj
    have hfr : Fresh2 x.m0 st1.data x.Out c52 (gOf σ52 env) 9 := by
      intro r hr b n hb'
      rcases regions_rs10 rfl hb' with ⟨hr9, -⟩ | ⟨rfl, rfl, rfl⟩
      · omega
      refine ⟨fun j hj ↦ ?_, by rw [e39]; exact hx.slotNoWrap _ htw, fun r2 b2 n2 hne hb2 hro ↦ ?_,
        fun _ j hj ↦ ?_, fun h ↦ by cases h⟩
      · obtain ⟨q, hq, i, hi, e⟩ := slotB j hj
        rw [e]; exact hk1 _ (hk0 _ (hx.wordByte hq hi).2.2.1.1 (hx.wordByte hq hi).1)
      · have hro' : r2 ∉ c52.ro := hro.resolve_left (by decide)
        rcases regions_rs10 rfl hb2 with ⟨hr2, hb2'⟩ | ⟨rfl, -⟩
        · rcases regions_rs9 (c := c49) rfl hb2' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
              ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
          · rw [eg 17 (by simp), g17]
            exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ by
              obtain ⟨q, hq, i', hi', e'⟩ := slotB i hi
              exact (hx.wordByte hq hi').2.1 (e' ▸ e ▸ (hx.pushByte hj).2)
          iterate 3 exact absurd (by decide) hro'
          · rw [eg 20 (by simp), f20]
            exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ by
              obtain ⟨q, hq, i', hi', e'⟩ := slotB i hi
              exact (hx.wordByte hq hi').2.1 (e' ▸ e ▸ (hx.frameByte hj).2.1)
          iterate 4 exact absurd (by decide) hro'
        · exact absurd rfl hne
      · obtain ⟨q, hq, i, hi, e⟩ := slotB j hj
        rw [e]; exact (hx.wordByte hq hi).2.2.2
    have hb' : BaseG x (gOf σ52 env) := by
      obtain ⟨⟨f20', f21⟩, f26, f22, f23, f24, f28⟩ := hb
      exact ⟨⟨(eg 20 (by simp)).trans f20', (eg 21 (by simp)).trans f21⟩, (eg 26 (by simp)).trans f26,
        (eg 22 (by simp)).trans f22, (eg 23 (by simp)).trans f23, (eg 24 (by simp)).trans f24,
        (eg 28 (by simp)).trans f28⟩
    have hab := base_aliases_bounds (k := k) (d := st1.data) (B := c52) hx (by rfl) rfl rfl hb'
      fun q hq ↦ by
        simp only [List.mem_singleton] at hq
        subst hq
        show Sym.eval (c52.envAt k (gOf σ52 env) st1.data) slotAddr = gOf σ52 env 39 + BitVec.ofInt 64 0
        simp only [slotAddr, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e39,
          show (c52.envAt k (gOf σ52 env) st1.data).vars 30 = gOf σ52 env 30 from rfl, e30,
          show (c52.envAt k (gOf σ52 env) st1.data).vars 25 = gOf σ52 env 25 from rfl, eg 25 (by simp), ← shl4]
        rfl
    refine .done _ (.inl ⟨_, hA.nextF hm hpc (B := c52) (σ := σ52) (p := 9) (lim := [(4, 40, 48)])
      w49_edge hfr hab.1 hab.2
      (covered_cov (ex := []) (fun _ _ ↦ rfl) w49_cov (H' := Hh x (gOf σ52 env)) fun a h ↦ by
        show x.Exts x.start (gOf σ52 env 25).toNat a
        rw [eg 25 (by simp)]; exact h) ?_⟩)
    have hk : Kept st.data.dmem st1.data.dmem := hk1
    refine ⟨hb', by rw [TaskG, eg 25 (by simp), eg 29 (by simp)]; exact ht, ?_,
      hm.df.trans hdf, e30, by rw [eg 32 (by simp)]; exact hne, ?_, ?_, ?_⟩
    · rw [eg 25 (by simp)]
      exact hext.frame hwr hW fun a h hin ↦ (hx.extOff a hin).1 (hWs a h)
    · rw [eg 32 (by simp)]; exact fun j hj ↦ hk _ (hmap j hj)
    · rw [eg 32 (by simp)]; exact hnw
    · rw [eg 32 (by simp)]
      exact Tramp.RtNow.frame hrt hk hW fun a h ↦ hx.stackOff (hWs a h)

end

end

end ProverAsm.Witness.X64.Tramp.Fc
