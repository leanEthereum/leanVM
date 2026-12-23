module

public import ProverAsm.Layout.FillJob.Tramp.Call

/-!
# The fills' trampolines: a task's head to the block's piece

`c47_step`: from a task's head, the walk calls `memcpy` on the padding block (its `256 N` bytes into the frame's
buffer); from its return, `c63` with the block's height and row count. `c63_step`: the edge to the block's piece
(`c67`), the trace rows' count loaded.

`Ok.envSame`: the environment's regions hold their entry bytes at every cut (they are no outer memory, apart from
the frame, and data memory at the entry).
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Commit (off UsizeAt KsAt)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverAsm.Runtime.LibcWitness (load_of_wordAt)
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)

public section

/-- The buffer's place in the frame. -/
structure BufOk (O : Offs) : Prop where
  bufIn : O.buf + 8 + 256 * O.nCols ≤ O.fsz - 48
  slots : ∀ o ∈ [O.stop, O.hp, O.pad, O.np, O.clo, O.wo, O.s32, O.n32, O.p63, O.n256, O.p256, O.t, O.h, O.L,
    O.b32, O.src], o + 8 ≤ O.buf
  extra : ∀ e ∈ O.extra, e.1 + 8 ≤ O.buf

/-! ## Arithmetic -/

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `min 32 r` as the code computes it. -/
theorem eval_min32 {r : Nat} (hr : r < 2 ^ 64) :
    (if !((BitVec.ofNat 64 r).ult (BitVec.ofNat 64 32)) then BitVec.ofNat 64 32 else BitVec.ofNat 64 r) =
      BitVec.ofNat 64 (min 32 r) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  by_cases h : r < 32
  · rw [decide_eq_true h]; simp [Nat.min_eq_right (Nat.le_of_lt h)]
  · rw [decide_eq_false h]; simp [Nat.min_eq_left (Nat.le_of_not_lt h)]

theorem wordAt_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : WordAt d a 8 n :=
  wordAt_of_digits (h.1.trans_eq (by decide)) fun i hi ↦ by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
    simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

theorem add_add_ofNat (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

/-- The task's rows start below the height. -/
theorem Ok.task_lt (hx : Ok O x) {t : Nat} (ht : t < x.cl.stop) : runRows * t < x.a.height := by
  have := hx.stopLe
  have hr : runRows = 32 := rfl
  rw [hr] at this ⊢
  have h1 : t < (x.a.height + 31) / 32 := by omega
  omega

omit [Kraken.Labels] in
theorem callOk2_writes {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat} {S : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S lim clim cp = true) : writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- The frame's byte `o` is not `memcpy`'s scratch: it is at or above RSP at the call. -/
theorem Ok.frame_notScratch (hx : Ok O x) {m1 : MachineData} (hr : rspOf m1 = x.fr O) {o : Nat}
    (ho : o < O.fsz + 8) : ¬ scratch m1 x.Sm (x.fr O + BitVec.ofNat 64 o) := by
  have e := hx.frameByte_toNat ho
  have hl := hx.lo_le_fr; have hlo := hx.lo_toNat; have hf := hx.fr_toNat
  have e2 : (x.fr O - BitVec.ofNat 64 x.Sm).toNat = (x.fr O).toNat - x.Sm := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (x.fr O).isLt
    rw [Nat.mod_eq_of_lt (by omega : x.Sm < 2 ^ 64)]
    omega
  simp only [scratch, InRange, hr]
  rw [BitVec.toNat_sub, e, e2]
  have := (x.fr O).isLt
  omega

end

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- **The environment's regions hold their entry bytes** at a cut whose regions are the frame and them. -/
theorem Ok.envSame (hx : Ok O x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) H c P g st) (hH : ∀ a, ¬ H g a) {E : List (BitVec 64 × Nat)}
    (hreg : c.regions g = (x.fr O, O.fsz + 8) :: E) (hE : ∀ q ∈ E, RegOk O x q)
    (hd : ∀ q ∈ c.dirty, q = (0, 0, O.fsz)) {q : BitVec 64 × Nat} (hq : q ∈ E) {i : Nat} (hi : i < q.2) :
    st.data.dmem.get? (q.1 + BitVec.ofNat 64 i) = x.m0.dmem.get? (q.1 + BitVec.ofNat 64 i) := by
  have hr := hE q hq
  refine hA.frame _ fun h ↦ ?_
  rcases h with ⟨d, hdm, b, sz, hb, h1, h2⟩ | h | h | h
  · have h0 := hd d hdm
    subst h0
    have hb' : (c.regions g)[0]? = some (b, sz) := hb
    rw [hreg] at hb'
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    simp only at h1 h2
    have hfr := hx.frame_ok
    have := apart_of_bytes (P := fun p ↦ ¬ scratchRet x.m0 x.S p) hr.1 (by omega : 0 < O.fsz + 8)
      (fun j hj ↦ (hr.2.2 j hj).2.1) fun j hj ↦ not_not.mpr (hx.frameByte hj).1
    have e := toNat_add_ofNat q.1 i (by have := hr.2.1; unfold NoWrap at this; omega)
    omega
  · exact hH _ h
  · exact (hr.2.2 i hi).2.2 h
  · unfold Unm at h
    have := (hr.2.2 i hi).1
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this

theorem Ok.envWord (hx : Ok O x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) H c P g st) (hH : ∀ a, ¬ H g a) {E : List (BitVec 64 × Nat)}
    (hreg : c.regions g = (x.fr O, O.fsz + 8) :: E) (hE : ∀ q ∈ E, RegOk O x q)
    (hd : ∀ q ∈ c.dirty, q = (0, 0, O.fsz)) {q : BitVec 64 × Nat} (hq : q ∈ E) {o v : Nat} (ho : o + 8 ≤ q.2)
    (hw : WordAt x.m0.dmem (q.1 + BitVec.ofNat 64 o) 8 v) : WordAt st.data.dmem (q.1 + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hx.envSame hA hH hreg hE hd hq (by omega)


/-! ## The padding's copy -/

/-- **The padding's copy**: from a task's head, `memcpy` copies the padding block into the buffer; at its return
(`c63`) the block's height and row count. -/
theorem c47_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) (hspec : MemcpySpec x.Sm) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c47 O) (P47 O x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 O.fsz (x.Out O) NoH (c63 O) (P63 O x) g' st' ∧
      g' 25 = g 25) st := by
  obtain ⟨hR, hT, hM, hW⟩ := hA.p
  obtain ⟨S, hrun, hchk⟩ := hw.w47
  have hreg := regions_rsT (c := c47 O) rfl hR
  have h0 : ((c47 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  refine At2.walk hp hA hrun ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  simp only [chk47, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hok⟩ := hchk
  set E := (c47 O).envAt k g st.data with hE
  have h0E : E.regions[0]? = some (x.fr O, O.fsz + 8) := h0
  have hwf := hA.wf
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hwf)
  have hs1 := hx.frameWrites h0E hm hwf limF_ok (callOk2_writes hok)
  have rdi : reg st1.data .rdi = x.fr O + BitVec.ofNat 64 (O.buf + 8) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hdi,
      show ((O.buf : Int) + 8) = ((O.buf + 8 : Nat) : Int) by push_cast; rfl, eval_ptr h0E]
  have rsi : reg st1.data .rsi = x.y.pad := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hsi]; exact hR.2.2.2.2.1
  have hq : (x.y.pad, 256 * O.nCols) ∈ envRegs O x := by simp [envRegs]
  have hpad := hx.envRegs_ok _ hq
  have hbi := hb.bufIn
  have hfr := hx.frame_ok
  have hn : 256 * O.nCols < 2 ^ 64 := by have := hfr.1; unfold NoWrap at this; omega
  have rdx : (reg st1.data .rdx).toNat = 256 * O.nCols := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hdx]
    show (BitVec.ofNat 64 (256 * O.nCols)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have rsp : rspOf st1.data = x.fr O := by
    show reg st1.data .rsp = _
    rw [show reg st1.data .rsp = _ from hm.regs .rsp _ hsp, show (0 : Int) = ((0 : Nat) : Int) from rfl, eval_ptr h0E,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have dTo : ∀ j < 256 * O.nCols, (x.fr O + BitVec.ofNat 64 (O.buf + 8) + BitVec.ofNat 64 j) =
      x.fr O + BitVec.ofNat 64 (O.buf + 8 + j) := fun j _ ↦ add_add_ofNat _ _ _
  have padSame : ∀ j < 256 * O.nCols, st1.data.dmem.get? (x.y.pad + BitVec.ofNat 64 j) =
      x.m0.dmem.get? (x.y.pad + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hs1 _ (hpad.2.2 j hj).2.1]
    exact hx.envSame hA (fun _ h ↦ h) hreg hx.envRegs_ok (fun q hq ↦ by simpa [c47, base] using hq) hq hj
  have hpre : MemcpyPre st1.data := by
    refine ⟨⟨Nat.zero_le _, by rw [rsp]; have := hfr.1; unfold NoWrap at this; omega, fun i hi ↦ ?_⟩,
      fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hk1 _ (hfr.2 i (by omega)).1
    · rw [rdx] at hj; rw [rdi, dTo j hj]; exact hk1 _ (hfr.2 _ (by omega)).1
    · rw [rdx] at hj; rw [rsi]; exact hk1 _ (hpad.2.2 j hj).1
    · unfold NoWrap; rw [rdi, rdx, hx.frameByte_toNat (by omega)]; unfold NoWrap at hfr; omega
    · unfold NoWrap; rw [rsi, rdx]; exact hpad.2.1
    · rw [rdi, rsi, rdx]
      exact apart_of_bytes (P := fun p ↦ scratchRet x.m0 x.S p) (by have := hx.colsPos; omega)
        (by have := hx.colsPos; omega) (fun j hj ↦ by rw [dTo j hj]; exact (hx.frameByte (by omega)).1)
        fun j hj ↦ (hpad.2.2 j hj).2.1
    · unfold Apart
      rw [rdi, rdx, rsp, hx.frameByte_toNat (by omega)]
      exact .inr (by omega)
  have hdIn : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a → InLim E (climP O) a := by
    intro a ha
    rw [rdi, rdx] at ha
    have e := hx.frameByte_toNat (i := O.buf + 8) (by omega)
    simp only [InRange] at ha
    rw [BitVec.toNat_sub, e] at ha
    refine ⟨_, List.mem_singleton_self _, _, _, h0E, ?_, ?_⟩ <;>
    · have := a.isLt; have := (x.fr O).isLt; unfold NoWrap at hfr; dsimp only; omega
  have hreg' : ∀ g', RegG O x g' → (c63 O).regions g' = (x.fr O, O.fsz + 8) :: envRegs O x :=
    fun _ h ↦ regions_rsT rfl h
  obtain ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩ := hR
  have hR' : RegG O x (gOf σ63 E) := ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩
  refine (hx.memcpyCall hspec hA hm hpc rfl hok limF_ok (le_refl _) h0 (fun q hq ↦ by simpa [c47, base] using hq) rfl rfl
    (by rw [hreg' _ hR']; rfl) rfl (fun q hq ↦ ?_) rsp (hm.df.trans hM.df) hpre
    (fun j hj ↦ by rw [rdx] at hj; rw [rdi, dTo j hj]; exact hx.frame_notScratch rsp (by omega))
    (fun a h ↦ .inl (hdIn a h))
    (fun st2 q hq ↦ envAliases_ok (E := []) (by rw [List.append_nil]; exact hreg' _ hR') hR' q
      (by simpa [c63, base] using hq)) (fun st2 hc hso hk hsv hdf2 ↦ ?_)).mono fun st2 h ↦ ⟨_, h, rfl⟩
  · simp only [climP, List.mem_singleton] at hq; subst hq
    exact ⟨rfl, show O.buf + 8 + 256 * O.nCols ≤ O.fsz by omega⟩
  -- the memory: the walk's and the copy's writes on the claim's stack
  have hs12 : SameOutside st.data.dmem st2.data.dmem (fun a ↦ scratchRet x.m0 x.S a) := fun a ha ↦ by
    refine (hso a fun h ↦ ha ?_).trans (hs1 a ha)
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := inLim0 h0E (hi := O.buf + 8 + 256 * O.nCols) (by omega) (hdIn a h)
      exact (hx.frameByte hi).1
    · exact hx.lowStack (hx.calleeLow rsp h)
  obtain ⟨hM2, hW2⟩ := hx.stackChange hM hW ((hm.kept_ro hwf).trans hk) hs12 hdf2
  -- the height and the block's rows
  have hpw : WordAt st.data.dmem (x.y.hp + BitVec.ofNat 64 0) 8 x.a.height :=
    hx.envWord hA (fun _ h ↦ h) hreg hx.envRegs_ok (fun q hq ↦ by simpa [c47, base] using hq)
      (q := (x.y.hp, 8)) (by simp [envRegs]) (o := 0) (by omega)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact wordAt_of_usizeAt hx.inv.1.2.2.2.2.2.1)
  have hload : E.load 3 0 8 = BitVec.ofNat 64 x.a.height := by
    rw [load_of_wordAt]
    have hb3 : E.base 3 = x.y.hp := by
      show (((c47 O).regions g)[3]?.map (·.1)).getD 0 = _
      rw [hreg]; rfl
    rw [hb3]; exact hpw
  have tlt := hx.task_lt hT.2.1
  have hrr : runRows = 32 := rfl
  rw [hrr] at tlt
  have hhn : x.a.height < 2 ^ 64 := hx.inv.1.2.2.2.2.2.1.1
  have ht32 : t32.eval E = BitVec.ofNat 64 (32 * (g 25).toNat) := by
    rw [t32, eval_shl _ (by decide)]; rfl
  have hrem : remS.eval E = BitVec.ofNat 64 (x.a.height - 32 * (g 25).toNat) := by
    show BinOp.apply .sub .W64 ((Sym.load 3 0 8).eval E) (t32.eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ht32, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, hload, sub_ofNat (by omega) hhn]
  have hG : BlockG x (gOf σ63 E) := by
    refine ⟨hload, ?_⟩
    show Sym.eval E (.ite (.not (.cmp .ult .W64 remS (.lit 32))) (.lit 32) remS) = _
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    rw [hrem, eval_min32 (by omega)]
    rfl
  -- the padding block in the buffer
  rw [rdi, rsi, rdx] at hc
  have hBuf : BufAt st2.data.dmem (x.rsp O + BitVec.ofNat 64 O.buf) (padBuf x.kind) := by
    intro c hc'
    have hcn : c < O.nCols := by rw [hx.nCols]; exact hc'
    have hks := hx.inv.1.2.2.2.2.2.2.2.2.2.1 c hc'
    have ea : ∀ i, x.rsp O + BitVec.ofNat 64 O.buf + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i =
        x.fr O + BitVec.ofNat 64 (O.buf + 8 + (256 * c + i)) := fun i ↦ by
      simp only [Ctx.rsp, add_add_ofNat]
      congr 2; rw [hrr]; omega
    simp only [padBuf, Vector.getElem_ofFn, Vector.toList_replicate]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have e0 := ea 0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e0
      unfold NoWrap
      rw [e0, hx.frameByte_toNat (by omega), List.length_replicate]
      unfold NoWrap at hfr; omega
    · have hl : i < 256 := by rw [length_ksBytes, List.length_replicate] at hi; omega
      rw [ea, ← dTo _ (by omega), hc _ (by omega), padSame _ (by omega),
        (show x.y.pad + BitVec.ofNat 64 (256 * c + i) = off x.y.pad (8 * runRows * c) + BitVec.ofNat 64 i by
          rw [off, add_add_ofNat, (show 8 * runRows * c + i = 256 * c + i by rw [hrr])])]
      exact hks.2 i hi
  exact ⟨⟨hR', hT, hM2, hW2⟩, hG, hBuf⟩

/-! ## The block's piece's start -/

/-- **The buffer survives writes below it in the frame.** -/
theorem Ok.bufKeep (hx : Ok O x) (hb : BufOk O) {d d' : DataMem} {B : Buf x.kind.nCommittedColumns}
    (h : BufAt d (x.rsp O + BitVec.ofNat 64 O.buf) B) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ a, W a → ∃ i < O.buf + 8, a = x.fr O + BitVec.ofNat 64 i) :
    BufAt d' (x.rsp O + BitVec.ofNat 64 O.buf) B := by
  intro c hc
  have hcn : c < O.nCols := by rw [hx.nCols]; exact hc
  have hbi := hb.bufIn
  refine ⟨(h c hc).1, fun i hi ↦ ?_⟩
  have hl : i < 256 := by
    have := hi; rw [length_ksBytes, Vector.length_toList] at this; have hr : runRows = 32 := rfl; omega
  have ea : x.rsp O + BitVec.ofNat 64 O.buf + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i =
      x.fr O + BitVec.ofNat 64 (O.buf + 8 + (256 * c + i)) := by
    simp only [Ctx.rsp, add_add_ofNat]
    congr 2; have hr : runRows = 32 := rfl; rw [hr]; omega
  rw [ea, hs _ fun hw ↦ ?_, ← ea]
  · exact (h c hc).2 i hi
  · obtain ⟨j, hj, e⟩ := hW _ hw
    have e1 := hx.frameByte_toNat (i := O.buf + 8 + (256 * c + i)) (by omega)
    have e2 := hx.frameByte_toNat (i := j) (by omega)
    rw [e] at e1
    omega

/-- **From the padding's copy to the block's piece**: the trace rows' count loaded. -/
theorem c63_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c63 O) (P63 O x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 O.fsz (x.Out O) NoH (c67 O) (P67 O x) g' st' ∧
      g' 25 = g 25) st := by
  obtain ⟨⟨hR, hT, hM, hW⟩, hG, hBuf⟩ := hA.p
  obtain ⟨S, hrun, hok⟩ := hw.w63
  have hreg := regions_rsT (c := c63 O) rfl hR
  have h0 : ((c63 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  have hbi := hb.bufIn
  refine At2.walk hp hA hrun ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  set E := (c63 O).envAt k g st.data with hE
  have h0E : E.regions[0]? = some (x.fr O, O.fsz + 8) := h0
  have hwf := hA.wf
  have hlimB : ∀ q ∈ limB O, q.1 = 0 ∧ q.2.2 ≤ O.buf + 8 := fun q hq ↦ by
    simp only [limB, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_refl _⟩
  have hsIn := frameWritesIn h0E hm hwf hlimB (edgeOk2_writes hok)
  have hs : SameOutside st.data.dmem st'.data.dmem (fun a ↦ scratchRet x.m0 x.S a) :=
    hsIn.mono fun _ ⟨_, hi, e⟩ ↦ e ▸ (hx.frameByte (by omega)).1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hwf
  obtain ⟨hM', hW'⟩ := hx.stackChange hM hW hk hs (hm.df.trans hM.df)
  have hBuf' := hx.bufKeep hb hBuf hsIn fun _ h ↦ h
  have hg' : ∀ j, j < 34 → gOf σ67 E j = g j := fun j hj ↦ by
    simp only [gOf, sv, σ67, List.lookup, show (j == 34) = false from by simp; omega]
    rfl
  have hR' : RegG O x (gOf σ67 E) := by
    obtain ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩ := hR
    simp (disch := decide) only [RegG, BaseG, hg']
    exact ⟨h17, h18, h5, h20, h21, h22, h23, h24, h26⟩
  have hT' : TaskG x (gOf σ67 E) := by simp (disch := decide) only [TaskG, hg']; exact hT
  have hG' : BlockG x (gOf σ67 E) := by simp (disch := decide) only [BlockG, hg']; exact hG
  have e25 : gOf σ67 E 25 = g 25 := hg' 25 (by decide)
  -- the rows' count
  have hnw : WordAt st.data.dmem (x.y.np + BitVec.ofNat 64 0) 8 (fillRows x.kind x.a.trace) :=
    hx.envWord hA (fun _ h ↦ h) hreg hx.envRegs_ok (fun q hq ↦ by simpa [c63, base] using hq)
      (q := (x.y.np, 8)) (by simp [envRegs]) (o := 0) (by omega)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact wordAt_of_usizeAt hx.inv.1.2.2.2.2.2.2.1)
  have h34 : gOf σ67 E 34 = BitVec.ofNat 64 (fillRows x.kind x.a.trace) := by
    show E.load 4 0 8 = _
    rw [load_of_wordAt]
    have hb4 : E.base 4 = x.y.np := by
      show (((c63 O).regions g)[4]?.map (·.1)).getD 0 = _
      rw [hreg]; rfl
    rw [hb4]; exact hnw
  have hreg' := regions_rsT (c := c67 O) rfl hR'
  refine .done _ ⟨_, hx.next (B := c67 O) (σ := σ67) hA hm hpc (p := 7) (by decide) hok
    (fun q hq ↦ by have := hlimB q hq; exact ⟨this.1, by omega⟩) h0 (fun q hq ↦ by simpa [c63, base] using hq)
    rfl rfl hreg' hx.envRegs_ok (fun r h1 h2 ↦ ?_)
    (fun q hq ↦ envAliases_ok (E := []) (by rw [List.append_nil]; exact hreg') hR' q (by simpa [c67, base] using hq))
    rfl ⟨⟨⟨hR', hT', hM', by simp only [tk]; exact hW'⟩, hG', hBuf'⟩, h34⟩, e25⟩
  have h2' : r ≤ 6 := h2
  show r ∈ roT
  simp only [roT, List.mem_cons, List.not_mem_nil, or_false]; omega

end

end

end ProverAsm.Contract.Layout.FillTramp
