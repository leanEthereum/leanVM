module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Reserve
public import ProverAsm.Bus.X64.LayoutTables.Counted.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Extend.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormSpecExtend

/-!
# `spec_extend`: from the entry to the loop

From the entry (`entry_step`): an empty slice goes to `done`; `n` forms with room for them go to `head` with the
old buffer; otherwise `do_reserve_and_handle`, back at `res` (`ResP`) with a buffer with room. From `res`
(`res_step`): to `head`, or `done` for an empty slice. Before the loop the length so far is `l` and the slots start
at `ptr + 24 l` (`start_head`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.LayoutFormSpecExtend

set_option Elab.async false

@[expose] public section

/-- The count `n`, `(end - start) >> 3` times the inverse of `3`. -/
abbrev nS : Sym := .bin .mul .W64 (.lit inv3) (.bin .shr .W64 (.bin .sub .W64 (.var 3) (.var 4)) (.lit 3))

/-- The slots' start, `ptr + (len + 2 len) · 8`. -/
abbrev slotS : Sym :=
  .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.load 1 16 8) (.bin .mul .W64 (.load 1 16 8) (.lit 2)))
    (.lit 8))

/-- The loop's ghosts before form `0`: `24 i` zero, the slots' start, the length, the forms left. -/
abbrev σ0Head (e34 : Sym) : List (Nat × Sym) :=
  [(31, .lit 0), (32, slotS), (33, .load 1 16 8), (34, e34), (30, .bin .add .W64 (.var 4) (.lit 0)),
    (35, .bin .add .W64 slotS (.lit 0))]

section
variable [Kraken.Labels] {env : Env}

/-- `cmpq` with `ja`: the branch is taken when `x` is above `y`. -/
theorem gt_test (x y : Sym) {b : Bool}
    (h : (SBool.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))).eval env = b) :
    b = true ↔ (y.eval env).toNat < (x.eval env).toNat := by
  rw [← h]
  show (!(CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) && !(CmpOp.apply .eq .W64 (x.eval env) (y.eval env))) =
    true ↔ _
  rw [eq64]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have : (x.eval env).toNat ≠ (y.eval env).toNat := fun he => h2 (BitVec.eq_of_toNat_eq he)
    omega
  · intro h
    exact ⟨by omega, fun he => by rw [he] at h; omega⟩

/-- `cmpq` with `je`: the branch is taken when the two are equal. -/
theorem eqv_test (x y : Sym) {b : Bool} (h : (SBool.cmp .eq .W64 x y).eval env = b) :
    b = true ↔ x.eval env = y.eval env := by
  rw [← h]
  show CmpOp.apply .eq .W64 (x.eval env) (y.eval env) = true ↔ _
  rw [eq64, beq_iff_eq]

/-- **The count's value**: `n` for a slice of `n` forms from `start` (ghost 4) to `end` (ghost 3). -/
theorem nS_eval {p : BitVec 64} {n : Nat} (h3 : env.vars 3 = off p (24 * n)) (h4 : env.vars 4 = p)
    (hn : 24 * n < 2 ^ 64) : nS.eval env = BitVec.ofNat 64 n := by
  have e : BinOp.apply .sub .W64 (env.vars 3) (env.vars 4) = BitVec.ofNat 64 (24 * n) := by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h3, h4, off]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  show BinOp.apply .mul .W64 (BitVec.ofNat 64 inv3) (BinOp.apply .shr .W64
    (BinOp.apply .sub .W64 (env.vars 3) (env.vars 4)) (BitVec.ofNat 64 3)) = _
  rw [e, count_eq n hn]

/-- **The slots' start**, `ptr + 24 l`. -/
theorem slotS_eval {p : BitVec 64} {l : Nat} (h8 : env.load 1 8 8 = p) (h16 : env.load 1 16 8 = BitVec.ofNat 64 l)
    (hl : 24 * l < 2 ^ 64) : slotS.eval env = off p (24 * l) := by
  have hx : 24 * (BitVec.ofNat 64 l).toNat < 2 ^ 64 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hl
  show BinOp.apply .add .W64 (env.load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.load 1 16 8)
    (BinOp.apply .mul .W64 (env.load 1 16 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [h8, h16, show BitVec.ofNat 64 2 = 2#64 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl, Counted.tri_eight _ hx,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), off]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData}

/-- The slice's `24 n` bytes do not wrap. -/
theorem len_lt (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) : 24 * fs.length < 2 ^ 64 := by
  by_cases hne : fs = []
  · simp [hne]
  · have := (pre_rs h (r := (reg m0 .rsi, 24 * fs.length)) (by simp [rsP, hne])).1
    have h' : (reg m0 .rsi).toNat + 24 * fs.length ≤ 2 ^ 64 := this
    omega

/-- An empty slice: its ends equal. -/
theorem nil_of_eq (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (he : reg m0 .rsi = reg m0 .rdx) : fs = [] := by
  have hn : 24 * fs.length < 2 ^ 64 := len_lt h
  have h2 : reg m0 .rdx = reg m0 .rsi + BitVec.ofNat 64 (24 * fs.length) := h.2.2.2.2.2.1
  rw [← he] at h2
  have h3 : BitVec.ofNat 64 (24 * fs.length) = 0 := by
    have := congrArg (· - reg m0 .rsi) h2
    simpa using this.symm
  have h4 := congrArg BitVec.toNat h3
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h4
  simpa using h4

/-- **The `Vec`'s words** at a `Std` cut, its header `b'` and length `l` there. -/
theorem vec_loads {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) c P g st)
    (hc : Std c = true) {b' : Buf} (hv : VecHdrAt st.data.dmem (reg m0 .rdi) b' l) :
    (c.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 b'.cap ∧ (c.envAt k g st.data).load 1 8 8 = b'.ptr ∧
      (c.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 l := by
  have hb : (c.envAt k g st.data).base 1 = reg m0 .rdi := by
    have hr : (c.envAt k g st.data).regions[1]? = some (g 5, 24) := by
      have := region_get (g := g) hc (i := 1) (by decide); exact this
    rw [Env.base_eq hr, (base0 hA).2.1]
  have e : ∀ o v, UsizeAt st.data.dmem (off (reg m0 .rdi) o) v →
      (c.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := fun o v hu => by
    rw [load_word (by rw [hb]; exact Counted.usize_mapped hu), hb]
    exact word_of_usizeAt hu
  have h0 : off (reg m0 .rdi) 0 = reg m0 .rdi := BitVec.add_zero _
  refine ⟨e 0 _ (by rw [h0]; exact hv.1), ?_, e 16 _ hv.2.2.1⟩
  rw [e 8 _ hv.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
