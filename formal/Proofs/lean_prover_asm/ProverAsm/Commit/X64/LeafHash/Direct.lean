module

public import ProverAsm.Commit.X64.LeafHash.Callee
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.LeafHash.Basic
public import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash
public meta import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash

/-!
# `LeafHasher::hash`: the entry's walk and the `Direct` arm

The walk from the entry (`wEntry`) has four leaves: with the tag `0` (`Direct`) the call of
`hash_many_from_state_uninit` on the rows in place; with the tag `1` (`Staged`) the panic of a zero
`image` (`.LLeafHasherHash_34`), the arm of an `image` above the tile (`.LLeafHasherHash_3`, whose
`per_tile` of zero panics), both ruled out by the precondition, and the first `div` (directive 32),
where the `Staged` arm goes on (`hS`).

`direct_call`: the call's precondition from the frame, its postcondition the digests of the rows;
`direct_exit`: the epilogue returns as `LeafHashPost` says.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Commit.LeafHasherHash (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) (45 :: panics) entry.i entry.S
sym_walk wDirect := run code (jumpTable code) [] afterDirect.i afterDirect.S

public section

section
variable [Kraken.Labels] {c : Call}

/-- The hasher's words, as the entry's environment loads them. -/
theorem Pre.loads (hp : Pre c) {E : Env} (hd : E.mem0 = c.m0.dmem) (hb : E.base 1 = c.h) :
    E.load 1 0 4 = BitVec.ofNat 64 c.tag ∧ E.load 1 8 8 = BitVec.ofNat 64 c.rb ∧
      E.load 1 16 8 = BitVec.ofNat 64 c.img := by
  have hm := hp.bufH.1
  refine ⟨load_of_wordAt (by decide) ⟨?_, ?_⟩, load_of_wordAt (by decide) ⟨?_, ?_⟩,
    load_of_wordAt (by decide) ⟨?_, ?_⟩⟩
  · intro i hi
    rw [hd, hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hm i (by omega)
  · rw [hd, hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro i hi
    rw [hd, hb, addr_add]
    exact hm _ (by omega)
  · rw [hd, hb]
  · intro i hi
    rw [hd, hb, addr_add]
    exact hm _ (by omega)
  · rw [hd, hb]

omit [Kraken.Labels] in
/-- **The hasher, by its tag**: any reading of it has the tag's arm, its `row_bytes` the word at
8 and, for `Staged`, its `image` the word at 16. -/
theorem hasher_read {staged : Bool} {rowBytes image : Nat}
    (h : LeafHasherAt c.m0.dmem c.h staged rowBytes image) :
    c.tag = (if staged then 1 else 0) ∧ c.rb = rowBytes ∧ (staged → c.img = image) :=
  ⟨h.1.2, h.2.1.2, fun hs => (h.2.2 hs).2⟩

/-- The `Direct` arm: the tag not `1`. -/
theorem Pre.direct (hp : Pre c) (ht : c.tag ≠ 1) : c.rowsLen = c.count * c.rb := by
  obtain ⟨staged, rowBytes, image, hh, -, hrows⟩ := hp.hasher
  obtain ⟨htag, hr, -⟩ := hasher_read hh
  cases staged
  · rw [hr]; exact hrows
  · exact absurd htag ht

/-- The `Staged` arm: the tag `1`. -/
theorem Pre.staged (hp : Pre c) (ht : c.tag = 1) :
    c.rowsLen = c.count * c.rb ∧ 0 < c.rb ∧ 0 < c.img ∧ c.img ≤ stageTileBytes ∧
      stageTileBytes * c.rb < 2 ^ 64 := by
  obtain ⟨staged, rowBytes, image, hh, himg, hrows⟩ := hp.hasher
  obtain ⟨htag, hr, hi⟩ := hasher_read hh
  cases staged
  · rw [ht] at htag; exact absurd htag (by decide)
  · obtain ⟨h1, h2, h3, h4⟩ := himg rfl
    rw [hr, hi rfl]
    exact ⟨hrows, h3, h1, h2, h4⟩

omit [Kraken.Labels] in
/-- The `Direct` digests: `hash_many` on the rows. -/
theorem leafDigests_false {rb img : Nat} {st} {rows : List UInt8} {n : Nat} :
    leafDigests false rb img st rows n = hashMany rows rb st n := by
  simp only [leafDigests, hashMany, leafImage, Bool.false_eq_true, ite_false]

omit [Kraken.Labels] in
theorem leafStateAddr_false {p : BitVec 64} : leafStateAddr p false = p + 16#64 := by
  simp only [leafStateAddr, Bool.false_eq_true, ite_false]

omit [Kraken.Labels] in
/-- The tag is a word of 4 bytes. -/
theorem tag_lt (c : Call) : c.tag < 2 ^ 32 := by
  have := sum_bytes_lt (fun i => (c.m0.dmem.get? (c.h + BitVec.ofNat 64 i)).getD 0) 4
  exact this

end

section
variable [Host] {k : Nat} {c : Call} {tr : MachineState → (MachineState → Prop) → Prop}

/-- `LeafHasher::hash` returned from the entry as `LeafHashSpec` says. -/
@[expose] def Done (c : Call) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ LeafHashPost c.S c.m0 st.data

/-- The entry's facts: nothing changed yet. -/
abbrev Pe (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun _ d => c.Fr d

/-- After the `Direct` arm's call: the digests of the rows at `out`. -/
def Pd (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun _ d =>
  c.Fr d ∧ d.df = false ∧ BytesAt d.dmem c.out (hashMany (bytesOf c.m0.dmem c.rows c.rowsLen) c.rb
    (lanesOf (bytesOf c.m0.dmem (c.h + 16#64) 200)) c.count)

/-- **The epilogue of the `Direct` arm** returns with the digests of the rows' images. -/
theorem direct_exit (hp : Placed code k) (hpre : Pre c) (hr : Run c tr) (ht : c.tag ≠ 1)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH afterDirect (Pd c) g st) :
    Eventually tr (Done c) st := by
  refine At2.walkR hr.lift hp hA (hpre.direct_in hA) wDirect (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  obtain ⟨hFr, hdf, hout⟩ := hA.p
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim (afterDirect.envAt k g st.data) []) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  have hs' : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p => hs p not_inLim_nil
  refine .done _ ⟨h1, h2, fun staged rowBytes image hh => ?_,
    ⟨fun p hp => (hs' p).trans (hFr p hp), h3⟩, hm.df.trans hdf⟩
  obtain ⟨htag, hr, -⟩ := hasher_read hh
  cases staged
  · rw [leafDigests_false, leafStateAddr_false, ← hr]
    intro i hi
    rw [hs']
    exact hout i hi
  · exact absurd htag ht

omit [Host] in
/-- A buffer's part. -/
theorem Pre.bufAt_sub [Kraken.Labels] (_hp : Pre c) {a : BitVec 64} {len : Nat}
    (h : BufAt c.m0 c.n a len) {o len' : Nat} (hle : o + len' ≤ len) (hpos : 0 < len') :
    BufAt c.m0 c.n (a + BitVec.ofNat 64 o) len' := by
  obtain ⟨hm, hnw, hap⟩ := h
  have ho : (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  refine ⟨fun i hi => by rw [addr_add]; exact hm _ (by omega), by unfold NoWrap at *; omega,
    Apart.sub hap (by omega) (by omega)⟩

/-- **The `Direct` arm's call**: `hash_many_from_state_uninit` on the rows in place, then the
epilogue. -/
theorem direct_call (hp : Placed code k) (hpre : Pre c) (hr : Run c tr) (ht : c.tag ≠ 1)
    (hA : At2 k c.m0 fsz c.Out NoH entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩) {st1 : MachineState}
    (hm : Match (entry.envAt k (gE c) c.m0) wEntry.S0 st1.data)
    (hpc : Stop.Ok (entry.envAt k (gE c) c.m0) k st1 (.call hashManySym 44)) :
    Eventually tr (Done c) st1 := by
  have hrows := hpre.direct ht
  obtain ⟨g17, g5, -, -⟩ := entry_ghosts c
  have g17' : gE c 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := g17
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hb1 : (entry.envAt k (gE c) c.m0).base 1 = c.h := (Env.base_eq rfl).trans g5
  obtain ⟨-, hl8, -⟩ := hpre.loads (E := entry.envAt k (gE c) c.m0) rfl hb1
  have hrbN : (BitVec.ofNat 64 c.rb).toNat = c.rb := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _ (by decide))]
  -- The registers at the call.
  have hrsp : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (gE c) c.m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact g17
  have hrdi : reg st1.data .rdi = c.rows := (hm.regs .rdi (.var 4) rfl).trans
    (gE_reg .rsi)
  have hrsi : reg st1.data .rsi = reg c.m0 .rdx := (hm.regs .rsi (.var 3) rfl).trans
    (gE_reg .rdx)
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 c.rb := (hm.regs .rdx (.load 1 8 8) rfl).trans hl8
  have hrcx : reg st1.data .rcx = c.h + 16#64 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx (.ptr 1 16) rfl]
    show (entry.envAt k (gE c) c.m0).base 1 + BitVec.ofInt 64 16 = _
    rw [hb1]
    rfl
  have hr8 : reg st1.data .r8 = c.out := (hm.regs .r8 (.var 2) rfl).trans
    (gE_reg .rcx)
  have hcount := hpre.outLt
  have hcn : c.count = (reg c.m0 .r8).toNat := rfl
  have hr9 : (reg st1.data .r9).toNat = 32 * c.count := by
    rw [show reg st1.data .r9 = _ from hm.regs .r9 (.bin .shl .W64 (.var 8) (.lit 5)) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 5 (by decide)]
    show ((gE c 8) <<< 5).toNat = _
    rw [show gE c 8 = reg c.m0 .r8 from gE_reg .r8, BitVec.toNat_shiftLeft]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Memory at the call: as at the entry outside the frame.
  have hwl : writesWithin wEntry.S0 [(0, 0, fsz)] = true := by decide +kernel
  have hsameL := hm.sameOutside_within hA.wf hwl
  have hframe : ∀ p, InLim (entry.envAt k (gE c) c.m0) [(0, 0, fsz)] p → c.frame p := fun p h => by
    have := inLim_single (env := entry.envAt k (gE c) c.m0) (r := 0) (b := gE c 17) (sz := fsz + 8)
      rfl (by rw [g17']; unfold NoWrap; rw [hfb]; omega) h
    rwa [g17'] at this
  have hsame : ∀ p, ¬c.frame p → st1.data.dmem.get? p = c.m0.dmem.get? p :=
    fun p hp => hsameL p fun h => hp (hframe p h)
  have hk : Kept c.m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hdf : st1.data.df = false := hm.df.trans hpre.df
  -- The rows, the state, the digests, for the callee.
  have hbufS := hpre.bufAt_sub hpre.bufH (o := 16) (len' := 200) (by omega) (by omega)
  have hS16 : c.h + BitVec.ofNat 64 16 = c.h + 16#64 := rfl
  rw [hS16] at hbufS
  have hpre1 : HashManyPre c.S st1.data := by
    refine ⟨hdf, callee_stackOk hpre.stack hpre.callee_le hrsp hk,
      hpre.tablesAt_callee hk (fun p hp _ => hsame p hp) hrsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (reg st1.data .r9).toNat % 32 = 0
      rw [hr9]; omega
    · show (reg st1.data .r9).toNat < 2 ^ 63
      rw [hr9]; exact hcount
    · show (reg st1.data .rsi).toNat = (reg st1.data .r9).toNat / 32 * (reg st1.data .rdx).toNat
      rw [hrsi, hr9, hrdx, hrbN, show (reg c.m0 .rdx).toNat = c.rowsLen from rfl, hrows,
        Nat.mul_div_cancel_left _ (by decide)]
    · show BufAt st1.data _ (reg st1.data .rdi) (reg st1.data .rsi).toNat
      rw [hrdi, hrsi]
      exact hpre.bufAt_callee hk hrsp hpre.bufRows
    · show BufAt st1.data _ (reg st1.data .rcx) 200
      rw [hrcx]
      exact hpre.bufAt_callee hk hrsp hbufS
    · show BufAt st1.data _ (reg st1.data .r8) (reg st1.data .r9).toNat
      rw [hr8, hr9]
      exact hpre.bufAt_callee hk hrsp hpre.bufOut
    · show Apart (reg st1.data .r8) (reg st1.data .r9).toNat (reg st1.data .rdi) (reg st1.data .rsi).toNat
      rw [hr8, hr9, hrdi, hrsi]
      exact hpre.apOR
    · show Apart (reg st1.data .r8) (reg st1.data .r9).toNat (reg st1.data .rcx) 200
      rw [hr8, hr9, hrcx]
      have := hpre.apOH
      have h16 : (c.h + 16#64).toNat = c.h.toNat + 16 :=
        toNat_add_ofNat _ 16 (by have := hpre.bufH.2.1; unfold NoWrap at this; omega)
      unfold Apart at this ⊢
      omega
    · show ApartTables (reg st1.data .r8) (reg st1.data .r9).toNat hashManyTables
      rw [hr8, hr9]
      exact hpre.apOT
    · show GotAt st1.data _ [(reg st1.data .r8, (reg st1.data .r9).toNat)] ["memcpy"]
      rw [hr8, hr9]
      exact hpre.gotAt_callee (fun p hp _ => hsame p hp) hrsp fun l hl => (hpre.slot hl).2.2.2
  -- The callee's accesses: its stack, the digests, the rows, the state, the tables, its GOT slot.
  have hh16 : (reg st1.data .rcx).toNat = c.h.toNat + 16 := by
    rw [hrcx]; exact toNat_add_ofNat _ 16 (by have := hpre.bufH.2.1; unfold NoWrap at this; omega)
  have hWr1 : ∀ q, ProverAsm.Keccak.X64.hashManyWr c.S st1.data q → c.Wr q := fun q h =>
    h.elim (hpre.callee_wr hrsp hpre.callee_le) fun h => by rw [hr8, hr9] at h; exact out_wr h
  have hRd1 : ∀ q, ProverAsm.Keccak.X64.hashManyRd c.S st1.data q → c.Rd q := fun q h => by
    rcases h with h | h | h | h | h
    · exact .inl (hWr1 q h)
    · rw [hrdi, hrsi] at h; exact .inr (.inr (.inl h))
    · exact rd_of_hasher h (by omega) (by omega)
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inr h))))
  have cs := hpre.callee_base hrsp
  have hm' : hashManyStack c.S ≤ max (hashManyStack c.S) c.S := Nat.le_max_left _ _
  -- The callee's footprint: the digests and its stack, outer memory.
  have hrc : ∀ a, (InRange c.out (32 * c.count) a ∨
      InRange (stackOf st1.data (hashManyStack c.S)) (hashManyStack c.S) a) → c.Out a :=
    fun a h => h.elim .inr fun h => .inl (inRange_sub h (by rw [cs, hst]; omega)
      (by rw [cs, hst]; omega))
  refine Eventually.bindR (At2.callR (B := afterDirect) (H' := NoH) (P' := Pd c) hA hm hpc hr.hm
    ⟨hpre1, hRd1, hWr1⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 1) (lim := [(0, 0, fsz)]) (clim := []) (cp := [])
    (Rc := fun a => InRange c.out (32 * c.count) a ∨
      InRange (stackOf st1.data (hashManyStack c.S)) (hashManyStack c.S) a)
    (by decide +kernel) fun st2 hq => ?_) fun st2 hA2 => direct_exit hp hpre hr ht hA2
  obtain ⟨hbytes, ⟨hso, hsv⟩, hdf2⟩ := hq
  have hso' : SameOutside st1.data.dmem st2.data.dmem fun a => InRange c.out (32 * c.count) a ∨
      InRange (stackOf st1.data (hashManyStack c.S)) (hashManyStack c.S) a := by
    have h := hso
    simp only [hr8, hr9] at h
    exact h
  refine ⟨⟨hso'.mono fun a h => .inr (.inl h), fun a h => .inl (hrc a h),
    fun r b n hr i hi h => entry_out hpre r b n hr i hi (hrc _ h), hsv.2, hsv.1⟩,
    (fun cc hc => by cases hc), fresh2_none (by decide : afterDirect.rs.length ≤ 1),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), show Pd c _ _ from ⟨?_, hdf2, ?_⟩⟩
  · -- What memory the run changed: the frame, the digests, the callee's stack.
    intro p hp
    rw [hso' p fun h => hp (h.elim .inl fun h => .inr (inRange_sub h (by rw [cs, hst]; omega)
      (by rw [cs, hst]; omega))), hsame p fun h => hp (.inr (inRange_sub h (by rw [hfb, hst]; omega)
      (by rw [hfb, hst]; omega)))]
  · -- The digests of the rows.
    have hrowsB : bytesOf st1.data.dmem c.rows c.rowsLen = bytesOf c.m0.dmem c.rows c.rowsLen :=
      bytesOf_congr fun i hi => hsame _ (hpre.not_frame hpre.bufRows hi)
    have hstB : bytesOf st1.data.dmem (c.h + 16#64) 200 = bytesOf c.m0.dmem (c.h + 16#64) 200 :=
      bytesOf_congr fun i hi => hsame _ (hpre.not_frame hbufS hi)
    have h := hbytes
    simp only [hr8, hr9, hrdi, hrsi, hrcx, hrdx, hrbN] at h
    rw [show (reg c.m0 .rdx).toNat = c.rowsLen from rfl, hrowsB, hstB,
      Nat.mul_div_cancel_left _ (by decide)] at h
    exact h

/-- **From the entry**: the `Direct` arm returns as `LeafHashSpec` says; the `Staged` arm, from the
first `div` on, as `hS` says. -/
theorem entry_spec (hp : Placed code k) (hpre : Pre c) (hr : Run c tr)
    (hS : c.tag = 1 → ∀ st1 : MachineState, Match (entry.envAt k (gE c) c.m0) wEntry.S3 st1.data →
      st1.pc = Host.addrOf (k + 32) → Eventually tr (Done c) st1) :
    Eventually tr (Done c) ⟨c.m0, Host.addrOf k⟩ := by
  have hA : At2 k c.m0 fsz c.Out NoH entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ :=
    at_entry hpre (fun p _ => rfl)
  obtain ⟨-, g5, -, -⟩ := entry_ghosts c
  have hb1 : (entry.envAt k (gE c) c.m0).base 1 = c.h := (Env.base_eq rfl).trans g5
  obtain ⟨ht4, -, hl16⟩ := hpre.loads (E := entry.envAt k (gE c) c.m0) rfl hb1
  have htlt := tag_lt c
  have himgN : (BitVec.ofNat 64 c.img).toNat = c.img := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _ (by decide))]
  -- The tag's test, as the walk's conditions have it.
  have htag : ∀ b, ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).eval
      (entry.envAt k (gE c) c.m0) = b) → (c.tag = 1 ↔ b = true) := fun b hb => by
    rw [← hb]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, ht4, beq_iff_eq]
    constructor
    · intro h; rw [h]
    · intro h
      have := congrArg BitVec.toNat h
      simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        show Width.W32.bits = 32 from rfl] at this
      omega
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wEntry (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `Direct`.
    refine direct_call hp hpre hr (fun h => ?_) hA hm hpc
    have := (htag _ (by simpa [CondsOk, AllOf, SBool.eval] using hc.1)).mp h
    simp at this
  · -- A zero `image`: ruled out.
    exfalso
    have hs := (htag _ (by simpa [CondsOk, AllOf, SBool.eval] using hc.2.1)).mpr rfl
    obtain ⟨-, -, hi, -, -⟩ := hpre.staged hs
    have := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hl16,
      BitVec.and_self, beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    rw [himgN, BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  · -- An `image` above the tile: ruled out.
    exfalso
    have hs := (htag _ (by simpa [CondsOk, AllOf, SBool.eval] using hc.2.2.1)).mpr rfl
    obtain ⟨-, -, -, hi, -⟩ := hpre.staged hs
    have := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl16, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
    obtain ⟨h1, h2⟩ := this
    have himgLt : c.img < 2 ^ 64 := wordOf_lt _ _ (by decide)
    have h1' : ¬(c.img < 16384) := by
      rw [BitVec.ult_eq_decide] at h1
      simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, show Width.W64.bits = 64 from rfl]
        at h1
      omega
    have h2' : c.img ≠ 16384 := fun h => h2 (by rw [h])
    simp only [stageTileBytes] at hi
    omega
  · -- `Staged`: the first `div`.
    have hs := (htag _ (by simpa [CondsOk, AllOf, SBool.eval] using hc.2.2.1)).mpr rfl
    exact hS hs st1 hm hpc

end

end

end ProverAsm.Commit.X64.LeafHash
