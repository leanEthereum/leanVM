module

public import ProverX64V3Clmul.Shim.StartK.DecodeHint
public import ProverX64V3Clmul.Shim.DecodeHint.NameKit
import Elf.X64.Sym.Cfg.RtPost

/-!
# `decode_hint`'s name arms: the call of `string_of`

The name arms (`WitnessStack` 6, `WitnessHeap` 7, `Print` 15) read the name's `&str` at
`nm i` (`NmP`: the index `j`, word `2`, below the names' count) and call
`string_of(out, ptr, len)` with `out` the frame's 24 bytes from `8`. After it (`strRet (i + 4)`,
`StrP`) the result's three words are the ghosts `42` to `44`: `ALLOC_FAILED` with the live blocks
unchanged, or the name's bytes in a new block (none for the empty name), handed out (`StrOut`).
`str_call` takes the call leaf from `nm i` to `strRet (i + 4)` under `StringOfSpec`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre NamesAt namesRegions)
open ProverX64V3Clmul.Shim.StartK (StringOfSpec)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept rtpost_mono)

set_option Elab.async false

@[expose] public section

/-- The name's bytes: name `j`'s UTF-8. -/
def nameBytes (names : List String) (j : Nat) : List UInt8 := (names.getD j "").toUTF8.toList

/-- **At a name's read** (`nm i`): DF clear, the runtime at the entry's `σ0`, the index (word `2`)
below the names' count, RAX `16 ·` the index, RDX the names' slice. -/
def NmP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (names : List String)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtH rt σ0 m0 σ0 d ∧ w m0 2 < names.length ∧ (g 39).toNat = 16 * w m0 2 ∧
    g 40 = reg m0 .rdx

/-- **`string_of`'s result** in the words `c`, `p`, `l` (capacity, pointer, length) for the bytes
`bs`, the runtime from `σ0` to `σ1`: `ALLOC_FAILED` (the capacity all ones, the status the
pointer's low `u32`, the live blocks unchanged), or `bs` in a new block (none for no byte) at a
pointer not null, fewer than `2^63` bytes. -/
def StrOut (S : Nat) (σ0 σ1 : RtState) (m0 d : MachineData) (bs : List UInt8) (c p l : BitVec 64) :
    Prop :=
  (c.toNat = 2 ^ 64 - 1 ∧ p.toNat % 2 ^ 32 = ProverAsm.Model.Shim.allocFailed ∧
      σ1.live = σ0.live) ∨
    (c.toNat = bs.length ∧ l.toNat = bs.length ∧
      ((bs.length = 0 ∧ p = 1#64 ∧ σ1.live = σ0.live) ∨
        (bs.length ≠ 0 ∧ p ≠ 0 ∧ bs.length < 2 ^ 63 ∧
          Handed S σ0 σ1 (fun _ ↦ False) m0 d p bs.length ∧ BytesAt d.dmem p bs ∧
          σ1.live = (p, bs.length) :: σ0.live)))

/-- **After `string_of`** (`strRet`): DF clear, the index below the names' count, the runtime at
some `σ1` given nothing, the result in the ghosts `42` to `44` (`StrOut`). -/
def StrP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (names : List String) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ w m0 2 < names.length ∧ ∃ σ1, RtH rt σ0 m0 σ1 d ∧ NoGift σ0 σ1 m0 ∧
    StrOut S σ0 σ1 m0 d (nameBytes names (w m0 2)) (g 42) (g 43) (g 44)

/-- `string_of`'s symbol. -/
abbrev strOfSym : Label := ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.entryLabel

end

public section

/-! ## Words -/

/-- A mapped word is the word `wordOf` reads. -/
theorem word_wordOf {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (wordOf d a 8) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    LibcWitness.wordOf_eq_ofBytes]

/-- `n` bytes are below `256^n`. -/
theorem wordOf_lt_pow (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt_pow d a n
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    generalize ((List.range n).map fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat *
      256 ^ i).sum = x at ih ⊢
    generalize ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat = b at hb ⊢
    generalize 256 ^ n = P at ih ⊢
    have : b * P ≤ 255 * P := Nat.mul_le_mul_right _ (by omega)
    omega

/-- A `u32` is below `2^32`. -/
theorem u32At_lt (d : DataMem) (a : BitVec 64) (k : Nat) : u32At d a k < 2 ^ 32 :=
  wordOf_lt_pow d _ 4

/-- A word's low `u32`. -/
theorem u32_of_u64 (d : DataMem) (a : BitVec 64) (k : Nat) :
    u32At d a k = u64At d a k % 2 ^ 32 := by
  rw [u64_split, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (u32At_lt d a k)]


/-! ## The call -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat}

/-- `string_of`'s `out`, the frame's 24 bytes from `8`, is on the stack. -/
theorem out8_scr (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64) 24 a) :
    scratchRet m0 S a ∧ (rspOf m0).toNat - frameSize + 8 ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - frameSize + 32 := by
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  have hfs : frameSize = 112 := rfl
  rw [hfs] at hS ⊢ h
  have hf := rsp_sub (x := rspOf m0) (n := 112) (by omega)
  have h8 : (rspOf m0 - BitVec.ofNat 64 112 + 8#64).toNat = (rspOf m0).toNat - 112 + 8 := by
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by rw [hf]; omega), hf]
  rw [inRange_iff (by rw [h8]; omega), h8] at h
  refine ⟨?_, by omega, by omega⟩
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte from `S` below RSP to the return address is on the stack. -/
theorem scr_of (hpre : DecodeHintPre rt S σ0 names arms m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- `string_of`'s `out`'s address. -/
theorem out8_toNat (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64).toNat = (rspOf m0).toNat - 104 := by
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  have hfs : frameSize = 112 := rfl
  rw [hfs] at hS ⊢
  have hf := rsp_sub (x := rspOf m0) (n := 112) (by omega)
  rw [show (8#64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by rw [hf]; omega), hf]
  omega

/-- A byte of `string_of`'s `out`: data memory, not the runtime's, on the stack. -/
theorem out8_byte (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {t : Nat}
    (ht : t < 24) :
    (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 + BitVec.ofNat 64 t)).isSome ∧
      ¬ σ0.own (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 + BitVec.ofNat 64 t) ∧
      scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 + BitVec.ofNat 64 t) := by
  have hin : InRange (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64) 24
      (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 + BitVec.ofNat 64 t) := by
    unfold InRange
    rw [BitVec.add_comm _ (BitVec.ofNat 64 t), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact ht
  obtain ⟨hsc, h1, h2⟩ := out8_scr hpre hS hin
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  generalize rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 + BitVec.ofNat 64 t = a at hsc h1 h2 ⊢
  have hfs : frameSize = 112 := rfl
  rw [hfs] at h1 h2 hS
  have := Callees.stack_ok hpre.1 (a := a) (by omega) (by omega)
  exact ⟨this.1, this.2, hsc⟩

/-- **The call of `string_of`** from a name's read (`nm i`): its precondition from `decode_hint`'s
(the name's `&str` and bytes as the entry had them), and its result at `strRet (i + 4)`. -/
theorem str_call (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {Ss : Nat}
    (hstr : StringOfSpec rt Ss) (hSs : Ss + frameSize ≤ S) {i : Nat}
    (hrs : (nm i).rs = stdRs ++ [(41, 16)]) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (nm i) (NmP rt σ0 m0 names) g st (rtRel σ0.own)) {Sy : SState}
    (hm : Match ((nm i).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((nm i).envAt k g st.data) k st1 (.call strOfSym (i + 4)))
    (hrsi : Sy.reg .rsi = some (.load 8 0 8)) (hrdx : Sy.reg .rdx = some (.load 8 8 8))
    (hrdi : Sy.reg .rdi = some (.ptr 0 8)) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hwl : writesWithin Sy [(0, 0, 8)] = true)
    (hok : callOk2 [] [] [(0, 8, 42), (0, 16, 43), (0, 24, 44)] (nm i) (strRet (i + 4)) 8 Sy
      [(0, 0, 8)] [(0, 8, 32)] [] = true)
    (hcv : ((nm i).dirty ++ [(0, 0, 8)] ++ [(0, 8, 32)]).all
      (covered [] (exOf [] [(0, 8, 42), (0, 16, 43), (0, 24, 44)]) (nm i) (strRet (i + 4))) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k m0 frameSize (OutD σ0 S m0) NoH (strRet (i + 4))
      (StrP rt S σ0 m0 names) (gC [] [] [(0, 8, 42), (0, 16, 43), (0, 24, 44)]
        ((nm i).envAt k g st.data) st2.data) st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, hrt, hjn, h39, h40⟩ := hA.p
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  have hfs : frameSize = 112 := rfl
  set j := w m0 2 with hjdef
  set p := reg m0 .rdx + BitVec.ofNat 64 (16 * j) with hpdef
  have hreg : ((nm i).envAt k g st.data).regions = regs8 m0 ++ [(g 41, 16)] :=
    cut_regions (ex := [(41, 16)]) hrs hA rfl
  have hb0 : ((nm i).envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 frameSize :=
    Env.base_eq (n := frameSize + 8) (by rw [hreg]; rfl)
  -- region `8`, the name's `&str`: at `p`
  have hb8 : ((nm i).envAt k g st.data).base 8 = p := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 40) (.var 39)) 8 0 rfl
    rw [BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (g 40) (g 39) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h40, hpdef]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [h39, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (g 39).isLt; omega)]
  -- the names' slice is listed, the `&str` at `p` its `j`-th 16 bytes
  have hsl : (reg m0 .rdx, 16 * names.length) ∈ ListedR names arms m0 := by
    simp [ListedR, namesRegions]
  have hmapS : Mapped m0.dmem (reg m0 .rdx) (16 * names.length) := hpre.2.2.2.2.2.2.1
  have hkp : ∀ t < 16, st.data.dmem.get? (p + BitVec.ofNat 64 t) = m0.dmem.get? (p + BitVec.ofNat 64 t) :=
    fun t ht ↦ by
      have e : p + BitVec.ofNat 64 t = reg m0 .rdx + BitVec.ofNat 64 (16 * j + t) := by
        rw [hpdef, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e]
      exact listed_kept hpre hS hA hreg rfl (fun _ h ↦ h.elim) hsl (by omega) (hmapS _ (by omega))
  -- the walk to the call: the runtime, memory kept, RSP and RDI
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk
  have hrt1 := leaf_rt hpre hS hA hreg hm hwl (by decide) hrt
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 frameSize := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show ((nm i).envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, BitVec.ofInt_ofNat, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show ((nm i).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    rfl
  have hRt : RtPre rt Ss σ0 st1.data :=
    Callees.rtpre_callee_off hpre.1 hSs (by decide) hrsp1 hk1 hrt1.1.1 hrt1.1.2.2.1.1
  -- the name's pointer and length, the entry's
  have hw8 : ∀ o, o % 8 = 0 → o + 8 ≤ 16 →
      wordOf st.data.dmem (p + BitVec.ofNat 64 o) 8 = fieldOf m0.dmem p (o / 8) := by
    intro o ho8 ho
    unfold fieldOf
    rw [show 8 * (o / 8) = o by omega]
    exact ProverAsm.Runtime.wordOf_congr fun t ht ↦ by
      rw [addr_add, hkp (o + t) (by omega), ← addr_add]
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 (fieldOf m0.dmem p 0) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show ((nm i).envAt k g st.data).load 8 0 8 = _
    rw [Callees.load8, hb8]
    exact congrArg _ (hw8 0 rfl (by decide))
  have hrdx1 : reg st1.data .rdx = BitVec.ofNat 64 (fieldOf m0.dmem p 1) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]
    show ((nm i).envAt k g st.data).load 8 8 8 = _
    rw [Callees.load8, hb8]
    exact congrArg _ (hw8 8 rfl (by decide))
  obtain ⟨hlen, hbytes, hnw⟩ := hpre.2.2.1 j hjn
  have hnb : nameBytes names j = names[j].toUTF8.toList := by
    unfold nameBytes; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn, Option.getD_some]
  have hlt0 : fieldOf m0.dmem p 0 < 2 ^ 64 := LibcWitness.wordOf_lt _ _
  have hlt1 : fieldOf m0.dmem p 1 < 2 ^ 64 := LibcWitness.wordOf_lt _ _
  -- the stack: `out` at RSP + 8, 24 bytes; `string_of`'s scratch stack inside `decode_hint`'s
  have hsr : ∀ a, scratchRet st1.data Ss a → scratchRet m0 S a := fun a ha ↦ by
    unfold scratchRet at ha ⊢
    rw [hrsp1] at ha
    have hf := rsp_sub (x := rspOf m0) (n := frameSize) (by omega)
    rw [inRange_iff (by rw [rsp_sub (by rw [hf]; omega), hf]; omega), rsp_sub (by rw [hf]; omega), hf] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  have hout : ∀ t < 24, InRange (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64) 24
      (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 + BitVec.ofNat 64 t) := fun t ht ↦ by
    unfold InRange
    rw [BitVec.add_comm _ (BitVec.ofNat 64 t), BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact ht
  have hPc : Callees.FPre rt Ss σ0 [(.rdi, 24)] st1.data := by
    refine ⟨hm.df.trans hdf, hRt, ?_, List.pairwise_singleton _ _⟩
    intro o ho
    simp only [objAddrs, List.map_cons, List.map_nil, List.mem_singleton] at ho
    subst ho
    dsimp only
    rw [hrdi1]
    refine ⟨fun t ht ↦ hk1.getRt (out8_byte hpre hS ht).2.1 (out8_byte hpre hS ht).1, ?_, ?_, fun t ht ↦ (out8_byte hpre hS ht).2.1, ?_⟩
    · unfold NoWrap
      rw [out8_toNat hpre hS]
      have := (rspOf m0).isLt
      omega
    · unfold Apart
      obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
      have hfs : frameSize = 112 := rfl
      rw [hrsp1, out8_toNat hpre hS]
      rw [hfs] at hSs hS ⊢
      have hf := rsp_sub (x := rspOf m0) (n := 112) (by omega)
      rw [rsp_sub (by rw [hf]; omega), hf]
      omega
    · intro l hl t ht h
      exact hpre.1.2.1.2.2.2.2.2 l hl t ht (out8_scr hpre hS h).1
  -- the name's bytes at the call: the entry's
  have hnmR : (BitVec.ofNat 64 (fieldOf m0.dmem p 0), fieldOf m0.dmem p 1) ∈ ListedR names arms m0 := by
    unfold ListedR namesRegions
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hjn, rfl⟩))))))
  have hlenN : fieldOf m0.dmem p 1 = (nameBytes names j).length := by
    rw [hnb, ProverAsm.Model.Shim.length_toUTF8_toList]; exact hlen
  have hkeep1 : ∀ {x : BitVec 64 × Nat}, x ∈ ListedR names arms m0 → ∀ t < x.2,
      (m0.dmem.get? (x.1 + BitVec.ofNat 64 t)).isSome →
      st1.data.dmem.get? (x.1 + BitVec.ofNat 64 t) = m0.dmem.get? (x.1 + BitVec.ofNat 64 t) := by
    intro x hx t ht hs
    rw [← listed_kept hpre hS hA hreg rfl (fun _ h ↦ h.elim) hx ht hs]
    refine hm.sameOutside_within hA.wf hwl _ fun hq ↦ ?_
    obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := hq
    rw [List.mem_singleton] at hq
    subst hq
    rw [hreg] at hb'
    simp only [regs8, frameRs, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    simp only at h1 h2
    exact ((hpre.2.2.2.2.2.2.2.2.1 x hx).2 t ht).2.1 (frame_scr hpre hS (by omega) (by omega))
  have hby : BytesAt st1.data.dmem (reg st1.data .rsi) (nameBytes names j) := by
    rw [hnb]
    intro t ht
    have hb := hbytes t ht
    have ht' : t < fieldOf m0.dmem p 1 := by rw [hlenN, hnb]; exact ht
    rw [hrsi1, hkeep1 hnmR t ht' (by rw [hb]; rfl), hb]
  have hl : (nameBytes names j).length = (reg st1.data .rdx).toNat := by
    rw [hrdx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, hlenN]
  have hnw' : NoWrap (reg st1.data .rsi) (nameBytes names j).length := by
    rw [hrsi1, ← hlenN]; exact (hpre.2.2.2.2.2.2.2.2.1 _ hnmR).1
  have hno : ∀ t < (nameBytes names j).length, ¬ σ0.own (reg st1.data .rsi + BitVec.ofNat 64 t) ∧
      ¬ scratchRet st1.data Ss (reg st1.data .rsi + BitVec.ofNat 64 t) := fun t ht ↦ by
    rw [hrsi1]
    obtain ⟨h1, h2, -⟩ := (hpre.2.2.2.2.2.2.2.2.1 _ hnmR).2 t (by rw [hlenN]; exact ht)
    exact ⟨h1, fun h ↦ h2 (hsr _ h)⟩
  -- the bytes of `decode_hint`'s regions at the call: the function's
  have hentE : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((nm i).envAt k g st.data).regions[r]? = some (b, n) →
      ∀ t < n, Ent σ0 S frameSize m0 [] (b + BitVec.ofNat 64 t) := by
    intro r b n hr t ht
    rw [hreg] at hr
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · rw [List.getElem?_append_left (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hr
      exact (regs8_ent hpre hS _ (List.mem_of_getElem? hr)).2 t ht
    · have hlen : (regs8 m0).length = 8 := rfl
      rw [List.getElem?_append_right (by omega), hlen] at hr
      rcases Nat.lt_or_ge (r - 8) 1 with h1 | h1
      · rw [show r - 8 = 0 by omega] at hr
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        -- region `8`: the `&str` at `p`, of the names' slice
        have hg41 : g 41 = p := by
          rw [← hb8]
          exact (Env.base_eq (n := 16) (by rw [hreg]; rfl)).symm
        rw [hg41]
        have e : p + BitVec.ofNat 64 t = reg m0 .rdx + BitVec.ofNat 64 (16 * j + t) := by
          rw [hpdef, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [e]
        obtain ⟨h1, h2, -⟩ := (hpre.2.2.2.2.2.2.2.2.1 _ hsl).2 (16 * j + t) (by omega)
        obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
        exact Callees.ent_of hpre.1 (hmapS _ (by omega)) h1
          (fun ⟨hl, hh⟩ ↦ h2 (scr_of hpre hl (Nat.lt_of_lt_of_le hh
            (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))))) fun r hr ↦ by cases hr
      · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at hr
        cases hr
  refine Eventually.mono (At2.call hA hm hpc (hstr σ0 (nameBytes names j)) ⟨hPc, hby, hl, hnw', hno⟩
    rfl (B := strRet (i + 4)) (σ := []) (res := []) (resM := [(0, 8, 42), (0, 16, 43), (0, 24, 44)])
    (p := 8) (lim := [(0, 0, 8)]) (clim := [(0, 8, 32)]) (cp := [])
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Ss a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h ↦ h
  intro st2 ⟨hdf2, hhole, σ1, hrp, hng, hres⟩
  -- `out`'s bytes: region `0` from `8` to `32`
  have hgift : ∀ a, InRange (reg st1.data .rdi) 24 a →
      InLim ((nm i).envAt k g st.data) [(0, 8, 32)] a := by
    intro a h
    rw [hrdi1] at h
    have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64) 24 := by
      unfold NoWrap; rw [out8_toNat hpre hS]; have := (rspOf m0).isLt; omega
    rw [inRange_nat hnw, out8_toNat hpre hS] at h
    have hfs : frameSize = 112 := rfl
    have hf := rsp_sub (x := rspOf m0) (n := frameSize) (by rw [hfs] at hS ⊢; omega)
    refine ⟨(0, 8, 32), List.mem_singleton_self _, _, _, (by rw [hreg]; rfl), ?_, ?_⟩ <;>
      simp only <;> rw [hf, hfs] <;> omega
  have hE1 : ∀ a, InLim ((nm i).envAt k g st.data) ((nm i).dirty ++ [(0, 0, 8)] ++ [(0, 8, 32)]) a →
      InLim ((strRet (i + 4)).envAt k (gC [] [] [(0, 8, 42), (0, 16, 43), (0, 24, 44)]
        ((nm i).envAt k g st.data) st2.data) st2.data) (strRet (i + 4)).dirty a :=
    fun a h ↦ covered_all (gC_gok _ _ _ _ _) hcv h
  refine ⟨⟨hrp.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr t ht h ↦ ?_,
      hrp.keep.call fun _ h ↦ ⟨.inl h, .inl h⟩,
      hrp.1.1⟩, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq), fun a h ↦ .inl (hE1 a (h.elim id False.elim)), ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hgift a h)
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (Callees.scratch_out hpre.1 hSs hrsp1 h)
    · exact hk1.out (fun _ ho ↦ .inl ho) h
  · have he := hentE r b n hr t ht
    rcases h with h | h | h
    · exact he.2 (.inl h)
    · exact he.2 (Callees.scratch_out hpre.1 hSs hrsp1 h)
    · have := hk1.getRt (fun ho ↦ he.2 (.inl ho)) he.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `StrP`: the runtime, the result's words
    have hrt2 : RtH rt σ0 m0 σ1 st2.data := ⟨⟨hrp.2.1, hrp.2.2.1, ⟨hrp.got, hrp.threads⟩,
      fun a ha ↦ (hng a ha).elim .inl fun h ↦ (hk1.isNoneRt h).elim .inl fun h ↦ .inr (.inl h)⟩, hrt1.2.trans hhole⟩
    have hng' : NoGift σ0 σ1 m0 := fun a ha ↦ (hng a ha).elim .inl hk1.isNoneRt
    set o := reg st1.data .rdi with hodef
    have hmo : Mapped st2.data.dmem o 24 := fun t ht ↦
      have hob := hPc.2.2.1 (o, 24) (by simp [objAddrs, hodef])
      hrp.keep.getRt (hob.2.2.2.1 t ht) (hob.1 t ht)
    have hw : ∀ kk, kk < 3 → word st2.data.dmem (o + BitVec.ofNat 64 (8 * kk)) =
        BitVec.ofNat 64 (fieldOf st2.data.dmem o kk) := fun kk hkk ↦
      word_wordOf fun t ht ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hmo _ (by omega)
    have hb0' : ((nm i).envAt k g st.data).base 0 = o - 8#64 := by
      rw [hb0, hrdi1, BitVec.add_sub_cancel]
    have hg : ∀ kk, kk < 3 → ((nm i).envAt k g st.data).base 0 + BitVec.ofNat 64 (8 + 8 * kk) =
        o + BitVec.ofNat 64 (8 * kk) := fun kk _ ↦ by
      rw [hb0', BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    have e42 : gC [] [] [(0, 8, 42), (0, 16, 43), (0, 24, 44)] ((nm i).envAt k g st.data) st2.data 42 =
        BitVec.ofNat 64 (fieldOf st2.data.dmem o 0) := by
      rw [← hw 0 (by decide), ← hg 0 (by decide)]; rfl
    have e43 : gC [] [] [(0, 8, 42), (0, 16, 43), (0, 24, 44)] ((nm i).envAt k g st.data) st2.data 43 =
        BitVec.ofNat 64 (fieldOf st2.data.dmem o 1) := by
      rw [← hw 1 (by decide), ← hg 1 (by decide)]; rfl
    have e44 : gC [] [] [(0, 8, 42), (0, 16, 43), (0, 24, 44)] ((nm i).envAt k g st.data) st2.data 44 =
        BitVec.ofNat 64 (fieldOf st2.data.dmem o 2) := by
      rw [← hw 2 (by decide), ← hg 2 (by decide)]; rfl
    have hlt : ∀ kk, (BitVec.ofNat 64 (fieldOf st2.data.dmem o kk)).toNat = fieldOf st2.data.dmem o kk :=
      fun kk ↦ by unfold fieldOf; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]
    refine ⟨hdf2, hjn, σ1, hrt2, hng', ?_⟩
    unfold StrOut
    rw [e42, e43, e44, hlt, hlt, hlt]
    rcases hres with ⟨h0, h4, hlv⟩ | ⟨h0, h2, hc⟩
    · refine .inl ⟨h0, ?_, hlv⟩
      rw [← h4, u32_of_u64]
      rfl
    · refine .inr ⟨h0, h2, ?_⟩
      rcases hc with ⟨hn, hq, hlv⟩ | ⟨hn, hq0, hlt, hH, hB, hlv⟩
      · exact .inl ⟨hn, by rw [hq], hlv⟩
      · exact .inr ⟨hn, hq0, hlt, Callees.handed_up_off hpre.1 (Callees.oldOk_nil _ _ _)
          (G := fun _ ↦ False) (G' := fun _ ↦ False) (fun _ h ↦ h) (fun _ h ↦ h.elim) hk1 hH, hB, hlv⟩

end

end

end ProverX64V3Clmul.Shim.DecodeHint
