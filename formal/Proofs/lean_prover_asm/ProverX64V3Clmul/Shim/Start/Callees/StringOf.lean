module

public import ProverX64V3Clmul.Shim.StartK.DecodeHint
public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Runtime.X64.FinishGrowB7
public import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.FinishGrowB7
public meta import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStringOf
import Elf.X64.Sym.Cfg.RtPost

/-!
# `string_of` meets `StartK.StringOfSpec`

`leanvm_prover_pin::string_of(out, ptr, len)` (RDI, RSI, RDX) copies `len` bytes into a new
`String`: for `len = 0` the empty one (capacity `0`, the dangling pointer `1`); else it calls
`finish_growB7_(tmp, 0, 1, len)` (`FinishGrowB7.FgB7Spec`) with `tmp` 24 bytes of its frame, and
on its error writes `ALLOC_FAILED` at `out` (the word all ones, the `u32` `4` at `8`), else copies
the bytes into the new block with `memcpy` and returns the `String` (`len`, the block, `len`).
`finish_grow`'s error is its contract's error disjunct; no path panics.

The cuts (`OutFrame`, the frame of 80 bytes: three pushes, 48 bytes of locals, the callee's return
slot; `out`; `memcpy`'s GOT slot): the entry, `post` after `finish_grow` (`tmp`'s two words the
ghosts `20` and `21`), `post2` after `memcpy`.
-/

namespace ProverX64V3Clmul.Shim.Start.StringOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Prove.LeanvmProverPinStringOf
open ProverAsm.Runtime.X64.OutFrame (OutPre Out Ent NoH okq entry_at entry_regions mid_regions
  regions_ent rtAt0 rtpre_callee scratch_out scratch_ret scratch_bounds scratch_stack stackOk_callee handed_up inLim_ent
  inLim_frame inLim_not_got gotSlots_write exit_rt stack_ok not_ent not_stack)
open ProverAsm.Runtime.X64.FinishGrow (word_at rsp_sub inRange_nat cZero cZero_spec unm_of_kept
  toNat_off add_ofNat_sub bytesOf_congr)
open ProverAsm.Runtime.X64.FinishGrowB7 (FgB7Spec FgB7Pre FgB7Post holeKept_ent)
open ProverX64V3Clmul.Shim.Callees (wordAt_leaf handed_kept apart_of_disj inRange_exists')
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The runtime function it calls through its GOT slot. -/
abbrev syms : List Label := ["memcpy"]

/-- The cuts' regions. -/
abbrev frameRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  ProverAsm.Runtime.X64.OutFrame.frameRs 80 syms m0

/-- The entry's ghosts. -/
abbrev g0 [Host] (m0 : MachineData) : Nat → BitVec 64 := ProverAsm.Runtime.X64.OutFrame.g0 80 syms m0

/-- The entry; the call of `finish_grow` returns to directive 32. -/
abbrev entry : Cut2 := ProverAsm.Runtime.X64.OutFrame.entry 80 syms 32

/-- The return address and the pushed R15, R14 and RBX. -/
def saveW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 15⟩, ⟨0, 64, 8, .var 14⟩, ⟨0, 56, 8, .var 1⟩]

/-- After the prologue: RBX the bytes (RSI), R15 `out`, R14 `len` (RDX). -/
def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 4), (.r15, .ptr 1 0), (.r14, .var 3), (.rbp, .var 7),
    (.r12, .var 12), (.r13, .var 13)]

/-- After `finish_grow`: `tmp`'s words (frame bytes `32` and `40`) the ghosts `20` and `21`;
`memcpy`'s call returns to directive 44. -/
abbrev post : Cut2 :=
  ProverAsm.Runtime.X64.OutFrame.mid 80 syms 32 44 keep (saveW ++ [⟨0, 32, 8, .var 20⟩, ⟨0, 40, 8, .var 21⟩])

/-- After `memcpy`: the local `String`'s capacity `len` and pointer (ghost 21). -/
abbrev post2 : Cut2 :=
  ProverAsm.Runtime.X64.OutFrame.mid 80 syms 44 0 keep (saveW ++ [⟨0, 8, 8, .var 3⟩, ⟨0, 16, 8, .var 21⟩])

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

sym_walk wPost2 := run code (jumpTable code) [] post2.i post2.S

/-! ## The facts the cuts carry -/

/-- **`string_of`'s precondition**, `StringOfSpec`'s, with `out` as `OutPre` states it. -/
structure Facts [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (bs : List UInt8)
    (m0 : MachineData) : Prop where
  out : OutPre rt S σ0 m0
  bytes : BytesAt m0.dmem (reg m0 .rsi) bs
  len : bs.length = (reg m0 .rdx).toNat
  nw : NoWrap (reg m0 .rsi) bs.length
  src : ∀ i < bs.length, ¬σ0.own (reg m0 .rsi + BitVec.ofNat 64 i) ∧
    ¬scratchRet m0 S (reg m0 .rsi + BitVec.ofNat 64 i)

/-- After `finish_grow`: the hole as at the entry; `len ≠ 0`; `tmp`'s first word (ghost 20) the
error `1`, the live blocks unchanged, or `0` and the new block (ghost 21). -/
def PostP [Host] (rt : Runtime) (σ0 : RtState) (S : Nat) (bs : List UInt8) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ bs.length ≠ 0 ∧ ∃ σ1, ProverAsm.Runtime.X64.OutFrame.RtAt rt σ0 m0 σ1 d ∧
    ((g 20 = 1#64 ∧ σ1.live = σ0.live) ∨ (g 20 = 0#64 ∧ g 21 ≠ 0 ∧ bs.length < 2 ^ 63 ∧
      Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) bs.length ∧
      σ1.live = (g 21, bs.length) :: σ0.live))

/-- After `memcpy`: the hole as at the entry; the new block (ghost 21) holds the bytes. -/
def Post2P [Host] (rt : Runtime) (σ0 : RtState) (S : Nat) (bs : List UInt8) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ bs.length ≠ 0 ∧
    ∃ σ1, ProverAsm.Runtime.X64.OutFrame.RtAt rt σ0 m0 σ1 d ∧ g 21 ≠ 0 ∧
    bs.length < 2 ^ 63 ∧
    Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) bs.length ∧
    σ1.live = (g 21, bs.length) :: σ0.live ∧ BytesAt d.dmem (g 21) bs

/-- `StringOfSpec`'s postcondition. -/
def Post [Host] (rt : Runtime) (S : Nat) (σ : RtState) (bs : List UInt8) (m m' : MachineData) :
    Prop :=
  let o := reg m .rdi; let n := bs.length; let q := fieldOf m'.dmem o 1
  m'.df = false ∧ HoleKept m m' ∧ ∃ σ', RtPost rt S σ σ' (InRange o 24) m m' ∧ NoGift σ σ' m ∧
    ((fieldOf m'.dmem o 0 = 2 ^ 64 - 1 ∧ u32At m'.dmem o 8 = ProverAsm.Model.Shim.allocFailed ∧
        σ'.live = σ.live) ∨
      (fieldOf m'.dmem o 0 = n ∧ fieldOf m'.dmem o 2 = n ∧
        ((n = 0 ∧ q = 1 ∧ σ'.live = σ.live) ∨
          (n ≠ 0 ∧ BitVec.ofNat 64 q ≠ 0 ∧ n < 2 ^ 63 ∧ Handed S σ σ' (fun _ ↦ False) m m' (BitVec.ofNat 64 q) n ∧
            BytesAt m'.dmem (BitVec.ofNat 64 q) bs ∧ σ'.live = (BitVec.ofNat 64 q, n) :: σ.live))))

/-- The function's return, its contract's. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (bs : List UInt8) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post rt S σ0 bs m0 st.data

end

/-! ## Facts -/

theorem syms_sub : syms.Sublist runtimeSyms := by decide

theorem syms_labs : ProverAsm.Runtime.X64.OutFrame.LabsOk syms := by unfold ProverAsm.Runtime.X64.OutFrame.LabsOk; decide

/-- The bytes a `BytesAt` names are the memory's bytes there. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs :=
  List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 => by
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [h i h2]
    rfl

/-- The `u32` `4` a leaf wrote, `ALLOC_FAILED`. -/
theorem u32_four [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    {r : Nat} {b : BitVec 64} {n off : Nat} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 4 ≤ n) (hw : ∀ t < 4, findWrite r (off + t) S'.mem = some (.lit 4, t)) :
    u32At m.dmem b off = 4 := by
  refine (wordAt_of_digits (n := 4) (v := 4) (by decide) fun t ht => ?_).2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf Sm : Nat} {σ0 : RtState} {bs : List UInt8}
  {m0 : MachineData}

/-- `out` as `OutPre` states it, from the frame's precondition. -/
theorem outPre_of {σ : RtState} {m : MachineData} (h : Callees.FPre rt S σ [(.rdi, 24)] m) :
    OutPre rt S σ m := by
  obtain ⟨hdf, hrt, ho, -⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho (reg m .rdi, 24) (List.mem_singleton_self _)
  exact ⟨hdf, hrt, h1, h2, h3, h4, h5⟩

/-- `tmp`, the 24 bytes `finish_grow` writes, 32 bytes into the frame. -/
abbrev tmpA (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 48

/-- `tmp`'s bytes are on the stack. -/
theorem tmp_scr (F : Facts rt S σ0 bs m0) (hS : 80 ≤ S) {a : BitVec 64}
    (h : InRange (tmpA m0) 24 a) : scratchRet m0 S a ∧ (rspOf m0).toNat - 48 ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - 24 := by
  obtain ⟨hS0, hS1, -⟩ := F.out.2.1.1
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [inRange_iff (by rw [h48]; omega), h48] at h
  refine ⟨?_, by omega, by omega⟩
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte of the source, `i` in: data memory at the entry, none of the runtime's, off the stack. -/
theorem src_ok (F : Facts rt S σ0 bs m0) {i : Nat} (hi : i < bs.length) :
    (m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (reg m0 .rsi + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (reg m0 .rsi + BitVec.ofNat 64 i) :=
  ⟨by rw [F.bytes i hi]; rfl, (F.src i hi).1, (F.src i hi).2⟩

/-- A byte the runtime owned or that was not data memory is no byte of the source. -/
theorem src_apart (F : Facts rt S σ0 bs m0) {a : BitVec 64} (ha : σ0.own a ∨ Unm m0 a) :
    ¬InRange (reg m0 .rsi) bs.length a := fun h => by
  obtain ⟨j, hj, rfl⟩ := inRange_exists' F.nw h
  obtain ⟨hm, ho, -⟩ := src_ok F hj
  rcases ha with ha | ha
  · exact ho ha
  · unfold Unm at ha; rw [Option.isNone_iff_eq_none.mp ha] at hm; cases hm

/-- **The source is kept** at a cut: no byte of it is dirty (the frame), outer memory or what was
not data memory. -/
theorem src_kept (F : Facts rt S σ0 bs m0) (hS : 80 ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 80 (Out σ0 S 80 m0) NoH c P g st (rtRel σ0.own))
    (hreg : c.regions g = frameRs m0)
    (hd : c.dirty.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 88)) = true) {i : Nat}
    (hi : i < bs.length) :
    st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨hm, ho, hs⟩ := src_ok F hi
  have hS0 := F.out.2.1.1.1
  have hS1 := F.out.2.1.1.2.1
  refine hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · exact hs (inLim_frame (syms := syms) hS0 hS hS1 hreg hd h)
  · exact h
  · rcases h with h | h
    · exact ho h
    · refine hs ?_
      unfold scratchRet
      have hS1 := F.out.2.1.1.2.1
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

end

/-! ## The walks -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf Sm : Nat} {σ0 : RtState} {bs : List UInt8}
  {m0 : MachineData}

omit [Host] in
/-- A byte the runtime owned or that was not data memory, as `Handed`'s first clause gives it. -/
theorem own_or_unm {a : BitVec 64} (h : σ0.own a ∨ (m0.dmem.get? a).isNone ∨ False) :
    σ0.own a ∨ Unm m0 a :=
  h.imp_right fun h => h.elim id False.elim

/-- **The entry's walk**: `len = 0` returns the empty `String`; else the call of `finish_grow`. -/
theorem entry_step (hp : Placed code k) (hfg : FgB7Spec rt Sf) (hS : Sf + 80 ≤ S)
    (F : Facts rt S σ0 bs m0) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 bs m0 st' ∨
      ∃ g', At2 k m0 80 (Out σ0 S 80 m0) NoH post (PostP rt σ0 S bs m0) g' st' (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hA := (entry_at (k := k) 32 syms_sub F.out hS80).toRel (rel := rtRel σ0.own)
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions 32 m0
  have hb0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := by
    rw [hreg]; rfl
  have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0 m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 80 := Env.base_eq hb0
  have hg3 : g0 m0 3 = reg m0 .rdx := hA.fixed.regs .rdx
  obtain ⟨hS0, hS1, -⟩ := F.out.2.1.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `len ≠ 0`: the call of `finish_grow`.
    have hz : (SBool.not (cZero (.var 3))).eval (entry.envAt k (g0 m0) m0) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hz
    have hn0 : bs.length ≠ 0 := fun h ↦ by
      have h3 : (Sym.var 3).eval (entry.envAt k (g0 m0) m0) = 0#64 := by
        show g0 m0 3 = _
        rw [hg3]
        exact BitVec.eq_of_toNat_eq (by rw [← F.len, h]; rfl)
      have := cZero_spec hz
      rw [h3] at this
      exact absurd this (by decide)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hbase0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = tmpA m0 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 32) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 32 = _
      rw [hbase0]
      bv_omega
    have hrcx : reg st1.data .rcx = reg m0 .rdx := (hm.regs .rcx (.var 3) rfl).trans hg3
    have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) rfl
    have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel (hm.kept_ro hA.wf)
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
    have hW1 : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 80)] a → Ent σ0 S 80 m0 a :=
      fun a h => inLim_ent syms_sub F.out hS80 hreg (by decide) h
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ F.out.2.1.2.1 fun a ha =>
      hso1 a fun h => (hW1 a h).2 (.inl ha)
    have hgs := gotSlots_write F.out hS80 hreg (by decide) F.out.2.1.2.2.2.2.1 hso1
    have hPc := rtpre_callee F.out.2.1 hS hrsp hk1 hinv hgs
    have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
    have htmp : ∀ i < 24, (rspOf m0).toNat - 48 ≤ (tmpA m0 + BitVec.ofNat 64 i).toNat ∧
        (tmpA m0 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - 24 := fun i hi ↦ by
      have := tmp_scr F hS80 (a := tmpA m0 + BitVec.ofNat 64 i)
        (by unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hi)
      exact ⟨this.2.1, this.2.2⟩
    have hFg : FgB7Pre rt Sf σ0 st1.data := by
      refine ⟨⟨hm.df.trans hA.p, hPc, ?_, ?_, ?_, ?_, ?_⟩, hrsi⟩
      · rw [hrdi]
        intro i hi
        have := htmp i hi
        exact hk1.getRt (stack_ok F.out.2.1 (by omega) (by omega)).2 (stack_ok F.out.2.1 (by omega) (by omega)).1
      · rw [hrdi]; unfold NoWrap; rw [h48]; omega
      · rw [hrdi, hrsp]
        unfold Apart
        rw [h48, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
        omega
      · rw [hrdi]
        intro i hi
        have := htmp i hi
        exact (stack_ok F.out.2.1 (by omega) (by omega)).2
      · rw [hrdi]
        intro l hl i hi h
        exact F.out.2.1.2.2.2.2.2 l hl i hi (tmp_scr F hS80 h).1
    refine Eventually.mono (At2.call hA hm hpc (hfg σ0) hFg rfl (B := post) (σ := [])
      (res := []) (resM := [(0, 32, 20), (0, 40, 21)]) (p := 3) (lim := [(0, 0, 80)])
      (clim := [(0, 32, 56)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨hdf2, hhk2, σ1, hrp, hown, hres⟩
    have hhk1 : HoleKept m0 st1.data := holeKept_ent (Kept.toRel fun _ h => h) hso1 hW1
    have hgift : ∀ a, InRange (reg st1.data .rdi) 24 a →
        InLim (entry.envAt k (g0 m0) m0) [(0, 32, 56)] a := by
      intro a h
      rw [hrdi] at h
      obtain ⟨-, h1, h2⟩ := tmp_scr F hS80 h
      refine ⟨(0, 32, 56), List.mem_singleton_self _, _, _, hb0, ?_, ?_⟩ <;>
        simp only <;> rw [rsp_sub (by omega)] <;> omega
    refine ⟨⟨hrp.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
        hrp.keep.call fun a h ↦ ⟨.inl h, .inl h⟩, hrp.1.1⟩, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 32, 20), (0, 40, 21)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · exact .inl (hgift a h)
      · exact .inr (.inl (.inr (.inr h)))
    · rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (scratch_out F.out.2.1 hS hrsp h)
      · exact hk1.out (fun _ h ↦ .inl h) h
    · have he := (regions_ent syms_sub F.out hS80 hreg hr).2 i hi
      rcases h with h | h | h
      · exact he.2 (.inl h)
      · exact he.2 (scratch_out F.out.2.1 hS hrsp h)
      · have := hk1.getRt (fun h ↦ he.2 (.inl h)) he.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `PostP`: `tmp`'s words, `finish_grow`'s result.
      have he32 : (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 32 = reg st1.data .rdi := by
        rw [hbase0, hrdi]; bv_omega
      have he40 : (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 40 =
          reg st1.data .rdi + 8#64 := by
        rw [hbase0, hrdi]; bv_omega
      have hrt : ProverAsm.Runtime.X64.OutFrame.RtAt rt σ0 m0 σ1 st2.data :=
        ⟨hrp.2.1, hrp.2.2.1, hrp.tail, fun a ha ↦ (hown a ha).elim .inl hk1.isNoneRt⟩
      have hg20 : gC [] [] [(0, 32, 20), (0, 40, 21)] (entry.envAt k (g0 m0) m0) st2.data 20 =
          word st2.data.dmem (reg st1.data .rdi) := by
        show word _ (_ + BitVec.ofNat 64 32) = _
        rw [he32]
      have hg21 : gC [] [] [(0, 32, 20), (0, 40, 21)] (entry.envAt k (g0 m0) m0) st2.data 21 =
          word st2.data.dmem (reg st1.data .rdi + 8#64) := by
        show word _ (_ + BitVec.ofNat 64 40) = _
        rw [he40]
      have hn : (reg st1.data .rcx).toNat = bs.length := by rw [hrcx, F.len]
      refine ⟨hdf2, hhk1.trans hhk2, hn0, σ1, hrt, ?_⟩
      rw [hg20, hg21]
      rcases hres with ⟨h1, hl⟩ | ⟨h0, ⟨hz, -⟩ | ⟨-, hlt, hq, hH, hlv⟩⟩
      · exact .inl ⟨h1, hl⟩
      · exact absurd (hn.symm.trans hz) hn0
      · rw [hn] at hH hlv hlt
        exact .inr ⟨h0, hq, hlt, handed_up F.out.2.1 hk1 hH, hlv⟩
  · -- `len = 0`: the empty `String`.
    have hz : (SBool.not (cZero (.var 3))).eval (entry.envAt k (g0 m0) m0) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    have hn : bs.length = 0 := by
      have := cZero_spec hz
      have h3 : (Sym.var 3).eval (entry.envAt k (g0 m0) m0) = reg m0 .rdx := hg3
      rw [h3] at this
      rw [F.len, of_decide_eq_true this.symm]
      rfl
    obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt syms_sub F.out hS80 hA hreg hm hpc
      (lim := [(0, 0, 80), (1, 0, 24)]) (by decide +kernel) (by decide +kernel) hA.p (rtAt0 F.out.2.1)
    have hw0 := wordAt_leaf hm hb1 (off := 0) (v := .lit 0) (by decide) (by decide +kernel)
    have hw8 := wordAt_leaf hm hb1 (off := 8) (v := .lit 1) (by decide) (by decide +kernel)
    have hw16 := wordAt_leaf hm hb1 (off := 16) (v := .var 3) (by decide) (by decide +kernel)
    refine .done _ (.inl ⟨h1, h2, hdf', holeKept_ent (Kept.toRel fun _ h => h) hso fun _ h => h, σ0, hpost,
      fun a h => .inl h, .inr ⟨?_, ?_, .inl ⟨hn, ?_, rfl⟩⟩⟩)
    · show wordOf _ (_ + BitVec.ofNat 64 0) 8 = _
      rw [hw0.2, hn]
      rfl
    · show wordOf _ (_ + BitVec.ofNat 64 16) 8 = _
      rw [hw16.2, hn]
      show (g0 m0 3).toNat = 0
      rw [hg3, ← F.len, hn]
    · show wordOf _ (_ + BitVec.ofNat 64 8) 8 = 1
      rw [hw8.2]
      rfl

/-- **After `finish_grow`**: its error writes `ALLOC_FAILED` and returns; else the call of
`memcpy`, the bytes into the new block. -/
theorem post_step (hp : Placed code k) (hmc : MemcpySpec Sm) (hS : Sm + 80 ≤ S)
    (F : Facts rt S σ0 bs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S 80 m0) NoH post (PostP rt σ0 S bs m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 bs m0 st' ∨
      ∃ g', At2 k m0 80 (Out σ0 S 80 m0) NoH post2 (Post2P rt σ0 S bs m0) g' st' (rtRel σ0.own)) st := by
  have hS80 : 80 ≤ S := by omega
  have hreg : (post.envAt k g st.data).regions = frameRs m0 := mid_regions syms_labs hA
  have hb0 : (post.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) := by
    rw [hreg]; rfl
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  have hbase0 : (post.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 80 := Env.base_eq hb0
  obtain ⟨hdf, hhk, hn0, σ1, hrt, hcase⟩ := hA.p
  obtain ⟨hS0, hS1, -⟩ := F.out.2.1.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `finish_grow` succeeded: the call of `memcpy`.
    have hc1 : (!CmpOp.apply .eq .W32 (UnOp.apply (.bytes 0 4) .W64 (g 20)) (BitVec.ofNat 64 1)) =
        true := hc.1
    obtain ⟨-, hq, hlt, hH, hlv⟩ : g 20 = 0#64 ∧ g 21 ≠ 0 ∧ bs.length < 2 ^ 63 ∧
        Handed S σ0 σ1 (fun _ ↦ False) m0 st.data (g 21) bs.length ∧
        σ1.live = (g 21, bs.length) :: σ0.live := by
      rcases hcase with ⟨h1, -⟩ | h
      · rw [h1] at hc1; exact absurd hc1 (by decide)
      · exact h
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (post.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hbase0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 21 := hm.regs .rdi (.var 21) rfl
    have hrsi : reg st1.data .rsi = reg m0 .rsi := (hm.regs .rsi (.var 4) rfl).trans (hA.fixed.regs .rsi)
    have hrdx : (reg st1.data .rdx).toNat = bs.length := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 3) rfl]
      show (g Reg64.rdx.idx).toNat = _
      rw [hA.fixed.regs .rdx]
      exact F.len.symm
    have hkst : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hkst
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
    have hsrc1 : ∀ i < bs.length, st1.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) =
        m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) := fun i hi ↦
      (hso1 _ fun h ↦ (src_ok F hi).2.2 (inLim_frame (syms := syms) hS0 hS80 hS1 hreg (by decide) h)).trans
        (src_kept F hS80 hA hreg (by decide) hi)
    have hH1 := handed_kept hH hkst
    have hstk : ∀ a, InRange (rspOf st1.data) 8 a → scratchRet m0 S a := fun a h ↦ by
      rw [hrsp, inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)] at h
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    have hpos : 0 < bs.length := Nat.pos_of_ne_zero hn0
    have hsk := stackOk_callee F.out.2.1 hS hrsp hk1
    have hMc : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ st1.data.df = false := by
      refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsk (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsk, hm.df.trans hdf⟩ <;>
        simp only [hrdi, hrsi, hrdx]
      · exact hH1.1
      · exact fun i hi ↦ hk1.getRt (src_ok F hi).2.1 (src_ok F hi).1
      · exact hH.2.1
      · exact F.nw
      · exact apart_of_disj F.nw hpos hpos fun i hi h ↦
          src_apart F (own_or_unm (hH.2.2 i hi).1) h
      · exact apart_of_disj (by rw [hrsp]; unfold NoWrap; rw [rsp_sub (by omega)]; omega) hpos
          (by decide) fun i hi h ↦ (hH.2.2 i hi).2.2 (hstk _ h)
    refine Eventually.mono (At2.call hA hm hpc hmc hMc rfl (B := post2) (σ := [])
      (res := []) (resM := []) (p := 3) (lim := [(0, 0, 80)]) (clim := []) (cp := [])
      (Rc := fun a => InRange (g 21) bs.length a ∨ scratch st1.data Sm a)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    rintro st2 ⟨⟨⟨dm, ⟨-, hbyt, hsoq, hsv⟩, hsoS⟩, hkp⟩, hdf2⟩
    simp only [hrdi, hrsi, hrdx] at hbyt hsoq
    have hqs : ∀ i < bs.length, ¬scratch st1.data Sm (g 21 + BitVec.ofNat 64 i) := fun i hi h ↦
      (hH.2.2 i hi).2.2 (scratch_ret F.out.2.1 hS hrsp h)
    have hfr : SameOutside st1.data.dmem st2.data.dmem
        (fun a => InRange (g 21) bs.length a ∨ scratch st1.data Sm a) := fun a ha ↦
      (hsoS a fun h ↦ ha (.inr h)).trans (hsoq a fun h ↦ ha (.inl h))
    -- The hole: the walk wrote its frame, `memcpy` the new block and its stack.
    have hhk2 : HoleKept m0 st2.data :=
      (hhk.trans (holeKept_ent hA.kept hso1 fun _ h ↦ inLim_ent syms_sub F.out hS80 hreg (by decide) h)).trans
        (HoleKept.of_sameOutside hfr fun _ h ↦ h.elim
          (ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hH1.1)
          fun h ↦ ProverX64V3Clmul.Runtime.Mapped.get_of_inRange hsk.2.2
            (show InRange _ (Sm + 8) _ from Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
    -- The runtime across the walk and `memcpy`.
    have hown1 : ∀ a, σ1.own a → ¬(InLim (post.envAt k g st.data) [(0, 0, 80)] a ∨
        InRange (g 21) bs.length a ∨ scratch st1.data Sm a) := by
      intro a ha h
      rcases h with h | h | h
      · exact not_ent (hrt.2.2.2 a ha) (inLim_ent syms_sub F.out hS80 hreg (by decide) h)
      · obtain ⟨j, hj, rfl⟩ := inRange_exists' hH.2.1 h
        exact (hH.2.2 j hj).2.1 ha
      · have := scratch_bounds F.out.2.1 hS hrsp h
        exact not_stack F.out.2.1 (hrt.2.2.2 a ha) (by omega) (by omega)
    have hsoW : SameOutside st.data.dmem st2.data.dmem (fun a => InLim (post.envAt k g st.data)
        [(0, 0, 80)] a ∨ InRange (g 21) bs.length a ∨ scratch st1.data Sm a) := fun a ha ↦
      (hfr a fun h ↦ ha (.inr h)).trans (hso1 a fun h ↦ ha (.inl h))
    have hrt2 : ProverAsm.Runtime.X64.OutFrame.RtAt rt σ0 m0 σ1 st2.data :=
      ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha ↦ hsoW a (hown1 a ha),
        ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 (hkst.trans hkp),
        hrt.2.2.1.frame hsoW (fun l hl i hi h ↦ by
          rcases h with h | h | h
          · exact inLim_not_got F.out hS80 hreg (by decide) l hl i hi h
          · exact hrt.2.2.1.1.2.1 (g 21, bs.length) (by rw [hlv]; exact List.mem_cons_self) l hl i hi h
          · exact F.out.2.1.2.2.2.2.2 l hl i hi (scratch_ret F.out.2.1 hS hrsp h)),
        hrt.2.2.2⟩
    have hbs1 : NativeRustcX64.bytesOf st1.data.dmem (reg m0 .rsi) bs.length = bs :=
      (bytesOf_congr hsrc1).trans (bytesOf_of_bytesAt F.bytes)
    rw [hbs1] at hbyt
    refine ⟨⟨hfr.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, Kept.toRel hkp, hsv.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · rcases h with h | h
      · obtain ⟨j, hj, rfl⟩ := inRange_exists' hH.2.1 h
        rcases own_or_unm (hH.2.2 j hj).1 with h | h
        · exact .inl (.inl h)
        · exact .inr h
      · exact .inl (scratch_out F.out.2.1 hS hrsp h)
    · have he := (regions_ent syms_sub F.out hS80 hreg hr).2 i hi
      rcases h with h | h
      · obtain ⟨j, hj, he'⟩ := inRange_exists' hH.2.1 h
        rw [he'] at he
        exact not_ent (own_or_unm (hH.2.2 j hj).1) he
      · exact he.2 (scratch_out F.out.2.1 hS hrsp h)
    · exact ⟨hdf2, hhk2, hn0, σ1, hrt2, hq, hlt, handed_kept hH (hkst.trans hkp), hlv,
        fun i hi ↦ (hsoS _ (hqs i hi)).trans (hbyt i hi)⟩
  · -- `finish_grow` failed: `ALLOC_FAILED`.
    have hc1 : (!CmpOp.apply .eq .W32 (UnOp.apply (.bytes 0 4) .W64 (g 20)) (BitVec.ofNat 64 1)) =
        false := hc.1
    obtain ⟨-, hl⟩ : g 20 = 1#64 ∧ σ1.live = σ0.live := by
      rcases hcase with h | ⟨h0, -⟩
      · exact h
      · rw [h0] at hc1; exact absurd hc1 (by decide)
    obtain ⟨e1, e2, hdf', -, hpost, hso, -⟩ := exit_rt syms_sub F.out hS80 hA hreg hm hpc
      (lim := [(1, 0, 24)]) (by decide +kernel) (by decide +kernel) hdf hrt
    have hw0 := wordAt_leaf hm hb1 (off := 0) (v := .lit 18446744073709551615) (by decide)
      (by decide +kernel)
    have h4 := u32_four hm hb1 (off := 8) (by decide) (by decide +kernel)
    refine .done _ (.inl ⟨e1, e2, hdf', hhk.trans (holeKept_ent hA.kept hso fun _ h ↦ h), σ1, hpost,
      hrt.2.2.2, .inl ⟨?_, h4, hl⟩⟩)
    show wordOf _ (_ + BitVec.ofNat 64 0) 8 = _
    rw [hw0.2]
    rfl

/-- **After `memcpy`**: the `String` (`len`, the block, `len`) at `out`, the return. -/
theorem post2_step (hp : Placed code k) (F : Facts rt S σ0 bs m0) (hS80 : 80 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S 80 m0) NoH post2 (Post2P rt σ0 S bs m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 bs m0) st := by
  have hreg : (post2.envAt k g st.data).regions = frameRs m0 := mid_regions syms_labs hA
  have hb1 : (post2.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  obtain ⟨hdf, hhk, hn0, σ1, hrt, hq, hlt, hH, hlv, hbyt⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost2 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨e1, e2, hdf', -, hpost, hso, hk⟩ := exit_rt syms_sub F.out hS80 hA hreg hm hpc
    (lim := [(0, 0, 80), (1, 0, 24)]) (by decide +kernel) (by decide +kernel) hdf hrt
  have hw0 := wordAt_leaf hm hb1 (off := 0) (v := .var 3) (by decide) (by decide +kernel)
  have hw8 := wordAt_leaf hm hb1 (off := 8) (v := .var 21) (by decide) (by decide +kernel)
  have hw16 := wordAt_leaf hm hb1 (off := 16) (v := .var 3) (by decide) (by decide +kernel)
  have hg3 : (g 3).toNat = bs.length := by
    show (g Reg64.rdx.idx).toNat = _
    rw [hA.fixed.regs .rdx]
    exact F.len.symm
  have hq1 : BitVec.ofNat 64 (fieldOf st'.data.dmem (reg m0 .rdi) 1) = g 21 := by
    show BitVec.ofNat 64 (wordOf _ (_ + BitVec.ofNat 64 8) 8) = _
    rw [hw8.2]
    show BitVec.ofNat 64 (g 21).toNat = g 21
    simp
  refine .done _ ⟨e1, e2, hdf', hhk.trans (holeKept_ent hA.kept hso fun _ h ↦ h), σ1, hpost, hrt.2.2.2,
    .inr ⟨?_, ?_, .inr ⟨hn0, hq1 ▸ hq, hlt, ?_, ?_, ?_⟩⟩⟩
  · show wordOf _ (_ + BitVec.ofNat 64 0) 8 = _
    rw [hw0.2]
    exact hg3
  · show wordOf _ (_ + BitVec.ofNat 64 16) 8 = _
    rw [hw16.2]
    exact hg3
  · rw [hq1]
    exact handed_kept hH hk
  · rw [hq1]
    exact fun i hi ↦ (hso _ fun he ↦ not_ent (own_or_unm (hH.2.2 i hi).1) he).trans (hbyt i hi)
  · rw [hq1]
    exact hlv

end

public section

/-- **`string_of` meets `StartK.StringOfSpec`**, placed at `k`, given `finish_growB7_`'s contract and
`memcpy`'s with 80 bytes less of stack. -/
theorem stringOf_spec [Host] {k : Nat} {rt : Runtime} {S Sf Sm : Nat} (hp : Placed code k)
    (hfg : FgB7Spec rt Sf) (hmc : MemcpySpec Sm) (hSf : Sf + 80 ≤ S) (hSm : Sm + 80 ≤ S) :
    StartK.StringOfSpec rt S := by
  intro σ0 bs m0 ⟨hF, hbs, hlen, hnw, hsrc⟩
  have F : Facts rt S σ0 bs m0 := ⟨outPre_of hF, hbs, hlen, hnw, hsrc⟩
  rw [show Kraken.label! ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.entryLabel = Host.addrOf k
    from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hfg hSf F) fun st h => ?_
  rcases h with h | ⟨g, h⟩
  · exact .done _ h
  · refine Eventually.bind (post_step hp hmc hSm F h) fun st' h' => ?_
    rcases h' with h' | ⟨_, h'⟩
    · exact .done _ h'
    · exact post2_step hp F (by omega) h'

end

#guard_axioms stringOf_spec

end ProverX64V3Clmul.Shim.Start.StringOf
