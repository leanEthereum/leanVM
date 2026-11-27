/-
  Rv64mc.Proof.Layout.FlushesKeccakBaseT

  The contract of `flushes_keccak` (function 187) and what its parts share. `PreT` and `OutT` are `flushes_set`'s
  (`sret` a caller's 48-byte frame object, aligned; it writes `sret`); `PostT` is a `Flushes` of `Form`s at `sret`,
  all that `tables` needs of 187's result (it calls 187 before allocating its buffer).

  The `Flushes` the body builds at `self = top - 0x4b0` is carried by `KInv m a N M`: a `Flushes` of `Form`s whose
  footprint lies below `N`, `N` at most `NEXT`. Unlike `FlushesBuildT.FInv` it asks nothing of a step but its
  `FlushesFormT` and its buffers kept or fresh (`KInv.step`, with `N` moved to `NEXT`), since `memory_if` has no
  footprint contract; it is kept by a memory agreeing on the 48 bytes and below `N` (`KInv.keep`). Its buffers allocated
  since the entry (`Lo`) make a step's writes into their spare slots fresh (`KInv.slot`). The saved words are
  `SavedT.MemOk` over the thirteen slots `cs`.

  ## Main definitions

  * `PostT`, `SpecT`, `cs`, `vs`, `Lo`, `KInv`, `sav`, `dfl`, `ent`

  ## Main results

  * `KInv.init`, `KInv.keep`, `KInv.step`, `KInv.slot`, `KInv.flushesT`, `KInv.move_out`, `ent_ok`
-/

import Rv64mc.Proof.Layout.FlushesSetT

namespace Rv64mc.Proof.Layout.FlushesKeccakBaseT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Layout.FlushesSetT (PreT OutT)

variable {env : Env}

/-- The total postcondition: a `Flushes` of `Form`s at `sret`. -/
def PostT (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  FlushesFormT env m' (regs .x10)

/-- **The total contract of `flushes_keccak`**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The saved words' offsets: `ra`, `s0` to `s11` at `top - 8` to `top - 104`. -/
abbrev cs : List Word := [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64,
  18446744073709551584#64, 18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64,
  18446744073709551552#64, 18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64,
  18446744073709551520#64, 18446744073709551512#64]

/-- The saved words' values, in `cs`' order. -/
abbrev vs (ret : Word) (regs : Reg → Word) : List Word :=
  [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24, regs .x25,
    regs .x26, regs .x27]

/-- Both vectors' buffers empty or allocated since the entry `m`. -/
def Lo (env : Env) (m M : MachineState) (a : Word) : Prop :=
  ((vecCap M a).toNat = 0 ∨ (env.next m).toNat ≤ (vecPtr M a).toNat) ∧
    ((vecCap M (a + 24#64)).toNat = 0 ∨ (env.next m).toNat ≤ (vecPtr M (a + 24#64)).toNat)

/-- **The `Flushes` at `a` while the body runs**: a `Flushes` of `Form`s whose footprint lies below `N`, `N` at most
    `NEXT`, its buffers allocated since the entry `m`. -/
def KInv (env : Env) (m : MachineState) (a : Word) (N : Nat) (M : MachineState) : Prop :=
  FlushesFormT env M a ∧ (∀ x : Word, FFoot M a x → x.toNat < N) ∧ N ≤ (env.next M).toNat ∧ Lo env m M a

/-- **`Flushes::default()`**: the header's capacities and lengths `0`. -/
theorem KInv.init {m M : MachineState} {a : Word} (hw : InWin env a 48) (h8 : a.toNat % 8 = 0)
    (h0 : M.getMem a = 0#64) (h16 : M.getMem (a + 16#64) = 0#64) (h24 : M.getMem (a + 24#64) = 0#64)
    (h40 : M.getMem (a + 40#64) = 0#64) : KInv env m a (env.next M).toNat M := by
  obtain ⟨hF, h0'⟩ := FlushesDefaultT.default hw h8 h0 h16 h24 h40
  have e40 : a + 24#64 + 16#64 = a + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨hF, fun x hx => absurd hx (h0' x), Nat.le_refl _, .inl ?_, .inl ?_⟩
  · rw [vecCap_eq, h0]; rfl
  · rw [vecCap_eq, h24]; rfl

/-- **A `Flushes` step**: its `FlushesFormT` and each buffer the step's entry's or fresh, the bound moved to `NEXT`
    after it. -/
theorem KInv.step {m M M' : MachineState} {a : Word} {N : Nat} (h : KInv env m a N M)
    (hm : (env.next m).toNat ≤ (env.next M).toNat) (hF : FlushesFormT env M' a)
    (k1 : PairT.KeptOrFresh env M M' a) (k2 : PairT.KeptOrFresh env M M' (a + 24#64)) :
    KInv env m a (env.next M').toNat M' := by
  obtain ⟨-, -, -, l1, l2⟩ := h
  refine ⟨hF, fun _ hx => FlushesMoveT.FFoot.lt hF hx, Nat.le_refl _, ?_, ?_⟩
  · rcases k1 with ⟨e1, e2⟩ | k1
    · rw [e1, e2]; exact l1
    · exact .inr (by omega)
  · rcases k2 with ⟨e1, e2⟩ | k2
    · rw [e1, e2]; exact l2
    · exact .inr (by omega)

/-- **A spare slot of either vector** was allocated since the entry and lies below `NEXT`. -/
theorem KInv.slot {m M : MachineState} {a b : Word} {N : Nat} (h : KInv env m a N M)
    (hb : PairT.SlotOut M a b ∨ PairT.SlotOut M (a + 24#64) b) :
    (env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next M).toNat := by
  obtain ⟨⟨hV1, hV2, -⟩, -, -, l1, l2⟩ := h
  have B1 := PairFormT.vecT_bufCap hV1
  have B2 := PairFormT.vecT_bufCap hV2
  rcases hb with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [vecCap_eq, vecPtr_eq] at B1 l1
    rcases B1 with c | ⟨-, hl, -⟩ <;> rcases l1 with c' | c' <;> (try unfold Env.Live at hl) <;> omega
  · rw [vecCap_eq, vecPtr_eq] at B2 l2
    rcases B2 with c | ⟨-, hl, -⟩ <;> rcases l2 with c' | c' <;> (try unfold Env.Live at hl) <;> omega

/-- **Kept** by a memory agreeing on the 48 bytes and below `N`, `NEXT` no lower. -/
theorem KInv.keep {m M M' : MachineState} {a : Word} {N : Nat} (h : KInv env m a N M) (hw : InWin env a 48)
    (hal : a.toNat % 8 = 0) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b)
    (hk : ∀ x : Word, x.toNat < N → M'.getMem x = M.getMem x) : KInv env m a N M' := by
  obtain ⟨hF, hb, h1, l1, l2⟩ := h
  have hlt : a.toNat + 48 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := StateDerivedT.kept48 hlt hs
  obtain ⟨hF', hsub, -⟩ := FlushesMoveT.move hF hn hw hal w0 w8 w16 w24 w32 w40 fun x hx => hk x (hb x hx)
  have e8 : a + 24#64 + 8#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨hF', fun x hx => hb x (hsub x hx), by omega, ?_, ?_⟩
  · rw [vecCap_eq, vecPtr_eq, w0, w8, ← vecCap_eq, ← vecPtr_eq]; exact l1
  · rw [vecCap_eq, vecPtr_eq, w24, e8, w32, ← e8, ← vecCap_eq, ← vecPtr_eq]; exact l2

/-- **A `Flushes` step's precondition** on `self`. -/
theorem KInv.flushesT {m M : MachineState} {a sp : Word} {N : Nat} (h : KInv env m a N M)
    (hs : StackObj sp a 48) :
    PairT.FlushesT env M sp a :=
  ⟨h.1.1, h.1.2.1, hs, h.1.2.2.1⟩

/-- **The result**: the 48 bytes copied to `d`, a `Flushes` of `Form`s. -/
theorem KInv.move_out {m M M' : MachineState} {a d : Word} {N : Nat} (h : KInv env m a N M)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env d 48) (hal : d.toNat % 8 = 0)
    (h0 : M'.getMem d = M.getMem a) (h8 : M'.getMem (d + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (d + 16#64) = M.getMem (a + 16#64)) (h24 : M'.getMem (d + 24#64) = M.getMem (a + 24#64))
    (h32 : M'.getMem (d + 32#64) = M.getMem (a + 32#64)) (h40 : M'.getMem (d + 40#64) = M.getMem (a + 40#64))
    (hk : ∀ x : Word, x.toNat < N → M'.getMem x = M.getMem x) : FlushesFormT env M' d :=
  (FlushesMoveT.move h.1 hn hw hal h0 h8 h16 h24 h32 h40 fun x hx => hk x (h.2.1 x hx)).1

/-- The prologue's thirteen saved words and `sret` at `top - 0x4d0` (instructions 1 to 14). -/
def sav (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs
  .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs
  .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs
  .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64) (regs
  .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64) (regs
  .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64) (regs
  .x26)).setMem (top + 18446744073709551512#64) (regs .x27)).setMem (top + 18446744073709550384#64) (regs .x10)

/-- `Flushes::default()` at `top - 0x4b0` (instructions 15 to 21). -/
def dfl (M : MachineState) (top : Word) : MachineState :=
  (((((M.setMem (top + 18446744073709550416#64) 0#64).setMem (top + 18446744073709550424#64) 8#64).setMem (top +
  18446744073709550432#64) 0#64).setMem (top + 18446744073709550440#64) 0#64).setMem (top + 18446744073709550448#64)
  8#64).setMem (top + 18446744073709550456#64) 0#64

/-- The prologue's stores (instructions 1 to 21). -/
def ent (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState := dfl (sav m top ret regs) top

/-- `self`, `top - 0x4b0`, and the stack pointer, `top - 0x4e0`, as numbers. -/
theorem self_nat {top : Word} (h : 1248 ≤ top.toNat) :
    (top + 18446744073709550416#64).toNat = top.toNat - 1200 ∧
      (top + 18446744073709550368#64).toNat = top.toNat - 1248 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- The prologue's twenty slots as numbers. -/
theorem ent_nat {top : Word} (h : 1248 ≤ top.toNat) :
    (top + 18446744073709551608#64).toNat = top.toNat - 8 ∧
    (top + 18446744073709551600#64).toNat = top.toNat - 16 ∧
    (top + 18446744073709551592#64).toNat = top.toNat - 24 ∧
    (top + 18446744073709551584#64).toNat = top.toNat - 32 ∧
    (top + 18446744073709551576#64).toNat = top.toNat - 40 ∧
    (top + 18446744073709551568#64).toNat = top.toNat - 48 ∧
    (top + 18446744073709551560#64).toNat = top.toNat - 56 ∧
    (top + 18446744073709551552#64).toNat = top.toNat - 64 ∧
    (top + 18446744073709551544#64).toNat = top.toNat - 72 ∧
    (top + 18446744073709551536#64).toNat = top.toNat - 80 ∧
    (top + 18446744073709551528#64).toNat = top.toNat - 88 ∧
    (top + 18446744073709551520#64).toNat = top.toNat - 96 ∧
    (top + 18446744073709551512#64).toNat = top.toNat - 104 ∧
    (top + 18446744073709550384#64).toNat = top.toNat - 1232 ∧
    (top + 18446744073709550416#64).toNat = top.toNat - 1200 ∧
    (top + 18446744073709550424#64).toNat = top.toNat - 1192 ∧
    (top + 18446744073709550432#64).toNat = top.toNat - 1184 ∧
    (top + 18446744073709550440#64).toNat = top.toNat - 1176 ∧
    (top + 18446744073709550448#64).toNat = top.toNat - 1168 ∧
    (top + 18446744073709550456#64).toNat = top.toNat - 1160 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega)⟩

/-- `dfl` keeps every word outside `[top - 0x4b0, top - 0x480)`. -/
theorem dfl_get {M : MachineState} {top x : Word} (ht : 1248 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 1200 ∨ top.toNat - 1152 ≤ x.toNat) : (dfl M top).getMem x = M.getMem x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, q15, q16, q17, q18, q19, q20⟩ := ent_nat (top := top) ht
  unfold dfl; repeat rw [get_ne (by omega)]

/-- `sav` keeps every word outside `[top - 0x4d0, top - 0x4c8)` and `[top - 104, top)`. -/
theorem sav_get {m : MachineState} {top ret x : Word} {regs : Reg → Word} (ht : 1248 ≤ top.toNat)
    (hx : (x.toNat < top.toNat - 1232 ∨ top.toNat - 1224 ≤ x.toNat) ∧
      (x.toNat < top.toNat - 104 ∨ top.toNat ≤ x.toNat)) :
    (sav m top ret regs).getMem x = m.getMem x := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, -⟩ := ent_nat (top := top) ht
  unfold sav; repeat rw [get_ne (by omega)]

/-- The prologue keeps `NEXT`. -/
theorem ent_next {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) : env.next (ent m top ret regs) = env.next m := by
  have hlay := env.layout
  have htl := hW.top_le
  show (ent m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
  unfold ent; rw [dfl_get (by omega) (.inl (by omega)), sav_get (by omega) ⟨.inl (by omega), .inl (by omega)⟩]

/-- `sav` writes only its frame. -/
theorem sav_frame {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    env.Frame top Tactic.F m (sav m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, -⟩ := ent_nat (top := top) (by omega)
  unfold sav
  repeat refine Tactic.frame_store ?_ (by omega) (by omega)
  exact Tactic.frame_refl hnx

/-- The prologue writes only its frame. -/
theorem ent_frame {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    env.Frame top Tactic.F m (ent m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, q15, q16, q17, q18, q19, q20⟩ := ent_nat (top := top) (by omega)
  have h := sav_frame (ret := ret) (regs := regs) hW hlim hnx
  unfold ent dfl
  repeat refine Tactic.frame_store ?_ (by omega) (by omega)
  exact h

/-- `sav` keeps the static data. -/
theorem sav_static {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hS : env.Static m) : env.Static (sav m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, -⟩ := ent_nat (top := top) (by omega)
  unfold sav
  repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))

/-- The prologue keeps the static data. -/
theorem ent_static {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (hS : env.Static m) : env.Static (ent m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, q15, q16, q17, q18, q19, q20⟩ := ent_nat (top := top) (by omega)
  have h := sav_static (ret := ret) (regs := regs) hW hlim hS
  unfold ent dfl
  repeat refine Env.static_setMem_stack ?_ (by omega)
  exact h

/-- The prologue's saved words. -/
theorem ent_saved {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) : Saved top cs (vs ret regs) (ent m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, -⟩ := ent_nat (top := top) (by omega)
  unfold ent
  simp only [Saved]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    rw [dfl_get (by omega) (.inr (by omega))] <;>
    unfold sav <;> (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]

/-- The prologue's `sret` and `Flushes::default()`. -/
theorem ent_self {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    (ent m top ret regs).getMem (top + 18446744073709550384#64) = regs .x10 ∧
      KInv env m (top + 18446744073709550416#64) (env.next (ent m top ret regs)).toNat (ent m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, q14, q15, q16, q17, q18, q19, q20⟩ :=
    ent_nat (top := top) (by omega)
  have e16 : top + 18446744073709550416#64 + 16#64 = top + 18446744073709550432#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : top + 18446744073709550416#64 + 24#64 = top + 18446744073709550440#64 := by rw [BitVec.add_assoc]; rfl
  have e40 : top + 18446744073709550416#64 + 40#64 = top + 18446744073709550456#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨?_, KInv.init (.inr ⟨by omega, by omega⟩) (by omega) ?_ ?_ ?_ ?_⟩
  · unfold ent; rw [dfl_get (by omega) (.inl (by omega))]; unfold sav; rw [MachineState.getMem_setMem_eq]
  · unfold ent dfl; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
  · rw [e16]; unfold ent dfl; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
  · rw [e24]; unfold ent dfl; (repeat rw [get_ne (by omega)]); rw [MachineState.getMem_setMem_eq]
  · rw [e40]; unfold ent dfl; rw [MachineState.getMem_setMem_eq]

/-- **The entry**: the saved words, `sret` saved, an empty `Flushes` at `top - 0x4b0`. -/
theorem ent_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1248 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hS : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    MemOk env top Tactic.F cs (vs ret regs) m (ent m top ret regs) ∧
      (ent m top ret regs).getMem (top + 18446744073709550384#64) = regs .x10 ∧
      env.next (ent m top ret regs) = env.next m ∧
      KInv env m (top + 18446744073709550416#64) (env.next m).toNat (ent m top ret regs) := by
  have hn := ent_next (ret := ret) (regs := regs) hW hlim
  obtain ⟨h1, h2⟩ := ent_self (ret := ret) (regs := regs) hW hlim h16
  rw [hn] at h2
  exact ⟨⟨ent_frame hW hlim hnx, by unfold ent dfl sav; simp only [MachineState.code_setMem], ent_static hW hlim hS,
    ent_saved hW hlim⟩, h1, hn, h2⟩

end Rv64mc.Proof.Layout.FlushesKeccakBaseT
