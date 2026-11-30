/-
  Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Inv

  What the two arms of `sumcheck_round_poly`'s functional proof share: `concat`'s functional contract sealed for the
  executor (`catW`), the result slot `next_scalar` and `next_scalars` write at `sp + 0x18` as their `SlotArgs`
  (`slot_args`), the vector `next_scalars` returns read off its header (`tail_of`), its elements kept across a call
  (`tail_call`) and across stores above them (`tail_store`), and the polynomial `concat` returns as `PolyAt`
  (`polyAt_of`).

  ## Main definitions

  * `CatS`, `CatQ`, `TailAt`

  ## Main results

  * `catW`, `slot_args`, `tail_of`, `tail_call`, `tail_store`, `polyAt_of`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyW.Join
import Rv64mc.Proof.Runtime.FromIterEW

namespace Rv64mc.Proof.Transcript.SumcheckRoundPolyW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (Mem BaseM BRegs HdrV)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

@[irreducible] def CatS (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  ConcatVec.Pre xs ys regs m
@[irreducible] def CatQ (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ConcatVec.Post env xs ys regs m r' m'

theorem catS {xs ys : List E} {regs : Reg → Word} {m : MachineState} :
    CatS xs ys regs m ↔ ConcatVec.Pre xs ys regs m := by unfold CatS; rfl
theorem catQ {env : Env} {xs ys : List E} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} : CatQ env xs ys regs m r' m' ↔ ConcatVec.Post env xs ys regs m r' m' := by
  unfold CatQ; rfl

theorem catW {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Runtime.ConcatVecEW.FnT env p i need)
    (xs ys : List E) :
    HoldsT env p i need (fun regs m => Runtime.ConcatVecET.PreT env regs m ∧ CatS xs ys regs m)
      (fun regs m r' m' => Runtime.ConcatVecET.PostT env regs m r' m' ∧ CatQ env xs ys regs m r' m')
      SretVecOut (Stop := AbortStop) := by
  unfold CatS CatQ; exact h xs ys

/-- **`sp + 0x18` as a result slot of `n` bytes** for a callee from `sp`: the transcript and its proof as the
    entry's `SlotArgs` place them, the slot in the frame below both. -/
theorem slot_args {env : Env} {ret top : Word} {regs r : Reg → Word} {m M : MachineState} {n : Nat}
    (hB : BaseM env ret top regs m M) (hS : NextScalar.SlotArgs env Layouts.ResultVecE.byteSize regs m)
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) (hn : n ≤ 24)
    (r2 : r .x2 = top + 18446744073709551440#64) (r10 : r .x10 = top + 18446744073709551464#64)
    (r11 : r .x11 = regs .x11) : NextScalar.SlotArgs env n r M := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have hs : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  obtain ⟨hF, hPS⟩ := slot_tr hB hS h2 hlim
  have hta : top.toNat ≤ (regs .x11).toNat := by have := hS.1.1; rw [h2] at this; exact this
  have hq := hS.2.2.1
  rw [h2] at hq
  have hpa : proofAddr M (regs .x11) = proofAddr m (regs .x11) := hB.2.2.2
  unfold NextScalar.SlotArgs
  rw [r2, r10, r11]
  refine ⟨hF, ⟨by omega, by omega⟩, hPS, .inl (by omega), ?_⟩
  unfold Apart
  rw [hpa]
  rcases hq with hq | hq
  · unfold Env.Live at hq; have := hB.1.1.1; have := hB.1.1.2.1; exact .inr (by omega)
  · exact .inl (by omega)

/-- `next_scalars`' vector as its header's words give it: `tail` at the pointer, of the length, allocated (`Live`)
    unless empty. -/
def TailAt (env : Env) (M : MachineState) (q l : Word) (tail : List E) : Prop :=
  EListAt M q (tail.map Model.limbs) ∧ l = BitVec.ofNat 64 tail.length ∧
    (tail = [] ∨ env.Live M q (Layouts.E.byteSize * tail.length))

/-- **The vector `next_scalars` returned**, read off the header at `sp + 0x18` (`FreshVecE`). -/
theorem tail_of {env : Env} {M M' : MachineState} {top : Word} {tail : List E}
    (h : Spec.Multilinear.FreshVecE env M M' (top + 18446744073709551464#64) tail) :
    TailAt env M' (M'.getMem (top + 18446744073709551472#64)) (M'.getMem (top + 18446744073709551480#64)) tail ∧
      (M'.getMem (top + 18446744073709551464#64)).toNat < 2 ^ 63 := by
  obtain ⟨ptr, cap, hv, hfr⟩ := h
  obtain ⟨hp, hc, hl, hle, hclt, he⟩ := hv
  have e8 : vecPtr M' (top + 18446744073709551464#64) = M'.getMem (top + 18446744073709551472#64) := by
    rw [vecPtr, BitVec.add_assoc]; rfl
  have e16 : vecLen M' (top + 18446744073709551464#64) = M'.getMem (top + 18446744073709551480#64) := by
    rw [vecLen, BitVec.add_assoc]; rfl
  have e0 : vecCap M' (top + 18446744073709551464#64) = M'.getMem (top + 18446744073709551464#64) := by
    rw [vecCap]; simp [Layouts.Vec.cap]
  rw [e8] at hp
  rw [e16] at hl
  rw [e0] at hc
  simp only [List.length_map] at hl he hle
  refine ⟨⟨hp ▸ he, hl, ?_⟩, by rw [hc, BitVec.toNat_ofNat]; omega⟩
  rcases hfr with h0 | ⟨-, h1⟩
  · exact .inl (List.eq_nil_of_length_eq_zero (by omega))
  · refine .inr ?_
    rw [hp]
    unfold Env.Live
    simp only [Layouts.E.byteSize] at h1 ⊢
    omega

/-- **The vector's elements across a call** whose `out` lies at or above `NEXT`. -/
theorem tail_call {env : Env} {M X : MachineState} {top q l : Word} {out : Word → Prop} {tail : List E}
    (h : TailAt env M q l tail) (hf : env.Frame top out M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ b, out b → (env.next M).toNat ≤ b.toNat) : TailAt env X q l tail := by
  obtain ⟨he, hl, hlv⟩ := h
  refine ⟨?_, hl, hlv.imp id fun h => h.frame hf⟩
  rcases hlv with h0 | hlv
  · subst h0; exact ⟨by simpa using he.1, fun k hk => absurd hk (by simp)⟩
  · refine he.keep (Env.Frame.keeps_live hf hnx (by simpa using hlv) fun b hb ho => ?_)
    have := hout b ho; unfold InRange at hb; unfold Env.Live at hlv; simp only [List.length_map] at hb; omega

/-- **The vector's elements across a store** at or above `NEXT` in `M1`, where they lived. -/
theorem tail_store {env : Env} {M1 M : MachineState} {q l c v : Word} {tail : List E}
    (h : TailAt env M q l tail) (hl1 : tail = [] ∨ env.Live M1 q (Layouts.E.byteSize * tail.length))
    (hc : (env.next M1).toNat ≤ c.toNat) (hn : c ≠ env.nextAddr) : TailAt env (M.setMem c v) q l tail := by
  obtain ⟨he, hl, hlv⟩ := h
  refine ⟨?_, hl, hlv.imp id fun h => by unfold Env.Live at h ⊢; rw [Tactic.next_setMem hn]; exact h⟩
  rcases hl1 with h0 | hl1
  · subst h0; exact ⟨by simpa using he.1, fun k hk => absurd hk (by simp)⟩
  · refine he.keep (Keeps.setMem fun hb => ?_)
    unfold InRange at hb; unfold Env.Live at hl1; simp only [List.length_map] at hb; omega

/-- **The polynomial `concat` returned** at `sp`, as `PolyAt`: fresh since a memory no lower than the entry's. -/
theorem polyAt_of {env : Env} {m M M' : MachineState} {top : Word} {poly : List E}
    (h : Spec.Multilinear.FreshVecE env M M' (top + 18446744073709551440#64) poly)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : PolyAt env m M' top poly := by
  obtain ⟨ptr, cap, hv, hfr⟩ := h
  obtain ⟨hp, hc, hl, hle, hclt, he⟩ := hv
  have e8 : vecPtr M' (top + 18446744073709551440#64) = M'.getMem (top + 18446744073709551448#64) := by
    rw [vecPtr, BitVec.add_assoc]; rfl
  have e16 : vecLen M' (top + 18446744073709551440#64) = M'.getMem (top + 18446744073709551456#64) := by
    rw [vecLen, BitVec.add_assoc]; rfl
  have e0 : vecCap M' (top + 18446744073709551440#64) = M'.getMem (top + 18446744073709551440#64) := by
    rw [vecCap]; simp [Layouts.Vec.cap]
  rw [e8] at hp
  rw [e16] at hl
  rw [e0] at hc
  simp only [List.length_map] at hl he hle
  refine ⟨hp ▸ he, by rw [hl, BitVec.toNat_ofNat]; omega, ?_⟩
  rcases hfr with h0 | ⟨h1, -⟩
  · exact .inl (by rw [hc, h0])
  · exact .inr (by rw [hp]; omega)

/-! ## Stores into the block and the frame -/

section Stores

variable {env : Env} {M1 : MachineState} {top : Word}

/-- An address the arms store to: in what was allocated since `M1`, or in the frame below `top`. -/
def StoreOk (env : Env) (M1 : MachineState) (top c : Word) : Prop :=
  (env.next M1).toNat ≤ c.toNat ∧ (c.toNat + 8 ≤ env.heapEnd.toNat ∨ (env.stackLimit.toNat ≤ c.toNat ∧
    c.toNat + 8 ≤ top.toNat))

theorem StoreOk.ne_next {c : Word} (h : StoreOk env M1 top c) : c ≠ env.nextAddr := fun he => by
  have hlay := env.layout
  rw [he] at h
  obtain ⟨-, h | ⟨h1, -⟩⟩ := h <;> omega

/-- `TrW` across a store `StoreOk`, the transcript and the proof (where not allocated before `M1`) at or above
    `top`. -/
theorem trW_st {a c v : Word} {t2 : Model.TState} {N : MachineState} (h : TrW env a t2 M1 N)
    (htop : env.stackLimit.toNat ≤ top.toNat) (hta : top.toNat ≤ a.toNat)
    (hpq : env.Live M1 (proofAddr M1 a) Layouts.Proof.byteSize ∨ top.toNat ≤ (proofAddr M1 a).toNat)
    (hc : StoreOk env M1 top c) : TrW env a t2 M1 (N.setMem c v) := by
  have hlay := env.layout
  refine h.store hc.ne_next hc.1 (fun hr => ?_) fun hr => ?_
  · unfold InRange at hr; obtain ⟨-, h1 | ⟨-, h1⟩⟩ := hc <;> omega
  · unfold InRange at hr
    rcases hpq with hpq | hpq
    · unfold Env.Live at hpq; have := hc.1; omega
    · obtain ⟨-, h1 | ⟨-, h1⟩⟩ := hc <;> omega

/-- `TailAt` across a store `StoreOk`, the elements allocated before `M1`. -/
theorem tail_st {q l c v : Word} {tail : List E} {N : MachineState} (h : TailAt env N q l tail)
    (hl1 : tail = [] ∨ env.Live M1 q (Layouts.E.byteSize * tail.length)) (hc : StoreOk env M1 top c) :
    TailAt env (N.setMem c v) q l tail :=
  tail_store h hl1 hc.1 hc.ne_next

/-- A store into the frame below `top` is `StoreOk`. -/
theorem StoreOk.frame {c : Word} (hnx : (env.next M1).toNat ≤ env.heapEnd.toNat)
    (h1 : env.stackLimit.toNat ≤ c.toNat) (h2 : c.toNat + 8 ≤ top.toNat) : StoreOk env M1 top c := by
  have hlay := env.layout
  exact ⟨by omega, .inr ⟨h1, h2⟩⟩

/-- What a store into the frame keeps is kept by the six header stores. -/
theorem hdr6 {P : MachineState → Prop} {N : MachineState} {k b c q l : Word}
    (hst : ∀ (N : MachineState) (c v : Word), env.stackLimit.toNat ≤ c.toNat → c.toNat + 8 ≤ top.toNat → P N →
      P (N.setMem c v)) (hP : P N)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) :
    P (SumcheckRoundPolyT.HdrStores N top k b c q l) := by
  have s : ∀ c : Nat, 2 ^ 64 - 152 ≤ c → c ≤ 2 ^ 64 - 112 →
      env.stackLimit.toNat ≤ (top + BitVec.ofNat 64 c).toNat ∧ (top + BitVec.ofNat 64 c).toNat + 8 ≤ top.toNat :=
    fun c h1 h2 => by
      have e : (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e]; omega
  unfold SumcheckRoundPolyT.HdrStores
  have s1 := s 18446744073709551504 (by norm_num) (by norm_num)
  have s2 := s 18446744073709551496 (by norm_num) (by norm_num)
  have s3 := s 18446744073709551488 (by norm_num) (by norm_num)
  have s4 := s 18446744073709551480 (by norm_num) (by norm_num)
  have s5 := s 18446744073709551472 (by norm_num) (by norm_num)
  have s6 := s 18446744073709551464 (by norm_num) (by norm_num)
  exact hst _ _ _ s1.1 s1.2 <| hst _ _ _ s2.1 s2.2 <| hst _ _ _ s3.1 s3.2 <| hst _ _ _ s4.1 s4.2 <|
    hst _ _ _ s5.1 s5.2 <| hst _ _ _ s6.1 s6.2 hP

/-- What a store into a block allocated since `M1` keeps is kept by two stores into a 16-byte block. -/
theorem blk2 {P : MachineState → Prop} {N : MachineState} {b v0 v1 : Word}
    (hst : ∀ (N : MachineState) (c v : Word), StoreOk env M1 top c → P N → P (N.setMem c v)) (hP : P N)
    (hb : (env.next M1).toNat ≤ b.toNat) (hbe : b.toNat + 16 ≤ env.heapEnd.toNat) :
    P ((N.setMem b v0).setMem (b + 8#64) v1) := by
  have hlay := env.layout
  have e8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat (by omega)
  exact hst _ _ _ ⟨by omega, .inl (by omega)⟩ (hst _ _ _ ⟨hb, .inl (by omega)⟩ hP)

/-- The same for four stores into a 32-byte block. -/
theorem blk4 {P : MachineState → Prop} {N : MachineState} {b v0 v1 v2 v3 : Word}
    (hst : ∀ (N : MachineState) (c v : Word), StoreOk env M1 top c → P N → P (N.setMem c v)) (hP : P N)
    (hb : (env.next M1).toNat ≤ b.toNat) (hbe : b.toNat + 32 ≤ env.heapEnd.toNat) :
    P ((((N.setMem b v0).setMem (b + 8#64) v1).setMem (b + 16#64) v2).setMem (b + 24#64) v3) := by
  have hlay := env.layout
  have e8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (b + 16#64).toNat = b.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (b + 24#64).toNat = b.toNat + 24 := toNat_add_ofNat (by omega)
  exact hst _ _ _ ⟨by omega, .inl (by omega)⟩ (hst _ _ _ ⟨by omega, .inl (by omega)⟩
    (hst _ _ _ ⟨by omega, .inl (by omega)⟩ (hst _ _ _ ⟨hb, .inl (by omega)⟩ hP)))

end Stores

/-- The six header stores' words at `sp + 0x18` and `sp + 0x30`. -/
theorem hdr_read (M : MachineState) (top k b c q l : Word) (hlim : 176 ≤ top.toNat) :
    (SumcheckRoundPolyT.HdrStores M top k b c q l).getMem (top + 18446744073709551472#64) = b ∧
      (SumcheckRoundPolyT.HdrStores M top k b c q l).getMem (top + 18446744073709551480#64) = k ∧
      (SumcheckRoundPolyT.HdrStores M top k b c q l).getMem (top + 18446744073709551496#64) = q ∧
      (SumcheckRoundPolyT.HdrStores M top k b c q l).getMem (top + 18446744073709551504#64) = l := by
  have e : ∀ c : Nat, 2 ^ 64 - 176 ≤ c → c < 2 ^ 64 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have n : ∀ c d : Nat, 2 ^ 64 - 176 ≤ c → c < 2 ^ 64 → 2 ^ 64 - 176 ≤ d → d < 2 ^ 64 → c ≠ d →
      top + BitVec.ofNat 64 c ≠ top + BitVec.ofNat 64 d := fun c d h1 h2 h3 h4 h5 =>
    Tactic.ne_of_toNat (by rw [e c h1 h2, e d h3 h4]; omega)
  unfold SumcheckRoundPolyT.HdrStores
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (n _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]

/-- **A header's vector** from its pointer and length words: `ConcatVec.Holds`. -/
theorem holds_of {M : MachineState} {a : Word} {xs : List E}
    (he : EListAt M (M.getMem (a + 8#64)) (xs.map Model.limbs)) (hl : M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length)
    (hlt : xs.length < 2 ^ 64) : ConcatVec.Holds M a xs :=
  ⟨he, by rw [vecLen, show BitVec.ofNat 64 Layouts.Vec.len = 16#64 from rfl, hl, BitVec.toNat_ofNat]; omega⟩

/-- A frame store keeps a buffer in the heap. -/
theorem elist_frame {env : Env} {N : MachineState} {b c v : Word} {es : List (Word × Word)} (h : EListAt N b es)
    (hbe : b.toNat + Layouts.E.byteSize * es.length ≤ env.heapEnd.toNat) (hc : env.stackLimit.toNat ≤ c.toNat) :
    EListAt (N.setMem c v) b es := by
  have hlay := env.layout
  exact h.keep (Keeps.setMem fun hr => by unfold InRange at hr; omega)

/-- **The first header** after the stores: one coefficient, `x`, in the 16-byte block `b`. -/
theorem holds_first {env : Env} {N : MachineState} {top b v0 v1 c q l : Word} {x : E}
    (hx : Model.limbs x = (v0, v1)) (hbe : b.toNat + 16 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) :
    ConcatVec.Holds (SumcheckRoundPolyT.HdrStores ((N.setMem b v0).setMem (b + 8#64) v1) top 1#64 b c q l)
      (top + 18446744073709551464#64) [x] := by
  have hlay := env.layout
  obtain ⟨r8, r16, -, -⟩ := hdr_read ((N.setMem b v0).setMem (b + 8#64) v1) top 1#64 b c q l (by omega)
  have he0 : EListAt N b [] := ⟨by simp only [List.length_nil]; omega, fun k hk => absurd hk (by simp)⟩
  have he1 := Runtime.FromIterEW.elist_step (a1 := b) (a2 := b + 8#64) (v1 := v0) (v2 := v1) he0
    (by simp only [List.length_nil]; omega)
    (by simp) (by rw [toNat_add_ofNat (by omega)]; simp)
  simp only [List.nil_append] at he1
  refine holds_of ?_ ?_ (by simp)
  · rw [show top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 by rw [BitVec.add_assoc]; rfl, r8]
    simp only [List.map_cons, List.map_nil, hx]
    exact hdr6 (P := fun N => EListAt N b [(v0, v1)]) (fun N c v h1 _ h => elist_frame h (by simpa using hbe) h1)
      he1 hlim
  · rw [show top + 18446744073709551464#64 + 16#64 = top + 18446744073709551480#64 by rw [BitVec.add_assoc]; rfl,
      r16]
    rfl

/-- **The first header** after the stores where `eq_factor` is `None`: two coefficients in the 32-byte block. -/
theorem holds_first2 {env : Env} {N : MachineState} {top b v0 v1 v2 v3 c q l : Word} {x y : E}
    (hx : Model.limbs x = (v0, v1)) (hy : Model.limbs y = (v2, v3)) (hbe : b.toNat + 32 ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) :
    ConcatVec.Holds (SumcheckRoundPolyT.HdrStores ((((N.setMem b v0).setMem (b + 8#64) v1).setMem (b + 16#64)
      v2).setMem (b + 24#64) v3) top 2#64 b c q l) (top + 18446744073709551464#64) [x, y] := by
  have hlay := env.layout
  obtain ⟨r8, r16, -, -⟩ := hdr_read ((((N.setMem b v0).setMem (b + 8#64) v1).setMem (b + 16#64) v2).setMem
    (b + 24#64) v3) top 2#64 b c q l (by omega)
  have he0 : EListAt N b [] := ⟨by simp only [List.length_nil]; omega, fun k hk => absurd hk (by simp)⟩
  have he1 := Runtime.FromIterEW.elist_step (a1 := b) (a2 := b + 8#64) (v1 := v0) (v2 := v1) he0
    (by simp only [List.length_nil]; omega)
    (by simp) (by rw [toNat_add_ofNat (by omega)]; simp)
  simp only [List.nil_append] at he1
  have he2 := Runtime.FromIterEW.elist_step (a1 := b + 16#64) (a2 := b + 24#64) (v1 := v2) (v2 := v3) he1
    (by simp only [List.length_singleton]; omega)
    (by rw [toNat_add_ofNat (by omega)]; simp) (by rw [toNat_add_ofNat (by omega)]; simp)
  simp only [List.singleton_append] at he2
  refine holds_of ?_ ?_ (by simp)
  · rw [show top + 18446744073709551464#64 + 8#64 = top + 18446744073709551472#64 by rw [BitVec.add_assoc]; rfl, r8]
    simp only [List.map_cons, List.map_nil, hx, hy]
    exact hdr6 (P := fun N => EListAt N b [(v0, v1), (v2, v3)])
      (fun N c v h1 _ h => elist_frame h (by simp only [List.length_cons, List.length_nil, Layouts.E.byteSize]; omega)
        h1) he2 hlim
  · rw [show top + 18446744073709551464#64 + 16#64 = top + 18446744073709551480#64 by rw [BitVec.add_assoc]; rfl,
      r16]
    rfl

/-- **The second header** after the stores: `next_scalars`' vector, its words stored at `sp + 0x30`. -/
theorem holds_tail {env : Env} {N : MachineState} {top k b c q l : Word} {tail : List E}
    (hT : TailAt env (SumcheckRoundPolyT.HdrStores N top k b c q l) q l tail)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) :
    ConcatVec.Holds (SumcheckRoundPolyT.HdrStores N top k b c q l) (top + 18446744073709551488#64) tail := by
  have hlay := env.layout
  obtain ⟨-, -, r24, r32⟩ := hdr_read N top k b c q l (by omega)
  obtain ⟨he, hl, -⟩ := hT
  have hlt := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hlt
  refine holds_of ?_ ?_ (by omega)
  · rw [show top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 by rw [BitVec.add_assoc]; rfl, r24]
    exact he
  · rw [show top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 by rw [BitVec.add_assoc]; rfl,
      r32]
    exact hl

end Rv64mc.Proof.Transcript.SumcheckRoundPolyW
