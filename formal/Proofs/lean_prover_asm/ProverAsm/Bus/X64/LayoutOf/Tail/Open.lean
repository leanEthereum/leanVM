module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Steps
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: open ranges

- `AgrO`: two memories with the same bytes on the blocks, but for the open ranges;
- `part_in`, `part_off`: ranges by their offsets in a block; `off_other`: a block apart from a range of another one;
- `blk_quiet`: a block at a call: off the callee's stack and off a slot of the frame.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Same inRegions_one inRegions_nil inRegions_append inRegions_perm
  live_apart off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutTables (FormssAt FormssShape)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The same bytes on the blocks `bl` outside the ranges `op`. -/
def AgrO (bl op : List Blk) (d d' : DataMem) : Prop :=
  ∀ a, InRegions bl a → ¬ InRegions op a → d'.get? a = d.get? a

end

public section

theorem part_num {b : BitVec 64} {N o m : Nat} (h : b.toNat + N ≤ 2 ^ 64) (ho : o + m ≤ N) (h0 : 0 < m)
    {x : BitVec 64} :
    InRange (off b o) m x ↔ b.toNat + o ≤ x.toNat ∧ x.toNat < b.toNat + o + m := by
  have he : (off b o).toNat = b.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he]

theorem part_in {b : BitVec 64} {N o m : Nat} (h : b.toNat + N ≤ 2 ^ 64) (ho : o + m ≤ N) (h0 : 0 < m) {x : BitVec 64}
    (hx : InRange (off b o) m x) : InRange b N x := by
  have := (part_num h ho h0).mp hx
  exact (NativeRustcX64.Sym.inRange_iff h).mpr (by omega)

theorem part_off {b : BitVec 64} {N o m o' m' : Nat} (h : b.toNat + N ≤ 2 ^ 64) (ho : o + m ≤ N) (h0 : 0 < m)
    (ho' : o' + m' ≤ N) (h0' : 0 < m') (hd : o + m ≤ o' ∨ o' + m' ≤ o) {x : BitVec 64} (hx : InRange (off b o) m x) :
    ¬ InRange (off b o') m' x := fun hx' ↦ by
  have h1 := (part_num h ho h0).mp hx
  have h2 := (part_num h ho' h0').mp hx'
  omega

theorem part_wrap {b : BitVec 64} {N o m : Nat} (h : b.toNat + N ≤ 2 ^ 64) (ho : o + m ≤ N) (h0 : 0 < m) :
    NoWrap (off b o) m := by
  have he : (off b o).toNat = b.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  unfold NoWrap
  omega

theorem AgrO.trans {bl op : List Blk} {d d' d'' : DataMem} (h : AgrO bl op d d') (h' : AgrO bl op d' d'') :
    AgrO bl op d d'' := fun a ha hn ↦ (h' a ha hn).trans (h a ha hn)

theorem AgrO.sub {bl bl' op : List Blk} {d d' : DataMem} (h : AgrO bl op d d') (hs : ∀ b ∈ bl', b ∈ bl)
    (ho : ∀ a, InRegions bl' a → ¬ InRegions op a) : Agr bl' d d' :=
  fun a ha ↦ h a (let ⟨b, hb, hx⟩ := ha; ⟨b, hs b hb, hx⟩) (ho a ha)

variable [Host] {z : Pm} {k nb Sc : Nat} {σ : RtState} {bl op l r : List Blk} {Q : DataMem → Prop} {d : MachineData}

/-- Two parts of the blocks share no byte. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.HeldO.off_other (H : HeldO z bl op Q σ d) (hp : bl.Perm (l ++ r))
    {a : BitVec 64} (ha : InRegions l a) : ¬ InRegions r a :=
  live_apart H.apart (H.live.trans (hp.append_right _)) ha

/-- A block's bytes do not wrap. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.HeldO.wrap (H : HeldO z bl op Q σ d) {b : Blk} (hb : b ∈ bl) :
    b.1.toNat + b.2 ≤ 2 ^ 64 := (H.apart.2.2 b (H.block hb)).2.1

/-- **A block at a call**: off the callee's stack, and none of the function's own bytes. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.HeldO.quiet (H : HeldO z bl op Q σ d) (C : z.Ok) (hsp : rspOf d = z.base)
    (hSc : Sc + z.F ≤ z.S) {a : BitVec 64} (ha : InRegions bl a) : ¬ scratchRet d Sc a ∧ ¬ z.Mine a :=
  ⟨fun h ↦ (C.stack_byte (C.callee_stack hsp hSc h)).2.1 (H.block_byte ha).2.2.2, H.mine_off C ha⟩

/-- **A cut's state as a snapshot**: the ghosts, and the memory of the blocks outside the open ranges. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.snap {wr : List Nat} {A : Cut2} {g : Nat → BitVec 64}
    {P : (Nat → BitVec 64) → DataMem → Prop} {st : MachineState} (hA : AtO z k nb wr A (fun _ ↦ bl) P g st) :
    AtO z k nb wr A (fun _ ↦ bl) (fun G d ↦ G = g ∧ AgrO bl (blks nb A g) st.data.dmem d) g st := by
  obtain ⟨hw, σ, H⟩ := hA.p
  exact ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hw, σ, H.move .rfl H.opn
    fun d hd ↦ ⟨rfl, hd⟩⟩

/-- The three words of a header. -/
theorem formss_hdr {d : DataMem} {a : BitVec 64} {fss : List (List FormRs)} {s : FormssShape} (h : FormssAt d a fss s) :
    HdrAt d a s.buf.cap s.buf.ptr fss.length ∧ HdrOk s.buf.cap s.buf.ptr fss.length :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.1.2.2.2⟩

/-- The end of a slice of `n` elements of 24 bytes. -/
theorem end_eval {env : Env} {p n l : Nat} (h : (env.vars n).toNat = l) : (endE p n).eval env = off (env.vars p)
    (24 * l) := by
  have e : env.vars n = BitVec.ofNat 64 l := by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [endE, Sym.eval, BinOp.apply, low_W64, ext_W64, e, off]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  omega

end

#guard_axioms part_off
#guard_axioms end_eval

end ProverAsm.Bus.X64.LayoutOf.Tail
