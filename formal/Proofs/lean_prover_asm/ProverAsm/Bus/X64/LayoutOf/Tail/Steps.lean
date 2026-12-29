module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Kit
public import ProverAsm.Bus.X64.LayoutOf.Tail.Values
public import ProverAsm.Bus.X64.LayoutOf.Tail.CutsC
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: what its steps share

- `TailEnv`: the entry's facts that every part uses;
- `KG`, `Keeps`: the ghosts and the memory that a part leaves alone;
- `AtO.conv`: the state at a cut with other blocks and other facts, from the memory;
- `slot_ob`, `image_at`: what a callee asks of a slot of the frame and of the image.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Same inRegions_one inRegions_nil inRegions_append inRegions_perm
  live_apart)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The entry's facts**, `Sc` bytes of stack for the callees. -/
structure TailEnv [Host] (Stp : MachineState → Prop) (rt : Runtime) (S Sc : Nat) (σ0 : RtState) (m0 : MachineData)
    (k : Nat) : Prop where
  hp : Placed code k
  ok : (lz rt S σ0 m0).Ok
  obj : ObjOk (lz rt S σ0 m0) obT [1]
  hS : Sc + 912 ≤ S
  al : (rspOf m0).toNat % 16 = 8
  img : ImageRead layoutImage σ0 S [(reg m0 .rdi, 208), (reg m0 .rcx, 48)] m0
  fmt : ImageRead formatImage σ0 S [(reg m0 .rdi, 208), (reg m0 .rcx, 48)] m0
  stop : ∀ st, AllocStop st → Stp st

/-- The ghosts from `lo` to 89 are the same. -/
def KG (lo : Nat) (g g' : Nat → BitVec 64) : Prop := ∀ j, lo ≤ j → j < 90 → g' j = g j

/-- `P` reads only these ghosts and the blocks `bl`. -/
def Keeps (lo : Nat) (bl : List Blk) (P : (Nat → BitVec 64) → DataMem → Prop) : Prop :=
  ∀ g g' d d', KG lo g g' → Agr bl d d' → P g d → P g' d'

/-- New ghosts only. -/
def newG (σs : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) : Bool :=
  σs.all (fun q ↦ decide (90 ≤ q.1)) && res.all (fun q ↦ decide (90 ≤ q.2)) && resM.all fun q ↦ decide (90 ≤ q.2.2)

end

public section

theorem lookup_none {σs : List (Nat × Sym)} {j : Nat} (h : σs.all (fun q ↦ decide (90 ≤ q.1)) = true) (hj : j < 90) :
    σs.lookup j = none := by
  rw [List.lookup_eq_none_iff]
  intro q hq
  have := of_decide_eq_true (List.all_eq_true.mp h q hq)
  simp only [bne_iff_ne, ne_eq]
  omega

theorem gC_low [Kraken.Labels] {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (h : newG σs res resM = true) {env : Env} {d : MachineData} {j : Nat} (hj : j < 90) :
    gC σs res resM env d j = env.vars j := by
  simp only [newG, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold gC
  rw [List.find?_eq_none.mpr fun q hq ↦ ?_, List.find?_eq_none.mpr fun q hq ↦ ?_]
  · simp only [sv, lookup_none h1 hj, Option.getD_none, Sym.eval]
  · have := of_decide_eq_true (List.all_eq_true.mp h3 q hq)
    simp only [beq_iff_eq]
    omega
  · have := of_decide_eq_true (List.all_eq_true.mp h2 q hq)
    simp only [beq_iff_eq]
    omega

theorem gOf_low [Kraken.Labels] {σs : List (Nat × Sym)} (h : newG σs [] [] = true) {env : Env} {j : Nat} (hj : j < 90) :
    gOf σs env j = env.vars j := by
  simp only [newG, Bool.and_eq_true] at h
  simp only [gOf, sv, lookup_none h.1.1 hj, Option.getD_none, Sym.eval]

theorem KG.trans {lo : Nat} {g g' g'' : Nat → BitVec 64} (h : KG lo g g') (h' : KG lo g' g'') : KG lo g g'' :=
  fun j h1 h2 ↦ (h' j h1 h2).trans (h j h1 h2)

theorem Agr.trans {bl : List Blk} {d d' d'' : DataMem} (h : Agr bl d d') (h' : Agr bl d' d'') : Agr bl d d'' :=
  fun a ha ↦ (h' a ha).trans (h a ha)

theorem Agr.sub {bl bl' : List Blk} {d d' : DataMem} (h : Agr bl d d') (hs : ∀ b ∈ bl', b ∈ bl) : Agr bl' d d' :=
  fun a ⟨b, hb, ha⟩ ↦ h a ⟨b, hs b hb, ha⟩

/-- **An array moved with its heap blocks and its buffer.** -/
theorem arr_agr {α : Type} {E : Elem α} {s c : Nat} {d d' : DataMem} {p : BitVec 64} {xs : List α} {h : List Blk}
    (hE : Movable E s) (ha : ArrAt E s d p xs h) (hc : xs.length ≤ c) (hd : Agr (h ++ [(p, s * c)]) d d') :
    ArrAt E s d' p xs h :=
  ha.move hE (fun _ hi ↦ hd _ ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
    inRange_base (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hc))⟩) fun y hy ↦ hd y (inRegions_append.mpr (.inl hy))

variable [Host] {z : Pm} {k nb Sc : Nat} {wr : List Nat} {A : Cut2} {bl bl' : List Blk}
  {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState} {σ : RtState}

/-- **The state at a cut with other blocks and other facts**: `P'` from the memory `st` and every memory that agrees
with it on the blocks. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.conv (hA : AtO z k nb wr A (fun _ ↦ bl) P g st) (h0 : blks nb A g =
    []) (hp : bl'.Perm bl)
    (hP : ∀ d, Agr bl st.data.dmem d → P' g d) : AtO z k nb wr A (fun _ ↦ bl') P' g st := by
  obtain ⟨hw, σ, H⟩ := hA.p
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hw, σ, ?_⟩
  rw [h0] at H ⊢
  exact H.move hp opIn_nil fun d hd ↦ hP d fun a ha ↦ hd a ((inRegions_perm hp).mpr ha) inRegions_nil

/-- The facts of a cut, at its memory. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.facts (hA : AtO z k nb wr A
    (fun _ ↦ bl) P g st) : P g st.data.dmem := by
  obtain ⟨-, σ, H⟩ := hA.p
  exact H.box _ fun _ _ _ ↦ rfl

/-- **The facts across an edge that writes no block.** -/
theorem slot_ob (C : z.Ok) {d : MachineData} (hsp : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S) {o n : Nat}
    (ho : 8 ≤ o) (hn : o + n ≤ z.F) (h0 : 0 < n) {rest : List Blk} : 0 < n ∧ NoWrap (off z.base o) n ∧
      ∀ a, InRange (off z.base o) n a → (z.Mine a ∨ InRegions rest a) ∧ ¬ scratchRet d Sc a := by
  obtain ⟨h1, h2⟩ := C.slot_off hsp hSc ho hn h0
  exact ⟨h0, h1, fun a ha ↦ ⟨.inl (h2 a ha).1, (h2 a ha).2⟩⟩

variable {Stp : MachineState → Prop} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A slot of `layout_of`'s frame. -/
theorem TailEnv.mine (e : TailEnv Stp rt S Sc σ0 m0 k) {o n : Nat} (hn : o + n ≤ 912) (h0 : 0 < n) {a : BitVec 64}
    (ha : InRange (off (lz rt S σ0 m0).base o) n a) : (lz rt S σ0 m0).Mine a := slot_mine e.ok hn h0 ha

theorem TailEnv.lim (e : TailEnv Stp rt S Sc σ0 m0 k) {A : Cut2} {bl : (Nat → BitVec 64) → List Blk}
    (hA : AtO (lz rt S σ0 m0) k nb wr A bl P g st) (hr : rsOk 912 nb A = true) {o n : Nat} (hn : o + n ≤ 912)
    (h0 : 0 < n) {a : BitVec 64} :
    InLim (A.envAt k g st.data) [(0, o, o + n)] a ↔ InRange (off (lz rt S σ0 m0).base o) n a :=
  slot_lim e.ok hA hr hn h0

theorem TailEnv.ob (e : TailEnv Stp rt S Sc σ0 m0 k) {d : MachineData} (hsp : rspOf d = (lz rt S σ0 m0).base)
    {o n : Nat}
    (ho : 8 ≤ o) (hn : o + n ≤ 912) (h0 : 0 < n) {rest : List Blk} {b : BitVec 64}
    (hb : b = off (lz rt S σ0 m0).base o) : 0 < n ∧ NoWrap b n ∧
      ∀ a, InRange b n a → ((lz rt S σ0 m0).Mine a ∨ InRegions rest a) ∧ ¬ scratchRet d Sc a := by
  subst hb
  exact slot_ob e.ok hsp e.hS ho hn h0

/-- The blocks of a state named by their ghosts, fixed. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.cst {A : Cut2} {bl : (Nat → BitVec 64) → List Blk}
    (hA : AtO z k nb wr A bl P g st) : AtO z k nb wr A (fun _ ↦ bl g) P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **An edge between cuts with no open range**: each fact of the new cut from the old one's. -/
theorem _root_.ProverAsm.Bus.X64.LayoutOf.Fn.AtO.go {cs : List (Label × Nat)} {A B : Cut2} {Sy : SState}
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {st' : MachineState} (C : (lz rt S σ0 m0).Ok)
    (hA : AtO (lz rt S σ0 m0) k (nbT cs) [1] A (fun _ ↦ bl) P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hck : eCk cs σs A B Sy lim = true) (h0 : blks (nbT cs) A g = [])
    (h1 : ∀ g, blks (nbT cs) B g = []) (hp : bl'.Perm bl)
    (hP : ∀ d, P g d → P' (gOf σs (A.envAt k g st.data)) d) :
    AtO (lz rt S σ0 m0) k (nbT cs) [1] B (fun _ ↦ bl') P' (gOf σs (A.envAt k g st.data)) st' := by
  have hk : edgeOk2 σs A B (nbT cs) Sy lim = true ∧ edgeCk 912 (nbT cs) [1] A B σs (nbT cs) lim = true := by
    simpa only [eCk, Bool.and_eq_true] using hck
  refine AtO.edge (B := B) C hA hm hpc hk.1 hk.2 fun σ H ↦ ?_
  rw [h0] at H
  rw [h1]
  exact H.move hp opIn_nil fun d hd ↦ hP d (H.box d fun a ha hn ↦ hd a ((inRegions_perm hp).mpr ha) hn)

/-- **The image at a call.** -/
theorem TailEnv.image (e : TailEnv Stp rt S Sc σ0 m0 k) {I : Image} {op ar : List Blk} {Q : DataMem → Prop}
    {d : MachineData} (hI : ImageRead I σ0 S [(reg m0 .rdi, 208), (reg m0 .rcx, 48)] m0)
    (H : HeldO (lz rt S σ0 m0) bl op Q σ d) (hsp : rspOf d = (lz rt S σ0 m0).base)
    (ha : ∀ a, InRegions ar a → (lz rt S σ0 m0).Mine a ∨ InRegions bl a) : ImageRead I σ Sc ar d :=
  H.image e.ok hI hsp e.hS (fun _ ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons.mpr (.inl (List.mem_singleton.mp hb)), h⟩)
    (fun _ h ↦ (inRegions_nil h).elim) ha

theorem TailEnv.base_al (e : TailEnv Stp rt S Sc σ0 m0 k) : (lz rt S σ0 m0).base.toNat % 16 = 8 ∧
    920 ≤ (rspOf m0).toNat + 8 ∧ (lz rt S σ0 m0).base.toNat = (rspOf m0).toNat - 912 := by
  obtain ⟨s1, s2, s3, s4⟩ := e.ok.stack
  have h := e.al
  simp only at s1 s2 s3 s4
  omega

end

#guard_axioms gC_low
#guard_axioms arr_agr
#guard_axioms AtO.conv
#guard_axioms TailEnv.image

end ProverAsm.Bus.X64.LayoutOf.Tail
