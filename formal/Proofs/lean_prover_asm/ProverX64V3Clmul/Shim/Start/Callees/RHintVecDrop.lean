module

public import ProverX64V3Clmul.Shim.Start.Callees.RHintVecExec
public import ProverX64V3Clmul.Shim.Start.Callees.RHintDrop
public import ProverAsm.Heavy

/-!
# `drop_glue::<Vec<RHint>>` and `drop_glue::<Option<Vec<RHint>>>` meet their contracts

Both drops call `drop_glue::<RHint>` on each element of the buffer (`CLoop.run`), then free the
buffer. The caller names the blocks `bl` the drop frees (`StartK.JtGlueSpec`), so the blocks given back
before element `i` are `bl`'s first ones, at the addresses the elements before it free (`Dk`), and
element `i`'s drop gives back the next ones (`Ck`). Element `i`'s drop (`RHintDrop.rhint_run`)
reads the element, inside the buffer, which is given back last, and the jump table,
a caller object; their bytes keep their entry values until then (`agree`). `elems` is the loop of
both drops; `rhintVecDrop_spec` and `optRHintVecDrop_spec` are the contracts.
-/

namespace ProverX64V3Clmul.Shim.Start.RHintVecDrop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue (arrayFree vecFree ptrOf VecOk)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)
open ProverX64V3Clmul.Shim.Start.RHintDrop (rF XR rhint_run u32_0 word_off rhintFree_eq jtA)

/-! ## The blocks in the order the drop frees them -/

public section

/-- Element `j` of the buffer at `p`. -/
abbrev el (p : BitVec 64) (j : Nat) : BitVec 64 := p + BitVec.ofNat 64 (40 * j)

/-- The addresses the first `i` elements free. -/
abbrev pre (d : DataMem) (p : BitVec 64) (i : Nat) : List (BitVec 64) := arrayFree 40 p i (rhintFree d)

/-- The blocks the first `i` elements give back. -/
def Dk (d : DataMem) (p : BitVec 64) (bl : List Blk) (i : Nat) : List Blk := bl.take (pre d p i).length

/-- The blocks element `i` gives back. -/
def Ck (d : DataMem) (p : BitVec 64) (bl : List Blk) (i : Nat) : List Blk :=
  (bl.drop (pre d p i).length).take (rhintFree d (el p i)).length

theorem pre_succ (d : DataMem) (p : BitVec 64) (i : Nat) :
    pre d p (i + 1) = pre d p i ++ rhintFree d (el p i) := by
  simp [pre, arrayFree, List.range_succ]

theorem pre_prefix (d : DataMem) (p : BitVec 64) {i j : Nat} (h : i ≤ j) : pre d p i <+: pre d p j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => rw [pre_succ]; exact ih.trans (List.prefix_append _ _)

theorem Dk_succ (d : DataMem) (p : BitVec 64) (bl : List Blk) (i : Nat) :
    Dk d p bl (i + 1) = Dk d p bl i ++ Ck d p bl i := by
  unfold Dk Ck
  rw [pre_succ, List.length_append, List.take_add]

/-- Element `i`'s blocks are at the addresses it frees. -/
theorem Ck_addrs {d : DataMem} {p : BitVec 64} {bl : List Blk} {n : Nat} {v : List (BitVec 64)}
    (hbl : bl.map (·.1) = pre d p n ++ v) {i : Nat} (hi : i < n) :
    (Ck d p bl i).map (·.1) = rhintFree d (el p i) := by
  obtain ⟨t, ht⟩ := pre_prefix d p (show i + 1 ≤ n from hi)
  rw [pre_succ] at ht
  unfold Ck
  rw [List.map_take, List.map_drop, hbl, ← ht]
  simp

/-- All the elements' blocks, then the buffer's. -/
theorem Dk_all {d : DataMem} {p : BitVec 64} {bl : List Blk} {n : Nat} {v : List (BitVec 64)}
    (hbl : bl.map (·.1) = pre d p n ++ v) : bl = Dk d p bl n ++ bl.drop (pre d p n).length ∧
      (bl.drop (pre d p n).length).map (·.1) = v := by
  refine ⟨(List.take_append_drop _ _).symm, ?_⟩
  rw [List.map_drop, hbl]
  simp

theorem Dk_mono {d : DataMem} {p : BitVec 64} {i j : Nat} (h : i ≤ j) {bl : List Blk} {b : Blk} (hb : b ∈ Dk d p bl i) :
    b ∈ Dk d p bl j := by
  unfold Dk at hb ⊢
  have hl := (pre_prefix d p h).length_le
  rw [show (pre d p i).length = min (pre d p i).length (pre d p j).length by omega, ← List.take_take] at hb
  exact List.mem_of_mem_take hb

theorem inRange_self {x : BitVec 64} {n j : Nat} (hj : j < n) : InRange x n (x + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj

/-! ## Memory an element's drop reads -/

/-- What an `RHint` frees, from its 40 bytes. -/
theorem rhintFree_congr {d d' : DataMem} {e : BitVec 64}
    (h : ∀ j < 40, d'.get? (e + BitVec.ofNat 64 j) = d.get? (e + BitVec.ofNat 64 j)) :
    rhintFree d' e = rhintFree d e := by
  have hw : ∀ o n, o + n ≤ 40 → wordOf d' (e + BitVec.ofNat 64 o) n = wordOf d (e + BitVec.ofNat 64 o) n :=
    fun o n hon ↦ wordOf_eq_of fun i hi ↦ by rw [add_add_ofNat]; exact h _ (by omega)
  have ht : wordOf d' e 4 = wordOf d e 4 := by
    have := hw 0 4 (by decide)
    rwa [BitVec.add_zero] at this
  have hf : ∀ o j, o + 8 * j + 8 ≤ 40 →
      fieldOf d' (e + BitVec.ofNat 64 o) j = fieldOf d (e + BitVec.ofNat 64 o) j :=
    fun o j h' ↦ by rw [word_off, word_off]; exact hw _ _ h'
  have hv : ∀ o, o + 16 ≤ 40 → vecFree d' (e + BitVec.ofNat 64 o) = vecFree d (e + BitVec.ofNat 64 o) :=
    fun o h' ↦ by unfold vecFree ptrOf; rw [hf o 0 (by omega), hf o 1 (by omega)]
  rw [rhintFree_eq, rhintFree_eq, u32_0, u32_0, ht, hv 8 (by decide), hv 16 (by decide)]

/-- A jump table, from its bytes. -/
theorem relJt_congr [Kraken.Labels] {d d' : DataMem} {jt : Label} {tg : List Label}
    (h : ∀ j < 4 * tg.length, d'.get? ((Kraken.label! jt).toBitVec + BitVec.ofNat 64 j) =
      d.get? ((Kraken.label! jt).toBitVec + BitVec.ofNat 64 j)) (hj : RelJtAt d jt tg) :
    RelJtAt d' jt tg := by
  obtain ⟨hm, hnw, hv⟩ := hj
  refine ⟨fun j hj' ↦ by rw [h j hj']; exact hm j hj', hnw, fun j hjl ↦ ?_⟩
  obtain ⟨v, hb, hv'⟩ := hv j hjl
  refine ⟨v, fun i hi ↦ ?_, hv'⟩
  simp only [List.length_map, List.length_range] at hi
  rw [add_add_ofNat, h _ (by omega), ← add_add_ofNat]
  exact hb i (by simpa using hi)

end

public section

variable [Host] {F : Fr} {rt : Runtime} {S : Nat} {σ : RtState} {objs all : List Blk} {m0 mp : MachineData}

/-- The return address a call pushes lies in the drop's stack. -/
theorem push_in (V : Pre F rt S σ objs all m0) {d : List Blk} {st : MachineState}
    (T : Tail F rt S σ all m0 mp d st) {x : BitVec 64} (h : InRange (rspOf st.data - 8#64) 8 x) :
    scratchRet m0 (S + F.P + 8) x := by
  have := V.T; have := V.top
  have hr : (rspOf st.data).toNat = (rspOf m0).toNat - F.P := by
    rw [T.rsp, KeccakGkr.toNat_sub_of_le (by omega)]
  rw [inRange_num (KeccakGkr.toNat_sub_of_le (S := 8) (by omega)) (by omega), hr] at h
  rw [scratchRet_iff V.T V.top]
  omega

end

/-! ## The loop -/

public section

variable [Host] {kh : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64} {bl : List Blk}
  {m0 mp : MachineData}

/-- The drops' objects: the value's 24 bytes and the jump table. -/
abbrev objsV [Kraken.Labels] (a : BitVec 64) : List Blk := [(a, 24), (jtA, 64)]

/-- The buffer at `a`, its length. -/
abbrev bp (d : DataMem) (a : BitVec 64) : BitVec 64 := ptrOf d a 1
abbrev bn (d : DataMem) (a : BitVec 64) : Nat := fieldOf d a 2

/-- **What the loop needs of the value at `a`**: the buffer's elements' and the buffer's blocks `bl`,
the elements' tags below 16, the length within the capacity, the reads inside a block of `bl`, the
jump table placed. -/
structure VOk [Kraken.Labels] (m0 : MachineData) (a : BitVec 64) (bl : List Blk) : Prop where
  addrs : bl.map (·.1) = pre m0.dmem (bp m0.dmem a) (bn m0.dmem a) ++ vecFree m0.dmem a
  len : DropGlue.VecOk m0.dmem a
  tags : RHintTagsOk m0.dmem a
  reads : ∀ r ∈ rhintVecReads m0.dmem a, ∃ b ∈ bl, Within r.1 r.2 b.1 b.2
  pos : ∀ b ∈ bl, 0 < b.2
  jt : RelJtAt m0.dmem ".LJTI12_0" rhintDropJt

section
variable (V : Pre vF rt S σ (objsV a) bl m0) (P : Pushed vF rt S σ m0 mp) (B : VOk m0 a bl)
include V B

/-- **The buffer**, with elements: a block of `bl` given back after them, holding them. -/
theorem buf_blk (hn : 0 < bn m0.dmem a) : ∃ b ∈ bl, b ∉ Dk m0.dmem (bp m0.dmem a) bl (bn m0.dmem a) ∧
    Within (bp m0.dmem a) (40 * bn m0.dmem a) b.1 b.2 := by
  have hn' : ¬ fieldOf m0.dmem a 2 = 0 := Nat.pos_iff_ne_zero.mp hn
  obtain ⟨b, hb, hw⟩ := B.reads (bp m0.dmem a, 40 * bn m0.dmem a)
    (by rw [show rhintVecReads m0.dmem a = [(bp m0.dmem a, 40 * bn m0.dmem a)] by simp [rhintVecReads, hn']]
        exact List.mem_singleton_self _)
  refine ⟨b, hb, fun hbd ↦ ?_, hw⟩
  -- The buffer's own block: last, its address the buffer's.
  have hcap : fieldOf m0.dmem a 0 ≠ 0 := by have := B.len; unfold DropGlue.VecOk at this; omega
  obtain ⟨hsplit, hlast⟩ := Dk_all B.addrs
  rw [show vecFree m0.dmem a = [bp m0.dmem a] by simp [vecFree, hcap]] at hlast
  obtain ⟨c, hc, hc1⟩ := List.map_eq_singleton_iff.mp hlast
  have hcb : c ∈ bl := by rw [hsplit, hc]; simp
  have hcd : c ∉ Dk m0.dmem (bp m0.dmem a) bl (bn m0.dmem a) := by
    have hnd := V.nodup
    rw [hsplit, hc, List.nodup_append] at hnd
    exact fun h ↦ hnd.2.2 c h c List.mem_cons_self rfl
  have hpc : InRange c.1 c.2 (bp m0.dmem a) := by
    rw [hc1]
    unfold InRange
    rw [BitVec.sub_self]
    exact B.pos c hcb
  refine V.blk_not_blocks (by unfold Dk; exact List.take_prefix _ _) hcb hcd hpc ⟨b, hbd, ?_⟩
  have := hw.inRange (V.blk hb).2.2 (i := 0) (by omega)
  rwa [BitVec.add_zero] at this

include P in
/-- **The loop over the elements**, from element `0` at the loop `L` (`drop_glue::<RHint>` called
on each, `40` bytes apart): every element's blocks given back, past the loop at the end. Each call's
stack is `8` bytes below the drop's callees' `S`; `free`'s, `8` below that. -/
theorem elems (hph : Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code kh) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hSf : Sf + 8 ≤ S) {L : CLoop} (hL : L.Ok vF)
    (hl : L.l = ProverX64V3Clmul.Isa.IsaRHintRHint.entryLabel) (hsz : L.sz = 40)
    {kv : Reg64 → BitVec 64} {st : MachineState}
    (I : L.At vF rt S σ bl m0 mp kv (bp m0.dmem a) (bn m0.dmem a) (Dk m0.dmem (bp m0.dmem a) bl) 0 st)
    (hpc : st.pc = Host.addrOf L.kC) {R : MachineState → Prop}
    (done : ∀ st', Tail vF rt S σ bl m0 mp (Dk m0.dmem (bp m0.dmem a) bl (bn m0.dmem a)) st' →
      (∀ r ∈ L.ks, st'.data.regs.get64 r = kv r) →
      st'.pc = Host.addrOf (L.kC + L.bC.length + L.bD.length) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hw : ∀ i, L.w (bp m0.dmem a) i = el (bp m0.dmem a) i := fun i ↦ by simp only [CLoop.w, hsz]
  have hn : bn m0.dmem a < 2 ^ 64 := fieldOf_lt _ _ _
  -- The buffer's block, and element `i` in it.
  have hel : ∀ i < bn m0.dmem a, ∃ b ∈ bl, b ∉ Dk m0.dmem (bp m0.dmem a) bl (bn m0.dmem a) ∧
      Within (el (bp m0.dmem a) i) 40 b.1 b.2 := fun i hi ↦ by
    obtain ⟨b, hb, hbn, hW⟩ := buf_blk V B (by omega)
    exact ⟨b, hb, hbn, (within_add (hW.noWrap (V.blk hb).2.2) (by omega) (by decide)).trans hW⟩
  have hjt : (jtA, 64) ∈ objsV a := by simp
  refine CLoop.run V P hdk hL (Fc := rF) (Sc := S - 8) (by show S - 8 + 0 + 8 ≤ S; omega)
    ⟨fun _ h ↦ absurd h List.not_mem_nil, Nat.le_refl _⟩ hn
    (D := Dk m0.dmem (bp m0.dmem a) bl) (C := Ck m0.dmem (bp m0.dmem a) bl)
    (fun i _ ↦ Dk_succ _ _ _ i) (fun i _ ↦ by unfold Dk; exact List.take_prefix _ _)
    (objsC := fun i ↦ RHintDrop.objs (L.w (bp m0.dmem a) i))
    (X := fun i m ↦ XR (L.w (bp m0.dmem a) i) (Ck m0.dmem (bp m0.dmem a) bl i) m)
    (fun i _ σc ↦ by rw [hl]; exact rhint_run hph hdk hfree (by omega) _ _ σc) ?_ ?_ ?_ _ 0 st rfl I hpc done
  · -- The element's objects: the element, in the buffer; the jump table, a caller object.
    intro i hi o ho
    obtain ⟨b, hb, hbn, hE⟩ := hel i hi
    have hbn' : b ∉ Dk m0.dmem (bp m0.dmem a) bl (i + 1) := fun h ↦ hbn (Dk_mono (by omega) h)
    simp only [RHintDrop.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · rw [hw]
      exact ⟨hE.noWrap (V.blk hb).2.2, gotApart_within hE (V.blk hb).2.2
        (V.pre.2.2.2.2.1.2.1 b (V.live b hb)), fun j hj ↦ .inr ⟨b, hb, hbn', hE.inRange (V.blk hb).2.2 hj⟩⟩
    · exact ⟨(V.obj _ hjt).2.1, (V.obj _ hjt).2.2.2, fun j hj ↦ .inl ⟨_, hjt, inRange_self hj⟩⟩
  · intro i hi
    obtain ⟨b, hb, -, hE⟩ := hel i hi
    rw [hw]
    exact List.pairwise_pair.mpr (apart_symm (V.apart_ob hjt hb within_self hE (by simp) (by simp)))
  · -- `XR` at the call: the element's and the table's bytes as at the entry.
    intro i hi st1 T1 _ m hrdi hso
    obtain ⟨b, hb, hbn, hE⟩ := hel i hi
    have hbi : b ∉ Dk m0.dmem (bp m0.dmem a) bl i := fun h ↦ hbn (Dk_mono (by omega) h)
    have hag : ∀ x, InRange b.1 b.2 x ∨ InRange jtA 64 x → m.dmem.get? x = m0.dmem.get? x := by
      rintro x (hx | hx)
      · rw [hso x fun h ↦ V.blk_off hb hx (push_in V T1 h)]
        exact T1.get_blk V P hb hbi hx
      · rw [hso x fun h ↦ (V.obj_off hjt hx).2.1 (push_in V T1 h)]
        exact T1.get_obj V P hjt hx
    have hag40 : ∀ j < 40, m.dmem.get? (el (bp m0.dmem a) i + BitVec.ofNat 64 j) =
        m0.dmem.get? (el (bp m0.dmem a) i + BitVec.ofNat 64 j) :=
      fun j hj ↦ hag _ (.inl (hE.inRange (V.blk hb).2.2 hj))
    show XR _ _ m
    rw [hw] at hrdi ⊢
    unfold XR
    refine ⟨hrdi, ?_, relJt_congr (fun j hj ↦ hag _ (.inr (inRange_self (by simpa [rhintDropJt] using hj))))
      B.jt, ?_⟩
    · rw [wordOf_eq_of fun j hj ↦ hag40 j (by omega), ← u32_0]
      exact B.tags i hi
    · rw [Ck_addrs B.addrs hi, rhintFree_congr hag40]

end

end

/-! ## The frame's registers -/

public section

theorem Dk_zero (d : DataMem) (p : BitVec 64) (bl : List Blk) : Dk d p bl 0 = [] := by
  simp [Dk, pre, arrayFree]

/-- The callee-saved registers at the end: pushed, or R13 and RBP, untouched. -/
theorem vcover {m0 : MachineData} {st : MachineState} {SR : SState}
    (hst : ∀ r ∈ rest2, st.data.regs.get64 r = m0.regs.get64 r)
    (hS : ∀ r ∈ rest2, SR.reg r = some (.reg r)) : Cover vF m0 st SR := by
  intro r hr
  revert hr
  cases r <;> intro hr <;> first
    | exact absurd hr (by decide)
    | exact .inl ⟨40, List.mem_cons_self⟩
    | exact .inl ⟨32, .tail _ List.mem_cons_self⟩
    | exact .inl ⟨24, .tail _ (.tail _ List.mem_cons_self)⟩
    | exact .inl ⟨16, .tail _ (.tail _ (.tail _ List.mem_cons_self))⟩
    | exact .inr ⟨hst _ List.mem_cons_self, hS _ List.mem_cons_self⟩
    | exact .inr ⟨hst _ (.tail _ List.mem_cons_self), hS _ (.tail _ List.mem_cons_self)⟩

theorem rest2_sub {l : List Reg64} (h13 : Reg64.r13 ∈ l) (hbp : Reg64.rbp ∈ l) : ∀ r ∈ rest2, r ∈ l := by
  intro r hr
  simp only [rest2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  exacts [h13, hbp]

/-- `nS` at a state with RSP the frame's. -/
theorem m_nV [Kraken.Labels] {m0 m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 vF.P) :
    Match (FE vF m0 m [] 0) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

/-- `gS` at a state with RSP the frame's and `free`'s GOT slot holding its address. -/
theorem m_gV [Kraken.Labels] {m0 m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 vF.P)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) :
    Match (FE vF m0 m [RHintDrop.got] 0) gS m :=
  m_got 0 (r := 0) (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

end

/-! ## `drop_glue::<Vec<RHint>>` -/

section
open ProverX64V3Clmul.Isa.IsaRHintVec

public section

/-- The loop of `drop_glue::<Vec<RHint>>`: R15 the cursor, R12 the count. -/
def vLoop (k : Nat) : CLoop where
  cur := .r15
  cnt := .r12
  ks := [.rbx, .r14, .r13, .rbp]
  sz := 40
  l := ProverX64V3Clmul.Isa.IsaRHintRHint.entryLabel
  bC := b2
  bD := b3
  kC := k + b2Offset
  lC := label_2

variable [Host] {k kh : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64} {bl : List Blk}
  {m0 : MachineData}

theorem vLoop_ok (hp : Placed code k) : (vLoop k).Ok vF where
  hC := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  hD := by
    show b3.IsInfixAt Host.prog (k + b2Offset + b2.length)
    rw [Nat.add_assoc, b2_next]
    exact b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  lC := by
    show Kraken.label! label_2 = Host.addrOf (k + b2Offset)
    rw [hp.label label_2_at, v_label_2_eq]
  xC := ⟨_, vq2_facts.1 ▸ vq2.run, vq2_facts.2.1, vq2_facts.2.2.1, vq2_facts.2.2.2.1, vq2_facts.2.2.2.2⟩
  xD := ⟨_, vq3_facts.1 ▸ vq3.run, vq3_facts.2.1, vq3_facts.2.2.1, vq3_facts.2.2.2.1, vq3_facts.2.2.2.2⟩
  saved := fun r hr ↦ by
    simp only [vLoop, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`drop_glue::<Vec<RHint>>`'s run**: the elements' blocks, then the buffer's, given back. -/
theorem vec_run (hp : Placed code k) (hph : Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code kh)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf + 8 ≤ S) (V : Pre vF rt S σ (objsV a) bl m0)
    (B : VOk m0 a bl) (hdi : reg m0 .rdi = a) :
    Eventually (step1 Host.exe) (Done vF rt S σ bl m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hk0 : Left σ bl [] m0 (⟨m0, 0⟩ : MachineState).data.dmem := Left.of_kept fun _ h ↦ h
  have hao : (a, 24) ∈ objsV a := List.mem_cons_self
  have hwf : (FE vF m0 m0 [(a, 24)] 0).WF :=
    wf1 ⟨V.frm_mapped hk0, V.frm_noWrap⟩ (V.area_obj hk0 hao within_self (by simp))
  have hm : Match (FE vF m0 m0 [(a, 24)] 0) eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(a, 24)]) (vF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hld : ∀ {f : Nat}, f < 3 →
      (FE vF m0 m0 [(a, 24)] 0).load 1 (8 * f) 8 = BitVec.ofNat 64 (fieldOf m0.dmem a f) :=
    fun _ ↦ by rw [load_rest (r := 0) rfl]; rfl
  refine df_then hdk (exec_at (R := fun st ↦ Match (FE vF m0 m0 [(a, 24)] 0) vq0.out st.data ∧
      PcOk (FE vF m0 m0 [(a, 24)] 0) vq0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) vq0.run hwf (fun _ h ↦ by rw [vq0_exit] at h; cases h) rfl hm
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 vq0_find vq0_written vq0_regs.1
  have T1 : Tail vF rt S σ bl m0 st1.data [] st1 :=
    ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩
  obtain ⟨-, h14, hbx, h12, hr2⟩ := vq0_regs
  have e14 : st1.data.regs.get64 .r14 = a := by
    rw [hm1.regs _ _ h14]
    show a + BitVec.ofInt 64 0 = a
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have ebx : st1.data.regs.get64 .rbx = bp m0.dmem a := by
    rw [hm1.regs _ _ hbx]; exact hld (f := 1) (by decide)
  have e12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (bn m0.dmem a) := by
    rw [hm1.regs _ _ h12]; exact hld (f := 2) (by decide)
  have e2 : ∀ r ∈ rest2, st1.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦ hm1.regs r _ (hr2 r hr)
  -- After the elements: the capacity tested, the buffer freed or the return.
  have fin : ∀ st, Tail vF rt S σ bl m0 st1.data (Dk m0.dmem (bp m0.dmem a) bl (bn m0.dmem a)) st →
      st.data.regs.get64 .r14 = a → st.data.regs.get64 .rbx = bp m0.dmem a →
      (∀ r ∈ rest2, st.data.regs.get64 r = m0.regs.get64 r) →
      st.pc = Host.addrOf (k + b4Offset) → Eventually (step1 Host.exe) (Done vF rt S σ bl m0) st := by
    intro st T h14' hbx' hr' hpc
    have hkT := T.kept P
    have hwf4 : (FE vF m0 st.data [(a, 24)] 0).WF :=
      wf1 ⟨V.frm_mapped hkT, V.frm_noWrap⟩ (V.area_obj hkT hao within_self (by simp))
    have hm4 : Match (FE vF m0 st.data [(a, 24)] 0) oS st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨T.rsp.trans frm8.symm, h14'.trans (BitVec.add_zero _).symm, trivial⟩
        trivial trivial trivial
    have hw0 : wordOf st.data.dmem (a + BitVec.ofNat 64 0) 8 = fieldOf m0.dmem a 0 :=
      T.wordOf_obj V P hao (within_add (V.obj _ hao).2.1 (by omega) (by decide))
    refine T.test hdk (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) (vq4_exit ▸ vq4.run) hwf4 hm4 rfl
      vq4_facts.1 ⟨vq4_facts.2.1, rfl⟩ hpc fun st5 T5 hm5 _ hpc5 ↦ ?_
    have hc : (cz 1 0).eval (FE vF m0 st.data [(a, 24)] 0) = decide (fieldOf m0.dmem a 0 = 0) := by
      show CmpOp.apply .eq .W64 ((FE vF m0 st.data [(a, 24)] 0).load 1 0 8) (BitVec.ofNat 64 0) = _
      rw [load_rest (r := 0) rfl, eq0, toNat_ofNat_word, hw0]
    have hk5 : ∀ r ∈ [Reg64.rbx, .r12, .r15, .r13, .rbp], st5.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr ↦ hm5.regs r _ (vq4_facts.2.2 r hr)
    have hr5 : ∀ r ∈ rest2, st5.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦
      (hk5 r (rest2_sub (by simp) (by simp) r hr)).trans (hr' r hr)
    rw [hc] at hpc5
    obtain ⟨hsplit, hlast⟩ := Dk_all B.addrs
    by_cases h0 : fieldOf m0.dmem a 0 = 0
    · simp only [h0, decide_true, ↓reduceIte, hp.label label_4_at, v_label_4_eq] at hpc5
      have hnil : bl.drop (pre m0.dmem (bp m0.dmem a) (bn m0.dmem a)).length = [] :=
        List.map_eq_nil_iff.mp (by rw [hlast]; simp [vecFree, h0])
      rw [hnil, List.append_nil] at hsplit
      rw [← hsplit] at T5
      exact ret_done V P hdk T5 (rest := []) (b6_in_code.trans hp.1 (List.cons_ne_nil _ _))
        (vq6_exit ▸ vq6.run) (wf0 ⟨V.frm_mapped (T5.kept P), V.frm_noWrap⟩) (m_nV T5.rsp) vq6_facts.1
        vq6_facts.2.1 vq6_facts.2.2.1 (vcover hr5 vq6_facts.2.2.2) hpc5
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b4_next] at hpc5
      have hlast' : (bl.drop (pre m0.dmem (bp m0.dmem a) (bn m0.dmem a)).length).map (·.1) =
          [bp m0.dmem a] := by rw [hlast]; simp [vecFree, h0]
      obtain ⟨b, hb, hb1⟩ := List.map_eq_singleton_iff.mp hlast'
      rw [hb] at hsplit
      have hk5' := T5.kept P
      exact free_done V P hdk (show Sf ≤ S by omega) hfree (b := b) hsplit.symm T5 (rest := [RHintDrop.got])
        (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) (vq5_exit ▸ vq5.run)
        (wf1 ⟨V.frm_mapped hk5', V.frm_noWrap⟩ (V.area_got hk5'))
        (m_gV T5.rsp fun _ hj ↦ RHintDrop.got_byteT V P T5 hj) vq5_facts.1 vq5_facts.2.1
        vq5_facts.2.2.2.1 (vcover hr5 vq5_facts.2.2.2.2) vq5_facts.2.2.1
        (by
          show st5.data.regs.get64 .rbx = b.1
          rw [hk5 .rbx List.mem_cons_self, hbx', hb1]) hpc5
  rw [vq0_exit] at hpc1
  have hc0 : (tz 16).eval (FE vF m0 m0 [(a, 24)] 0) = decide (bn m0.dmem a = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hld (f := 2) (by decide), and_self_eq0, toNat_field]
  simp only [PcOk, hc0] at hpc1
  by_cases hn0 : bn m0.dmem a = 0
  · simp only [hn0, decide_true, ↓reduceIte, hp.label label_3_at, v_label_3_eq] at hpc1
    exact fin st1 (by rw [hn0, Dk_zero]; exact T1) e14 ebx e2 hpc1
  simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
  -- `b1`: the cursor at the buffer.
  refine T1.write V P hdk (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) (vq1_exit ▸ vq1.run)
    (fun _ h ↦ by cases h) (wf0 ⟨V.frm_mapped (T1.kept P), V.frm_noWrap⟩) (m_nV T1.rsp) rfl rfl
    (fun w hw ↦ by rw [vq1_facts.1] at hw; cases hw) ⟨vq1_facts.2.1, rfl⟩ hpc1 fun st2 T2 hm2 _ hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [Nat.add_assoc, b1_next] at hpc2
  have hk2 : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r13, .rbp], st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ hm2.regs r _ (vq1_facts.2.2.2 r hr)
  have h15 : st2.data.regs.get64 .r15 = bp m0.dmem a := by
    rw [hm2.regs _ _ vq1_facts.2.2.1]; exact ebx
  have I : (vLoop k).At vF rt S σ bl m0 st1.data (fun r ↦ st2.data.regs.get64 r) (bp m0.dmem a)
      (bn m0.dmem a) (Dk m0.dmem (bp m0.dmem a) bl) 0 st2 :=
    { tail := by rw [Dk_zero]; exact T2
      cur := by show st2.data.regs.get64 .r15 = _; rw [h15]; simp [CLoop.w, vLoop]
      cnt := by show st2.data.regs.get64 .r12 = _; rw [hk2 .r12 (by simp), e12, Nat.sub_zero]
      keep := fun _ _ ↦ rfl
      lt := Nat.pos_of_ne_zero hn0 }
  refine elems V P B hph hdk hfree hSf (vLoop_ok hp) rfl rfl I hpc2 fun st' T' hks hpc' ↦ ?_
  have hkv : ∀ r ∈ [Reg64.r14, .rbx, .r13, .rbp], st'.data.regs.get64 r = st1.data.regs.get64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact (hks _ (by simp [vLoop])).trans (hk2 _ (by simp))
  refine fin st' T' ((hkv .r14 (by simp)).trans e14) ((hkv .rbx (by simp)).trans ebx)
    (fun r hr ↦ (hkv r (rest2_sub (by simp) (by simp) r hr)).trans (e2 r hr)) ?_
  rw [hpc']
  show Host.addrOf (k + b2Offset + b2.length + b3.length) = _
  rw [Nat.add_assoc k b2Offset, b2_next, Nat.add_assoc, b3_next]

/-- **`drop_glue::<Vec<RHint>>` meets `StartK.RHintVecDropSpec`**, placed at `k`, using `drop_glue::<RHint>`'s
code and `free`'s contract with `Sf ≤ S - 56` bytes of stack. -/
theorem rhintVecDrop_spec (hp : Placed code k) (hph : Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code kh)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 56 ≤ S) : StartK.RHintVecDropSpec rt S := by
  intro σ bl m0 ⟨⟨hlen, htags⟩, hjt, hap, hpre⟩
  have eS : S - (vF.P + 8) + vF.P + 8 = S := by show S - (40 + 8) + 40 + 8 = S; omega
  have V := RHintDrop.pre_of (F := vF) ⟨by decide, by decide⟩ (by show 40 + 8 ≤ S; omega) hap hpre
  rw [hp.label entry_at, v_entry_eq]
  refine Eventually.bind (vec_run hp hph hdk hfree (by show Sf + 8 ≤ S - (40 + 8); omega) V
    ⟨hpre.2.2.2.2.1, hlen, htags, hpre.2.2.2.2.2.2.2.2, fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2, hjt⟩ rfl)
    fun st hd ↦ .done _ ?_
  obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
  exact ⟨hpc, hrsp, by rw [← eS]; exact hpost, hd.hole⟩

end

end

#guard_axioms rhintVecDrop_spec

/-! ## `drop_glue::<Option<Vec<RHint>>>` -/

public section

/-- The capacity compared with all ones, `None`'s niche. -/
theorem eq_ones {x : Nat} (hx : x < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 18446744073709551615) =
      decide (x = 2 ^ 64 - 1) := by
  rw [show BitVec.ofNat 64 18446744073709551615 = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl]
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)]

end

section
open ProverX64V3Clmul.Isa.IsaRHintOption

public section

/-- The loop of `drop_glue::<Option<Vec<RHint>>>`: R14 the cursor, R12 the count. -/
def oLoop (k : Nat) : CLoop where
  cur := .r14
  cnt := .r12
  ks := [.rbx, .r15, .r13, .rbp]
  sz := 40
  l := ProverX64V3Clmul.Isa.IsaRHintRHint.entryLabel
  bC := b3
  bD := b4
  kC := k + b3Offset
  lC := label_3

variable [Host] {k kh : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64} {bl : List Blk}
  {m0 : MachineData}

theorem oLoop_ok (hp : Placed code k) : (oLoop k).Ok vF where
  hC := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  hD := by
    show b4.IsInfixAt Host.prog (k + b3Offset + b3.length)
    rw [Nat.add_assoc, b3_next]
    exact b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  lC := by
    show Kraken.label! label_3 = Host.addrOf (k + b3Offset)
    rw [hp.label label_3_at, o_label_3_eq]
  xC := ⟨_, oq3_facts.1 ▸ oq3.run, oq3_facts.2.1, oq3_facts.2.2.1, oq3_facts.2.2.2.1, oq3_facts.2.2.2.2⟩
  xD := ⟨_, oq4_facts.1 ▸ oq4.run, oq4_facts.2.1, oq4_facts.2.2.1, oq4_facts.2.2.2.1, oq4_facts.2.2.2.2⟩
  saved := fun r hr ↦ by
    simp only [oLoop, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`drop_glue::<Option<Vec<RHint>>>`'s run**: `None` frees nothing; `Some`, the elements' blocks,
then the buffer's. -/
theorem opt_run (hp : Placed code k) (hph : Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code kh)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf + 8 ≤ S) (V : Pre vF rt S σ (objsV a) bl m0)
    (hnone : fieldOf m0.dmem a 0 = 2 ^ 64 - 1 → bl = [])
    (hsome : fieldOf m0.dmem a 0 ≠ 2 ^ 64 - 1 → VOk m0 a bl) (hdi : reg m0 .rdi = a) :
    Eventually (step1 Host.exe) (Done vF rt S σ bl m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hk0 : Left σ bl [] m0 (⟨m0, 0⟩ : MachineState).data.dmem := Left.of_kept fun _ h ↦ h
  have hao : (a, 24) ∈ objsV a := List.mem_cons_self
  have hwf : (FE vF m0 m0 [(a, 24)] 0).WF :=
    wf1 ⟨V.frm_mapped hk0, V.frm_noWrap⟩ (V.area_obj hk0 hao within_self (by simp))
  have hm : Match (FE vF m0 m0 [(a, 24)] 0) eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(a, 24)]) (vF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hld : ∀ {f : Nat}, f < 3 →
      (FE vF m0 m0 [(a, 24)] 0).load 1 (8 * f) 8 = BitVec.ofNat 64 (fieldOf m0.dmem a f) :=
    fun _ ↦ by rw [load_rest (r := 0) rfl]; rfl
  -- `b0`: the pushes, `None` tested.
  refine df_then hdk (exec_at (R := fun st ↦ Match (FE vF m0 m0 [(a, 24)] 0) oq0.out st.data ∧
      PcOk (FE vF m0 m0 [(a, 24)] 0) oq0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) oq0.run hwf (fun _ h ↦ by rw [oq0_exit] at h; cases h) rfl hm
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have hcn : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval (FE vF m0 m0 [(a, 24)] 0) =
      decide (fieldOf m0.dmem a 0 = 2 ^ 64 - 1) := by
    simp only [SBool.eval, Sym.eval]
    rw [hld (f := 0) (by decide), eq_ones (fieldOf_lt _ _ _)]
  rw [oq0_exit] at hpc1
  simp only [PcOk, hcn] at hpc1
  by_cases hN : fieldOf m0.dmem a 0 = 2 ^ 64 - 1
  · -- `None`: the return.
    simp only [hN, decide_true, ↓reduceIte, hp.label label_5_at, o_label_5_eq] at hpc1
    obtain rfl := hnone hN
    have P := V.pushed hwf hm1 oq0_find oq0_written oq0_regs.1
    have T1 : Tail vF rt S σ [] m0 st1.data [] st1 :=
      ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩
    exact ret_done V P hdk T1 (rest := []) (b7_in_code.trans hp.1 (List.cons_ne_nil _ _))
      (oq7_exit ▸ oq7.run) (wf0 ⟨V.frm_mapped (T1.kept P), V.frm_noWrap⟩) (m_nV T1.rsp) oq7_facts.1
      oq7_facts.2.1 oq7_facts.2.2.1
      (vcover (fun r hr ↦ hm1.regs r _ (oq0_regs.2 r hr)) oq7_facts.2.2.2) hpc1
  have B := hsome hN
  simp only [hN, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
  -- `b1`: the capacity, the buffer and the length; the length tested.
  refine df_then hdk (exec_at (R := fun st ↦ Match (FE vF m0 m0 [(a, 24)] 0) oq1.out st.data ∧
      PcOk (FE vF m0 m0 [(a, 24)] 0) oq1.exit (Host.addrOf (k + b1Offset + b1.length)) st)
    (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) oq1.run hwf (fun _ h ↦ by rw [oq1_exit] at h; cases h)
    hpc1 hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have P := V.pushed hwf hm2 oq1_find oq1_written oq1_regs.1
  have T2 : Tail vF rt S σ bl m0 st2.data [] st2 :=
    ⟨P.rsp, hdf2.trans (hdf1.trans V.df), ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩
  obtain ⟨-, h15, hbx, h12, hr2⟩ := oq1_regs
  have e15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (fieldOf m0.dmem a 0) := by
    rw [hm2.regs _ _ h15]; exact hld (f := 0) (by decide)
  have ebx : st2.data.regs.get64 .rbx = bp m0.dmem a := by
    rw [hm2.regs _ _ hbx]; exact hld (f := 1) (by decide)
  have e12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (bn m0.dmem a) := by
    rw [hm2.regs _ _ h12]; exact hld (f := 2) (by decide)
  have e2 : ∀ r ∈ rest2, st2.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦ hm2.regs r _ (hr2 r hr)
  -- After the elements: the capacity tested, the buffer freed or the return.
  have fin : ∀ st, Tail vF rt S σ bl m0 st2.data (Dk m0.dmem (bp m0.dmem a) bl (bn m0.dmem a)) st →
      st.data.regs.get64 .r15 = BitVec.ofNat 64 (fieldOf m0.dmem a 0) →
      st.data.regs.get64 .rbx = bp m0.dmem a →
      (∀ r ∈ rest2, st.data.regs.get64 r = m0.regs.get64 r) →
      st.pc = Host.addrOf (k + b5Offset) → Eventually (step1 Host.exe) (Done vF rt S σ bl m0) st := by
    intro st T h15' hbx' hr' hpc
    have hkT := T.kept P
    refine T.test hdk (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) (oq5_exit ▸ oq5.run)
      (wf0 ⟨V.frm_mapped hkT, V.frm_noWrap⟩) (m_nV T.rsp) rfl oq5_facts.1 ⟨oq5_facts.2.1, rfl⟩ hpc
      fun st5 T5 hm5 _ hpc5 ↦ ?_
    have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval
        (FE vF m0 st.data [] 0) = decide (fieldOf m0.dmem a 0 = 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15))
        (BitVec.ofNat 64 0) = _
      rw [h15', and_self_eq0, toNat_field]
    have hk5 : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15, .r13, .rbp], st5.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr ↦ hm5.regs r _ (oq5_facts.2.2 r hr)
    have hr5 : ∀ r ∈ rest2, st5.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦
      (hk5 r (rest2_sub (by simp) (by simp) r hr)).trans (hr' r hr)
    rw [hc] at hpc5
    obtain ⟨hsplit, hlast⟩ := Dk_all B.addrs
    by_cases h0 : fieldOf m0.dmem a 0 = 0
    · simp only [h0, decide_true, ↓reduceIte, hp.label label_5_at, o_label_5_eq] at hpc5
      have hnil : bl.drop (pre m0.dmem (bp m0.dmem a) (bn m0.dmem a)).length = [] :=
        List.map_eq_nil_iff.mp (by rw [hlast]; simp [vecFree, h0])
      rw [hnil, List.append_nil] at hsplit
      rw [← hsplit] at T5
      exact ret_done V P hdk T5 (rest := []) (b7_in_code.trans hp.1 (List.cons_ne_nil _ _))
        (oq7_exit ▸ oq7.run) (wf0 ⟨V.frm_mapped (T5.kept P), V.frm_noWrap⟩) (m_nV T5.rsp) oq7_facts.1
        oq7_facts.2.1 oq7_facts.2.2.1 (vcover hr5 oq7_facts.2.2.2) hpc5
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b5_next] at hpc5
      have hlast' : (bl.drop (pre m0.dmem (bp m0.dmem a) (bn m0.dmem a)).length).map (·.1) =
          [bp m0.dmem a] := by rw [hlast]; simp [vecFree, h0]
      obtain ⟨b, hb, hb1⟩ := List.map_eq_singleton_iff.mp hlast'
      rw [hb] at hsplit
      have hk5' := T5.kept P
      exact free_done V P hdk (show Sf ≤ S by omega) hfree (b := b) hsplit.symm T5 (rest := [RHintDrop.got])
        (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) (oq6_exit ▸ oq6.run)
        (wf1 ⟨V.frm_mapped hk5', V.frm_noWrap⟩ (V.area_got hk5'))
        (m_gV T5.rsp fun _ hj ↦ RHintDrop.got_byteT V P T5 hj) oq6_facts.1 oq6_facts.2.1
        oq6_facts.2.2.2.1 (vcover hr5 oq6_facts.2.2.2.2) oq6_facts.2.2.1
        (by
          show st5.data.regs.get64 .rbx = b.1
          rw [hk5 .rbx List.mem_cons_self, hbx', hb1]) hpc5
  rw [oq1_exit] at hpc2
  have hc0 : (tz 16).eval (FE vF m0 m0 [(a, 24)] 0) = decide (bn m0.dmem a = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hld (f := 2) (by decide), and_self_eq0, toNat_field]
  simp only [PcOk, hc0] at hpc2
  by_cases hn0 : bn m0.dmem a = 0
  · simp only [hn0, decide_true, ↓reduceIte, hp.label label_4_at, o_label_4_eq] at hpc2
    exact fin st2 (by rw [hn0, Dk_zero]; exact T2) e15 ebx e2 hpc2
  simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b1_next] at hpc2
  -- `b2`: the cursor at the buffer.
  refine T2.write V P hdk (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) (oq2_exit ▸ oq2.run)
    (fun _ h ↦ by cases h) (wf0 ⟨V.frm_mapped (T2.kept P), V.frm_noWrap⟩) (m_nV T2.rsp) rfl rfl
    (fun w hw ↦ by rw [oq2_facts.1] at hw; cases hw) ⟨oq2_facts.2.1, rfl⟩ hpc2 fun st3 T3 hm3 _ hpc3 ↦ ?_
  simp only [PcOk] at hpc3
  rw [Nat.add_assoc, b2_next] at hpc3
  have hk3 : ∀ r ∈ [Reg64.rbx, .r12, .r15, .r13, .rbp], st3.data.regs.get64 r = st2.data.regs.get64 r :=
    fun r hr ↦ hm3.regs r _ (oq2_facts.2.2.2 r hr)
  have h14 : st3.data.regs.get64 .r14 = bp m0.dmem a := by
    rw [hm3.regs _ _ oq2_facts.2.2.1]; exact ebx
  have I : (oLoop k).At vF rt S σ bl m0 st2.data (fun r ↦ st3.data.regs.get64 r) (bp m0.dmem a)
      (bn m0.dmem a) (Dk m0.dmem (bp m0.dmem a) bl) 0 st3 :=
    { tail := by rw [Dk_zero]; exact T3
      cur := by show st3.data.regs.get64 .r14 = _; rw [h14]; simp [CLoop.w, oLoop]
      cnt := by show st3.data.regs.get64 .r12 = _; rw [hk3 .r12 (by simp), e12, Nat.sub_zero]
      keep := fun _ _ ↦ rfl
      lt := Nat.pos_of_ne_zero hn0 }
  refine elems V P B hph hdk hfree hSf (oLoop_ok hp) rfl rfl I hpc3 fun st' T' hks hpc' ↦ ?_
  have hkv : ∀ r ∈ [Reg64.r15, .rbx, .r13, .rbp], st'.data.regs.get64 r = st2.data.regs.get64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact (hks _ (by simp [oLoop])).trans (hk3 _ (by simp))
  refine fin st' T' ((hkv .r15 (by simp)).trans e15) ((hkv .rbx (by simp)).trans ebx)
    (fun r hr ↦ (hkv r (rest2_sub (by simp) (by simp) r hr)).trans (e2 r hr)) ?_
  rw [hpc']
  show Host.addrOf (k + b3Offset + b3.length + b4.length) = _
  rw [Nat.add_assoc k b3Offset, b3_next, Nat.add_assoc, b4_next]

/-- **`drop_glue::<Option<Vec<RHint>>>` meets `StartK.OptRHintVecDropSpec`**, placed at `k`, using
`drop_glue::<RHint>`'s code and `free`'s contract with `Sf ≤ S - 56` bytes of stack. -/
theorem optRHintVecDrop_spec (hp : Placed code k)
    (hph : Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code kh) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 56 ≤ S) : StartK.OptRHintVecDropSpec rt S := by
  intro σ bl m0 ⟨hok, hjt, hap, hpre⟩
  have eS : S - (vF.P + 8) + vF.P + 8 = S := by show S - (40 + 8) + 40 + 8 = S; omega
  have V := RHintDrop.pre_of (F := vF) ⟨by decide, by decide⟩ (by show 40 + 8 ≤ S; omega) hap hpre
  rw [hp.label entry_at, o_entry_eq]
  have hmap := hpre.2.2.2.2.1
  refine Eventually.bind (opt_run hp hph hdk hfree (by show Sf + 8 ≤ S - (40 + 8); omega) V
    (fun hN ↦ List.map_eq_nil_iff.mp (by rw [hmap]; simp [optRHintVecFree, hN]))
    (fun hN ↦ ⟨by rw [hmap]; simp only [optRHintVecFree, hN, ↓reduceIte]; rfl, (hok hN).1, (hok hN).2,
      fun r hr ↦ hpre.2.2.2.2.2.2.2.2 r (by simp only [optRHintVecReads, hN, ↓reduceIte]; exact hr),
      fun b hb ↦ (hpre.2.2.2.2.2.2.1 b hb).2, hjt⟩) rfl)
    fun st hd ↦ .done _ ?_
  obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
  exact ⟨hpc, hrsp, by rw [← eS]; exact hpost, hd.hole⟩

end

end

#guard_axioms optRHintVecDrop_spec

end ProverX64V3Clmul.Shim.Start.RHintVecDrop
