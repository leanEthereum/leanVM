module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Inv

/-!
# `spec_extend`: into the loop and across its leaves

The loop's cuts have four regions: the frame, the `Vec`, the source form `i` at `start + 24 i` (ghost 30, by the
alias `start + 24 i`) and its slot at `ptr + 24 (l + i)` (ghost 35, by the alias `ptr + 24 l + 24 i`;
`loop_bases`). A leaf to `head` makes the last two new (`fresh_head`): the source form the function's to read,
the slot in the buffer, both apart from the frame, the `Vec` and each other; `to_head` is the edge rule with them.
A leaf of the loop writes the frame or the slot (`loop_lim`), which keeps the heap (`heap_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

theorem srcAt_eq : srcAt = .bin .add .W64 (.var 4) (.var 31) := rfl

theorem dstAt_eq : dstAt = .bin .add .W64 (.var 32) (.var 31) := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {Ou : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}

omit [Host] in
theorem loop_regions {pc ret : Nat} {w : List Write} (g : Nat → BitVec 64) :
    (loopCut pc ret w).regions g = [(g 17, 104), (g 5, 24), (g 30, 24), (g 35, 24)] := rfl

/-- **The loop's bases**: the source form at `start + 24 i`, the slot at `ptr + 24 l + 24 i`. -/
theorem loop_bases {pc ret : Nat} {w : List Write}
    (hA : At2 k m0 96 Ou Hh (loopCut pc ret w) P g st (rtRel (σX σ0 b).own)) :
    g 30 = g 4 + g 31 ∧ g 35 = g 32 + g 31 := by
  have h2 := hA.m.aliases srcAt 2 0 rfl
  have h3 := hA.m.aliases dstAt 3 0 rfl
  rw [Env.base_eq (b := g 30) (n := 24) rfl] at h2
  rw [Env.base_eq (b := g 35) (n := 24) rfl] at h3
  simp only [srcAt_eq, dstAt_eq, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.ofInt_ofNat, BitVec.add_zero] at h2 h3
  exact ⟨h2.symm, h3.symm⟩

/-- **The source form `i` and its slot are new regions** of a loop cut: the form the function's to read, the slot
`l + i < cap` of the buffer, apart from the frame, the `Vec` and each other. -/
theorem fresh_head (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    {d : MachineData} (hk : KeptRel (rtRel (σX σ0 b).own) m0.dmem d.dmem) {g' : Nat → BitVec 64} {pc ret : Nat}
    {w : List Write}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 96) (h5 : g' 5 = reg m0 .rdi) {i : Nat} (hi : i < fs.length)
    (h30 : g' 30 = off (reg m0 .rsi) (24 * i)) {b' : Buf} (h35 : g' 35 = b'.ptr + BitVec.ofNat 64 (24 * (l + i)))
    (hli : l + i < b'.cap) {σ : RtState} {ts' : List (Option Node)}
    (hnb : ∀ x ∈ b'.block 24 ++ ts'.flatMap formBlocks, NewBlk (σX σ0 b) m0 σ d x.1 x.2) :
    Fresh2 m0 d (Out 96 [] (σX σ0 b) S m0) (loopCut pc ret w) g' 2 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hne : fs ≠ [] := by rintro rfl; simp at hi
  obtain ⟨hnwS, -, -, -⟩ := pre_rs h (r := (reg m0 .rsi, 24 * fs.length)) (by simp [rsP, hne])
  have hvs := pre_vec_src h hne
  obtain ⟨hnwV, -, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  -- the source form: the function's to read
  have hsrc : ∀ j < 24, Mine [] (σX σ0 b) S m0 (off (reg m0 .rsi) (24 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [off, addr_add]
    exact src_mine h (by omega)
  have hnw2 : NoWrap (off (reg m0 .rsi) (24 * i)) 24 := NoWrap.shift hnwS (by omega) (by decide)
  have hnwF : NoWrap (rspOf m0 - BitVec.ofNat 64 96) 104 := by
    unfold NoWrap; rw [rsp_sub (by omega)]; omega
  -- the slot: of the buffer
  have hslot : ∀ j < 24, ((σX σ0 b).own (b'.ptr + BitVec.ofNat 64 (24 * (l + i)) + BitVec.ofNat 64 j) ∨
      Unm m0 (b'.ptr + BitVec.ofNat 64 (24 * (l + i)) + BitVec.ofNat 64 j)) ∧
      (d.dmem.get? (b'.ptr + BitVec.ofNat 64 (24 * (l + i)) + BitVec.ofNat 64 j)).isSome := fun j hj => by
    rw [addr_add]
    have := buf_byte hnb (o := 24 * (l + i) + j) (by omega)
    exact ⟨this.1, this.2.2.1⟩
  have hnw3 : NoWrap (b'.ptr + BitVec.ofNat 64 (24 * (l + i))) 24 :=
    NoWrap.shift (buf_byte hnb (o := 0) (by omega)).2.2.2 (by omega) (by decide)
  have hfr : ∀ j < 104, (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 j)).isSome ∧
      ¬(σX σ0 b).own (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 j) := fun j hj =>
    let hf := frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (by omega)).2
    ⟨hf.1, hf.2.1⟩
  have hvec : ∀ j < 24, (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j)).isSome ∧
      ¬(σX σ0 b).own (reg m0 .rdi + BitVec.ofNat 64 j) := fun j hj => ⟨(vec_mine h hj).1, (vec_mine h hj).2.1⟩
  have a30 : Apart (off (reg m0 .rsi) (24 * i)) 24 (rspOf m0 - BitVec.ofNat 64 96) 104 :=
    apart_of_sep (Q := fun a => ¬scratchRet m0 S a) (by decide) (by decide) (fun j hj => (hsrc j hj).2.2.1)
      fun j hj hq => hq (frame_stack hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (by omega)).2)
  have a31 : Apart (off (reg m0 .rsi) (24 * i)) 24 (reg m0 .rdi) 24 := by
    have hnwS' : (reg m0 .rsi).toNat + 24 * fs.length ≤ 2 ^ 64 := hnwS
    have e : (off (reg m0 .rsi) (24 * i)).toNat = (reg m0 .rsi).toNat + 24 * i :=
      toNat_add_ofNat _ _ (by omega)
    unfold Apart at hvs ⊢
    rw [e]
    omega
  have a32 : Apart (b'.ptr + BitVec.ofNat 64 (24 * (l + i))) 24 (off (reg m0 .rsi) (24 * i)) 24 :=
    apart_of_new (by decide) (fun j hj => (hslot j hj).1) (by decide) fun j hj => ⟨(hsrc j hj).1, (hsrc j hj).2.1⟩
  have a30' : Apart (b'.ptr + BitVec.ofNat 64 (24 * (l + i))) 24 (rspOf m0 - BitVec.ofNat 64 96) 104 :=
    apart_of_new (by decide) (fun j hj => (hslot j hj).1) (by decide) hfr
  have a31' : Apart (b'.ptr + BitVec.ofNat 64 (24 * (l + i))) 24 (reg m0 .rdi) 24 :=
    apart_of_new (by decide) (fun j hj => (hslot j hj).1) (by decide) hvec
  have sym : ∀ {x y : BitVec 64} {n m : Nat}, Apart x n y m → Apart y m x n := fun h => Or.symm h
  intro r hr bb n hb
  rw [loop_regions] at hb
  match r, hr, hb with
  | 2, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h30]
    refine ⟨fun j hj => hk.getRt (hsrc j hj).2.1 (hsrc j hj).1, hnw2, fun r2 b2 n2 hne hb2 _ => ?_, fun _ j hj =>
        (hsrc j hj).not_out hC,
      fun hb => absurd hb (by simp [loopCut])⟩
    rw [loop_regions] at hb2
    match r2, hb2 with
    | 0, hb2 => cases hb2; rw [h17]; exact a30
    | 1, hb2 => cases hb2; rw [h5]; exact a31
    | 2, _ => exact absurd rfl hne
    | 3, hb2 => cases hb2; rw [h35]; exact sym a32
  | 3, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h35]
    refine ⟨fun j hj => (hslot j hj).2, hnw3, fun r2 b2 n2 hne hb2 _ => ?_, fun hb => absurd hb (by simp [loopCut]),
      fun _ j hj => ?_⟩
    · rw [loop_regions] at hb2
      match r2, hb2 with
      | 0, hb2 => cases hb2; rw [h17]; exact a30'
      | 1, hb2 => cases hb2; rw [h5]; exact a31'
      | 2, hb2 => cases hb2; rw [h30]; exact a32
      | 3, _ => exact absurd rfl hne
    · rcases (hslot j hj).1 with ho | hu
      · exact .inl (.inl ho)
      · exact .inr (Option.isNone_iff_eq_none.mp hu)

/-- **A leaf to `head`** before form `i`, under `σ` (the low ghosts kept; 30 and 35 `start` and the slots' start
plus RBX's new value): the source form and its slot new. -/
theorem to_head (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {A : Cut2}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) A P g st (rtRel (σX σ0 b).own)) {Sy : SState}
        {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + head.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A head 2 Sy lim = true)
    (h4 : sv σ 4 = .var 4) (h5 : sv σ 5 = .var 5) (h17 : sv σ 17 = .var 17) {e31 e32 : Sym}
    (h30 : sv σ 30 = .bin .add .W64 (.var 4) e31) (h31 : sv σ 31 = e31)
    (h35 : sv σ 35 = .bin .add .W64 e32 e31) (h32 : sv σ 32 = e32)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ Hp (σX σ0 b) m0 g a →
      InLim (head.envAt k (gOf σ (A.envAt k g st.data)) st'.data) head.dirty a ∨
        Hp (σX σ0 b) m0 (gOf σ (A.envAt k g st.data)) a)
    {i : Nat} (hP : LoopP rt σ0 b l fs m0 i (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 i)
      (gOf σ (A.envAt k g st.data)) st' (rtRel (σX σ0 b).own) := by
  have e4 : gOf σ (A.envAt k g st.data) 4 = reg m0 .rsi := by
    simp only [gOf, h4, Sym.eval]; exact hA.fixed.regs .rsi
  have e5 : gOf σ (A.envAt k g st.data) 5 = reg m0 .rdi := by
    simp only [gOf, h5, Sym.eval]; exact hA.fixed.regs .rdi
  have e17 : gOf σ (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 96 := by
    simp only [gOf, h17, Sym.eval]; exact base17 hA
  have e30 : gOf σ (A.envAt k g st.data) 30 =
      gOf σ (A.envAt k g st.data) 4 + gOf σ (A.envAt k g st.data) 31 := by
    simp only [gOf, h30, h4, h31, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  have e35 : gOf σ (A.envAt k g st.data) 35 =
      gOf σ (A.envAt k g st.data) 32 + gOf σ (A.envAt k g st.data) 31 := by
    simp only [gOf, h35, h32, h31, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  obtain ⟨-, hi, h31', -, -, b', ts', h32', ⟨σ', -, -, hcap, -, -, -, hnb, -, -⟩, -⟩ := id hP
  refine hA.next hm hpc hok (fresh_head h hC (hA.kept.trans (hm.kept_ro hA.wf)) e17 e5 hi
    (by rw [e30, e4, h31']) (by rw [e35, h32', h31', off, addr_add, Nat.mul_add]) (by omega) hnb)
    (fun q hq => ?_) (fun q hq => by cases hq) hcov hP
  simp only [head, loopCut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [Env.base_eq (b := gOf σ (A.envAt k g st.data) 30) (n := 24) rfl, e30]
    simp only [srcAt_eq, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
      BitVec.add_zero]
    show gOf σ (A.envAt k g st.data) 4 + gOf σ (A.envAt k g st.data) 31 = _
    rw [e4]
  · rw [Env.base_eq (b := gOf σ (A.envAt k g st.data) 35) (n := 24) rfl, e35]
    simp only [dstAt_eq, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
      BitVec.add_zero]
    rfl

/-- **A leaf of the loop keeps the heap**: it writes the frame (region 0) or the slot (region 3) after the clones
`fs'` (their trees `ts1` among the heap's); the heap's trees keep their bytes. -/
theorem heap_leaf (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {A : Cut2}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) A P g st (rtRel (σX σ0 b).own)) {Sy : SState}
        {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true)
    (hl : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 104)) || (q.1 == 3 && decide (q.2.2 ≤ 24))) = true)
    (h0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104))
    {b' : Buf} {ts' : List (Option Node)} {fs' : List FormRs}
    (h3 : ∀ bb n, (A.envAt k g st.data).regions[3]? = some (bb, n) →
      bb = b'.ptr + BitVec.ofNat 64 (24 * (l + fs'.length)) ∧ n = 24 ∧ l + fs'.length < b'.cap)
    (hH : Heap rt σ0 b l fs m0 b' ts' st.data) {ts1 : List (Option Node)}
    (hsl : FormSliceAt st.data.dmem (off b'.ptr (24 * l)) fs' ts1)
    (hsub : ∀ x ∈ ts1.flatMap formBlocks, x ∈ ts'.flatMap formBlocks) (hle : l + fs'.length ≤ b'.cap) :
    Heap rt σ0 b l fs m0 b' ts' st'.data ∧ FormSliceAt st'.data.dmem (off b'.ptr (24 * l)) fs' ts1 ∧
      Agree st.data.dmem st'.data.dmem (ts'.flatMap formBlocks) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨σ, hrt, -, -, hsz, -, hsw, hnb, -, -⟩ := id hH
  obtain ⟨hnwV, -, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
  have hnwV' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
  -- a byte of the `Vec`: the function's
  have hvec : ∀ a, InRange (reg m0 .rdi) 24 a → Mine [] (σX σ0 b) S m0 a := fun a ha => by
    rw [inRange_iff hnwV'] at ha
    obtain ⟨j, hj, rfl⟩ := addr_of_range ha.1 ha.2
    exact vec_mine h hj
  -- a written byte: on the frame or the slot
  have hcase : ∀ a, InLim (A.envAt k g st.data) lim a →
      (scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬(σX σ0 b).own a ∧
        ∀ lb ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr lb + BitVec.ofNat 64 t) ∨
      ∃ j < 24, l + fs'.length < b'.cap ∧ a = b'.ptr + BitVec.ofNat 64 (24 * (l + fs'.length) + j) := by
    intro a ⟨q, hq, bb, sz, hb, h1, h2⟩
    have hq' := List.all_eq_true.mp hl q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    rcases hq' with ⟨hq0, hq2⟩ | ⟨hq3, hq2⟩
    · rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hlo] at h1 h2
      obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 96) (a := a) (n := 104)
        (by rw [hlo]; omega) (by rw [hlo]; omega)
      have hf := frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC hj).2
      exact .inl ⟨frame_stack hC (frame_in hC (j := j) (by omega)).1 (frame_in hC hj).2, hf.1, hf.2.1,
        fun lb hl t ht => frame_not_got hC hj hl ht⟩
    · rw [hq3] at hb
      obtain ⟨rfl, rfl, hlt⟩ := h3 _ _ hb
      have hnw := (buf_byte hnb (o := 0) (by omega)).2.2.2
      unfold NoWrap at hnw
      have e := toNat_add_ofNat b'.ptr (24 * (l + fs'.length)) (by omega)
      rw [e] at h1 h2
      obtain ⟨j, hj, rfl⟩ := addr_of_range (b := b'.ptr + BitVec.ofNat 64 (24 * (l + fs'.length))) (a := a) (n := 24)
        (by rw [e]; omega) (by rw [e]; omega)
      exact .inr ⟨j, by omega, hlt, addr_add _ _ _⟩
  refine heap_frame hH hsl hsub hle (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (holeKept_of_match hm hA.wf rfl) (fun a ha => ?_) fun lb hl t ht ha => ?_
  · rcases hcase a ha with ⟨hsr, hmap, hno, -⟩ | ⟨j, hj, hlt, rfl⟩
    · exact ⟨fun hv => (hvec a hv).2.2.1 hsr, .inl ⟨hmap, hno⟩⟩
    · refine ⟨fun hv => not_mine_of_new (buf_byte hnb (o := 24 * (l + fs'.length) + j) (by omega)).1
        ⟨(hvec _ hv).1, (hvec _ hv).2.1⟩, .inr ⟨j, hj, hlt, rfl⟩⟩
  · rcases hcase _ ha with ⟨-, -, -, hng⟩ | ⟨j, hj, hlt, he⟩
    · exact hng lb hl t ht rfl
    · have hbm := buf_block_mem (b := b') (by omega)
      obtain ⟨_, -, hsw2⟩ := hsw
      have hlive : (b'.ptr, 24 * b'.cap) ∈ σ.live :=
        hsw2.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hbm))
      exact blk_not_got (hrt.1.2.2.2.1 _ hlive) (by omega) (j := 24 * (l + fs'.length) + j) (by omega) hl ht he.symm

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
