module

public import X86.Pilot.Prove2XiA

/-!
# `StableProver::prove`'s `XiOk`: `powers` (541 to 545), and the step

From `Mid541`: walk `w541` and `powers(xi, 5)` into frame 288, to cut 545. The transcript's rest after the grind (zero
bits, `grindBits` of 4) and `xi` (`Mid541.run`) is `restXi`; the objects and the `Stats`' words are kept, the change
writing only `W545` (the stack below the body's RSP, frames 88 and 288, the prover state's first 232 bytes, the fresh
block, the registry). `xiOk`: `XiOk` from `Calls`, for at least 656 bytes of the callees' stack.
-/

namespace X86.Pilot.Prove2XiB

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.Prove2Model X86.Pilot.Prove2Defs X86.Pilot.Prove2Cuts X86.Pilot.Prove2Kit X86.Pilot.Prove2BodyKit
  X86.Pilot.Prove2Calls X86.Pilot.Prove2XiA X86.Code.F.Prove_2
open X86.Pilot.StackOpenModel hiding Callees
open X86.Pilot.StackOpenDefs (at' psOf PSOk vecE esAt eAt)
open X86.Pilot.Prove2Spec (ContR.bind)

@[expose] public section

/-- The grind before `xi` is of zero bits. -/
theorem grindXi : grindBits (xiBase + 3 - 1) = 0 := by decide

section
variable [XHost] [AllocModel]

/-- What `XiOk` writes, from the cut-518 memory `d0`: `W541`, frame 288 (`powers`' `out`), bytes not data memory in
`d0`, the registry. -/
def W545 (K : Nat) (m : MachineData) (d0 : DataMem) (q : BitVec 64) : Prop :=
  W541 K m q ∨ ((B m).toNat + 288 ≤ q.toNat ∧ q.toNat < (B m).toNat + 312) ∨ d0.get? q = none ∨
    InRange base size q

theorem xiB {C : Callees} {Rp : Rep C} {K k : Nat} (hp : Placed code k) (hK : 656 ≤ K) (hc : Calls)
    {m : MachineData} (hpre : Pre C Rp K m) {e : C.Ex} {cm : C.Cm} {bu : C.Bu} {st0 st : MachineState}
    (h : At518 C Rp K k m e cm bu st0) (hM : Mid541 K k m st0 st) :
    Eventually stepX (fun st' => ∃ xi, At545 C Rp K k m e cm bu xi st') st := by
  have hK16 : 16 ≤ K := by omega
  have bd := h.bd
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre hK16
  obtain ⟨bL, bH⟩ := bLo hpre hK16
  have eG : (G m).toNat = (B m).toNat - 16 := by omega
  have eB : B m = G m + BitVec.ofNat 64 16 := by
    have := aG hpre hK16 0
    simp only [at', add_ofNat_zero] at this
    exact this
  have hk0 : Kept m.dmem st0.data.dmem := bd.cf.kept
  have hk6 : Kept m.dmem st.data.dmem := hM.cf.kept
  have hreg := stk_reg hpre hK16
  -- `w541`: the call to `powers`
  let E := Env.ofMachine st.data [(G m, 2464)] (fun _ => 0) (Host.addrOf (k + 545)).toBitVec
  have hwf : E.WF := envB_wf hpre hK16 hk6 _
  have hm : Match E Prove2WalksE.S541 st.data := envB_match hpre hK16 hM.rsp hM.rbx _
  ok_split Prove2WalksE.w541_ok0 with kp bx cx si di sp ra ww rg
  refine walk_then hp Prove2WalksE.w541 hwf (by walk_ret) hM.pc hm ⟨fun st7 ⟨hm7, _, hpc7⟩ => ?_, trivial⟩
  have hk67 : Kept st.data.dmem st7.data.dmem := hm7.kept hwf
  have hf7 : SameOutside st.data.dmem st7.data.dmem (W539 K m) :=
    (hm7.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      change some (G m, 2464) = some (b, sz) at hb
      cases hb
      dsimp only at h1 h2
      exact .inl ⟨by omega, by omega⟩
  have hsp7 : rspOf st7.data = G m + BitVec.ofNat 64 8 := (reg_of hm7 sp).trans (eval_ptr rfl 8)
  have hbx7 : st7.data.regs.get64 .rbx = at' (B m) 1536 := (reg_of hm7 bx).trans ((eval_ptr rfl 1552).trans
    (aG hpre hK16 1536).symm)
  have hout : FieldPowers.outOf st7.data = at' (B m) 288 := (reg_of hm7 di).trans ((eval_ptr rfl 304).trans
    (aG hpre hK16 288).symm)
  have hn : FieldPowers.nOf st7.data = 5 := by
    unfold FieldPowers.nOf
    rw [show reg st7.data .rcx = st.data.regs.get64 .r15 from (reg_of hm7 cx)]
    rw [show st.data.regs.get64 .r15 = BitVec.ofNat 64 5 from hM.r15]
    rfl
  have hx : FieldPowers.xOf st7.data = pair (reg st.data .rdx) (reg st.data .rax) := by
    unfold FieldPowers.xOf
    rw [show reg st7.data .rdx = st.data.regs.get64 .rdx from reg_all hm7 kp (by simp),
      show reg st7.data .rsi = st.data.regs.get64 .rax from reg_of hm7 si]
  have hW9 : ∀ q, W539 K m q → q.toNat < (B m).toNat + 2392 := fun q hq => by rcases hq with hq | hq <;> omega
  have hcf7 : CallFrame m (B m) (svWs m) st7.data := hM.cf.keep hf7 (sv_out hpre hK16 hW9) hm7.df hk67
  -- `powers`' precondition
  have eO : (at' (B m) 288).toNat = (B m).toNat + 288 := toNat_add_ofNat _ _ (by omega)
  have e7 : (rspOf st7.data).toNat = (B m).toNat - 8 := by rw [hsp7, gNat hpre hK16 (by decide)]; omega
  have eW : (W 96 st7.data).toNat = (B m).toNat - 8 - (stack + 96) := by
    unfold W
    rw [toNat_below (by omega), e7]
  obtain ⟨wM, wN, wG⟩ := stkPart hpre hK16 (hk6.trans hk67) (b := W 96 st7.data) (n := stack + 96 + 8) (by omega)
    (by omega)
  obtain ⟨oM, oN, oG⟩ := stkPart hpre hK16 (hk6.trans hk67) (b := at' (B m) 288) (n := 24) (by omega) (by omega)
  obtain ⟨tM0, tV⟩ := ImageFacts.fieldMul_table hpre.img
  have hP : FieldPowers.Pre st7.data := by
    refine ⟨⟨by omega, wM, wN, wG, hcf7.df.trans hpre.stk.df⟩, by rw [hn]; decide, ?_, ?_, ?_, ?_,
      tM0.of_kept (hk6.trans hk67), hpre.gT.1, hpre.gAl, tbl_apart hpre hK16 hpre.gT (by omega) (by omega), ?_,
      hpre.gT.2.2.1⟩
    · rw [hout]; exact oM
    · rw [hout]; exact oN
    · rw [hout]; unfold Apart; rw [eO, eW]; omega
    · rw [hout]; exact oG
    · rw [hout]; exact tbl_apart hpre hK16 hpre.gT (by omega) (by omega)
  -- the call
  have hn0 : FieldPowers.nOf st7.data ≠ 0 := by rw [hn]; decide
  let X78 : BitVec 64 → Prop := fun q => InRange (at' (B m) 288) 24 q ∨ st7.data.dmem.get? q = none ∨
    InRange base size q ∨ InRange (W 96 st7.data) (stack + 96) q
  have hQ : ∀ d', FieldPowers.Post st7.data d' → SameOutside st7.data.dmem d'.dmem X78 ∧ Saved st7.data d' :=
    fun d' hq => by
      obtain ⟨-, -, -, hnz, hfr, hsv⟩ := hq
      have hF := (hnz hn0).2.2.1
      refine ⟨hfr.mono fun q hq => ?_, hsv⟩
      rw [hout] at hq
      rcases hq with hq | hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl (fresh_none hF hq))
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
  have hX78 : ∀ q, X78 q → ((B m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (B m).toNat) ∨
      ((B m).toNat + 288 ≤ q.toNat ∧ q.toNat < (B m).toNat + 312) ∨ st7.data.dmem.get? q = none ∨
      InRange base size q := fun q hq => by
    rcases hq with hq | hq | hq | hq
    · rw [inRange_iff (by omega), eO] at hq
      exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · rw [inRange_iff (by omega), eW] at hq
      exact .inl ⟨by omega, by omega⟩
  refine CallFrame.step hcf7 hpc7 hc.pow hP hQ (sv_out2 hpre hK16 (hk6.trans hk67) fun q hq => by
      rcases hX78 q hq with h | h | h | h
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inr (.inl h)
      · exact .inr (.inr h))
    fun st8 hpc8 hsp8 hq8 hcf8 hcs8 => .done _ ⟨pair (reg st.data .rdx) (reg st.data .rax), ?_⟩
  have hf8 : SameOutside st7.data.dmem st8.data.dmem X78 := (hQ _ hq8).1
  obtain ⟨hc8, hl8, -, hnz8, -, hsv8⟩ := hq8
  obtain ⟨hb0, -, hF, hpw, hA⟩ := hnz8 hn0
  rw [hn] at hF hpw hA
  have hk78 : Kept st7.data.dmem st8.data.dmem := hsv8.2.1
  have hk07 : Kept st0.data.dmem st7.data.dmem := hM.kp.trans hk67
  have hk08 : Kept st0.data.dmem st8.data.dmem := hk07.trans hk78
  have hk68 : Kept st.data.dmem st8.data.dmem := hk67.trans hk78
  -- the change as numbers
  have hf08 : SameOutside st0.data.dmem st8.data.dmem (W545 K m st0.data.dmem) :=
    ((hM.fr.trans hf7).trans hf8).mono fun q hq => by
      rcases hq with (hq | hq) | hq
      · exact .inl hq
      · exact .inl (.inl hq)
      · rcases hX78 q hq with h | h | h | h
        · exact .inl (.inl (.inl h))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl (none_back hk07 h)))
        · exact .inr (.inr (.inr h))
  have hf68 : SameOutside st.data.dmem st8.data.dmem fun q => W539 K m q ∨ X78 q := hf7.trans hf8
  have hlv7 : ∀ q, live st7.data.dmem q = live st.data.dmem q :=
    live_eq hf7 fun i hi hx => hreg i hi ((inS hpre hK16).mpr (by rcases hx with hx | hx <;> omega))
  have hl78 : ∀ q, (st7.data.dmem.get? q).isSome → live st8.data.dmem q = live st7.data.dmem q := fun q hq =>
    hA.2 q fun he => by
      have h0 := fresh_none hF (q := FieldPowers.blk st7.data st8.data)
        (by unfold InRange; rw [BitVec.sub_self]; decide)
      rw [he, h0] at hq
      exact absurd hq (by decide)
  have hl68 : ∀ q, (st.data.dmem.get? q).isSome → live st8.data.dmem q = live st.data.dmem q := fun q hq =>
    (hl78 q (hk67 q hq)).trans (hlv7 q)
  have hl08 : ∀ q, (st0.data.dmem.get? q).isSome → live st8.data.dmem q = live st0.data.dmem q := fun q hq =>
    (hl68 q (hM.kp q hq)).trans (hM.lv q)
  -- frame words
  have hfw : ∀ o, o + 8 ≤ 2448 → (o + 8 ≤ 88 ∨ 96 ≤ o) → (o + 8 ≤ 288 ∨ 312 ≤ o) → (o + 8 ≤ 1536 ∨ 1768 ≤ o) →
      word st8.data.dmem (at' (B m) o) = word st0.data.dmem (at' (B m) o) := fun o h1 h2 h3 h4 =>
    hf08.word fun i hi hw => by
      have e : (at' (B m) o + BitVec.ofNat 64 i).toNat = (B m).toNat + o + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      obtain ⟨hd, hr⟩ := stk_byte hpre hK16 hk0 (q := at' (B m) o + BitVec.ofNat 64 i) (by omega) (by omega)
      rcases hw with ((hw | hw) | hw) | hw | hw | hw
      · omega
      · omega
      · omega
      · omega
      · rw [hw] at hd; exact absurd hd (by decide)
      · exact hr hw
  -- the objects
  have hobj : ∀ o n, o + n ≤ 2448 → 0 < n → (o + n ≤ 88 ∨ 96 ≤ o) → (o + n ≤ 288 ∨ 312 ≤ o) →
      (o + n ≤ 1536 ∨ 1768 ≤ o) → ∀ q, W545 K m st0.data.dmem q → st0.data.dmem.get? q = none ∨
        InRange base size q ∨ (InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (at' (B m) o) n q) :=
    fun o n h1 h2 h3 h4 h5 q hq => by
      rcases hq with ((hq | hq) | hq) | hq | hq | hq
      · exact .inr (.inr ⟨(inS hpre hK16).mpr ⟨by omega, by omega⟩, fun hh => by
          rw [inF hpre hK16 h1 h2] at hh; omega⟩)
      · exact .inr (.inr ⟨(inS hpre hK16).mpr ⟨by omega, by omega⟩, fun hh => by
          rw [inF hpre hK16 h1 h2] at hh; omega⟩)
      · exact .inr (.inr ⟨(inS hpre hK16).mpr ⟨by omega, by omega⟩, fun hh => by
          rw [inF hpre hK16 h1 h2] at hh; omega⟩)
      · exact .inr (.inr ⟨(inS hpre hK16).mpr ⟨by omega, by omega⟩, fun hh => by
          rw [inF hpre hK16 h1 h2] at hh; omega⟩)
      · exact .inl hq
      · exact .inr (.inl hq)
  -- the prover state
  have hdr : ∀ q, InRange (at' (at' (B m) 1536) 232) 48 q ↔ (B m).toNat + 1768 ≤ q.toNat ∧
      q.toNat < (B m).toNat + 1816 := fun q => by
    rw [ConstraintsProvePs.at_at', inF hpre hK16 (by decide) (by decide)]
  have hp1 : ∀ q, InRange (at' (B m) 1536) 232 q → ¬InRange (at' (at' (B m) 1536) 232) 48 q := fun q h1 h2 => by
    rw [inF hpre hK16 (by decide) (by decide)] at h1
    rw [hdr] at h2
    omega
  have hp2 : ∀ q, InRange (at' (B m) 1536) 232 q → InRange (Stack K m).1 (Stack K m).2 q := fun q h1 => by
    rw [inF hpre hK16 (by decide) (by decide)] at h1
    rw [inS hpre hK16]
    omega
  have hX68 : ∀ q, (W539 K m q ∨ X78 q) → st.data.dmem.get? q = none ∨ InRange base size q ∨
      ((B m).toNat - (stack + K) ≤ q.toNat ∧ q.toNat < (B m).toNat) ∨ ((B m).toNat + 88 ≤ q.toNat ∧
        q.toNat < (B m).toNat + 96) ∨ ((B m).toNat + 288 ≤ q.toNat ∧ q.toNat < (B m).toNat + 312) := fun q hq => by
    rcases hq with (hq | hq) | hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · rcases hX78 q hq with h | h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
      · exact .inl (none_back hk67 h)
      · exact .inr (.inl h)
  obtain ⟨heap8, s8, k8⟩ := psHeap_keep hM.heap hf68 (fun q hq => by
    rcases hX68 q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr (.inr ⟨(inS hpre hK16).mpr (by omega), fun hh => ?_⟩))
      rw [hdr] at hh
      omega) hp1 hp2 hk68
  have hps8 : psOf st8.data.dmem (at' (B m) 1536) = psOf st.data.dmem (at' (B m) 1536) :=
    StackOpenHead.psOf_eq (fun q hq => hf68 q fun hx => by
      rw [inF hpre hK16 (by decide) (by decide)] at hq
      obtain ⟨hd, hr⟩ := stk_byte hpre hK16 hk6 (q := q) (by omega) (by omega)
      rcases hX68 q hx with h | h | h | h | h
      · rw [h] at hd; exact absurd hd (by decide)
      · exact hr h
      · omega
      · omega
      · omega) s8 k8
  have hok8 : PSOk st8.data.dmem (at' (B m) 1536) := StackOpenHead.psOk_keep2 hM.ok (fun q hq => hf68 q fun hx => by
    rw [hdr] at hq
    obtain ⟨hd, hr⟩ := stk_byte hpre hK16 hk6 (q := q) (by omega) (by omega)
    rcases hX68 q hx with h | h | h | h | h
    · rw [h] at hd; exact absurd hd (by decide)
    · exact hr h
    · omega
    · omega
    · omega) hk68 hl68
  -- the transcript
  have hrb : restBus C cm (wOf C Rp m e) bu (stOf C m e) = (Mv.grindE 0).bind fun _ =>
      Mv.sampleE.bind fun xi => restXi C cm (wOf C Rp m e) bu xi (stOf C m e) := by
    simp only [restBus, grindXi]
    rfl
  have c1 := ContR.bind (Prove2Spec.ContR.congr h.tr.1 hrb) (.grind0 .ret)
  have c2 := ContR.bind c1 hM.run
  rw [← hps8] at c2
  -- the powers
  have hcap : capAt st8.data.dmem (at' (B m) 288) = 5 := by
    unfold capAt
    rw [← hout, hc8]
    exact hn
  have hlen : lenAt st8.data.dmem (at' (B m) 288) = 5 := by
    unfold lenAt
    rw [← hout, hl8]
    exact hn
  have hptr : ptrAt st8.data.dmem (at' (B m) 288) = FieldPowers.blk st7.data st8.data := by
    unfold ptrAt FieldPowers.blk
    rw [hout]
  have hg : FieldPowers.gOf st7.data = gS := by
    have hk := tbl_keep hpre hK16 hpre.gT tM0 (bd.fr.trans (hM.fr.trans hf7)) fun q hq => by
      rcases hq with ((hq | hq) | hq) | (hq | hq) <;> omega
    unfold FieldPowers.gOf
    rw [word128_congr fun i hi => hk i hi, tV]
    rfl
  have hV : VecAt st8.data.dmem (at' (B m) 288) 16 := by
    refine ⟨by rw [hcap, hlen]; exact Nat.le_refl _, by rw [hcap]; decide, fun _ => ?_⟩
    rw [hcap, hptr]
    refine ⟨hb0, hA.1, hF.2.2.1, hF.1, hF.2.2.2, apart_of_out hF.1 (by decide) (by decide) fun i hi hin => ?_⟩
    have := oM i hi
    rw [fresh_none hF hin] at this
    exact absurd this (by decide)
  have hvE : vecE st8.data.dmem (at' (B m) 288) = powersE (pair (reg st.data .rdx) (reg st.data .rax))
      (xiBase + 3) := by
    unfold vecE esAt powersE
    rw [hptr, hlen]
    refine List.map_congr_left fun t ht => ?_
    have ht' : t < 5 := List.mem_range.mp ht
    have he : eAt st8.data.dmem (FieldPowers.blk st7.data st8.data) t =
        word128 st8.data.dmem (FieldPowers.blk st7.data st8.data + BitVec.ofNat 64 (16 * t)) := by
      unfold eAt word128
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [he]
    exact (hpw t ht').trans (by rw [hg, hx])
  -- the cut
  have hrsp8 : rspOf st8.data = B m := by
    rw [hsp8, hsp7, BitVec.add_assoc, eB]
    rfl
  refine ⟨hpc8, ⟨hrsp8, hcf8, (bd.fr.trans hf08).mono fun q hq => ?_, fun q hq => (hl08 q (hk0 q hq)).trans
    (bd.lv q hq)⟩, h.sz, ⟨c2, hok8, heap8⟩, (hcs8 .rbx rfl).trans hbx7, ⟨hV, hvE⟩,
    Prove2BodyKit.ObjAt.keep h.buAt hf08 (hobj 1176 312 (by decide) (by decide) (by omega) (by omega) (by omega))
      hk08 hl08,
    Prove2BodyKit.ObjAt.keep h.cmAt hf08 (hobj 2280 112 (by decide) (by decide) (by omega) (by omega) (by omega))
      hk08 hl08,
    Prove2BodyKit.ObjAt.keep h.wtAt hf08 (hobj 888 288 (by decide) (by decide) (by omega) (by omega) (by omega))
      hk08 hl08,
    ⟨by rw [hfw 336 (by decide) (by omega) (by omega) (by omega)]; exact h.stats.1,
      by rw [hfw 344 (by decide) (by omega) (by omega) (by omega)]; exact h.stats.2.1,
      by rw [hfw 352 (by decide) (by omega) (by omega) (by omega)]; exact h.stats.2.2.1,
      fun t ht => by rw [hfw (1488 + 8 * t) (by omega) (by omega) (by omega) (by omega)]; exact h.stats.2.2.2 t ht⟩,
    by rw [hfw 360 (by decide) (by omega) (by omega) (by omega)]; exact h.out⟩
  rcases hq with hq | ((hq | hq) | hq) | hq | hq | hq
  · exact hq
  · exact .inr (.inl ((inS hpre hK16).mpr (by omega)))
  · exact .inr (.inl ((inS hpre hK16).mpr (by omega)))
  · exact .inr (.inl ((inS hpre hK16).mpr (by omega)))
  · exact .inr (.inl ((inS hpre hK16).mpr (by omega)))
  · exact .inr (.inr (.inr (none_back hk0 hq)))
  · exact .inr (.inr (.inl hq))

/-- **`XiOk`** from the proved callees, for at least 656 bytes of the callees' stack. -/
theorem xiOk {C : Callees} {Rp : Rep C} {K k : Nat} (hp : Placed code k) (hK : 656 ≤ K) (hc : Calls) :
    XiOk C Rp K k := fun _ hpre _ _ _ _ h =>
  Eventually.bind (xiA hp hK hc hpre h) fun _ hM => xiB hp hK hc hpre h hM

end

end

end X86.Pilot.Prove2XiB
