module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafFit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Hit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the leaf's `memmove`s

The leaf with room moves its keys from the edge on a slot on (`memmove`, from `vac`), then their values
(`lf1_step`, to `lf2`). Each `memmove` is within the leaf's block, from the frame: `memmove_pre` its
precondition, `memmove_post` the bytes it leaves. The leaf's other words, its length and parent link,
are kept (`lenPar_keep`), and so is the gap at the slots no `memmove` writes (`gap_keep`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverAsm.Bus.X64.LayoutTables.Clone (wordAt_congr)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## Addresses in the leaf -/

/-- `c + (x + a)`, the address `c(x, a)`, as an offset of `a`. -/
theorem add3_off {x a : BitVec 64} {c : Nat} (hc : c < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BinOp.apply .add .W64 x a) = off a (c + x.toNat) := by
  have e : BitVec.ofNat 64 c + x = BitVec.ofNat 64 (c + x.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [add_eq, add_eq, off, ← e]
  ac_rfl

/-- A byte of a range of a node of `N` bytes, at its offset. -/
theorem inRange_off_iff {a p : BitVec 64} {o n N : Nat} (hnw : NoWrap a N) (ho : o < N) (h : o + n ≤ N) :
    InRange (off a o) n p ↔ a.toNat + o ≤ p.toNat ∧ p.toNat < a.toNat + o + n := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [off, toNat_add_ofNat _ _ (by omega)]; omega), off, toNat_add_ofNat _ _ (by omega)]

/-- A byte of a range of the leaf is the leaf's. -/
theorem inRange_leaf {a p : BitVec 64} {o n : Nat} (h : InRange (off a o) n p) (hn : o + n ≤ 544) :
    InRange a 544 p :=
  Clone.inRange_sub h hn (by decide)

/-! ## The leaf's words kept -/

/-- **The leaf's length and parent link kept** by memory that changes off the leaf or in a range of it
past the parent word and before the parent's edge. -/
theorem lenPar_keep {d d' : DataMem} {a : BitVec 64} {L : Nat} {par : Option (BitVec 64 × Nat)}
    (hlen : WordAt d (off a 538) 2 L) (hpar : ParAt d a par) (hnw : NoWrap a 544) {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) {o n : Nat} (h8 : 8 ≤ o) (hn : o + n ≤ 536)
    (hR : ∀ p, R p → ¬InRange a 544 p ∨ InRange (off a o) n p) :
    WordAt d' (off a 538) 2 L ∧ ParAt d' a par := by
  have hx : ∀ x < 544, (x < 8 ∨ 536 ≤ x) → ¬R (a + BitVec.ofNat 64 x) := fun x hx h hr => by
    rcases hR _ hr with h1 | h1
    · exact h1 (Clone.inRange_add hx)
    · unfold NoWrap at hnw
      rw [inRange_off_iff hnw (by omega) (by omega), toNat_add_ofNat _ _ (by omega)] at h1
      omega
  refine ⟨wordAt_congr hs hlen fun t ht => ?_, parAt_congr hpar hs (fun t ht => hx t (by omega) (by omega))
    fun t ht => ?_⟩ <;>
  · rw [off, addr_add]; exact hx _ (by omega) (by omega)

/-- **The gap kept** by memory that changes off the leaf and its keys' buffers. -/
theorem gap_keep {d d' : DataMem} {a : BitVec 64} {ks : List KV} {i : Nat} {mk mv : Bool}
    (hg : Gap d a ks i mk mv) (hL : ks.length < 11) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → ¬InRange a 544 p ∧ ¬InBufs ks p) : Gap d' a ks i mk mv :=
  gap_frame hg hs fun j hj => by
    have h1 := slot_lt (mv := mk) (i := i) hj
    have h2 := slot_lt (mv := mv) (i := i) hj
    exact ⟨fun t ht h => (hR _ h).1 (by rw [off, addr_add]; exact Clone.inRange_add (by omega)),
      fun t ht h => (hR _ h).1 (by rw [off, addr_add]; exact Clone.inRange_add (by omega)),
      fun u hu h => (hR _ h).2 ⟨j, hj, Clone.inRange_add hu⟩⟩

/-- The leaf's block, of the tree's. -/
theorem leaf_blk {T : Node} {cx : Path} {a : BitVec 64} {ks : List KV} (hT : plug cx (.mk a ks []) = T)
    (hok : PathOk cx) : (a, 544) ∈ formBlocks (some T) := by
  show _ ∈ T.blocks
  rw [← hT]
  exact blocks_plug cx _ hok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A `Std0` cut's regions miss a callee's scratch stack** below the frame. -/
theorem std_not_scratch (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) c P g' st (rtRel σ0.own)) (hc : Std0 c = true)
    {Sr : Nat} (hSr : Sr + 368 ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368)
    {D : MachineData} {r : Nat} (hr : r < 6) {b : BitVec 64} {sz : Nat}
    (hb : (c.envAt k g' D).regions[r]? = some (b, sz)) {i : Nat} (hi : i < sz) :
    ¬scratch d Sr (b + BitVec.ofNat 64 i) := fun h => by
  have hC := ctx hpre hS
  have hstd := std_cut hpre hA hc
  rcases Nat.lt_or_ge r 5 with h5 | h5
  · rcases hstd.cases h5 hb with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
    · have := (callee_out hC hSr hd h).2.1
      have := (frame_in hC hi).1
      omega
    · exact (hmine i hi).2.2.1 (callee_out hC hSr hd h).2.2
  · obtain rfl : r = 5 := by omega
    rw [self_region hA hc, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact (hC.xs _ ⟨_, List.mem_cons_self, Clone.inRange_add hi⟩).2.2 (callee_out hC hSr hd h).2.2

/-- **`memmove` within a node of `N` bytes, from the frame: its precondition.** -/
theorem memmove_pre (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 368)
    {a : BitVec 64} {N : Nat} (hnw : NoWrap a N)
    (hwb : ∀ x < N, (d.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧ ¬scratchRet m0 S (a + BitVec.ofNat 64 x))
    {o o' n : Nat} (ho : o + n ≤ N) (ho' : o' + n ≤ N) (ho1 : o < N) (ho1' : o' < N)
    (hrdi : reg d .rdi = off a o) (hrsi : reg d .rsi = off a o') (hrdx : (reg d .rdx).toNat = n) :
    MemmovePre Sr d := by
  have hC := ctx hpre hS
  unfold NoWrap at hnw
  have hmap : ∀ o, o + n ≤ N → Mapped d.dmem (off a o) n := fun o h j hj => by
    rw [off, addr_add]; exact (hwb _ (by omega)).1
  have hap : Apart a N (rspOf d) 8 :=
    apart_of_sep (Q := fun p => ¬scratchRet m0 S p) (by omega) (by decide) (fun x hx => (hwb x hx).2)
      fun j hj h => h (by
        rw [hrsp]
        have hf := frame_in hC (j := j) (by omega)
        exact frame_stack hC hf.1 hf.2)
  have e : ∀ o, o < N → (off a o).toNat = a.toNat + o := fun o h => by
    rw [off, toNat_add_ofNat _ _ (by omega)]
  refine ⟨callee_stackOk_rt hC hSr hrsp hk, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hrdi, hrsi, hrdx]
  · exact hmap o ho
  · exact hmap o' ho'
  · unfold NoWrap; rw [e o ho1]; omega
  · unfold NoWrap; rw [e o' ho1']; omega
  · unfold Apart at hap ⊢; rw [e o ho1]; omega

/-- **`memmove` (or `memcpy`) into a block of the world, from the frame: what it leaves.** The
destination holds the source's bytes; memory changes only there and on the callee's stack. -/
theorem memmove_post (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    {d d' : MachineData} (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 368) {a : BitVec 64} {N : Nat}
    (hwb : ∀ x < N, ¬scratchRet m0 S (a + BitVec.ofNat 64 x))
    {o n : Nat} {s : BitVec 64} (ho : o + n ≤ N) (hrdi : reg d .rdi = off a o)
    (hrsi : reg d .rsi = s) (hrdx : (reg d .rdx).toNat = n)
    (hq : UpToScratch Sr MemmovePost d d') :
    BytesAt d'.dmem (off a o) (NativeRustcX64.bytesOf d.dmem s n) ∧
      SameOutside d.dmem d'.dmem (fun p => scratch d Sr p ∨ InRange (off a o) n p) ∧
      Kept d.dmem d'.dmem ∧ (∀ r, calleeSaved r = true → d'.regs.get64 r = d.regs.get64 r) := by
  have hC := ctx hpre hS
  obtain ⟨⟨dd, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩ := hq
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  refine ⟨fun j hj => ?_, fun p hp => (hsd p fun h => hp (.inl h)).trans (hsa p fun h => hp (.inr h)),
    hkept, hsv.1⟩
  have hj' : j < n := by simpa [NativeRustcX64.bytesOf] using hj
  rw [← hby j hj]
  refine hsd _ fun h => hwb (o + j) (by omega) ?_
  rw [← addr_add]
  exact (callee_out hC hSr hrsp h).2.2

end

/-! ## The values' `memmove` -/

sym_walk wLf1 := run code jt cuts lf1.i lf1.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The keys moved** (`lf1`): the values' `memmove`, on to `lf2`. -/
theorem lf1_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) lf1 (PLf1 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) lf2 (PLf2 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .lf2 g'' < μ .lf1 g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 lf1 = true := by decide +kernel
  obtain ⟨⟨t, h, kk, kb, m, c, T, H, cx, a, ks, d0, hL, hl, hk0, hk, hdf, hs0, hgap, hlen, hpar⟩, hsl, h57, h58⟩ :=
    hA.p
  obtain ⟨hSe, hf, h40, h56⟩ := hL
  obtain ⟨σ, xs, -, hW, -, -, -, hAr, -, hPS, hn, h30⟩ := id hSe
  have ha30 : g' 30 = a := h30
  obtain ⟨f1, -⟩ := findKey_spec m ks
  rw [hf] at f1
  set i := (g' 49).toNat with hi
  have hil : i ≤ ks.length := by simpa using f1
  have hblk := leaf_blk hAr.1 hPS.ok
  have hnw : NoWrap a 544 := world_nowrap hpre hW (List.mem_append_left _ hblk)
  have hnw' := hnw
  unfold NoWrap at hnw'
  -- the leaf's bytes and its keys' buffers: the world's, off the stack
  have hwb : ∀ p, InRange a 544 p ∨ InBufs ks p → InRegions (formBlocks (some T) ++ xs) p := fun p hp =>
    hp.elim (fun h => ⟨_, List.mem_append_left _ hblk, h⟩) fun h => (leaf_bufs hpre hW hAr.1 hPS.ok hn h).2
  have hsr : ∀ p, InRange a 544 p ∨ InBufs ks p → ¬scratchRet m0 S p := fun p hp =>
    (world_byte hpre hS hk0 hW (.inr (hwb p hp))).2.2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLf1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  -- the frame's write: the return address
  have hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S) := fun p hp =>
    hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel) p fun hR => hp (by
      have hf := frame_of_lim hA (rs0_of_std hc) hS hC (lim := [(0, 0, 8)]) (by decide +kernel) hR
      exact frame_stack hC hf.1 hf.2)
  have hnot : ∀ p, scratchRet m0 S p → ¬InRange a 544 p ∧ ¬InBufs ks p := fun p h =>
    ⟨fun h' => hsr p (.inl h') h, fun h' => hsr p (.inr h') h⟩
  have hgap1 := gap_keep hgap hl hs1 hnot
  obtain ⟨hlen1, hpar1⟩ := lenPar_keep hlen hpar hnw hs1 (o := 8) (n := 0) (le_refl _) (by omega)
    fun p h => .inl (hnot p h).1
  -- the call's arguments
  have hL40 : (g' 40).toNat = ks.length := h40
  have hrdi : reg st1.data .rdi = off a (296 + 24 * i) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.lit 296) (.bin .add .W64 (.var 57) (.var 30)))
        (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 296) (BinOp.apply .add .W64 (g' 57) (g' 30)) = _
    rw [add3_off (by decide), ha30, h57]
  have hrsi : reg st1.data .rsi = off a (272 + 24 * i) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.lit 272) (.bin .add .W64 (.var 57) (.var 30)))
        (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 272) (BinOp.apply .add .W64 (g' 57) (g' 30)) = _
    rw [add3_off (by decide), ha30, h57]
  have hrdx : (reg st1.data .rdx).toNat = 24 * (ks.length - i) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 58) (by decide +kernel)]
    show (g' 58).toNat = _
    rw [h58, hL40]
  have hwb1 : ∀ x < 544, (st1.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx =>
    ⟨(hk.trans hk1) _ (world_byte hpre hS hk0 hW (.inr (hwb _ (.inl (Clone.inRange_add hx))))).1,
      hsr _ (.inl (Clone.inRange_add hx))⟩
  have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
    ⟨memmove_pre hpre hS hSr hk01 hrsp hnw hwb1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
        (df_leaf hm).trans hdf⟩
  refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := lf2) (σ := []) (res := []) (resM := []) (p := 6)
    (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun p => scratch st1.data Sr p ∨ InRange (off a (296 + 24 * i)) (24 * (ks.length - i)) p)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ :=
    memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (by omega) hrdi hrsi hrdx hq
  have hdst : ∀ p, InRange (off a (296 + 24 * i)) (24 * (ks.length - i)) p → InRange a 544 p := fun p h =>
    inRange_leaf h (by omega)
  set env := lf1.envAt k g' st.data
  set g'' := gC [] [] [] env st2.data
  have hg : ∀ j, g'' j = g' j := fun j => by
    rw [show g'' j = _ from gC_gok [] [] [] env st2.data j (by simp [exOf])]; rfl
  refine ⟨⟨hs12.mono fun p hp => .inr (.inl hp),
      fun p hp => hp.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
        (world_out hW (hwb p (.inl (hdst p h))) (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun r b sz hr j hj hrc => ?_, Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun p h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)), ?_⟩
  · have hr6 : r < 6 := by
      have := regions_lt (B := lf1.toCut) (g' := g') hr
      have : lf1.rs.length = 6 := rfl
      omega
    rcases hrc with h | h
    · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr hj h
    · exact world_not_std hpre hS hA hc hk0 hW hr6 hr hj (hwb _ (.inl (hdst _ h)))
  -- the values moved
  have hR12 : ∀ p, (scratch st1.data Sr p ∨ InRange (off a (296 + 24 * i)) (24 * (ks.length - i)) p) →
      InRange (off a (296 + 24 * i)) (24 * (ks.length - i)) p ∨ ¬(InRange a 544 p ∨ InBufs ks p) :=
    fun p hp => hp.elim (fun h => .inr fun h' => hsr p h' (callee_out hC hSr hrsp h).2.2) .inl
  have hgap2 : Gap st2.data.dmem a ks i true true :=
    gap_vals (by omega) hil hnw hgap1 hby hs12 hR12 fun p h => (leaf_bufs hpre hW hAr.1 hPS.ok hn h).1
  obtain ⟨hlen2, hpar2⟩ := lenPar_keep hlen1 hpar1 hnw hs12 (by omega) (by omega) fun p hp =>
    (hR12 p hp).elim .inr fun h => .inl fun h' => h (.inl h')
  have hs02 : SameOutside d0.dmem st2.data.dmem (fun p => InRange a 544 p ∨ scratchRet m0 S p) :=
    ((hs0.trans hs1).trans hs12).mono fun p hp => by
      rcases hp with (h | h) | h | h
      · exact h
      · exact .inr h
      · exact .inr (callee_out hC hSr hrsp h).2.2
      · exact .inl (hdst p h)
  have hF : Fit rt S σ0 m0 f g tf tg true true g' st2.data :=
    ⟨t, h, kk, kb, m, c, T, H, cx, a, ks, d0, ⟨hSe, hf, h40, h56⟩, hl, hk0, (hk.trans hk1).trans hk12, hdf2,
      hs02, hgap2, hlen2, hpar2⟩
  exact ⟨fit_congr hF (fun j _ => hg j) rfl rfl, by unfold SlotW at hsl ⊢; rw [hg, hg, hg]; exact hsl⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
