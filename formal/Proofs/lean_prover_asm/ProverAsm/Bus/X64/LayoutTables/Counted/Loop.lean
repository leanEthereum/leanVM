module

public import ProverAsm.Bus.X64.LayoutTables.Counted.Src
public import ProverAsm.Bus.X64.LayoutTables.Counted.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Counted.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.CountedClosure0

/-!
# `counted`'s closure: the three passes

After `malloc`, a null block ends at `handle_error`; a block is the result's buffer, the `Vec` with capacity
`n + 3` and no form (`post_step`). Then the three passes, each `spec_extend` from a slice of the table
(`pass_call`): the prefix (`head0_step`), the counter's copy on the frame (`head1_step`), the suffix
(`head2_step`); after each the loop goes back to its head (`ret_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Counted

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.CountedClosure0

set_option Elab.async false

@[expose] public section

/-- `(n + 2n)·8` is `24·n`, for `24·n < 2^64`. -/
theorem tri_eight (x : BitVec 64) (hx : 24 * x.toNat < 2 ^ 64) :
    (x + x * 2#64) * 8#64 = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (x * 2#64).toNat = x.toNat * 2 := by
    rw [BitVec.toNat_mul, show (2#64).toNat = 2 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have h3 : (x + x * 2#64).toNat = x.toNat * 3 := by
    rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_mul, h3, show (8#64).toNat = 8 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {p s : BitVec 64}
  {pre suf : List FormRs} {tp ts : List (Option Node)} {fc : FormRs} {tc : Option Node} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-! ## The result's buffer -/

sym_walk wPost := run code (jumpTable code) cuts post.i post.S

/-- **After `malloc`**: null ends at `handle_error`; a block is the result's buffer, the `Vec` on the frame with
capacity `n + 3` and no form. -/
theorem post_step (hp : Placed code k) (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) (hcap : suf.length + 3 ≤ 384307168202282325)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) post
      (AllocdPost rt σ0 m0 (formBlocks tc) [] (fix m0 p s suf.length) 27 (24 * (suf.length + 3))) g st
          (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0)
      (Hp σ0 m0) (head 0) (Inv rt σ0 m0 tc (fix m0 p s suf.length) (done pre suf fc 0)) g' st'
          (rtRel (TRel σ0 tc))) st := by
  have hstd := std_cut h hC hA (by decide +kernel)
  have hn := suf_lt h
  obtain ⟨hdf, hkx, hfx, σ, hrt, -, hcase⟩ := hA.p
  have h23 : g 23 = BitVec.ofNat 64 suf.length := hfx (23, BitVec.ofNat 64 suf.length) (by simp [fix])
  have hn' : (g 23).toNat = suf.length := by rw [h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, _, hpc⟩ => ?_, trivial⟩
  · -- a block: the result's buffer
    have hnz : g 27 ≠ 0 := fun h0 => by
      have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 27) (.var 27)) (.lit 0)).eval
          (post.envAt k g st.data) = false := by
        simpa [SBool.eval] using hc.1
      have := (zero_test (.var 27) h1).mpr h0
      cases this
    obtain ⟨-, hl, hnbj, h8⟩ := hcase.resolve_left fun h => hnz h.1
    have hok : edgeOk2 [] post (head 0) 5 wPost.S0 [(0, 16, 40)] = true := by decide +kernel
    have hw := edgeOk2_within hok
    have hk := hm.kept_ro hA.wf
    have hb0 := hstd.frame' (k := k) (d := st.data)
    let sh : FormsShape := ⟨⟨suf.length + 3, g 27⟩, []⟩
    have hblk : sh.blocks = [(g 27, 24 * (suf.length + 3))] := by
      simp [sh, FormsShape.blocks, Buf.block]
    have hvec : VecHdrAt st'.data.dmem (frAt m0 16) sh.buf 0 := by
      have h0 := usize_leaf hm hb0 (off := 16) (by omega) (wrote_spec (v := capG) (by decide +kernel))
      have h8' := usize_leaf hm hb0 (off := 24) (by omega) (wrote_spec (v := .var 27) (by decide +kernel))
      have h16 := usize_leaf hm hb0 (off := 32) (by omega) (wrote_spec (v := .lit 0) (by decide +kernel))
      rw [capG_eval, show (post.envAt k g st.data).vars 23 = g 23 from rfl, cap_toNat _ (by omega), hn'] at h0
      exact vecHdrAt_words (b := sh.buf) (o := 16) h0 h8' h16 (by omega)
        (by show suf.length + 3 < 2 ^ 63; omega) hnz h8
    refine .done _ (.inr ⟨_, hA.next (B := head 0) hm hpc (σ := []) (p := 5) (lim := [(0, 16, 40)]) hok
      (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, ?_, hfx, σ, sh, ?_, ⟨hvec, rfl, fun i hi => absurd hi (by simp [done, slices])⟩,
        by show 24 * (suf.length + 3) < 2 ^ 63; omega, ?_, fun x hx => ?_, ?_⟩⟩)
    · -- the counter's tree: the leaf writes the frame only
      exact hkx.frame (hm.sameOutside_within hA.wf hw) fun a ha hx => (hC.xs a hx).2.2
        (lim_frame_byte hC hstd (lim := [(0, 16, 40)]) (by decide) ha).1
    · exact rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt fun r hr b n hb => by
        have hb' : (post.regions g)[r]? = some (b, n) := hb
        rw [std_none (by decide +kernel) hr] at hb'
        cases hb'
    · rw [hblk, hl]
      simp [blkLive]
    · rw [hblk, List.mem_singleton] at hx
      subst hx
      exact hnbj.kept hk
    · rw [hblk]
      exact List.pairwise_singleton _ _
  · -- null: `handle_error`
    exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))

/-! ## The passes -/

/-- The prefix's and the suffix's facts for `pass_call`, from the precondition. -/
theorem src_hq (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) (hSr : specExtendStack Sr H + 144 ≤ S)
    {q : BitVec 64} {fs : List FormRs} {tq : List (Option Node)} (hr : (q, 24 * fs.length) ∈ rsP m0 p s suf.length)
    (hsub : ∀ x ∈ tq.flatMap formBlocks, x ∈ blks tp ts tc)
    (hmine : ∀ i < 24 * fs.length, Mine (formBlocks tc) σ0 S m0 (q + BitVec.ofNat 64 i)) :
    NoWrap q (24 * fs.length) ∧
      (∀ i < 24 * fs.length, (m0.dmem.get? (q + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (q + BitVec.ofNat 64 i)) ∧
      Apart (frAt m0 16) 24 q (24 * fs.length) ∧
      Apart q (24 * fs.length)
        (rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 (specExtendStack Sr H)) (specExtendStack Sr H + 8) ∧
      ∀ x ∈ tq.flatMap formBlocks, Apart q (24 * fs.length) x.1 x.2 := by
  obtain ⟨hnw, hst, hbl⟩ := (pre_rs h).1 _ hr
  exact ⟨hnw, fun i hi => ⟨(hmine i hi).1, (hmine i hi).2.1⟩, apart_vec hC hst, apart_callee hC hSr hst,
    fun x hx => hbl x (hsub x hx)⟩

sym_walk wHead0 := run code (jumpTable code) cuts (head 0).i (head 0).S

/-- **Pass 0**: `spec_extend` from the prefix. -/
theorem head0_step (hp : Placed code k) (hspec : SpecExtendSpec rt Sr) (hS : countedClosureStack Sr H ≤ S)
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (head 0)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) (done pre suf fc 0)) g st (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0)
      (ret 0) (Inv rt σ0 m0 tc (fix m0 p s suf.length) (done pre suf fc 1)) g' st' (rtRel (TRel σ0 tc))) ∨
          AtStop st') st := by
  have hSr : specExtendStack Sr H + 144 ≤ S := hS
  have h21 : g 21 = p := hA.p.2.2.1 (21, p) (by simp [fix])
  have hlen : pre.length = 2 := h.2.2.2.2.2.2.2.2.1
  have hr : (p, 24 * pre.length) ∈ rsP m0 p s suf.length := by rw [hlen]; simp [rsP]
  have hsub : ∀ x ∈ tp.flatMap formBlocks, x ∈ blks tp ts tc := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ hx)
  have hsl0 := h.2.2.2.2.2.2.2.2.2.1
  have hH : HeightsAt m0.dmem p pre.length H := by rw [hlen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hmine, htmine⟩ := src_mine h hr (fun x hx => List.mem_append_left _ hx) hsl0 hH
  have hpw := pre_blks_pw h
  have e : done pre suf fc 0 ++ pre = done pre suf fc 1 := by simp [done, slices]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead0 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] (head 0) (ret 0) 5 wHead0.S0 [(0, 0, 8)] [(0, 16, 40)] [] = true := by
    decide +kernel
  have hw := callOk2_within hok
  have hd : DirtyOk 144 (head 0) = true := by decide +kernel
  have hlok : LimOk (head 0) [(0, 0, 8)] = true := by decide +kernel
  have hrsi : reg st1.data .rsi = p := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.var 21) rfl]
    exact h21
  have hrdx : reg st1.data .rdx = off (reg st1.data .rsi) (24 * pre.length) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .add .W64 (.var 21) (.lit 48)) rfl, hrsi, hlen]
    show BinOp.apply .add .W64 (g 21) (BitVec.ofNat 64 48) = p + BitVec.ofNat 64 (24 * 2)
    rw [h21]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  have := pass_call (fs2 := pre) (ts2 := tp) (hs := heights m0.dmem p pre.length) h hC hspec hS hA
    (by decide +kernel) hm hpc rfl hok (by decide +kernel) (by decide +kernel) rfl rfl (by decide) rfl rfl hrdx
    (by rw [hrsi]; exact slice_at hC hA hd hm hw hlok hsl0 hmine htmine) (heights_length _ _ _)
    (by rw [hrsi]; exact heights_at hC hA hd hm hw hlok hH hmine)
    (fun _ => by rw [hrsi]; exact src_hq h hC hSr hr hsub hmine)
    (fun x hx => (pre_blk h (hsub x hx)).1) (fun x hx => (pre_blk h (hsub x hx)).2.2.2)
    (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).1
  rw [e] at this
  exact this

sym_walk wHead2 := run code (jumpTable code) cuts (head 2).i (head 2).S

/-- **Pass 2**: `spec_extend` from the suffix. -/
theorem head2_step (hp : Placed code k) (hspec : SpecExtendSpec rt Sr) (hS : countedClosureStack Sr H ≤ S)
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (head 2)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) (done pre suf fc 2)) g st (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0)
      (ret 2) (Inv rt σ0 m0 tc (fix m0 p s suf.length) (done pre suf fc 3)) g' st' (rtRel (TRel σ0 tc))) ∨
          AtStop st') st := by
  have hSr : specExtendStack Sr H + 144 ≤ S := hS
  have hn := suf_lt h
  have h22 : g 22 = s := hA.p.2.2.1 (22, s) (by simp [fix])
  have h23 : g 23 = BitVec.ofNat 64 suf.length := hA.p.2.2.1 (23, BitVec.ofNat 64 suf.length) (by simp [fix])
  have hn' : (g 23).toNat = suf.length := by rw [h23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr : (s, 24 * suf.length) ∈ rsP m0 p s suf.length := by simp [rsP]
  have hsub : ∀ x ∈ ts.flatMap formBlocks, x ∈ blks tp ts tc := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hsl0 := h.2.2.2.2.2.2.2.2.2.2.1
  have hH := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hmine, htmine⟩ := src_mine h hr (fun x hx => List.mem_append_right _ hx) hsl0 hH
  have hpw := pre_blks_pw h
  have e : done pre suf fc 2 ++ suf = done pre suf fc 3 := by simp [done, slices]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead2 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] (head 2) (ret 2) 5 wHead2.S0 [(0, 0, 8)] [(0, 16, 40)] [] = true := by
    decide +kernel
  have hw := callOk2_within hok
  have hd : DirtyOk 144 (head 2) = true := by decide +kernel
  have hlok : LimOk (head 2) [(0, 0, 8)] = true := by decide +kernel
  have hrsi : reg st1.data .rsi = s := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.var 22) rfl]
    exact h22
  have hrdx : reg st1.data .rdx = off (reg st1.data .rsi) (24 * suf.length) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx
      (.bin .add .W64 (.var 22) (.bin .mul .W64 (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 23) (.lit 2)))
        (.lit 8))) rfl, hrsi]
    show BinOp.apply .add .W64 (g 22) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 23)
      (BinOp.apply .mul .W64 (g 23) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = s + BitVec.ofNat 64 (24 * suf.length)
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [h22, show BitVec.ofNat 64 2 = 2#64 from rfl, show BitVec.ofNat 64 8 = 8#64 from rfl,
      tri_eight _ (by omega), hn']
  have := pass_call (fs2 := suf) (ts2 := ts) (hs := heights m0.dmem s suf.length) h hC hspec hS hA
    (by decide +kernel) hm hpc rfl hok (by decide +kernel) (by decide +kernel) rfl rfl (by decide) rfl rfl hrdx
    (by rw [hrsi]; exact slice_at hC hA hd hm hw hlok hsl0 hmine htmine) (heights_length _ _ _)
    (by rw [hrsi]; exact heights_at hC hA hd hm hw hlok hH hmine)
    (fun _ => by rw [hrsi]; exact src_hq h hC hSr hr hsub hmine)
    (fun x hx => (pre_blk h (hsub x hx)).1) (fun x hx => (pre_blk h (hsub x hx)).2.2.2)
    (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.1
  rw [e] at this
  exact this

/-- **The counter's copy on the frame, after a leaf** that leaves it alone: the counter's 24 bytes. -/
theorem counter_copy {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) c P g st (rtRel (TRel σ0 tc)))
    (hstd : StdCut 144 5 [1] (formBlocks tc) σ0 S m0 c g) (hfx : ∀ q ∈ fix m0 p s suf.length, g q.1 = q.2)
    (hcw : ∀ w ∈ copyW, w ∈ c.words) {Sy : SState} {d' : MachineData} (hm : Match (c.envAt k g st.data) Sy d')
    (hu : untouched Sy 0 40 24 = true) : Same m0.dmem d'.dmem (reg m0 .rdx) (frAt m0 40) 24 := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hnone := untouched_spec hu
  have m3 : (reg m0 .rdx, 24) ∈ rsA m0 := by simp [rsA]
  refine moved_bytes (rsA_mapped h m3) fun j hj t ht => ?_
  have kb : ∀ (o v : Nat), o < 24 → (⟨0, 40 + o, 8, .var v⟩ : Write) ∈ c.words → o + 8 ≤ 24 →
      d'.dmem.get? (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 (40 + o + t)) = some (byteOf (g v) t) :=
    fun o v _ hw ho => LayoutTables.known_byte hA hm hw hb0 (by simp only; omega)
      (fun i hi => by
        have := hnone (o + i) (by simp only at hi; omega)
        rwa [show 40 + (o + i) = 40 + o + i by omega] at this) t ht
  match j, hj with
  | 0, _ =>
    have := kb 0 24 (by omega) (hcw _ (by simp [copyW])) (by omega)
    rwa [hfx (24, word m0.dmem (off (reg m0 .rdx) 0)) (by simp [fix])] at this
  | 1, _ =>
    have := kb 8 25 (by omega) (hcw _ (by simp [copyW])) (by omega)
    rwa [hfx (25, word m0.dmem (off (reg m0 .rdx) 8)) (by simp [fix])] at this
  | 2, _ =>
    have := kb 16 26 (by omega) (hcw _ (by simp [copyW])) (by omega)
    rwa [hfx (26, word m0.dmem (off (reg m0 .rdx) 16)) (by simp [fix])] at this

sym_walk wHead1 := run code (jumpTable code) cuts (head 1).i (head 1).S

/-- **Pass 1**: `spec_extend` from the counter's copy on the frame. -/
theorem head1_step (hp : Placed code k) (hspec : SpecExtendSpec rt Sr) (hS : countedClosureStack Sr H ≤ S)
    (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0) (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (head 1)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) (done pre suf fc 1)) g st (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0)
      (ret 1) (Inv rt σ0 m0 tc (fix m0 p s suf.length) (done pre suf fc 2)) g' st' (rtRel (TRel σ0 tc))) ∨
          AtStop st') st := by
  have hSr : specExtendStack Sr H + 144 ≤ S := hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hstd := std_cut h hC hA (by decide +kernel)
  have hkx := hA.p.2.1
  have hf40 := frAt_toNat hC (o := 40) (by omega)
  have hpw := pre_blks_pw h
  have hsub : ∀ x ∈ [tc].flatMap formBlocks, x ∈ blks tp ts tc := fun x hx => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    exact List.mem_append_right _ hx
  have e : done pre suf fc 1 ++ [fc] = done pre suf fc 2 := by simp [done, slices]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] (head 1) (ret 1) 5 wHead1.S0 [(0, 0, 8)] [(0, 16, 40)] [] = true := by
    decide +kernel
  have hw := callOk2_within hok
  have hrsi : reg st1.data .rsi = frAt m0 40 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 40) rfl]
    exact hstd.ptr 40
  have hrdx : reg st1.data .rdx = off (reg st1.data .rsi) (24 * [fc].length) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.ptr 0 64) rfl]
    refine (hstd.ptr 64).trans ?_
    rw [hrsi]
    exact (off_add _ 40 24).symm
  -- the copy: the counter's bytes, its tree as at the entry
  have hsame := counter_copy h hA hstd hA.p.2.2.1 (fun w hw => by simp [head, mk, List.mem_append, hw]) hm
    (by decide +kernel)
  have hagree : Agree m0.dmem st1.data.dmem (formBlocks tc) := fun a ha =>
    (hkx.frame (hm.sameOutside_within hA.wf hw) (fun a' ha' hx => (hC.xs a' hx).2.2
      (lim_frame_byte hC hstd (lim := [(0, 0, 8)]) (by decide) ha').1)) a ha
  have hsame0 : Same m0.dmem st1.data.dmem (reg m0 .rdx) (off (frAt m0 40) (24 * 0)) 24 := by
    rw [show off (frAt m0 40) (24 * 0) = frAt m0 40 from BitVec.add_zero _]
    exact hsame
  obtain ⟨hhh, hhu, hhle⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 (by omega)
  have hw8 : (word m0.dmem (off (reg m0 .rdx) (24 * 0 + 8))).toNat = hhh := by
    rw [word_of_usizeAt hhu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhu.1]
  have := pass_call (fs2 := [fc]) (ts2 := [tc]) (hs := heights m0.dmem (reg m0 .rdx) 1) h hC hspec hS hA
    (by decide +kernel) hm hpc rfl hok (by decide +kernel) (by decide +kernel) rfl rfl (by decide) rfl rfl hrdx
    (by
      rw [hrsi]
      refine ⟨rfl, fun i hi _ => ?_⟩
      match i, hi with
      | 0, _ => exact FormAt.move h.2.2.2.2.2.2.2.2.2.2.2.1 hsame0 hagree)
    (heights_length _ _ _)
    (by
      rw [hrsi]
      intro i hi
      rw [heights_length] at hi
      match i, hi with
      | 0, _ =>
        simp only [heights, List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero, hw8]
        exact ⟨UsizeAt.move hhu (hsame.sub (k := 24 * 0 + 8) (m := 8) (by omega)), hhle⟩)
    (fun _ => by
      rw [hrsi]
      refine ⟨by unfold NoWrap; rw [hf40, List.length_singleton]; omega,
        fun i hi => (frame_byte hC (by simp at hi; omega)).2,
        by unfold Apart; rw [frAt_toNat hC (o := 16) (by omega), hf40, List.length_singleton]; omega,
        by unfold Apart; rw [List.length_singleton, hf40, rsp_sub (by rw [rsp_sub (by have := hC.hS; omega)]; omega),
          rsp_sub (by have := hC.hS; omega)]; omega, fun x hx => ?_⟩
      have := (pre_blk h (hsub x hx)).2.2.2
      unfold Apart at this ⊢
      rw [rsp_sub hS0] at this
      rw [hf40]
      have := hC.hS
      simp only [List.length_singleton]
      omega)
    (fun x hx => (pre_blk h (hsub x hx)).1) (fun x hx => (pre_blk h (hsub x hx)).2.2.2)
    (by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (List.pairwise_append.mp hpw).2.1)
  rw [e] at this
  exact this

/-! ## Back to the head -/

sym_walk wRet0 := run code (jumpTable code) cuts (ret 0).i (ret 0).S
sym_walk wRet1 := run code (jumpTable code) cuts (ret 1).i (ret 1).S
sym_walk wRet2 := run code (jumpTable code) cuts (ret 2).i (ret 2).S

/-- From `ret j` the leaf back to `head (j + 1)`, writing nothing. -/
theorem ret_next {j : Nat} {fs : List FormRs} (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0)
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (ret j)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g st (rtRel (TRel σ0 tc)))
    (hc : Std (ret j) = true) {Sy : SState} {st' : MachineState} (hm : Match ((ret j).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (head (j + 1)).i)) (hok : edgeOk2 [] (ret j) (head (j + 1)) 5 Sy [] = true)
    (hcov : ((ret j).dirty ++ []).all (covered [] [] (ret j) (head (j + 1))) = true)
    (hl : WriteOk 5 [1] (ret j) [] = true) :
    At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (head (j + 1))
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) (gOf [] ((ret j).envAt k g st.data)) st' (rtRel (TRel σ0 tc)) :=
  hA.next hm hpc (σ := []) (p := 5) (lim := []) hok (fresh2_none (by simp [head, mk, rs0]))
    (fun q hq => by simp [head, mk] at hq) (fun q hq => by simp [head, mk] at hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr)
    (inv_leaf h hC hA hc hm (edgeOk2_within hok) hl (by decide))

theorem ret0_step (hp : Placed code k) (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) {fs : List FormRs}
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (ret 0)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g st (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0)
      (head 1) (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g' st' (rtRel (TRel σ0 tc))) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRet0 ⟨trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ret_next h hC hA (by decide +kernel) hm hpc (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩, trivial⟩

theorem ret1_step (hp : Placed code k) (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) {fs : List FormRs}
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (ret 1)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g st (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0)
      (head 2) (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g' st' (rtRel (TRel σ0 tc))) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRet1 ⟨trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ret_next h hC hA (by decide +kernel) hm hpc (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩, trivial⟩

theorem ret2_step (hp : Placed code k) (h : CountedClosurePre rt S H σ0 p s pre suf tp ts fc tc m0)
    (hC : Ctx 144 S (formBlocks tc) σ0 m0) {fs : List FormRs}
    (hA : At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0) (ret 2)
      (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g st (rtRel (TRel σ0 tc))) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 144 (Out 144 (formBlocks tc) σ0 S m0) (Hp σ0 m0)
      (head 3) (Inv rt σ0 m0 tc (fix m0 p s suf.length) fs) g' st' (rtRel (TRel σ0 tc))) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRet2 ⟨trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ret_next h hC hA (by decide +kernel) hm hpc (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Counted
