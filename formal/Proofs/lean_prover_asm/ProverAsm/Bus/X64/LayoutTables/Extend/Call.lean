module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Step
public import ProverAsm.Bus.X64.LayoutTables.Term.Call

/-!
# `spec_extend`: `clone_subtree`

A nonempty form `i`'s clone: `clone_subtree(16(%rsp) + 24, root, height)` entered at the frame's base, its result
the frame's 24 bytes at offset 24. Its precondition from the source form, whose tree is live and the function's to
read (`clone_pre`); after it the heap holds the copy's blocks too, each handed out of the runtime's memory or
unmapped memory, apart from the buffer and the earlier clones (`heap_after`); the call from `head` to `cl`
(`clone_call`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- `clone_subtree`'s result words, at the frame's offsets 24, 32 and 40, into the ghosts 36, 37 and 38. -/
abbrev resW : List (Nat × Nat × Nat) := [(0, 24, 36), (0, 32, 37), (0, 40, 38)]

/-- A load of a `usize` is its value. -/
theorem load_usize [Kraken.Labels] {env : Env} {r o v : Nat}
    (hu : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) v) : env.load r o 8 = BitVec.ofNat 64 v := by
  rw [load_word (Counted.usize_mapped hu)]
  exact word_of_usizeAt hu

section
variable [Host] {k : Nat} {rt : Runtime} {S S' Sr H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData}

/-- **A byte a callee leaves alone**: none of the runtime's, off the stack, not in the callee's range `G` (on the
stack), data memory. -/
theorem stays (hC : Ctx 96 S [] (σX σ0 b) m0) (hSr : S' + 96 ≤ S) {d1 d2 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96) {σ σ' : RtState} {G : BitVec 64 → Prop}
    (hpost : RtPost rt S' σ σ' G d1 d2) (hG : ∀ a, G a → scratchRet m0 S a) {a : BitVec 64}
    (hno : ¬σ.own a) (hns : ¬scratchRet m0 S a) (hmap : (d1.dmem.get? a).isSome) :
    d2.dmem.get? a = d1.dmem.get? a :=
  hpost.2.2.2.1 a fun hR => by
    rcases hR with h | h | h | h
    · exact hno h
    · exact hns (callee_out hC hSr hrsp h).2.2
    · exact hns (hG a h)
    · rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap

/-- **The heap after `clone_subtree`**: the copy's blocks `n'.blocks` added, handed out of the runtime's memory or
unmapped memory; the buffer and the earlier clones' bytes as before the call. -/
theorem heap_after (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hSr : S' + 96 ≤ S) {d1 d2 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96)
    (hk0 : Kept m0.dmem d1.dmem) {σ σ' : RtState} {b' : Buf} {ts' : List (Option Node)}
    (hrt : RtOk rt (σX σ0 b) m0 σ d1) (hv : VecHdrAt d1.dmem (reg m0 .rdi) b' l) (hroom : l + fs.length ≤ b'.cap)
    (hsz : 24 * b'.cap < 2 ^ 63) (hby : BytesAt d1.dmem b'.ptr (bytesOf m0.dmem b.ptr (24 * l)))
    (hsw : ∃ rest, σ0.live.Perm (b.block 24 ++ rest) ∧
      σ.live.Perm (b'.block 24 ++ ts'.flatMap formBlocks ++ rest))
    (hnb : ∀ x ∈ b'.block 24 ++ ts'.flatMap formBlocks, NewBlk (σX σ0 b) m0 σ d1 x.1 x.2)
    (hpw : (b'.block 24 ++ ts'.flatMap formBlocks).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2))
    (hno : NotOwned σ [(reg m0 .rdi, 24)]) {G : BitVec 64 → Prop} (hpost : RtPost rt S' σ σ' G d1 d2)
    (hG : ∀ a, G a → scratchRet m0 S a) (hown : ∀ p, σ'.own p → σ.own p ∨ (d1.dmem.get? p).isNone)
    {n' : Node} {bs : List (BitVec 64 × Nat)} (hnew : NewBlocks S' σ σ' d1 d2 bs) (hbs : bs.Perm n'.blocks) :
    Heap rt σ0 b l fs m0 b' (ts' ++ [some n']) d2 ∧
      ∀ a, InRegions (b'.block 24 ++ ts'.flatMap formBlocks) a → d2.dmem.get? a = d1.dmem.get? a := by
  have hvm : ∀ i < 24, d2.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) :=
    fun i hi => stays hC hSr hrsp hpost hG (hno _ ⟨_, List.mem_singleton_self _, inRange_add hi⟩)
      (vec_mine h hi).2.2.1 (hk0 _ (vec_mine h hi).1)
  have hkeep : ∀ a, InRegions (b'.block 24 ++ ts'.flatMap formBlocks) a → d2.dmem.get? a = d1.dmem.get? a :=
    fun a ha => by
      obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases ha
      exact stays hC hSr hrsp hpost hG ((hnb x hx).2.2 i hi).2 (newBlk_not_stack hC (hnb x hx) hi) ((hnb x hx).1 i hi)
  have e : (ts' ++ [some n']).flatMap formBlocks = ts'.flatMap formBlocks ++ n'.blocks := by simp [formBlocks]
  have hnew' : ∀ x ∈ n'.blocks, Handed S' σ σ' (fun _ => False) d1 d2 x.1 x.2 := fun x hx =>
    hnew.1 x (hbs.mem_iff.mpr hx)
  have hold_pos : ∀ x ∈ b'.block 24 ++ ts'.flatMap formBlocks, 0 < x.2 := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact Counted.Buf.block_pos (by decide) x hx
    · obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
      exact Counted.formBlocks_pos x ht
  refine ⟨⟨σ', ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a ho =>
      (hown a ho).elim (hrt.2 a) fun hu => .inr (unm_of_kept hk0 hu)⟩,
    hv.move fun i hi => hvm i hi, hroom, hsz, BytesAt.move hby fun i hi => ?_, ?_, ?_, ?_,
    fun p hp ho => (hown p ho).elim (hno p hp) fun hu => ?_⟩, hkeep⟩
  · -- the old elements' bytes, in the buffer
    have hi' : i < 24 * l := by simpa [NativeRustcX64.bytesOf] using hi
    have hl := hv.2.2.2.1
    exact hkeep _ ⟨_, List.mem_append_left _ (buf_block_mem (b := b') (by omega)), inRange_add (by omega)⟩
  · obtain ⟨rest, h0, h1⟩ := hsw
    refine ⟨rest, h0, (hnew.2.2.trans ((hbs.append h1).trans List.perm_append_comm)).trans ?_⟩
    rw [e]
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)
  · rw [e, ← List.append_assoc]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hnb x hx).step hpost.1.2 hown
    · exact newBlk_of_handed hk0 hrt.2 (hnew' x hx)
  · rw [e, ← List.append_assoc]
    refine List.pairwise_append.mpr ⟨hpw, (hbs.pairwise_iff fun h => Or.symm h).mp hnew.2.1, fun x hx y hy => ?_⟩
    refine Or.symm (apart_of_sep (Q := fun a => σ.own a ∨ (d1.dmem.get? a).isNone) (Counted.Node.blocks_pos n' y hy)
      (hold_pos x hx) (fun i hi => ?_) fun i hi hq => ?_)
    · rcases ((hnew' y hy).2.2 i hi).1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr h1
      · exact h1.elim
    · rcases hq with h1 | h1
      · exact ((hnb x hx).2.2 i hi).2 h1
      · have := (hnb x hx).1 i hi
        rw [Option.isNone_iff_eq_none.mp h1] at this
        cases this
  · obtain ⟨r, hr, hin⟩ := hp
    simp only [List.mem_singleton] at hr
    subst hr
    obtain ⟨hnwV, -, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
    have hnwV' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnwV
    rw [inRange_iff hnwV'] at hin
    obtain ⟨j, hj, rfl⟩ := addr_of_range hin.1 hin.2
    have := hk0 _ (vec_mine h hj).1
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **`clone_subtree`'s precondition** for form `i`'s tree `n` at height `hh`, entered at the frame's base with its
result the frame's 24 bytes at offset 24. -/
theorem clone_pre (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hSr : S' + 96 ≤ S) {d1 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 96)
    (hk0 : Kept m0.dmem d1.dmem) (hdf : d1.df = false) {σ : RtState} (hrt : RtOk rt (σX σ0 b) m0 σ d1)
    {new : List (BitVec 64 × Nat)} (hsw : ∃ rest, σ0.live.Perm (b.block 24 ++ rest) ∧ σ.live.Perm (new ++ rest))
    (hrdi : reg d1 .rdi = fr m0 24)
    {i : Nat} (hi' : i < ts.length) {n : Node} {hh : Nat} (hts : ts[i] = some n) (hrsi : reg d1 .rsi = n.addr)
    (hrdx : (reg d1 .rdx).toNat = hh) (hnode : NodeAt d1.dmem hh none n) (hcnt : Clone.count n < 2 ^ 64) :
    Clone.ClonePre rt S' σ hh none n d1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  have htree : ∀ x ∈ n.blocks, x ∈ ts.flatMap formBlocks := fun x hx =>
    List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', by rw [hts]; exact hx⟩
  have hfr : ∀ j < 24, fr m0 24 + BitVec.ofNat 64 j = rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 (24 + j) :=
    fun j hj => by rw [fr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfrS : ∀ j < 24, scratchRet m0 S (fr m0 24 + BitVec.ofNat 64 j) := fun j hj => by
    rw [hfr j hj]
    exact frame_stack hC (frame_in hC (j := 24 + j) (by omega)).1 (frame_in hC (j := 24 + j) (by omega)).2
  have hlive : ∀ x ∈ n.blocks, x ∈ σ.live := fun x hx => by
    obtain ⟨rest, h0, h1⟩ := hsw
    have hx0 := h0.mem_iff.mp (pre_blk h (List.mem_append_right _ (htree x hx))).1
    rcases List.mem_append.mp hx0 with hold | hr
    · exact (Counted.not_mem_both (pre_blks_pw h) hold (htree x hx) (Counted.Node.blocks_pos n x hx)).elim
    · exact h1.mem_iff.mpr (List.mem_append_right _ hr)
  have h24 : (fr m0 24).toNat = (rspOf m0).toNat - 96 + 24 := frame_toNat hC (by omega)
  refine ⟨callee_rtPre hC hSr hrsp hk0 hrt, hdf, ?_, hrsi, hrdx, hnode, hcnt, fun j hj => ?_, hlive,
    ⟨fun r hr => ?_, ?_⟩⟩
  · rw [hrsp, hlo]
    have := h.2.2.1
    omega
  · rw [hrdi, hfr j hj]
    exact hk0 _ (frame_ok hC (frame_in hC (j := 24 + j) (by omega)).1 (frame_in hC (j := 24 + j) (by omega)).2).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · rw [hrdi]
      refine ⟨frame_offStack hC hSr hrsp (o := 24) (by omega) (by omega) (by omega), fun j hj ho => ?_,
        fun lb hl t ht hin => ?_⟩
      · rw [off, hfr j hj] at ho
        exact frame_not_own hC hrt (frame_in hC (j := 24 + j) (by omega)).1
          (frame_in hC (j := 24 + j) (by omega)).2 ho
      · rw [inRange_iff (by rw [h24]; omega), h24] at hin
        obtain ⟨u, hu, hue⟩ := addr_of_range (b := fr m0 24) (a := gotAddr lb + BitVec.ofNat 64 t) (n := 24)
          (by rw [h24]; omega) (by rw [h24]; omega)
        exact hC.got lb hl t ht (hue ▸ hfrS u hu)
    · obtain ⟨-, -, hnw, hap, -⟩ := pre_blk h (List.mem_append_right _ (htree r hr))
      refine ⟨⟨hnw, apart_callee hC hSr hrsp (Counted.Node.blocks_pos n r hr) hnw hap⟩, fun j hj =>
        mine_not_own hrt (tree_mine h (htree r hr) hj), hrt.1.2.2.2 r (hlive r hr)⟩
  · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ?_⟩
    · show Apart (reg d1 .rdi) 24 y.1 y.2
      rw [hrdi]
      exact apart_of_sep (Q := scratchRet m0 S) (n := 24) (by decide) (Counted.Node.blocks_pos n y hy) hfrS
        fun j hj => (tree_mine h (htree y hy) hj).2.2.1
    · have := (List.pairwise_flatMap.mp (List.pairwise_append.mp (pre_blks_pw h)).2.1).1 _ (List.getElem_mem hi')
      rwa [hts] at this

/-- **Form `i`'s clone**: from `head`, a nonempty form's `clone_subtree` (RDI the frame's offset 24, RSI the root,
RDX the height), back at `cl` with the copy among the heap's trees and its words on the frame; or a stop. -/
theorem clone_call (hcl : Clone.CloneSubtreeSpec rt Sr) (hS : specExtendStack Sr H ≤ S)
    (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {i : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 i) g st)
    {Sy : SState} (hm : Match (head.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (head.envAt k g st.data) k st1 (.call Clone.cloneSubtreeLabel 51))
    (hok : callOk2 [] [] resW head cl 4 Sy [(0, 0, 8)] [(0, 24, 48)] [] = true)
    (hcov : (head.dirty ++ [(0, 0, 8)] ++ [(0, 24, 48)]).all (covered [] (exOf [] resW) head cl) = true)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) (hdi : Sy.reg .rdi = some (.ptr 0 24))
    (hsi : Sy.reg .rsi = some (.load 2 0 8)) (hdx : Sy.reg .rdx = some (.load 2 8 8))
    (hne : ∀ hi : i < fs.length, fs[i].terms ≠ []) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) cl (ClP rt σ0 b l fs m0 i) g' st2) ∨
        AtStop st2) st1 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS96 : Clone.cloneStack Sr H + 96 ≤ S := by unfold specExtendStack at hS; unfold Clone.cloneStack; omega
  have hlo := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨hdf, hi, h31, h33, h34, b', ts', h32, hH, hsl⟩ := hA.p
  have hsl0 := h.2.2.2.2.2.2.1
  have hi' : i < ts.length := by rw [hsl0.1]; exact hi
  have e30 : g 30 = off (reg m0 .rsi) (24 * i) := by rw [(loop_bases hA).1, (base0 hA).2.2.1, h31]
  have hstd := std_cut h hA (c := head) rfl fun q n hb => by
    cases hb
    exact ⟨rfl, i, hi, e30⟩
  have hw := callOk2_within hok
  have hl : LimOk head [(0, 0, 8)] = true := rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 :=
    (hm.regs .rsp _ hsp).trans ((hstd.ptr 0).trans (BitVec.add_zero _))
  have hrdi : reg st1.data .rdi = fr m0 24 := (hm.regs .rdi _ hdi).trans (hstd.ptr 24)
  -- the heap after the leaf
  obtain ⟨σ, -, hv0, hroom0, -⟩ := id hH
  have hti : (fs.take i).length = i := by simp only [List.length_take]; omega
  have e35 : g 35 = b'.ptr + BitVec.ofNat 64 (24 * (l + (fs.take i).length)) := by
    rw [(loop_bases hA).2, h32, h31, hti, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have hfr0 : (head.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104) := by
    show some (g 17, 104) = _
    rw [base17 hA]
  obtain ⟨hH1, hsl1, -⟩ := heap_leaf h hC hA hm hw (by decide) hfr0 (fun bb n hb => by
      have hb' : some (g 35, 24) = some (bb, n) := hb
      cases hb'
      exact ⟨e35, rfl, by rw [hti]; omega⟩) hH hsl (fun _ hx => hx) (by rw [hti]; omega)
  obtain ⟨σ, hrt, hv, hroom, hsz, hby, hsw, hnb, hpw, hno⟩ := hH1
  -- the source form and its tree
  obtain ⟨-, hsame, hag⟩ := src_keep h hC hA hm hw hl hi hi' h31
  obtain ⟨-, hsame0, -⟩ := src_keep (Sy := head.S) (st' := st) (lim := []) h hC hA hA.m rfl rfl hi hi' h31
  have hf0 := hsl0.2 i hi hi'
  rw [← e30] at hf0
  cases hts : ts[i] with
  | none =>
    rw [hts] at hf0
    exact absurd hf0.2.2 (hne hi)
  | some n =>
  rw [hts] at hf0 hag
  obtain ⟨hh, h0w, h8w, h16w, hnode, hent⟩ := hf0
  have hb2 : (head.envAt k g st.data).base 2 = g 30 := Env.base_eq (n := 24) rfl
  have hrsi : reg st1.data .rsi = n.addr := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hsi]
    show (head.envAt k g st.data).load 2 0 8 = _
    rw [load_usize (v := n.addr.toNat) (by
      rw [hb2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact UsizeAt.move h0w (hsame0.head (by omega))), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdx : (reg st1.data .rdx).toNat = hh := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hdx]
    show ((head.envAt k g st.data).load 2 8 8).toNat = _
    rw [load_usize (v := hh) (by rw [hb2]; exact UsizeAt.move h8w (hsame0.sub (k := 8) (by omega))),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8w.1]
  have hhH : hh ≤ H := by
    have hs8 := h.2.2.2.2.2.2.2.2.1 i (by rw [h.2.2.2.2.2.2.2.1]; exact hi)
    rw [e30, off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at h8w
    rw [usizeAt_eq h8w hs8.1]
    exact hs8.2
  have hcnt : Clone.count n < 2 ^ 64 := by
    unfold Clone.count
    rw [hent]
    exact terms_lt h hi
  have hpre := clone_pre h hC hS96 hrsp hk0 ((df_leaf hm).trans hdf) hrt hsw hrdi hi' hts hrsi hrdx
    (NodeAt.agree _ hnode hag) hcnt
  have hfrG : ∀ a, InRange (reg st1.data .rdi) 24 a → scratchRet m0 S a ∧
      InLim (head.envAt k g st.data) [(0, 24, 48)] a := fun a ha => by
    have h24 : (fr m0 24).toNat = (rspOf m0).toNat - 96 + 24 := frame_toNat hC (by omega)
    rw [hrdi, inRange_iff (by rw [h24]; omega), h24] at ha
    exact ⟨frame_stack hC (by omega) (by omega), (0, 24, 48), List.mem_singleton_self _, _, _, hfr0,
      by simp only [hlo]; omega, by simp only [hlo]; omega⟩
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc
    (hcl (Clone.cloneStack Sr H) σ hh none n (by unfold Clone.cloneStack; omega)) hpre rfl (σ := []) (res := [])
    (resM := resW) (p := 4) (lim := [(0, 0, 8)]) (clim := [(0, 24, 48)]) (cp := []) hok
    (Rc := fun a => σ.own a ∨ scratch st1.data (Clone.cloneStack Sr H) a ∨ (st1.data.dmem.get? a).isNone)
    fun st2 hQ => ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨σ', n', bs, hpost, -, hown, hu0, hu8, hu16, hnode2, hent2, hbs, hnew, hdf2⟩ := hQ
  obtain ⟨hH2, hkeep⟩ := heap_after h hC hS96 hrsp hk0 hrt hv hroom hsz hby hsw hnb hpw hno hpost
    (fun a ha => (hfrG a ha).1) hown hnew hbs
  have hbuf : ∀ j < 24 * b'.cap, InRegions (b'.block 24 ++ ts'.flatMap formBlocks) (b'.ptr + BitVec.ofNat 64 j) :=
    fun j hj => ⟨_, List.mem_append_left _ (buf_block_mem (b := b') (by omega)), inRange_add hj⟩
  refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r bb sz hr j hj hR => ?_, hpost.1.2, hpost.1.1⟩,
    nofun, fresh2_none (by decide), (fun q hq => ?_), (fun q hq => by cases hq),
    (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := exOf [] resW) (gC_gok _ _ _ _ _) hcov ha))
      (fun ha => .inr (.inl ha))),
    hdf2, hi, h31, h33, h34, b', ts', some n', h32, hH2, ⟨hsl1.1, fun j hj hj' => ?_⟩, ?_⟩
  · -- the callee's footprint
    rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inl (.inr (.inl ha)))
    · exact .inl (hfrG a ha).2
    · exact .inr (.inl (.inr (.inr ha)))
  · rcases ha with ha | ha | ha
    · exact (hrt.2 a ha).imp_left .inl
    · exact .inl (callee_out hC hS96 hrsp ha).1
    · exact .inr (unm_of_kept hk0 ha)
  · -- the cut's regions: the frame, the `Vec`, the source form and the slot
    have hmap : (st1.data.dmem.get? (bb + BitVec.ofNat 64 j)).isSome := hk1 _ (hA.wf.mapped r bb sz hr j hj)
    have hr' : (head.regions g)[r]? = some (bb, sz) := hr
    by_cases h3 : r < 3
    · rcases hR with ho | hsc | hu
      · exact reg0_not_own hC hstd hrt h3 hr hj ho
      · exact scratch_miss hC hS96 hstd hrsp (fun r' h3' bb' n' hb' j' hj' hs => by
          have hb'' : (head.regions g)[r']? = some (bb', n') := hb'
          match r', h3', hb'' with
          | 3, _, hb'' =>
            cases hb''
            rw [e35, addr_add] at hs
            exact newBlk_not_stack hC (hnb _ (List.mem_append_left _ (buf_block_mem (b := b') (by omega))))
              (i := 24 * (l + (fs.take i).length) + j') (by rw [hti]; omega) hs) hr hj hsc
      · rw [Option.isNone_iff_eq_none.mp hu] at hmap; cases hmap
    · have hr3 : r = 3 := by
        have := regions_lt (B := head.toCut) (g' := g) hr'
        simp [head, loopCut, loopRs] at this
        omega
      subst hr3
      cases hr'
      rw [e35, addr_add] at hR hmap
      have hx := hnb _ (List.mem_append_left _ (buf_block_mem (b := b') (by omega)))
      have hjo : 24 * (l + (fs.take i).length) + j < 24 * b'.cap := by rw [hti]; omega
      rcases hR with ho | hsc | hu
      · exact (hx.2.2 _ hjo).2 ho
      · exact newBlk_not_stack hC hx hjo (callee_out hC hS96 hrsp hsc).2.2
      · rw [Option.isNone_iff_eq_none.mp hu] at hmap; cases hmap
  · -- `cl`'s aliases: the ghosts 4, 30, 31, 32, 35 as at `head`
    simp only [cl, loopCut, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [Env.base_eq (b := g 30) (n := 24) rfl]
      simp only [srcAt_eq, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      exact (loop_bases hA).1.symm
    · rw [Env.base_eq (b := g 35) (n := 24) rfl]
      simp only [dstAt_eq, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      exact (loop_bases hA).2.symm
  · -- the earlier clones, as before the call
    have hj2 : j < i := by rw [← hti]; exact hj
    refine (hsl1.2 j hj hj').move (fun t ht => ?_) fun p hp => ?_
    · rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hkeep _ (hbuf _ (by omega))
    · obtain ⟨x, hx, u, hu, rfl⟩ := InRegions.cases hp
      exact hkeep _ ⟨x, List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj', hx⟩),
        inRange_add hu⟩
  · -- the copy's words on the frame
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
    rw [hrdi] at hu0 hu8 hu16
    refine slice_one ⟨hh, hu0, hu8, ?_, hnode2, hent2.trans hent⟩
    unfold Clone.count at hu16
    rwa [hent] at hu16

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
