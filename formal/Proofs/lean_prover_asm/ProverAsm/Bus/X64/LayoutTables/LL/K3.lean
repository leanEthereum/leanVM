module

public import ProverAsm.Bus.X64.LayoutTables.LL.K2

/-!
# `layout_limb`: `a = b` set, the second `dying_next` and the return

The second `dying_next` (`kd2_step`) frees the constant's leaf: the record at the frame's 8 is gone, the result's
`col(a, 0)` and its blocks are kept (`KQ`: none of their bytes the runtime's, on the stack or in the leaf).
`ke2_step` returns with `col(a, 0)` (`exit_res`). `kpath` composes the path `a = b` from `kP` to the return: the
constant when `a` is unset, else `col(a, 0)`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP live_pairwise)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt HandleAt FrontAt HeadAt count restBlocks kvAt
  DyingNextPre DyingNextPost DyingNextSpec dyingNextLabel)
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-- The bytes a call keeps for the caller: the result's and the blocks `L`'s, none the runtime's, off the entry's
stack, data memory, and not in the leaf at `a`. -/
def KQ (S : Nat) (m0 : MachineData) (a : BitVec 64) (L : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) :
    Prop :=
  ∀ p, InRange (reg m0 .rdi) 24 p ∨ InRegions L p →
    ¬σ.own p ∧ ¬scratchRet m0 S p ∧ (d.dmem.get? p).isSome ∧ ¬InRange a 544 p

/-- A byte of a frame range is on the entry's stack. -/
theorem frame_scr (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {w n : Nat} (hwn : w + n ≤ 552)
    {p : BitVec 64} (hp : InRange (frB 544 m0 + BitVec.ofNat 64 w) n p) : scratchRet m0 S p := by
  have hC := ctx h hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨j, -, hj, rfl⟩ := frame_index hC (o := w) (l := n) (by omega) hp
  exact frame_stack hC (by rw [frame_toNat hC (by omega)]; omega) (by rw [frame_toNat hC (by omega)]; omega)

omit [Host] in
/-- The constant's leaf, its key's capacity word `0`: its only block. -/
theorem leaf_blocks {d : DataMem} {a : BitVec 64} {keys : List (Buf × List Nat × E)} (hl : keys.length = 1)
    (hn : NodeAt d 0 none (.mk a keys [])) (hcap : UsizeAt d (a + BitVec.ofNat 64 8) 0) :
    formBlocks (some (.mk a keys [])) = [(a, 544)] := by
  obtain ⟨kk, rfl⟩ : ∃ kk, keys = [kk] := by
    rcases keys with _ | ⟨kk, _ | ⟨_, _⟩⟩ <;> simp at hl
    exact ⟨kk, rfl⟩
  unfold NodeAt at hn
  obtain ⟨-, -, -, hk, -⟩ := hn
  have h0 : kk.1.cap = 0 := Tables.UsizeAt.unique (hk 0 (by simp)).1.1.1 (by simpa [off] using hcap)
  simp [formBlocks, Node.blocks, Node.size, Buf.block, h0]

/-- **The second `dying_next`**, from `kD2` to `kE2`: the constant's leaf freed, the record gone, `col(a, 0)` in the
result kept. -/
theorem kd2_step (hp : Placed code k) (hdn : DyingNextSpec rt Sd) (hSd : Sd + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kD2 (fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) rK [(g 52, 8), (g 53, 544)] g d ∧
      X2 m0 (g 51) (g 53) (g 52) (g 25).toNat d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 kE2 (fun g d =>
      Held rt σ0 m0 544 (PL m0 (P51 P)) (rL [] [8]) [(g 52, 8), (g 53, 544)] g d ∧
        X3 m0 (g 53) (g 52) (g 25).toNat d) g' st') st := by
  have hS : 544 ≤ S := by omega
  obtain ⟨hF, hX⟩ := hA.p
  have h22 := hF.2.1.1
  have hC := ctx h hS
  have hstd := (std_cut h hC hA (by decide) h22).regsOk
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨⟨keys, hl1, hit, -⟩, hf8, hcap, hcol, hht⟩ := hX
  obtain ⟨-, i0, i8, i16, i24, i64, -⟩ := hit
  rw [frontEdge_leaf] at i8 i24
  rw [count_leaf, hl1] at i64
  have hoff : ∀ j, off (frB 544 m0 + BitVec.ofNat 64 40) j = frB 544 m0 + BitVec.ofNat 64 (40 + j) := fun j => by
    rw [off, addr_add]
  rw [hoff] at i8 i16 i24 i64
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wKD2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr0, hr1, hr2⟩ := kd2_regs
  obtain ⟨u40, u48, u56, u64, u104⟩ := kd2_un
  have hw : writesWithin wKD2.S0 [(0, 0, 544)] = true := callOk2_within kd2_call
  have hF1 := l_keepQ h hS (c := kD2) (by decide) hA h22 hF (W := []) (fun _ h => nomatch h)
    (fun _ h => nomatch h) hm hw (by decide +kernel)
    (fun q hq h7 => absurd h7 (by simp at hq; subst hq; decide)) (by simp) (by simp [k_kept.2.2.2.2.2.2.2.2])
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrsi : reg st1.data .rsi = frB 544 m0 + BitVec.ofNat 64 40 := (hm.regs .rsi _ hr2).trans (hstd.ptr 40)
  have hrdi : reg st1.data .rdi = frB 544 m0 + BitVec.ofNat 64 160 := (hm.regs .rdi _ hr1).trans (hstd.ptr 160)
  -- the iterator's words, the constant's root word at the call
  have j40 := fword_leaf h hS (c := kD2) (by decide) hA h22 hm (by decide) u40 i0
  have j48 := fword_leaf h hS (c := kD2) (by decide) hA h22 hm (by decide) u48 i8
  have j56 := fword_leaf h hS (c := kD2) (by decide) hA h22 hm (by decide) u56 i16
  have j64 := fword_leaf h hS (c := kD2) (by decide) hA h22 hm (by decide) u64 i24
  have j104 := fword_leaf h hS (c := kD2) (by decide) hA h22 hm (by decide) u104 i64
  -- bytes off the entry's stack are kept
  have hkeep : ∀ p, ¬scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp =>
    frame_leaf_keep h hS (c := kD2) (by decide) hA h22 hm hw hp
  have j8 : UsizeAt st1.data.dmem (frB 544 m0 + BitVec.ofNat 64 8) (g 51).toNat :=
    UsizeAt.move hf8 ((keptK_same hA hm hb0 (by decide) k_kept.2.2.2.2.2.2.2.2).head (by omega))
  obtain ⟨-, -, -, σ, s, -, -, hnb, hat⟩ := hF
  have hblk : (g 51, 544) ∈ s.blocks rK := rec_blocks hat hf8
  have hnbA := hnb _ (List.mem_append_right _ hblk)
  have hnbP : ∀ x ∈ [(g 52, 8), (g 53, 544)], NewBlk σ0 m0 σ st.data x.1 x.2 := fun x hx =>
    hnb x (List.mem_append_left _ hx)
  have hkeepA : ∀ j < 544, st1.data.dmem.get? (g 51 + BitVec.ofNat 64 j) =
      st.data.dmem.get? (g 51 + BitVec.ofNat 64 j) := fun j hj =>
    hkeep _ (newBlk_byte hC (L := [(g 51, 544)]) (fun x hx => by simp at hx; subst hx; exact hnbA)
      (p := g 51 + BitVec.ofNat 64 j) ⟨(g 51, 544), List.mem_singleton_self _, inRange_add hj⟩).2.2.1
  have jcap : UsizeAt st1.data.dmem (g 51 + BitVec.ofNat 64 8) 0 := UsizeAt.move hcap fun i hi => by
    rw [addr_add]
    exact hkeepA (8 + i) (by omega)
  have hres : Same st.data.dmem st1.data.dmem (reg m0 .rdi) (reg m0 .rdi) 24 := fun i hi =>
    hkeep _ (res_mine h hC hi).2.2.1
  have hagP : Agree st.data.dmem st1.data.dmem [(g 52, 8), (g 53, 544)] := fun p hp =>
    hkeep _ (newBlk_byte hC hnbP hp).2.2.1
  have jcol : FormAt st1.data.dmem (reg m0 .rdi) (.term [(g 25).toNat] (eNew 1 0 0))
      (some (colN (g 53) (g 52) (g 25).toNat)) :=
    hcol.move hres (hagP.mono fun x hx => by
      simp [formBlocks, colN, Node.blocks, Node.size, Buf.block] at hx ⊢
      tauto)
  have jht : HeightsAt st1.data.dmem (reg m0 .rdi) 1 0 := Tables.HeightsAt.move_one hht hres
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 544 := by
    have e : rspOf st1.data = frB 544 m0 + BitVec.ofNat 64 0 := (hm.regs .rsp _ hr0).trans (hstd.ptr 0)
    rw [e]
    exact BitVec.add_zero _
  have hstepE : ∀ {s : GShape} {keys' : List (Buf × List Nat × E)}, s.forms = [some (.mk (g 51) keys' [])] →
      keys'.length = 1 → (frE s).step = (.taken, none, [(g 51, 544)]) := by
    intro s keys' ht hl
    have hfr : frE s = .edge (.mk (g 51) keys' []) 0 1 := by simp [frE, ht]
    have hc : ¬1 < count (.mk (g 51) keys' []) := by rw [count_leaf, hl]; exact Nat.lt_irrefl 1
    have h1 : Front.step (.edge (.mk (g 51) keys' []) 0 1) =
        (.taken, none, LayoutOf.DyingNext.pathBlocks (.mk (g 51) keys' []) 1) := by
      simp [Front.step, hc]
    rw [hfr, h1, pathBlocks_leaf]
  refine Eventually.mono (Limb.held_callXD (l := dyingNextLabel)
    (Pc := fun σ s d => DyingNextPre rt Sd σ (frE s) d ∧ KQ S m0 (g 51) [(g 52, 8), (g 53, 544)] σ d ∧
      (g 51, 544) ∈ σ.live)
    (Qc := fun σ s d d' => DyingNextPost rt Sd σ (frE s) d d' ∧ KQ S m0 (g 51) [(g 52, 8), (g 53, 544)] σ d ∧
      (g 51, 544) ∈ σ.live)
    (fun σ s m hm' => Eventually.mono (hdn σ (frE s) m hm'.1) fun _ hx => .inl ⟨hx.1, hx.2.1, hx.2.2, hm'.2⟩)
    hC (d := 0) (Sr := Sd) (by decide) (by omega) (B := kE2) (p := 7) (by decide) rfl (r := rK) (rk := rL [] [8])
    (r' := rL [] [8]) hA hstd hm hpc hF1 (σs := []) (res := []) (resM := dnRes) (ws := [(40, 32), (104, 8), (160, 24)])
    (by decide) (lim := [(0, 0, 544)]) kd2_call (by decide +kernel) hr0 (by simp [recs_rL]) (recsIn_rL (by simp))
        (by simp)
    (fun d2 q hq => by simp [kE2, withRes, mk] at hq)
    (padF := fun g => [(g 52, 8), (g 53, 544)]) (hpad := fun d2 => by
      simp only [gC_dn (show 52 < 60 by decide), gC_dn (show 53 < 60 by decide)]; rfl) ?_ ?_
    (Q := fun g' => PL m0 (P51 P) g' ∧ g' 52 = g 52 ∧ g' 53 = g 53 ∧ g' 25 = g 25) (fun d2 => by
      obtain ⟨h22', hPg, h51⟩ := hF1.2.1
      have hk := keep_gC (k := k) (σs := []) (res := []) (resM := dnRes) (c := kD2) (d := st.data) (d2 := d2)
        (by simp) (by simp) (by simp [dnRes]) hP ⟨h22', hPg⟩
      exact ⟨⟨hk.1, hk.2, by rw [gC_dn (by decide)]; exact h51⟩, by rw [gC_dn (by decide)]; rfl,
        by rw [gC_dn (by decide)]; rfl, by rw [gC_dn (by decide)]; rfl⟩)
    (X := X3 m0 (g 53) (g 52) (g 25).toNat) ?_)
    fun st2 hx => ?_
  · -- `dying_next`'s precondition, the bytes it keeps
    intro σ s hrt hperm hnb hat hrsp1' hk hdf
    obtain ⟨keys', ht, hl1', hn, -⟩ := rec_tree hat j8
    have hfr : frE s = .edge (.mk (g 51) keys' []) 0 1 := by simp [frE, ht]
    have hblk' : (g 51, 544) ∈ s.blocks rK := rec_blocks hat j8
    have hmem : (g 51, 544) ∈ [(g 52, 8), (g 53, 544)] ++ s.blocks rK := List.mem_append_right _ hblk'
    have hlive : (g 51, 544) ∈ σ.live := hperm.mem_iff.mpr (List.mem_append_left _ hmem)
    have hpw := live_pairwise hrt hperm
    have hbs : Front.blocks (.edge (.mk (g 51) keys' []) 0 1) = [(g 51, 544)] := restBlocks_leaf _ _ _
    rw [hfr]
    refine ⟨dn_pre h hSd hrt hk hdf (by rw [hrsp1']; exact BitVec.add_zero _) hrsi hrdi ?_ (fun b hb => ?_)
      (by rw [hbs]; exact List.pairwise_singleton _ _), fun p hp => ?_, hlive⟩
    · have hn' := hn
      unfold NodeAt at hn'
      obtain ⟨hl11, h538, h0, -, -, -⟩ := hn'
      refine ⟨by simp [count_leaf, hl1'], j40, by rw [hoff, frontEdge_leaf]; exact j48, by rw [hoff]; exact j56,
        by rw [hoff, frontEdge_leaf]; exact j64, by rw [hoff, count_leaf, hl1']; exact j104, ?_⟩
      rw [LayoutOf.DyingNext.frontAt_mk]
      exact ⟨⟨hl11, h538, h0⟩, fun _ => ⟨rfl, by omega⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
    · rw [hbs, List.mem_singleton] at hb
      subst hb
      exact ⟨hlive, hnb _ hmem, by simp⟩
    · rcases hp with hp | hp
      · have hnw : NoWrap (reg m0 .rdi) 24 := (res_off h).1.1
        unfold NoWrap at hnw
        rw [inRange_iff hnw] at hp
        obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
        have hmi := res_mine h hC hi
        exact ⟨mine_not_own hrt hmi, hmi.2.2.1, hk.getRt hmi.2.1 hmi.1, fun hin => mine_not_new (L := [(g 51, 544)])
          (fun x hx => by simp at hx; subst hx; exact hnb _ hmem) hmi ⟨_, List.mem_singleton_self _, hin⟩⟩
      · have hb := newBlk_byte hC (fun x hx => hnb x (List.mem_append_left _ hx)) hp
        refine ⟨hb.2.1, hb.2.2.1, hb.2.2.2, fun hin => ?_⟩
        obtain ⟨x, hx, hxp⟩ := hp
        exact Tables.apart_ne ((List.pairwise_append.mp hpw).2.2 x hx _ hblk') (hnb x (List.mem_append_left _ hx)).2.1
          (hnb _ hmem).2.1 hxp hin
  · -- the call's footprint: the constant's record gone with its leaf
    intro s hat
    obtain ⟨keys', ht, hl1', hn, -⟩ := rec_tree hat j8
    obtain ⟨s0, hat0, -, hbl, -⟩ := Arith.gat_popLast (rk := rL [] [8]) (a := (8, constant 0)) hat
    have hfb : formBlocks (s.forms.getD 0 none) = [(g 51, 544)] := by
      rw [ht]
      exact leaf_blocks hl1' hn jcap
    have hbl' : s.blocks rK = s0.blocks (rL [] [8]) ++ [(g 51, 544)] := by
      rw [← hfb]
      exact hbl
    refine ⟨s0, [(g 51, 544)], [], hat0, by rw [hbl']; exact List.perm_append_comm,
      Arith.blkIn_short (by decide) (by decide), fun σ d2 hq => ?_⟩
    obtain ⟨hq, -, hlive⟩ := hq
    obtain ⟨σ', hpost, hno, hlv, -, -, hdf2, hhk⟩ := hq
    rw [hstepE ht hl1'] at hpost hlv
    refine ⟨σ', [], _, hpost, fun a ha => ?_, fun a ha hng => hno a ?_, ⟨[(g 51, 544)], [], [],
      ⟨σ.live.erase (g 51, 544), List.perm_cons_erase hlive, by rw [hlv]; rfl⟩, by simp, by simp⟩,
      fun b hb => by simp at hb, hdf2, hhk, fun _ hat' => ⟨s0, hat', by simp⟩⟩
    · rw [hrsi, hrdi] at ha
      rcases ha with ha | ha | ha | ⟨b, hb, hab⟩
      · exact .inl ⟨(40, 32), by simp, ha⟩
      · rw [hoff] at ha
        exact .inl ⟨(104, 8), by simp, ha⟩
      · exact .inl ⟨(160, 24), by simp, ha⟩
      · exact .inr ⟨b, hb, hab⟩
    · rw [hrsi, hrdi] at ha ⊢
      rcases ha with ha | ha | ha | ⟨b, hb, hab⟩
      · exact .inl (by unfold InRange at ha ⊢; omega)
      · exact .inl (inRange_shift (j := 64) (n := 8) ha (by decide))
      · exact .inr ha
      · exact absurd ⟨b, hb, hab⟩ hng
  · -- after the call: the handle null, `col(a, 0)` kept
    intro σ s sk d2 hat _ hq _
    obtain ⟨keys', ht, hl1', -, -⟩ := rec_tree hat j8
    obtain ⟨hq, hkq, -⟩ := hq
    obtain ⟨σ', hpost, -, -, -, hh, -⟩ := hq
    rw [hstepE ht hl1'] at hpost hh
    have hso : ∀ p, InRange (reg m0 .rdi) 24 p ∨ InRegions [(g 52, 8), (g 53, 544)] p →
        d2.dmem.get? p = st1.data.dmem.get? p := fun p hp => by
      obtain ⟨hown, hscr, hsome, hleaf⟩ := hkq p hp
      refine hpost.2.2.2.1 p ?_
      rintro (h1 | h1 | h1 | h1)
      · exact hown h1
      · exact hscr (callee_out hC (Sr := Sd) (by omega) hrsp1 h1).2.2
      · rw [hrsi, hrdi] at h1
        rcases h1 with h1 | h1 | h1 | ⟨b, hb, hab⟩
        · exact hscr (frame_scr h hS (w := 40) (n := 32) (by decide) h1)
        · rw [hoff] at h1
          exact hscr (frame_scr h hS (w := 104) (n := 8) (by decide) h1)
        · exact hscr (frame_scr h hS (w := 160) (n := 24) (by decide) h1)
        · simp only [List.mem_singleton] at hb
          subst hb
          exact hleaf hab
      · rw [← Option.not_isSome, hsome] at h1
        exact absurd h1 (by decide)
    have hres2 : Same st1.data.dmem d2.dmem (reg m0 .rdi) (reg m0 .rdi) 24 := fun i hi =>
      hso _ (.inl (inRange_add hi))
    have hag2 : Agree st1.data.dmem d2.dmem [(g 52, 8), (g 53, 544)] := fun p hp => hso p (.inr hp)
    rw [hrdi] at hh
    refine ⟨hh, jcol.move hres2 (hag2.mono fun x hx => by
      simp [formBlocks, colN, Node.blocks, Node.size, Buf.block] at hx ⊢
      tauto), Tables.HeightsAt.move_one jht hres2⟩
  · rcases hx with hx | ⟨g', hA'⟩
    · exact .inl hx
    · obtain ⟨⟨hdf, ⟨hPL, h52, h53, h25⟩, rest⟩, hX⟩ := hA'.p
      refine .inr ⟨g', hA'.withP ⟨⟨hdf, hPL, rest⟩, ?_⟩⟩
      rw [h52, h53, h25]
      exact hX

/-- **The return when the result already holds `f`**, of height `0`, from a cut with no record: the blocks the code
filled (`pad`) are `f`'s tree's; the leaf writes nothing. -/
theorem exit_res (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {c : Cut2} (hc : Std c = true)
    {Q : (Nat → BitVec 64) → Prop} {hz : List Nat} {pad : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {f : (Nat → BitVec 64) → FormRs} {n : (Nat → BitVec 64) → Option Node} {g : Nat → BitVec 64} {st : MachineState}
    (hpad : (pad g).Perm (formBlocks (n g)))
    (hA : AtLL k S σ0 m0 c (fun g d => Held rt σ0 m0 544 Q (rL [] hz) (pad g) g d ∧
      FormAt d.dmem (reg m0 .rdi) (f g) (n g) ∧ HeightsAt d.dmem (reg m0 .rdi) 1 0) g st) (h22 : MissG m0 g)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hex : exitOk 544 c.toCut Sy (.var 16) [] = true) (hx : ExOk 544 [1] c [] = true) :
    Done rt S σ0 (f g) m0 st' := by
  have hC := ctx h hS
  have hstdC := std_cut h hC hA hc h22
  have hb1 := res_region hc hA (d := st.data)
  obtain ⟨⟨hdf, -, -, σ, s, hrt, hperm, hnb, hat⟩, hres, hht⟩ := hA.p
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
  have hdm : st'.data.dmem = st.data.dmem := nowrite_dmem hA hm (exitOk_within hex)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtOk rt σ0 m0 σ st'.data :=
    ⟨by rw [hdm]; exact hrt.1, hrt.2, fun p hp hn => by rw [hdm]; exact hrt.hole p hp hn, hrt.threads⟩
  have ht0 : s.t = [] := List.length_eq_zero_iff.mp hat.1.1.1
  have hv0 : s.vecs = [] := List.length_eq_zero_iff.mp hat.1.2.1
  have hf0 : s.forms = [] := List.length_eq_zero_iff.mp hat.2.2.2.1
  have hbs : s.blocks (rL [] hz) = [] := by simp [GShape.blocks, Tables.tabsBlocks, ht0, hv0, hf0]
  rw [hbs, List.append_nil] at hperm hnb
  have hfr := exit_frame (R := InRange (reg m0 .rdi) 24) hC hA hstdC (fun i hi b n hb j hj => by
      rw [List.mem_singleton] at hi
      subst hi
      have hb' : (c.envAt k g st.data).regions[1]? = some (b, n) := hb
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact inRange_add hj) hx e4
  refine .inl ⟨e1, e2, post_of h hC hrt' (hperm.trans (hpad.append_right _))
    (fun x hx => (hnb x (hpad.mem_iff.mpr hx)).kept hk) (by rw [hdm]; exact hres) (by rw [hdm]; exact hht) e3 hfr
    ((df_leaf hm).trans hdf)⟩

/-- **After the second `dying_next`**: the handle null, the return with `col(a, 0)`. -/
theorem ke2_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 kE2 (fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) (rL [] [8]) [(g 52, 8), (g 53, 544)] g d ∧
      X3 m0 (g 53) (g 52) (g 25).toNat d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 (.term [(g 25).toNat] (eNew 1 0 0)) m0) st := by
  obtain ⟨hF, hh, hcol, hht⟩ := hA.p
  have h22 := hF.2.1.1
  have k160 := kword h hS (c := kE2) (by decide) hA h22 (w := 160) (v := .var 60) (by decide)
  have h60 : g 60 = 0 := bv_of_toNat (Tables.UsizeAt.unique k160 hh) rfl
  have hA' := hA.withP (P' := fun g d => Held rt σ0 m0 544 (PL m0 (P51 P)) (rL [] [8]) [(g 52, 8), (g 53, 544)] g d ∧
    FormAt d.dmem (reg m0 .rdi) (.term [(g 25).toNat] (eNew 1 0 0)) (some (colN (g 53) (g 52) (g 25).toNat)) ∧
    HeightsAt d.dmem (reg m0 .rdi) 1 0) ⟨hF, hcol, hht⟩
  refine At2.walk hp hA' (cuts := cuts) (jt := jt) wKE2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hpad : [(g 52, 8), (g 53, 544)].Perm (formBlocks (some (colN (g 53) (g 52) (g 25).toNat))) := by
      have := List.Perm.swap (g 53, 544) (g 52, 8) []
      simpa [formBlocks, Node.blocks, Node.size, Buf.block] using this
    exact exit_res h hS (c := kE2) (by decide) (pad := fun g => [(g 52, 8), (g 53, 544)])
      (f := fun g => .term [(g 25).toNat] (eNew 1 0 0)) (n := fun g => some (colN (g 53) (g 52) (g 25).toNat)) hpad hA'
      h22 hm hpc ke2_exit (by decide)
  · exfalso
    have := (zero_test (.var 60) hc.1).mpr h60
    cases this

/-- `HMal`'s facts `P`, whichever its result. -/
theorem hmal_p {Q : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {j n : Nat}
    {g : Nat → BitVec 64} {d : MachineData} (h : HMal rt σ0 m0 544 Q r pad j n g d) : Q g := by
  rcases h with ⟨-, hH⟩ | ⟨-, hH⟩ <;> exact hH.2.1

/-- **`a = b`, from `kP` to the return**: the constant when `a` is unset (`hF0`), else `col(a, 0)` (`hF1`, `a`'s value
ghost 25 at any ghosts of `P`). -/
theorem kpath (hp : Placed code k) {Sm : Nat} (hmal : MallocSpec rt Sm) (hSm : Sm + 544 ≤ S)
    (hdn : DyingNextSpec rt Sd) (hSd : Sd + 544 ≤ S) (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P)
    {F : FormRs} (hF0 : ∀ g, P g → ¬ASet g → F = constant 0)
    (hF1 : ∀ g g', P g → P g' → ASet g → F = .term [(g' 25).toNat] (eNew 1 0 0)) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtLL k S σ0 m0 kP (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL []) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 F m0) st := by
  have hS : 544 ≤ S := by omega
  refine Eventually.bind (kp_step hp hmal hSm h hP hA) fun st1 ⟨g1, hA1⟩ => ?_
  refine Eventually.bind (km1_step hp h hS hA1 (hmal_p hA1.p).1) fun st2 hx => ?_
  rcases hx with hx | ⟨g2, hA2⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kn1_step (P := P51 P) hp h hS hA2) fun st3 hx => ?_
  rcases hx with ⟨hna, g3, hA3⟩ | ⟨hsa, g3, hA3⟩
  · have hc := kc_step hp h hS hA3
    rwa [← hF0 g2 hA2.p.2.1.2.1 hna] at hc
  have hP2 : P g2 := hA2.p.2.1.2.1
  refine Eventually.bind (kq_step hp hmal hSm h hP hA3) fun st4 ⟨g4, hA4⟩ => ?_
  refine Eventually.bind (km2_step hp h hS hA4 (hmal_p hA4.p).1) fun st5 hx => ?_
  rcases hx with hx | ⟨g5, hA5⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kn2_step hp hmal hSm h hP hA5) fun st6 ⟨g6, hA6⟩ => ?_
  refine Eventually.bind (km3_step hp h hS hA6 (hmal_p hA6.p).1) fun st7 hx => ?_
  rcases hx with hx | ⟨g7, hA7⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (kn3_step hp h hS hA7) fun st8 ⟨g8, hA8⟩ => ?_
  refine Eventually.bind (kd1_step hp hdn hSd h hP hA8) fun st9 hx => ?_
  rcases hx with hx | ⟨g9, hA9⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (ke1_step hp h hS hA9) fun st10 ⟨g10, hA10⟩ => ?_
  refine Eventually.bind (kf1_step hp h hS hA10) fun st11 ⟨g11, hA11⟩ => ?_
  refine Eventually.bind (kd2_step hp hdn hSd h hP hA11) fun st12 hx => ?_
  rcases hx with hx | ⟨g12, hA12⟩
  · exact .done _ (.inr hx)
  have he := ke2_step hp h hS hA12
  rwa [← hF1 g2 g12 hP2 hA12.p.1.2.1.2.1 hsa] at he

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
