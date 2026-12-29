module

public import ProverAsm.Bus.X64.LayoutTables.Tables.DFacts
import Elf.X64.Sym.Cfg.RtPost

/-!
# `tables`' drops before `h343`: one `drop_glue::<[Form]>`

`drop_call`: at a cut of phase H's frame with `FStage (t :: ts)`, the leaf calls `drop_glue::<[Form]>` on `t`'s
forms (`DropFormsSpec`); at the call's return `DStage`: `t`'s trees are freed, its header and buffer remain.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The callee's stack does not wrap around. -/
theorem stack_noWrap (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {d : MachineData}
    (hd : rspOf d = fr0 m0) : NoWrap (rspOf d - BitVec.ofNat 64 Sr) (Sr + 8) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold NoWrap
  rw [hd, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  omega

/-- A new block is apart from the callee's stack. -/
theorem newBlk_apart_stack (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d d1 : MachineData}
    (hd : rspOf d1 = fr0 m0) {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ d b n) (hn : 0 < n) :
    Apart b n (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8) :=
  apart_of_pt hn (by omega) fun i hi j hj he => NewBlk.not_stack hpre hb hi (by
    rw [he]
    exact (rtPre_callee_stack (pre_rt hpre) hSr hd (inRange_add hj)).1)

omit [Host] in
/-- `RtPost` with a larger write set. -/
theorem RtPost.mono [Kraken.Labels] {σ σ' : RtState} {G G' : BitVec 64 → Prop} {d1 d2 : MachineData}
    (h : RtPost rt Sr σ σ' G d1 d2) (hG : ∀ a, G a → G' a) : RtPost rt Sr σ σ' G' d1 d2 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h' => h'.imp_right (Or.imp_right (Or.imp_left (hG a))),
    fun a h' => (h.2.2.2.2.1 a h').imp_right (Or.imp_right (hG a)), h.got, h.threads⟩

/-- **What a call that frees the blocks `F` may write** (its memory, its scratch stack, `F`, what was not data
memory), entered at the frame's base: no byte of the caller's and none of the new live blocks `K`, apart from
`F`. -/
theorem rc_split_rt (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    {F K : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ F ++ K, NewBlk σ0 m0 σ d1 x.1 x.2) (hl : ∀ x ∈ K, x ∈ σ.live)
    (hFK : ∀ x ∈ F, ∀ y ∈ K, Apart x.1 x.2 y.1 y.2) {a : BitVec 64}
    (h : σ.own a ∨ scratch d1 Sr a ∨ InRegions F a ∨ (d1.dmem.get? a).isNone) :
    ¬Mine σ0 S m0 a ∧ ¬InRegions K a := by
  have hK : ∀ {y}, y ∈ K → NewBlk σ0 m0 σ d1 y.1 y.2 := fun hy => hnb _ (List.mem_append_right _ hy)
  have hin : ∀ {y}, y ∈ K → InRange y.1 y.2 a → ∃ i < y.2, a = y.1 + BitVec.ofNat 64 i := fun hy hya => by
    have hnwy := (hK hy).2.1
    unfold NoWrap at hnwy
    have hya' := (inRange_iff hnwy).mp hya
    exact addr_of_range hya'.1 hya'.2
  rcases h with h | h | ⟨x, hx, hxa⟩ | h
  · exact ⟨fun hm' => hm'.not_own hrt h, fun ⟨y, hy, hya⟩ => (safe_live hrt (hl y hy) hya).1 h⟩
  · refine ⟨fun hm' => (callee_out hpre hSr hrsp h).2 hm' rfl, fun ⟨y, hy, hya⟩ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hin hy hya
    exact NewBlk.not_stack hpre (hK hy) hi (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
  · have hbx := hnb x (List.mem_append_left _ hx)
    exact ⟨(newBlk_byte (S := S) hnb ⟨x, List.mem_append_left _ hx, hxa⟩).2.2.1, fun ⟨y, hy, hya⟩ =>
      apart_ne (hFK x hx y hy) hbx.2.1 (hK hy).2.1 hxa hya⟩
  · refine ⟨fun hm' => ?_, fun ⟨y, hy, hya⟩ => ?_⟩
    · have := hk0.getRt hm'.not_own0 hm'.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · obtain ⟨i, hi, rfl⟩ := hin hy hya
      have := (hK hy).1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- `rc_split_rt` for a caller that states `Kept` of the entry's data memory (`Tables.B`, not yet ported). -/
theorem rc_split (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) {σ : RtState} {d1 : MachineData}
    (hrsp : rspOf d1 = fr0 m0) (hk0 : Kept m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    {F K : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ F ++ K, NewBlk σ0 m0 σ d1 x.1 x.2) (hl : ∀ x ∈ K, x ∈ σ.live)
    (hFK : ∀ x ∈ F, ∀ y ∈ K, Apart x.1 x.2 y.1 y.2) {a : BitVec 64}
    (h : σ.own a ∨ scratch d1 Sr a ∨ InRegions F a ∨ (d1.dmem.get? a).isNone) :
    ¬Mine σ0 S m0 a ∧ ¬InRegions K a :=
  rc_split_rt hpre hSr hrsp hk0.toRel hrt hnb hl hFK h

/-- **After a call that frees the blocks `F`**: the runtime's state, and the other new blocks `K` still new. -/
theorem post_split_rt {σ σ' : RtState} {d1 d2 : MachineData} {F K : List (BitVec 64 × Nat)}
    (hpost : RtPostFree rt Sr σ σ' (InRegions F) d1 d2) (hh : HoleKept d1 d2)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    (hnb : ∀ x ∈ F ++ K, NewBlk σ0 m0 σ d1 x.1 x.2) (hFK : ∀ x ∈ F, ∀ y ∈ K, Apart x.1 x.2 y.1 y.2) :
    RtOk rt σ0 m0 σ' d2 ∧ ∀ x ∈ K, NewBlk σ0 m0 σ' d2 x.1 x.2 := by
  refine ⟨⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hh,
        hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩, fun x hx => ?_⟩
  · rcases hpost.owns a h with h | h | ⟨x, hx, hxa⟩
    · exact hrt.2 a h
    · exact hk0.isNoneRt h
    · exact (newBlk_byte (S := 0) hnb ⟨x, List.mem_append_left _ hx, hxa⟩).1
  · have hbx := hnb x (List.mem_append_right _ hx)
    refine ⟨fun i hi => hpost.keepFree.getRt (fun h => h.elim (hbx.2.2 i hi).2 fun ⟨y, hy, hya⟩ =>
      apart_ne (hFK y hy x hx) (hnb y (List.mem_append_left _ hy)).2.1 hbx.2.1 hya (inRange_add hi)) (hbx.1 i hi),
      hbx.2.1,
      fun i hi => ⟨(hbx.2.2 i hi).1, fun ho' => ?_⟩⟩
    rcases hpost.owns _ ho' with h | h | ⟨y, hy, hya⟩
    · exact (hbx.2.2 i hi).2 h
    · have := hbx.1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact apart_ne (hFK y hy x hx) (hnb y (List.mem_append_left _ hy)).2.1 hbx.2.1 hya (inRange_add hi)

/-- `post_split_rt` for a caller that states `Kept` of the entry's data memory (`Tables.B`, not yet ported). -/
theorem post_split {σ σ' : RtState} {d1 d2 : MachineData} {F K : List (BitVec 64 × Nat)}
    (hpost : RtPostFree rt Sr σ σ' (InRegions F) d1 d2) (hh : HoleKept d1 d2)
    (hk0 : Kept m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    (hnb : ∀ x ∈ F ++ K, NewBlk σ0 m0 σ d1 x.1 x.2) (hFK : ∀ x ∈ F, ∀ y ∈ K, Apart x.1 x.2 y.1 y.2) :
    RtOk rt σ0 m0 σ' d2 ∧ ∀ x ∈ K, NewBlk σ0 m0 σ' d2 x.1 x.2 :=
  post_split_rt hpost hh hk0.toRel hrt hnb hFK

/-- **`drop_glue::<[Form]>` of the temporary `t`**, from a cut `A` of phase H's frame to `B`: `FStage (t :: ts)`
before, `DStage` after, with `X` of the ghosts. -/
theorem drop_call (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAr : A.rs = rsH) (hBr : B.rs = rsH)
    (hBal : B.aliases = []) (hBb : B.bounds = alignedH)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P g st) {t : Temp} {ts : List Temp} (hF : FStage rt σ0 m0 (t :: ts) g st.data)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call dropFormsLabel B.i))
    {σs : List (Nat × Sym)} (hok : callOk2 σs [] [] A B 7 Sy [(0, 0, 2064)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ []).all (covered σs (exOf [] []) A B) = true)
    (h17' : ∀ d2, gC σs [] [] (A.envAt k g st.data) d2 17 = g 17)
    (h22 : ∀ d2, gC σs [] [] (A.envAt k g st.data) d2 22 = g 22)
    (hrsp : rspOf st1.data = fr0 m0) (hrdi : reg st1.data .rdi = t.s.buf.ptr)
    (hrsi : (reg st1.data .rsi).toNat = t.fs.length)
    (hun : (recsD.all fun q => untouched Sy 0 q.1 q.2) = true)
    {X : (Nat → BitVec 64) → Prop} (hX : ∀ d2, X (gC σs [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g d => DStage rt σ0 m0 t.o t.s.buf ts g d ∧ X g) g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hdf, ⟨h22a, h22b⟩, σ, s, hrt, hperm, hnb, ht⟩, htm⟩ := hF
  set E0 := A.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have h17 := (base0 hA hA0).1
  obtain ⟨hfs, hlen, ho⟩ := htm t List.mem_cons_self
  have hhdr := hfs.1
  have hcap : t.s.buf.cap ≠ 0 := by have := hhdr.2.2.2.1; omega
  have hblkB : t.s.buf.block 24 = [(t.s.buf.ptr, 24 * t.s.buf.cap)] := by simp [Buf.block, hcap]
  -- the blocks: `F` the trees', `K` the others new
  let F := t.s.forms.flatMap formBlocks
  let K := (t.s.buf.block 24 ++ tempBlocks ts) ++ hBlocks g s
  have hL : (tempBlocks (t :: ts) ++ hBlocks g s).Perm (F ++ K) := List.perm_iff_count.mpr fun a => by
    simp only [F, K, tempBlocks, FormsShape.blocks, List.flatMap_cons, List.count_append]
    omega
  have hpermFK : σ.live.Perm ((F ++ K) ++ σ0.live) := hperm.trans (hL.append_right _)
  have hnbFK : ∀ x ∈ F ++ K, NewBlk σ0 m0 σ st.data x.1 x.2 := fun x hx => hnb x (hL.mem_iff.mpr hx)
  have hliveFK : ∀ x ∈ F ++ K, x ∈ σ.live := fun x hx => hpermFK.mem_iff.mpr (List.mem_append_left _ hx)
  have hpw : (F ++ K).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := live_pairwise hrt hpermFK
  have hFK : ∀ x ∈ F, ∀ y ∈ K, Apart x.1 x.2 y.1 y.2 := (List.pairwise_append.mp hpw).2.2
  have hBK : (t.s.buf.ptr, 24 * t.s.buf.cap) ∈ K := by simp [K, hblkB]
  have hBF : ∀ x ∈ F, Apart t.s.buf.ptr (24 * t.s.buf.cap) x.1 x.2 := fun x hx => apart_symm (hFK x hx _ hBK)
  have hBnb := hnbFK _ (List.mem_append_right _ hBK)
  -- a byte of a new block is not the caller's
  have hnotMine : ∀ {x}, x ∈ F ++ K → ∀ {p}, InRange x.1 x.2 p → ¬Mine σ0 S m0 p :=
    fun hx _ hp => (newBlk_byte (S := S) hnbFK ⟨_, hx, hp⟩).2.2.1
  have h22K : (g 22, 624) ∈ K := by simp [K, hBlocks]
  have hblk := region6_live hAr (g := g) (hliveFK _ (List.mem_append_right _ h22K))
  -- the leaf
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hs1 := hm.sameOutside_within hA.wf (callOk2_within hok)
  have hrt1 : RtOk rt σ0 m0 σ st1.data :=
    RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha =>
      lim_safe hpre hS hA hA0 hrt (lim := [(0, 0, 2064)]) rfl hblk ha
  have hagL : Agree st.data.dmem st1.data.dmem (F ++ K) := fun p ⟨x, hx, hp⟩ => hs1 p fun hl =>
    hnotMine hx hp (frame_lim hpre hS hA hA0 (by decide) hl)
  have hunH : ((recsH 280).all fun q => untouched Sy 0 q.1 q.2) = true := by
    simp only [recsD, List.all_append, Bool.and_eq_true] at hun
    exact hun.1
  have ht1 := HTables.leaf hA hA0 hm ht (by decide) hunH (hagL.mono fun x hx => by simp [K, hBlocks, hx])
  have htm1 := Temps.leaf hA hA0 hm (fun u hu => htm u (List.mem_cons_of_mem _ hu)) hun
    (hagL.mono fun x hx => by simp [K, hx])
  have hhdr1 : VecHdrAt st1.data.dmem (off (fr0 m0) t.o) t.s.buf t.fs.length :=
    hhdr.move (untouched_same hm hb0 (recsD_frame ho) (List.all_eq_true.mp hun _ ho))
  have hfs1 : FormsAt st1.data.dmem (off (fr0 m0) t.o) t.fs t.s :=
    hfs.move (untouched_same hm hb0 (recsD_frame ho) (List.all_eq_true.mp hun _ ho))
      (hagL.mono fun x hx => by
        simp only [FormsShape.blocks, List.mem_append] at hx
        rcases hx with hx | hx
        · simp [K, tempBlocks, FormsShape.blocks, hx]
        · exact List.mem_append_left _ hx)
  -- `drop_glue`'s precondition
  have hFnw : ∀ x ∈ F, NoWrap x.1 x.2 := fun x hx => (hnbFK x (List.mem_append_left _ hx)).2.1
  have hsl : 24 * t.fs.length ≤ 24 * t.s.buf.cap := Nat.mul_le_mul_left _ hhdr.2.2.2.1
  have hPc : DropFormsPre rt Sr σ t.fs t.s.forms st1.data := by
    refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt1, hm.df.trans hdf, hrsi, hfs.2.1,
      fun i hi hi' => by rw [hrdi]; exact hfs1.2.2 i hi hi', fun x hx => ⟨hliveFK x (List.mem_append_left _ hx),
        fun i hi => hk1 _ ((hnbFK x (List.mem_append_left _ hx)).1 i hi), hFnw x hx⟩, ?_, ?_⟩
    · -- the slice is in the buffer's live block
      intro p ⟨r, hr, hp⟩
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi] at hp
      have hnw : t.s.buf.ptr.toNat + 24 * t.s.buf.cap ≤ 2 ^ 64 := hBnb.2.1
      have hlc := hhdr.2.2.2.1
      have hp' := (inRange_iff (show t.s.buf.ptr.toNat + 24 * t.fs.length ≤ 2 ^ 64 by omega)).mp hp
      exact (safe_live hrt1 (hliveFK _ (List.mem_append_right _ hBK))
        (show InRange t.s.buf.ptr (24 * t.s.buf.cap) p from (inRange_iff hnw).mpr (by omega))).1
    · -- the slice, the stack and the trees' blocks are apart
      have hBnw : t.s.buf.ptr.toNat + 24 * t.s.buf.cap ≤ 2 ^ 64 := hBnb.2.1
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.singleton_append] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · show NoWrap (reg st1.data .rdi) (24 * t.fs.length)
          rw [hrdi]
          unfold NoWrap
          omega
        rcases List.mem_cons.mp hr with rfl | hr
        · exact stack_noWrap hpre hSr hrsp
        · exact hFnw r hr
      · simp only [List.singleton_append, List.pairwise_cons]
        refine ⟨fun y hy => ?_, fun y hy => ?_, (List.pairwise_append.mp hpw).1⟩
        · rw [hrdi]
          rcases List.mem_cons.mp hy with rfl | hy
          · have hpos : 0 < t.fs.length := hlen
            exact apart_sub (newBlk_apart_stack hpre hSr hrsp hBnb (by omega)) hsl
          · exact apart_sub (hBF y hy) hsl
        · have hy' := List.mem_append_left K hy
          exact apart_symm (newBlk_apart_stack hpre hSr hrsp (hnbFK y hy')
            (FormsShape.blocks_pos (s := t.s) (by
              simp only [FormsShape.blocks, List.mem_append]
              exact .inr hy)))
  -- the call
  have hnb1 : ∀ x ∈ F ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => (hnbFK x hx).kept hk1
  have hRc : ∀ {a}, σ.own a ∨ scratch st1.data Sr a ∨ InRegions F a ∨ (st1.data.dmem.get? a).isNone →
      ¬Mine σ0 S m0 a ∧ ¬InRegions K a := fun h =>
    rc_split_rt hpre hSr hrsp hk0 hrt1 hnb1 (fun y hy => hliveFK y (List.mem_append_right _ hy)) hFK h
  refine Eventually.mono (At2.call hA hm hpc (hdrop σ t.fs t.s.forms) hPc rfl
    (σ := σs) (res := []) (resM := []) (p := 7) (lim := [(0, 0, 2064)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions F a ∨ (st1.data.dmem.get? a).isNone)
    hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨σ', hpost, hlv, hdf2, hhk⟩
  have hframe := hpost.frame
  have hlive2 : σ'.live.Perm (K ++ σ0.live) :=
    (List.perm_append_left_iff F).mp (hlv.symm.trans (by rw [← List.append_assoc]; exact hpermFK))
  obtain ⟨hrt2, hnbK⟩ := post_split_rt hpost hhk hk0 hrt1 hnb1 hFK
  have hR : ∀ a, (σ.own a ∨ scratch st1.data Sr a ∨ InRegions F a ∨ (st1.data.dmem.get? a).isNone) →
      ¬Mine σ0 S m0 a ∧ ¬InRegions K a := fun a h => hRc h
  have hB' : ∀ s', hBlocks (gC σs [] [] E0 st2.data) s' = hBlocks g s' := fun s' => by
    simp only [hBlocks, h22]
  refine ⟨CallEff.of_rt_free hpost hk0 hrt1.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hpre hSr hrsp h).1)
      (fun a ⟨x, hx, hxa⟩ => (newBlk_byte (S := S) hnbFK ⟨x, List.mem_append_left _ hx, hxa⟩).1)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h => regions_miss hpre hS hA0 hAr hA (R := fun a => σ.own a ∨ scratch st1.data Sr a ∨
        InRegions F a) (fun a h => ⟨(hR a (h.imp_right (Or.imp_right Or.inl))).1, fun hp =>
          (hR a (h.imp_right (Or.imp_right Or.inl))).2 ⟨_, h22K, hp⟩⟩) r b n hr i hi h),
    (fun c hc => by cases hc), fresh2_none (by rw [hBr]; decide), (by rw [hBal]; exact fun q hq => by cases hq),
    (by rw [hBb]; exact aligned_ok hpre hS (c := B) hB0 (by rw [h17']; exact h17)),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    ⟨⟨⟨hdf2, by unfold ResultBuf; rw [h22]; exact ⟨h22a, h22b⟩, σ', s, hrt2, by rw [hB']; exact hlive2,
      fun x hx => by rw [hB'] at hx; exact hnbK x hx, ?_⟩,
      ⟨t.fs.length, hhdr1.move (frame_same hpre hS hframe (fun a h => (hR a h).1) (recsD_frame ho))⟩, ho,
      Temps.keep hpre hS htm1 hframe fun a h => ⟨(hR a h).1, fun ⟨x, hx, hxa⟩ => (hR a h).2
        ⟨x, by simp [K, hx], hxa⟩⟩⟩, hX st2.data⟩⟩
  · exact HTables.keep hpre hS ht1 (by decide) hframe fun a h =>
      ⟨(hR a h).1, fun ⟨x, hx, hxa⟩ => (hR a h).2 ⟨x, by simp [K, hBlocks, hx], hxa⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
