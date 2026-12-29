module

public import ProverAsm.Bus.X64.LayoutTables.Tables.Drop

/-!
# `tables`' drops before `h343`: one buffer freed

After a drop (`DStage`) the code tests the dropped `Vec`'s capacity: `0` skips the `free` (`skip_edge`), otherwise
the leaf calls `free` on its buffer (`free_call`, `FreeSpec`). Either way the next cut has `FStage` of the
temporaries left.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A capacity of `0`**: no `free`, from `A` to `B`. -/
theorem skip_edge (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {A B : Cut2} (hA0 : Std0 A = true)
    (hB0 : Std0 B = true) (hAr : A.rs = rsH) (hBr : B.rs = rsH) (hBal : B.aliases = []) (hBb : B.bounds = alignedH)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P g st) {o : Nat} {b : Buf} {ts : List Temp} (hD : DStage rt σ0 m0 o b ts g st.data)
    (hcap : b.cap = 0) {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] A B 7 Sy [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (h17' : gOf [] (A.envAt k g st.data) 17 = g 17) (h22 : gOf [] (A.envAt k g st.data) 22 = g 22)
    (hun : (recsD.all fun q => untouched Sy 0 q.1 q.2) = true)
    {X : (Nat → BitVec 64) → Prop} (hX : X (gOf [] (A.envAt k g st.data))) :
    AtT k S σ0 m0 B (fun g d => FStage rt σ0 m0 ts g d ∧ X g) (gOf [] (A.envAt k g st.data)) st' := by
  obtain ⟨⟨hdf, ⟨h22a, h22b⟩, σ, s, hrt, hperm, hnb, ht⟩, -, -, htm⟩ := hD
  have hblk : b.block 24 = [] := by simp [Buf.block, hcap]
  rw [hblk, List.nil_append] at hperm hnb
  have hlive : ∀ x ∈ tempBlocks ts ++ hBlocks g s, x ∈ σ.live := fun x hx =>
    hperm.mem_iff.mpr (List.mem_append_left _ hx)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf (edgeOk2_within hok)
  have hnotMine : ∀ {x}, x ∈ tempBlocks ts ++ hBlocks g s → ∀ {p}, InRange x.1 x.2 p → ¬Mine σ0 S m0 p :=
    fun hx _ hp => (newBlk_byte (S := S) hnb ⟨_, hx, hp⟩).2.2.1
  have hag : Agree st.data.dmem st'.data.dmem (tempBlocks ts ++ hBlocks g s) := fun p ⟨x, hx, hp⟩ =>
    hs p fun hl => hnotMine hx hp (frame_lim hpre hS hA hA0 (by decide) hl)
  have hunH : ((recsH 280).all fun q => untouched Sy 0 q.1 q.2) = true := by
    simp only [recsD, List.all_append, Bool.and_eq_true] at hun
    exact hun.1
  have h17 := (base0 hA hA0).1
  have hB' : ∀ s', hBlocks (gOf [] (A.envAt k g st.data)) s' = hBlocks g s' := fun s' => by
    simp only [hBlocks, h22]
  refine hA.next hm hpc hok (fresh2_none (by rw [hBr]; decide)) (by rw [hBal]; exact fun q hq => by cases hq)
    (by rw [hBb]; exact aligned_ok hpre hS (c := B) hB0 (by rw [h17']; exact h17))
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ⟨⟨⟨hm.df.trans hdf, by unfold ResultBuf; rw [h22]; exact ⟨h22a, h22b⟩, σ, s,
      RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ha => lim_safe hpre hS hA hA0 hrt (lim := []) rfl
        (region6_live hAr (hlive _ (by simp [hBlocks]))) ha,
      by rw [hB']; exact hperm,
      fun x hx => by rw [hB'] at hx; exact (hnb x hx).kept hk,
      HTables.leaf hA hA0 hm ht (by decide) hunH (hag.mono fun x hx => by simp [hBlocks, hx])⟩,
      Temps.leaf hA hA0 hm htm hun (hag.mono fun x hx => List.mem_append_left _ hx)⟩, hX⟩

/-- **`free` of the dropped `Vec`'s buffer `b`**, from `A` to `B`: `DStage` before, `FStage` of the temporaries
left after, with `X` of the ghosts. -/
theorem free_call (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) (hAr : A.rs = rsH) (hBr : B.rs = rsH)
    (hBal : B.aliases = []) (hBb : B.bounds = alignedH)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 A P g st) {o : Nat} {b : Buf} {ts : List Temp} (hD : DStage rt σ0 m0 o b ts g st.data)
    (hcap : b.cap ≠ 0) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    {σs : List (Nat × Sym)} (hok : callOk2 σs [] [] A B 7 Sy [(0, 0, 2064)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ []).all (covered σs (exOf [] []) A B) = true)
    (h17' : ∀ d2, gC σs [] [] (A.envAt k g st.data) d2 17 = g 17)
    (h22 : ∀ d2, gC σs [] [] (A.envAt k g st.data) d2 22 = g 22)
    (hrsp : rspOf st1.data = fr0 m0) (hrdi : reg st1.data .rdi = b.ptr)
    (hun : (recsD.all fun q => untouched Sy 0 q.1 q.2) = true)
    {X : (Nat → BitVec 64) → Prop} (hX : ∀ d2, X (gC σs [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g d => FStage rt σ0 m0 ts g d ∧ X g) g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨⟨hdf, ⟨h22a, h22b⟩, σ, s, hrt, hperm, hnb, ht⟩, ⟨len, hhdr⟩, -, htm⟩ := hD
  set E0 := A.envAt k g st.data with hE0
  have h17 := (base0 hA hA0).1
  let blk := (b.ptr, 24 * b.cap)
  let K := tempBlocks ts ++ hBlocks g s
  have hblk : b.block 24 = [blk] := by simp [Buf.block, hcap, blk]
  rw [hblk] at hperm hnb
  have hpermBK : σ.live.Perm (([blk] ++ K) ++ σ0.live) := by simpa [K, List.append_assoc] using hperm
  have hnbBK : ∀ x ∈ [blk] ++ K, NewBlk σ0 m0 σ st.data x.1 x.2 := fun x hx =>
    hnb x (by simpa [K, List.append_assoc] using hx)
  have hliveBK : ∀ x ∈ [blk] ++ K, x ∈ σ.live := fun x hx => hpermBK.mem_iff.mpr (List.mem_append_left _ hx)
  have hpw := live_pairwise hrt hpermBK
  have hFK : ∀ x ∈ [blk], ∀ y ∈ K, Apart x.1 x.2 y.1 y.2 := (List.pairwise_append.mp hpw).2.2
  have hnotMine : ∀ {x}, x ∈ [blk] ++ K → ∀ {p}, InRange x.1 x.2 p → ¬Mine σ0 S m0 p :=
    fun hx _ hp => (newBlk_byte (S := S) hnbBK ⟨_, hx, hp⟩).2.2.1
  have h22K : (g 22, 624) ∈ K := by simp [K, hBlocks]
  have hblk6 := region6_live hAr (g := g) (hliveBK _ (List.mem_append_right _ h22K))
  -- the leaf
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hs1 := hm.sameOutside_within hA.wf (callOk2_within hok)
  have hrt1 : RtOk rt σ0 m0 σ st1.data :=
    RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha =>
      lim_safe hpre hS hA hA0 hrt (lim := [(0, 0, 2064)]) rfl hblk6 ha
  have hag : Agree st.data.dmem st1.data.dmem ([blk] ++ K) := fun p ⟨x, hx, hp⟩ => hs1 p fun hl =>
    hnotMine hx hp (frame_lim hpre hS hA hA0 (by decide) hl)
  have hunH : ((recsH 280).all fun q => untouched Sy 0 q.1 q.2) = true := by
    simp only [recsD, List.all_append, Bool.and_eq_true] at hun
    exact hun.1
  have ht1 := HTables.leaf hA hA0 hm ht (by decide) hunH (hag.mono fun x hx => by simp [K, hBlocks, hx])
  have htm1 := Temps.leaf hA hA0 hm htm hun (hag.mono fun x hx => by simp [K, hx])
  have hnb1 : ∀ x ∈ [blk] ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => (hnbBK x hx).kept hk1
  have hB1 := hnb1 blk (by simp)
  -- `free`'s precondition
  have hptr : b.ptr ≠ 0 := hhdr.2.2.2.2.2.1
  have hPc : FreePre rt Sr σ (24 * b.cap) st1.data ∧ st1.data.df = false :=
    ⟨freePre_live (rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt1)
      (by show (reg st1.data .rdi, 24 * b.cap) ∈ σ.live; rw [hrdi]; exact hliveBK blk (by simp))
      fun i hi h => by
        exact NewBlk.not_stack hpre hB1 hi (by
          have := (rtPre_callee_stack (pre_rt hpre) hSr hrsp h).1
          rwa [show st1.data.regs.get64 .rdi = b.ptr from hrdi] at this), hm.df.trans hdf⟩
  have hRc : ∀ {a}, σ.own a ∨ scratch st1.data Sr a ∨ InRegions [blk] a ∨ (st1.data.dmem.get? a).isNone →
      ¬Mine σ0 S m0 a ∧ ¬InRegions K a := fun h =>
    rc_split_rt hpre hSr hrsp hk0 hrt1 hnb1 (fun y hy => hliveBK y (List.mem_append_right _ hy)) hFK h
  have hG : ∀ a, InRange (reg st1.data .rdi) (24 * b.cap) a → InRegions [blk] a := fun a h =>
    ⟨blk, List.mem_singleton_self _, by rw [hrdi] at h; exact h⟩
  refine Eventually.mono (At2.call hA hm hpc (hfree σ (24 * b.cap)) hPc rfl
    (σ := σs) (res := []) (resM := []) (p := 7) (lim := [(0, 0, 2064)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions [blk] a ∨ (st1.data.dmem.get? a).isNone)
    hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hcase⟩, hdf2⟩
  have hhk : HoleKept st1.data st2.data := hcase.2
  obtain ⟨h0, -⟩ | ⟨-, hpost0, hl⟩ := hcase
  · exact absurd (hrdi.symm.trans h0) hptr
  have hpost := RtPostFree.mono_rt (G' := InRegions [blk]) hpost0 hG
  have hframe := hpost.frame
  have hlive2 : σ'.live.Perm (K ++ σ0.live) := by
    rw [hl, hrdi]
    simpa using hpermBK.erase blk
  obtain ⟨hrt2, hnbK⟩ := post_split_rt hpost hhk hk0 hrt1 hnb1 hFK
  have hB' : ∀ s', hBlocks (gC σs [] [] E0 st2.data) s' = hBlocks g s' := fun s' => by
    simp only [hBlocks, h22]
  refine ⟨CallEff.of_rt_free hpost hk0 hrt1.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hpre hSr hrsp h).1)
      (fun a ⟨x, hx, hxa⟩ => (newBlk_byte (S := S) hnb1 ⟨x, List.mem_append_left _ hx, hxa⟩).1)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h => regions_miss hpre hS hA0 hAr hA (R := fun a => σ.own a ∨ scratch st1.data Sr a ∨
        InRegions [blk] a) (fun a h => ⟨(hRc (h.imp_right (Or.imp_right Or.inl))).1, fun hp =>
          (hRc (h.imp_right (Or.imp_right Or.inl))).2 ⟨_, h22K, hp⟩⟩) r b n hr i hi h),
    (fun c hc => by cases hc), fresh2_none (by rw [hBr]; decide), (by rw [hBal]; exact fun q hq => by cases hq),
    (by rw [hBb]; exact aligned_ok hpre hS (c := B) hB0 (by rw [h17']; exact h17)),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    ⟨⟨⟨hdf2, by unfold ResultBuf; rw [h22]; exact ⟨h22a, h22b⟩, σ', s, hrt2, by rw [hB']; exact hlive2,
      fun x hx => by rw [hB'] at hx; exact hnbK x hx,
      HTables.keep hpre hS ht1 (by decide) hframe fun a h =>
        ⟨(hRc h).1, fun ⟨x, hx, hxa⟩ => (hRc h).2 ⟨x, by simp [K, hBlocks, hx], hxa⟩⟩⟩,
      Temps.keep hpre hS htm1 hframe fun a h => ⟨(hRc h).1, fun ⟨x, hx, hxa⟩ => (hRc h).2
        ⟨x, by simp [K, hx], hxa⟩⟩⟩, hX st2.data⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
