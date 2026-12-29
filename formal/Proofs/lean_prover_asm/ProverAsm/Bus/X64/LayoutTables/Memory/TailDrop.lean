module

public import ProverAsm.Bus.X64.LayoutTables.Memory.TailPair
import Elf.X64.Sym.Cfg.RtPost

/-!
# The tail of a `Flushes` method: drops

`tail_drop`: `drop_glue::<[Form]>(p, n)` on a slice on the frame or in a block that the method owns; `tail_free`: `free`
of a block that the method owns.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F : Nat} {σ0 σ : RtState} {m0 d1 : MachineData} {R : Rw}

/-- **A slice's place**: on the frame from 8 on, or at the start of a block of `Bl`. -/
def SliceIn (F : Nat) (m0 : MachineData) (Bl : List (BitVec 64 × Nat)) (p : BitVec 64) (n : Nat) : Prop :=
  (∃ o, 8 ≤ o ∧ o + n ≤ F + 8 ∧ p = frB F m0 + BitVec.ofNat 64 o) ∨ ∃ x ∈ Bl, p = x.1 ∧ n ≤ x.2

/-- **`drop_glue::<[Form]>`'s precondition** at a callee entered at the frame's base: the slice on the frame or in a
block `Bl` that the function allocated, the trees' blocks others that it allocated. -/
theorem drop_pre (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1) (hdf : d1.df = false)
    {fs : List FormRs} {ns : List (Option Node)} {p : BitVec 64} {Bl : List (BitVec 64 × Nat)}
    (hN : ∀ x ∈ ns.flatMap formBlocks ++ Bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hNp : (ns.flatMap formBlocks ++ Bl).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    (hf : FormSliceAt d1.dmem p fs ns) (hn : 0 < fs.length) (hp : SliceIn F m0 Bl p (24 * fs.length))
    (hrdi : reg d1 .rdi = p) (hrsi : (reg d1 .rsi).toNat = fs.length) : DropFormsPre rt Sr σ fs ns d1 := by
  have hpos : ∀ x ∈ ns.flatMap formBlocks, 0 < x.2 := fun x hx => by
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hx
    exact Tables.formBlocks_pos ht
  have hNg : ∀ x ∈ ns.flatMap formBlocks, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx =>
    ⟨(hN x (List.mem_append_left _ hx)).1, (hN x (List.mem_append_left _ hx)).2, hpos x hx⟩
  have hNpg := (List.pairwise_append.mp hNp).1
  unfold DropFormsPre
  rw [hrdi]
  refine ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, hrsi, hf.1, hf.2, fun x hx =>
    ⟨(hNg x hx).1, (hNg x hx).2.1.1, (hNg x hx).2.1.2.1⟩, ?_⟩
  rcases hp with ⟨o, h8, ho, rfl⟩ | ⟨x, hx, rfl, hle⟩
  · obtain ⟨-, hno, -, hD⟩ := callee_env hC hSr hrsp hrt hk0 (ws := [(o, 24 * fs.length)])
      (by simp only [List.mem_singleton]; rintro w rfl; exact ⟨h8, ho, by show 0 < 24 * fs.length; omega⟩)
      (List.pairwise_singleton _ _) hNg (Kept.refl _) hNpg
    exact ⟨hno, hD⟩
  · obtain ⟨hl, hnb⟩ := hN x (List.mem_append_right _ hx)
    have hap : ∀ y ∈ ns.flatMap formBlocks, Apart y.1 y.2 x.1 x.2 := fun y hy =>
      (List.pairwise_append.mp hNp).2.2 y hy x hx
    obtain ⟨-, -, -, hD⟩ := callee_env hC hSr hrsp hrt hk0 (ws := []) nofun List.Pairwise.nil
      (bl := x :: ns.flatMap formBlocks) (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        exacts [⟨hl, hnb, by omega⟩, hNg y hy]) (Kept.refl _)
      (List.pairwise_cons.mpr ⟨fun y hy => Tables.apart_symm (hap y hy), hNpg⟩)
    simp only [frameAreas, List.map_nil, List.nil_append] at hD
    obtain ⟨hD1, hD2⟩ := hD
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hD2
    refine ⟨fun q ⟨r, hr, hin⟩ => ?_, fun r hr => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_,
      List.pairwise_cons.mpr ⟨fun y hy => h1 y (List.mem_cons_of_mem _ hy), (List.pairwise_cons.mp h2).2⟩⟩⟩
    · rw [List.mem_singleton] at hr
      subst hr
      have hnw := hnb.2.1
      unfold NoWrap at hnw
      rw [inRange_iff (by show x.1.toNat + 24 * fs.length ≤ _; omega)] at hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
      exact (hnb.2.2 i (Nat.lt_of_lt_of_le hi hle)).2
    · rcases List.mem_cons.mp hr with rfl | hr
      · have hnw := hnb.2.1
        unfold NoWrap at hnw ⊢
        show x.1.toNat + 24 * fs.length ≤ _
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hD1 _ (List.mem_cons_self ..)
        · exact hD1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    · refine Tables.apart_sub ?_ hle
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Tables.apart_symm (h1 x (List.mem_cons_self ..))
      · exact Tables.apart_symm (hap y hy)

variable {Bl Bl' : List (BitVec 64 × Nat)} {X X' : MachineData → Prop}

/-- **`drop_glue::<[Form]>(p, n)`**, from a cut `A` of the tail to `B`: the forms `fs`, their trees `ns`, whose blocks
are the method's; it then owns `Bl'`. -/
theorem tail_drop (hdrop : DropFormsSpec rt Sr) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    {A B : Cut2} (hAc : FrameCut F A) (hBc : FrameCut F B) {q : Nat} (hBp : B.rs.length ≤ q)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtTail k F S σ0 m0 R A (TailP rt σ0 m0 R Bl X) g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call dropFormsLabel B.i))
    (hok : callOk2 [] [] [] A B q Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {fs : List FormRs} {ns : List (Option Node)} {p : BitVec 64}
    (hBl : Bl.Perm (ns.flatMap formBlocks ++ Bl')) (hn : 0 < fs.length) (hp : SliceIn F m0 Bl' p (24 * fs.length))
    (hrdi : reg st1.data .rdi = p) (hrsi : (reg st1.data .rsi).toNat = fs.length) {Xr : MachineData → Prop}
    (hX1 : X st.data → Agree st.data.dmem st1.data.dmem Bl → FormSliceAt st1.data.dmem p fs ns ∧ Xr st1.data)
    (hX' : ∀ d2 : MachineData, Xr st1.data → Agree st1.data.dmem d2.dmem Bl' →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtTail k F S σ0 m0 R B (TailP rt σ0 m0 R Bl' X') g' st2) st1 :=
  tail_call hO hC hSr hAc hBc hBp hA hm hpc hok hcv hrsp hBl (X1 := fun d => FormSliceAt d.dmem p fs ns ∧ Xr d) hX1
    (fun σ hl hpw hrt _ hk0 hrsp1 hdf hX m hm' => by
      subst hm'
      exact hdrop σ fs ns _ (drop_pre (hO.ctx0 hC) hSr hrsp1 hk0 hrt hdf (Bl := Bl')
        (fun x hx => hl x (hBl.mem_iff.mpr hx)) ((hBl.pairwise_iff fun {_ _} h => Tables.apart_symm h).mp hpw) hX.1 hn
        hp hrdi hrsi))
    fun d2 hX => hX' d2 hX.2

/-- **`free(p)`**, from a cut `A` of the tail to `B`: `p` the block `x` that the method owns; it then owns `Bl'`. -/
theorem tail_free (hfree : FreeSpec rt Sr) (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    {A B : Cut2} (hAc : FrameCut F A) (hBc : FrameCut F B) {q : Nat} (hBp : B.rs.length ≤ q)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtTail k F S σ0 m0 R A (TailP rt σ0 m0 R Bl X) g st) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hok : callOk2 [] [] [] A B q Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {x : BitVec 64 × Nat} (hBl : Bl.Perm ([x] ++ Bl'))
    (hrdi : reg st1.data .rdi = x.1) {Xr : MachineData → Prop}
    (hX1 : X st.data → Agree st.data.dmem st1.data.dmem Bl → Xr st1.data)
    (hX' : ∀ d2 : MachineData, Xr st1.data → Agree st1.data.dmem d2.dmem Bl' →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtTail k F S σ0 m0 R B (TailP rt σ0 m0 R Bl' X') g' st2) st1 := by
  refine tail_call hO hC hSr hAc hBc hBp hA hm hpc hok hcv hrsp hBl hX1
    (fun σ hl hpw hrt hR hk0 hrsp1 hdf _ m hm' => ?_) hX'
  subst hm'
  have hC0 := hO.ctx0 hC
  obtain ⟨hlx, hnb⟩ := hl x (hBl.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _)))
  have hr : (reg st1.data .rdi, x.2) = x := by rw [hrdi]
  refine Eventually.mono (hfree σ x.2 _ ⟨freePre_live hR (by show (reg st1.data .rdi, x.2) ∈ _; rw [hr]; exact hlx)
    fun i hi h => ?_, hdf⟩) fun st2 ⟨h1, h2, ⟨σ', hpost⟩, hdf2⟩ => ⟨h1, h2, ?_⟩
  · have h' : scratchRet st1.data Sr (x.1 + BitVec.ofNat 64 i) := by rw [← hrdi]; exact h
    exact newBlk_not_stack hC0 hnb hi (callee_stack hC0 hSr hrsp1 h').1
  · obtain ⟨hpost, hhk⟩ := hpost
    rw [hrdi] at hpost
    rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hl2⟩
    · exact absurd h0 (hrt.rtAt.2.1.2.2 x hlx).2.2.1
    · refine ⟨σ', RtPostFree.mono_rt hpost fun a h => ⟨x, List.mem_singleton_self _, h⟩, ?_, hdf2, hhk⟩
      rw [hl2]
      exact List.perm_cons_erase hlx

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
