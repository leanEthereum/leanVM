module

public import ProverAsm.Bus.X64.LeafLayout.Loops
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeafLayout.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLayout

/-!
# `leaf::layout`: the call of `stack_offsets`

`so_step`: `stack_offsets(&kappas)` into the frame's 32 bytes at RSP, by its contract (`StackOffsetsSpec`): the
buffer holds the kappas (`bs.map (·.kappa)`); its result is the frame's 32 bytes, its slice the buffer (the
dangling pointer `8` for no blocks), its stack below the frame. After it (`rt`), the frame's words are the offsets' `Vec`
and the log-size, the offsets a block handed out during the call.
-/

namespace ProverAsm.Bus.X64.LeafLayout

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Bus.LeafLayout ProverAsm.Model.Bus.Balance
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (Out Hp Mine FrOnly DirtyOk base17 usizes_mapped inRange_elim
  poolWords labelAddr stackOffsetsGot StackOffsetsPre StackOffsetsPost StackOffsetsSpec stackOffsetsLabel
  UsizesAt.of_eq)
open ProverAsm.Model.Layout (stackOffsetsRs)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus.LeafLayout

set_option Elab.async false

@[expose] public section

sym_walk wSo := run code (jumpTable code) cuts so.i so.S

/-- The words `stack_offsets` writes into the frame: its result's four, ghosts 28 to 31. -/
def resM : List (Nat × Nat × Nat) := [(0, 8, 28), (0, 16, 29), (0, 24, 30), (0, 32, 31)]

/-- The model's layout is `stack_offsets`' on the kappas. -/
theorem layout_eq (bs : List Block) :
    layout bs = ⟨(stackOffsetsRs (bs.map (·.kappa))).2, (stackOffsetsRs (bs.map (·.kappa))).1⟩ := by
  rw [ProverAsm.Model.Layout.stackOffsetsRs_eq]; rfl

/-- `stack_offsets`' offsets: one per size. -/
theorem offsets_length (sizes : List Nat) : (stackOffsetsRs sizes).1.length = sizes.length := by
  rw [ProverAsm.Model.Layout.stackOffsetsRs_eq, ProverAsm.Model.Layout.length_stackOffsets]

theorem pow_kappas (bs : List Block) :
    ((bs.map (·.kappa)).map (2 ^ ·)).sum = (bs.map fun b ↦ 2 ^ b.kappa).sum := by
  rw [List.map_map]; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bs : List Block} {m0 : MachineData}

/-- A range off the entry's stack is off a callee's, entered 80 bytes below the entry's RSP. -/
theorem offStack_callee (hrt : RtPre rt S σ0 m0) (hSr : Sr + 80 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {b : BitVec 64} {n : Nat} (h : OffStack m0 S b n) :
    OffStack d Sr b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold Apart at h2 ⊢
  rw [hd, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  rw [toNat_sub_ofNat hS0] at h2
  omega

/-- **The call of `stack_offsets`**: to `rt`, its result in the frame; or `stack_offsets` stops. -/
theorem so_step (hp : Placed code k) (hso : StackOffsetsSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : LeafLayoutPre rt S σ0 bs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) so (PSo rt σ0 m0 bs) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) ret (PRt rt σ0 m0 bs) g' st') ∨ AtStop st') st := by
  have hS : 80 ≤ S := by omega
  have hrt := pre_rt hpre
  obtain ⟨hdf, hcase⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hn40 := len40 hpre
  have h80 := toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  have h3 : (g 3).toNat = bs.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have h17 := base17 hA
  have hb0 : (so.envAt k g st.data).regions[0]? = some (g 17, 88) := rfl
  obtain ⟨-, -, -, -, hk64, hsum, -, ⟨hpools, hpp, hal⟩, -⟩ := pre_parts hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSo ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (so.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, h17]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 72 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) rfl]
    show (so.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0, h17]
    apply BitVec.eq_of_toNat_eq
    rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega), h80,
      toNat_sub_ofNat (by omega)]
    omega
  have h72 := toNat_sub_ofNat (x := rspOf m0) (n := 72) (by omega)
  have hrsi : reg st1.data .rsi = g 21 := hm.regs .rsi (.var 21) rfl
  have hrdx : reg st1.data .rdx = g 3 := hm.regs .rdx (.var 3) rfl
  -- the slot's bytes: the frame's
  have hslot : ∀ i < 32, (rspOf m0).toNat - 80 ≤ (rspOf m0 - BitVec.ofNat 64 72 + BitVec.ofNat 64 i).toNat ∧
      (rspOf m0 - BitVec.ofNat 64 72 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8 := fun i hi => by
    rw [toNat_add_ofNat _ _ (by omega), h72]; omega
  -- a byte the function only reads, at the call
  have hmine1 : ∀ a, Mine σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha =>
    (hso1 a fun h => ha.2.2 (by
      obtain ⟨h1, h2⟩ := inLim_frame hrt hS hA rfl (lim := [(0, 0, 80)]) (by decide) h
      exact frame_stack hrt hS h1 h2)).trans (mine_kept hrt hS hA (by decide +kernel) ha)
  -- the runtime and the buffer
  have hσ : ∃ σ1, RtAt rt σ0 m0 σ1 st1.data ∧
      ((bs = [] ∧ g 21 = 8#64 ∧ σ1 = σ0) ∨ (0 < bs.length ∧ σ1.live = (g 21, 8 * bs.length) :: σ0.live ∧
        NewBlk σ0 m0 σ1 st1.data (g 21) (8 * bs.length) ∧ g 21 ≠ 0 ∧
        UsizesAt st1.data.dmem (g 21) (bs.map (·.kappa)))) := by
    rcases hcase with ⟨hn, h21, hra⟩ | ⟨hn, ⟨σ1, hra, hl, hnb, h21⟩, hk⟩
    · exact ⟨σ0, rtAt_leaf hrt hS hA rfl hm (lim := [(0, 0, 80)]) (by decide +kernel) (by decide) hra,
        .inl ⟨hn, h21, rfl⟩⟩
    · refine ⟨σ1, rtAt_leaf hrt hS hA rfl hm (lim := [(0, 0, 80)]) (by decide +kernel) (by decide) hra,
        .inr ⟨hn, hl, hnb.kept hk1, h21, UsizesAt.of_eq hk fun i hi => ?_⟩⟩
      simp only [List.length_map] at hi
      exact heap_kept hrt hS hA rfl hm (lim := [(0, 0, 80)]) (by decide +kernel) (by decide) (hnb.2.2 i hi).1
  obtain ⟨σ1, hrt1, hcase1⟩ := hσ
  -- the buffer's area, as `stack_offsets` takes it
  have hbufA : ∀ i < 8 * bs.length, σ0.own (g 21 + BitVec.ofNat 64 i) ∨ Unm m0 (g 21 + BitVec.ofNat 64 i) :=
    fun i hi => by
      rcases hcase1 with ⟨hn, -, -⟩ | ⟨-, -, hnb, -⟩
      · subst hn; exact absurd hi (by simp)
      · exact (hnb.2.2 i hi).1
  have hpmine : ∀ p ∈ poolWords, ∀ i < 8 * p.2.length, Mine σ0 S m0 (labelAddr p.1 + BitVec.ofNat 64 i) :=
    fun p hp i hi => by
      obtain ⟨hw, hoff, -, -, hown⟩ := hpools p hp
      exact mine_of_region hrt (usizes_mapped hw) hoff hown hi
  -- the precondition
  have hPc : StackOffsetsPre rt Sr σ1 (bs.map (·.kappa)) st1.data := by
    refine ⟨callee_rtPre hrt hSr hrsp hk0 hrt1, fun i hi => ?_, ?_, by rw [hrdx, h3, List.length_map],
      fun s hs => ?_, by rw [pow_kappas]; exact hsum, by rw [List.length_map]; omega,
      ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩, ?_, ⟨fun p hp => ?_, hpp, hal⟩, (Coarsen.df_leaf hm).trans hdf⟩
    · obtain ⟨h1, h2⟩ := hslot i hi
      rw [hrdi]; exact hk0 _ (frame_ok hrt hS h1 h2).1
    · rw [hrsi]
      rcases hcase1 with ⟨hn, h21, -⟩ | ⟨-, -, -, -, hu⟩
      · subst hn; rw [h21]; exact ⟨by unfold NoWrap; decide, fun i h => absurd h (by simp)⟩
      · exact hu
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs; exact hk64 b hb
    · -- the frame's slot
      rw [List.mem_singleton] at hr
      subst hr
      refine ⟨⟨?_, ?_⟩, fun i hi ho => ?_, fun l hl i hi hin => ?_⟩
      · unfold NoWrap; rw [hrdi, h72]; omega
      · unfold Apart; rw [hrdi, h72, hrsp, toNat_sub_ofNat (by rw [h80]; omega), h80]; omega
      · obtain ⟨h1, h2⟩ := hslot i hi
        rw [hrdi] at ho
        exact frame_not_own hrt hS hrt1 h1 h2 ho
      · obtain ⟨j, hj, he⟩ := inRange_elim hin
        rw [hrdi] at he
        obtain ⟨h1, h2⟩ := hslot j hj
        exact hrt.2.2.2.2.2 l hl i hi (he ▸ frame_stack hrt hS h1 h2)
    · -- the buffer
      rw [hrsi, hrdi, List.length_map]
      rcases hcase1 with ⟨hn, h21, -⟩ | ⟨-, hlv, hnb, -, -⟩
      · subst hn; rw [h21]
        exact ⟨fun l _ i _ h => by unfold InRange at h; simp at h, fun i h => absurd h (by simp)⟩
      · refine ⟨fun l hl i hi h => hrt1.2.1.2.2.1 _ (by rw [hlv]; exact List.mem_cons_self ..) l hl i hi h,
          fun i hi => ⟨fun hs => heap_not_stack hrt (hbufA i hi) (callee_stack hrt hSr hrsp hs).1,
            (hnb.2.2 i hi).2, fun hin => ?_⟩⟩
        obtain ⟨j, hj, he⟩ := inRange_elim hin
        obtain ⟨h1, h2⟩ := hslot j hj
        exact heap_not_stack hrt (hbufA i hi) (by rw [show g 21 + BitVec.ofNat 64 i = _ from he]; exact frame_stack hrt hS h1 h2)
    · -- the pools
      obtain ⟨hw, hoff, -, hapG, -⟩ := hpools p hp
      refine ⟨UsizesAt.of_eq hw fun i hi => hmine1 _ (hpmine p hp i hi), offStack_callee hrt hSr hrsp hoff,
        fun a ha => ?_, hapG, fun i hi => mine_not_own hrt1 (hpmine p hp i hi)⟩
      rw [List.mem_singleton] at ha
      subst ha
      rw [hrdi]
      have h2 := hoff.2
      unfold Apart at h2 ⊢
      rw [toNat_sub_ofNat hS0] at h2
      rw [h72]
      omega
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hso σ1 (bs.map (·.kappa))) hPc rfl
    (σ := []) (res := []) (resM := resM) (p := 4) (lim := [(0, 0, 80)]) (clim := [(0, 8, 40)]) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  rintro st2 ⟨σ2, q, hpost, hng, ⟨⟨cap, -, hw8, hw16, -, -, hq0, hq8⟩, hoffs⟩, hn', hmu, hcase2, hdf2⟩
  rw [hrdi] at hw8 hw16 hn' hmu
  rw [offsets_length, List.length_map] at hw16
  -- the frame's words after the call
  have e8 : g 17 + BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 72 := by
    apply BitVec.eq_of_toNat_eq
    rw [h17, toNat_add_ofNat _ _ (by omega), h80, h72]; omega
  have hword : ∀ o' o v, o' = 8 + o → UsizeAt st2.data.dmem (off (rspOf m0 - BitVec.ofNat 64 72) o) v →
      word st2.data.dmem ((so.envAt k g st.data).base 0 + BitVec.ofNat 64 o') = BitVec.ofNat 64 v :=
    fun o' o v ho h => by
      rw [Env.base_eq hb0, ho, ← addr_add, e8]
      exact ProverAsm.Bus.X64.word_of_usizeAt h
  have g28 := hword 8 0 _ rfl (by rw [off, BitVec.add_zero]; exact hn')
  have g29 := hword 16 8 _ rfl hw8
  have g30 := hword 24 16 _ rfl hw16
  have g31 := hword 32 24 _ rfl hmu
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at g29
  have hn64 : bs.length < 2 ^ 64 := by omega
  have e29 : gC [] [] resM (so.envAt k g st.data) st2.data 29 = q := g29
  have e21 : gC [] [] resM (so.envAt k g st.data) st2.data 21 = g 21 := rfl
  refine ⟨CallEff.of_rtpost_in hpost hk0 (fun a h => (hrt1.2.2 a h).imp Or.inl id)
      (fun a h => .inl (callee_scratch hrt hSr hrsp h).1) (fun a h => ?_)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] resM) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)),
    hdf2, ?_, ?_, ?_, ?_, ?_, ?_, σ2, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_⟩
  · -- the gift: the frame's slot
    obtain ⟨i, hi, rfl⟩ := inRange_elim h
    refine ⟨(0, 8, 40), List.mem_singleton_self _, g 17, 88, hb0, ?_, ?_⟩ <;>
      (rw [hrdi, toNat_add_ofNat _ _ (by omega), h72, h17, h80]; dsimp only; omega)
  · -- the call misses the regions
    have hr' : (so.regions g)[r]? = some (b, n) := hr
    have hr4 : r < 4 := by have := regions_lt (B := so.toCut) hr'; exact this
    obtain ⟨h0, -⟩ := std_regions hA (fun r hr => by interval_cases r <;> rfl) rfl
    obtain ⟨-, -, hbyte⟩ := std_bytes hpre hS hA (fun r hr => by interval_cases r <;> rfl) rfl hr4 hr'
    rintro (ho | hsc)
    · by_cases hr0 : r = 0
      · subst hr0
        rw [h0, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        have := (hbyte i hi).2.2
        simp only [↓reduceIte] at this
        exact hrt1.2.2 _ ho |>.elim (hbyte i hi).2.1 fun hu => by
          have hm' := (hbyte i hi).1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm'; cases hm'
      · have := (hbyte i hi).2.2
        simp only [hr0, ↓reduceIte] at this
        exact mine_not_own hrt1 this ho
    · obtain ⟨-, hlt, hsr⟩ := callee_scratch hrt hSr hrsp hsc
      by_cases hr0 : r = 0
      · subst hr0
        rw [h0, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        rw [toNat_add_ofNat _ _ (by omega), h80] at hlt
        omega
      · have := (hbyte i hi).2.2
        simp only [hr0, ↓reduceIte] at this
        exact this.2.2 hsr
  · show (word _ _).toNat = _; rw [g28, BitVec.toNat_ofNat, List.length_map, Nat.mod_eq_of_lt hn64]
  · show (word _ _).toNat = _; rw [g30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  · show (word _ _).toNat = _
    rw [g31, BitVec.toNat_ofNat, layout_eq]
    exact Nat.mod_eq_of_lt hmu.1
  · show word _ _ ≠ 0; rw [g29]; exact hq0
  · show (word _ _).toNat % 8 = 0; rw [g29]; exact hq8
  · show UsizesAt _ (word _ _) _; rw [g29, layout_eq]; exact hoffs
  · rcases hng a h with h | h
    · exact hrt1.2.2 a h
    · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
  · -- the live blocks
    rw [e29, e21]
    rcases hcase1 with ⟨hn, -, rfl⟩ | ⟨hn, hl, hnb, h21, -⟩
    · rcases hcase2 with ⟨-, hl2⟩ | ⟨hn2, -⟩
      · exact .inl ⟨hn, hl2⟩
      · subst hn; exact absurd hn2 (by simp)
    · rcases hcase2 with ⟨hn2, -⟩ | ⟨-, hH, hl2⟩
      · simp only [List.length_map] at hn2; omega
      · simp only [List.length_map] at hH hl2
        refine .inr ⟨hn, ?_, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
          ⟨fun i hi => hpost.1.2 _ (hnb.1 i hi), hnb.2.1, fun i hi => ⟨(hnb.2.2 i hi).1, fun ho => ?_⟩⟩, h21⟩
        · rw [hl2, hl]
        · rcases (hH.2.2 i hi).1 with h | h | h
          · exact hrt1.2.2 _ h
          · exact .inr (ProverAsm.Commit.X64.unm_of_kept hk0 h)
          · exact h.elim
        · rcases hng _ ho with h | h
          · exact (hnb.2.2 i hi).2 h
          · have := hnb.1 i hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this

end

end

end ProverAsm.Bus.X64.LeafLayout
