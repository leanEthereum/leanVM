module

public import ProverAsm.Bus.X64.LayoutOf.Body.Rules
public import ProverAsm.Bus.X64.LayoutOf.Bytecode
public import Bridge.ProverAsm.Statement.RawVec
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the calls that write a slot of the frame

- `AtB.grow`: `RawVec<Block>::grow_one` on a `Vec` in the frame. The old block goes, the new one comes with the old
  block's bytes at its start.
- `AtB.bcBlock`: the closure `bytecode_block`, which writes a `Block` to the frame and hands out its coordinates' block.

Both contracts are taken with any stop `Stp`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive Disjoint stackRegion NotOwned)
open ProverAsm.Bus.X64.LayoutTables (SwapLive)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff scratchRet_iff inRange_num toNat_sub_of_le not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- `RawVec<leaf::Block>::grow_one`: a `Block` is 40 bytes. -/
def blockGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5BlockE8\
    grow_oneBQ_"

/-- **`grow_one`'s contract**, its stops in `Stp`. -/
def GrowTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecTo Stp (Kraken.label! blockGrowOneSym) (GrowOnePreFor 40 rt S σ h) (GrowOnePostFor 40 8 rt S σ h)

/-- **`bytecode_block`'s contract**, its stops in `Stp`. -/
def BcTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ lb cnt, SpecTo Stp (Kraken.label! LayoutOf.Bytecode.blockLabel) (LayoutOf.Bytecode.BlockPre rt S σ lb cnt)
      (LayoutOf.Bytecode.BlockPost rt S σ lb cnt)

/-- The block of a `Vec` of capacity `c` at `p`, its elements of `n` bytes. -/
def vblk (p : BitVec 64) (n c : Nat) : List Blk := if c = 0 then [] else [(p, n * c)]

end

public section

variable [Host] {k nb p : Nat} {rt : Runtime} {S Sr lb lm : Nat} {σ0 σ : RtState} {rows : Vector Nat 6}
  {m0 : MachineData} {A B : Cut2} {bx bx' : (Nat → BitVec 64) → List Blk}
  {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
  {σs : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)} {Stp : MachineState → Prop}

/-- A callee's `RtPostRel` as a `Frame`: what it writes, `W`, is not the runtime's after it. -/
theorem frame_split {σ' : RtState} {m m' : MachineData} {G0 Rel W G : BitVec 64 → Prop}
    (h : RtPostRel rt S σ σ' G0 Rel m m') (h0 : ∀ q, G0 q → W q ∨ G q) (hr : ∀ q, Rel q → G q)
    (hn : ∀ q, W q → σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) :
        Frame rt σ σ' (fun a ↦ scratch m S a ∨ W a) G m m' := by
  obtain ⟨⟨-, hk⟩, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨fun q hq ↦ hk q fun h ↦ hq (h.imp_right (hr q)), hinv, hla, hs.mono fun q hq ↦ ?_, fun q hq ↦ ?_, hgs⟩
  · rcases hq with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact (h0 q h).elim (fun h ↦ .inr (.inl (.inr h))) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases ho q hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact (h0 q h).elim (fun h ↦ (hn q h hq).imp_right .inl) fun h ↦ .inr (.inr h)

/-- A range none of whose bytes the runtime may hand out is apart from the body's blocks. -/
theorem Held.apart_of {bx pad : List Blk} {P : DataMem → Prop} {d : MachineData}
    (H : Held rt S σ0 m0 bx pad P σ d) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (ha : ∀ q, a.toNat ≤ q.toNat → q.toNat < a.toNat + n → ¬ Src σ0 m0 q) {b : Blk} (hb : b ∈ bx ++ pad) :
    Apart a n b.1 b.2 := by
  have hpos := (H.apart.2.2 _ (H.block hb)).2.2.2.2.1
  by_contra hc
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hpos hc
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  exact ha _ h1 h2 (H.new _ hb _ (inRange_base hj))

/-- A slot of the frame. -/
theorem Ctx.slot (C : Ctx rt S σ0 lb lm rows m0) {H n : Nat} (hH : H + n ≤ fsz) (hn : 0 < n) :
    (off (base m0) H).toNat = (base m0).toNat + H ∧ NoWrap (off (base m0) H) n ∧
      ∀ q, InRange (off (base m0) H) n q ↔ (base m0).toNat + H ≤ q.toNat ∧ q.toNat < (base m0).toNat + H + n := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  have he : (off (base m0) H).toNat = (base m0).toNat + H := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨he, by unfold NoWrap; omega, fun q ↦ ?_⟩
  rw [NativeRustcX64.Sym.inRange_iff (by omega), he]

theorem Ctx.slot_mine (C : Ctx rt S σ0 lb lm rows m0) {H n : Nat} (hH : H + n ≤ fsz) (hn : 0 < n) {q : BitVec 64}
    (hq : InRange (off (base m0) H) n q) : Mine m0 q := by
  obtain ⟨-, -, h⟩ := C.slot hH hn
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  have := (h q).mp hq
  exact .inl ((NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega))

/-- The stack of a callee, apart from a slot of the frame and from the body's blocks. -/
theorem Ctx.stackRegion_facts (C : Ctx rt S σ0 lb lm rows m0) {m : MachineData} (hr : rspOf m = base m0)
    (hSr : Sr + fsz ≤ S) : (rspOf m - BitVec.ofNat 64 Sr).toNat = (base m0).toNat - Sr ∧ Sr ≤ (base m0).toNat ∧
      ∀ q : BitVec 64, (base m0).toNat - Sr ≤ q.toNat → q.toNat < (base m0).toNat + 8 → ¬ Src σ0 m0 q := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  have hle : Sr ≤ (base m0).toNat := by omega
  have he : (rspOf m - BitVec.ofNat 64 Sr).toNat = (base m0).toNat - Sr := by
    rw [hr]
    exact toNat_sub_of_le hle
  refine ⟨he, hle, fun q hq1 hq2 ↦ (C.stack_byte ((scratchRet_iff h1 h2).mpr ⟨?_, ?_⟩)).2.1⟩ <;> omega

/-- The frame's slot at the ranges of a cut. -/
theorem AtB.slot_lim (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true)
    {H n : Nat} (hH : H + n ≤ fsz) (hn : 0 < n) {q : BitVec 64} :
    InLim (A.envAt k g st.data) [(0, H, H + n)] q ↔ InRange (off (base m0) H) n q := by
  obtain ⟨-, -, h⟩ := C.slot hH hn
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨-, -⟩, h0⟩, -⟩, -⟩, -⟩ := hr
  have hb : (A.envAt k g st.data).regions[0]? = some (base m0, fsz + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, h0, ← hA.base0]
    rfl
  rw [h]
  constructor
  · rintro ⟨x, hx, b, sz, hb', h1, h2⟩
    rw [List.mem_singleton] at hx
    subst hx
    rw [hb] at hb'
    cases hb'
    simp only at h1 h2
    omega
  · intro h'
    exact ⟨_, List.mem_singleton_self _, _, _, hb, by simp only; omega, by simp only; omega⟩

theorem vblk_ne {q : BitVec 64} {n c : Nat} (h : c ≠ 0) : vblk q n c = [(q, n * c)] := by
  unfold vblk
  rw [ite_eq_right h]

/-- **A call of `grow_one`** on the `Vec` at slot `H` of the frame, of capacity `c` and pointer `q`. Its new capacity
and pointer are the ghosts `jc` and `jp`. -/
theorem AtB.grow (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call blockGrowOneSym B.i)) (hgr : GrowTo Stp rt Sr)
        (hSr : Sr + fsz ≤ S)
    {H jc jp c : Nat} {q : BitVec 64} {bxr : List Blk}
    (hok : callOk2 σs [] [(0, H, jc), (0, H + 8, jp)] A B B.rs.length Sy lim [(0, H, H + 16)] [] = true)
    (hck : callCk nb A B σs [] [(0, H, jc), (0, H + 8, jp)] Sy lim [(0, H, H + 16)] = true)
    (hrdi : Sy.reg .rdi = some (.ptr 0 H)) (hH : H + 16 ≤ fsz) (hH8 : 8 ≤ H) (hj : jc ≠ jp)
    (hc : UsizeAt st1.data.dmem (off (base m0) H) c) (hq : UsizeAt st1.data.dmem (off (base m0) (H + 8)) q.toNat)
    (hc' : 40 * c < 2 ^ 63) (hbx : (bx g).Perm (vblk q 40 c ++ bxr))
    (hbx' : ∀ g' : Nat → BitVec 64, (∀ j, (σs.lookup j).isNone → j ≠ jc → j ≠ jp → g' j = g j) →
      (bx' g' ++ blks nb B g').Perm ((g' jp, 40 * max (2 * c) 4) :: bxr ++ blks nb A g))
    (hin : ∀ g' : Nat → BitVec 64, (∀ j, (σs.lookup j).isNone → j ≠ jc → j ≠ jp → g' j = g j) →
      ∀ b ∈ (g' jp, 40 * max (2 * c) 4) :: bxr, b ∈ bx' g')
    (hP : ∀ (g' : Nat → BitVec 64) (d : DataMem), (∀ j, (σs.lookup j).isNone → j ≠ jc → j ≠ jp → g' j = g j) →
      (∀ j e, σs.lookup j = some e → j ≠ jc → j ≠ jp → g' j = e.eval (A.envAt k g st.data)) →
      (g' jc).toNat = max (2 * c) 4 → 40 * max (2 * c) 4 < 2 ^ 63 → Al8 (g' jp) →
      (∀ i < 40 * c, d.get? (g' jp + BitVec.ofNat 64 i) = st1.data.dmem.get? (q + BitVec.ofNat 64 i)) →
      (∀ a, InRegions bxr a → d.get? a = st1.data.dmem.get? a) → P' g' d) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtB k nb rt S σ0 m0 B bx' P' g' st2) ∨ Stp st2) st1 := by
  have hr : rsOk nb A = true := by
    simp only [callCk, Bool.and_eq_true] at hck
    exact hck.1.1.1.1
  have hb0 : (A.envAt k g st.data).base 0 = base m0 := by
    simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨-, -⟩, h0⟩, -⟩, -⟩, -⟩ := hr
    rw [Env.base_eq (env := A.envAt k g st.data) (b := g 17) (n := fsz + 8)
      (by show (A.regions g)[0]? = _; rw [Cut.regions_get, h0]; rfl), hA.base0]
  have hr1 : reg st1.data .rdi = off (base m0) H := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (H : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
  obtain ⟨hs1, hs2, hs3⟩ := C.slot (H := H) (n := 16) hH (by decide)
  have hcl := hc.1
  have hw : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  let hd : VecHdr := ⟨BitVec.ofNat 64 c, q⟩
  have hold : hd.block 40 = vblk q 40 c := by
    unfold VecHdr.block vblk
    by_cases h0 : c = 0
    · rw [ite_eq_left h0, ite_eq_left (by show BitVec.ofNat 64 c = 0; rw [h0]; rfl)]
    · rw [ite_eq_right h0, ite_eq_right fun h ↦ h0 ((hw hcl).symm.trans (congrArg BitVec.toNat h))]
      simp only [hd, hw hcl]
  have hsub : ∀ b ∈ vblk q 40 c, b ∈ bx g := fun b hb ↦ hbx.mem_iff.mpr (List.mem_append_left _ hb)
  refine AtB.call C hA hm hpc (fun σ ↦ hgr σ hd) hok hck hSr (bx' := bx') (P' := P') (fun σ Hd hrt hsp ↦ ?_)
    fun σ d2 Hd hsp hpost ↦ ?_
  · obtain ⟨hst, hle, hsrc⟩ := C.stackRegion_facts hsp hSr
    obtain ⟨-, hs, -, -⟩ := C.stack
    have hstk : ∀ q', (off (base m0) H).toNat ≤ q'.toNat → q'.toNat < (off (base m0) H).toNat + 16 → ¬ Src σ0 m0 q' :=
      fun q' h1 h2 ↦ (C.mine (C.slot_mine hH (by decide) ((hs3 q').mpr (by omega)))).2.1
    obtain ⟨hf1, hf2, hf3, hf4⟩ := C.stack
    refine ⟨Hd.df, hrt, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hr1]
      show WordAt _ _ 8 (BitVec.ofNat 64 c).toNat
      rw [hw hcl]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt hc
    · rw [hr1]
      have := ProverAsm.Bus.X64.wordAt_of_usizeAt hq
      rw [off, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      exact this
    · show 40 * (BitVec.ofNat 64 c).toNat < _
      rwa [hw hcl]
    · rw [hold]
      intro b hb
      have hl := Hd.block (List.mem_append_left _ (hsub b hb))
      exact ⟨hl, (Hd.apart.2.2 b hl).1, (Hd.apart.2.2 b hl).2.1⟩
    · intro r hr'
      rw [hold, hr1] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hs2
      rcases List.mem_cons.mp hr' with rfl | hr'
      · unfold NoWrap stackRegion
        simp only
        omega
      · exact (Hd.apart.2.2 _ (Hd.block (List.mem_append_left _ (hsub r hr')))).2.1
    · rw [hold, hr1]
      refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, ?_⟩⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · unfold Apart stackRegion
          simp only
          omega
        · exact Hd.apart_of (by decide) hstk (List.mem_append_left _ (hsub r hr'))
      · exact Hd.apart_of (Nat.succ_pos _) (fun q' h1 h2 ↦ hsrc q' (by simp only [stackRegion, hst] at h1; exact h1)
          (by simp only [stackRegion, hst] at h2; omega)) (List.mem_append_left _ (hsub r hr'))
      · unfold vblk
        split
        · exact .nil
        · exact List.pairwise_singleton _ _
    · rw [hr1]
      exact fun q' hq' ho ↦ (C.mine (C.slot_mine hH (by decide) (inRegions_one.mp hq'))).2.1 (Hd.own ho)
    · rw [hr1]
      exact fun l hl i hi h ↦ (C.mine (C.slot_mine hH (by decide) h)).2.2.1 l hl i hi rfl
  · obtain ⟨σ2, h', hrel, ⟨hc2, hq2⟩, hcap, hsz, hal, -, hby, hlive, hmv, hno, -, hhole, hdf⟩ := hpost
    rw [hold] at hrel hlive hmv
    rw [hr1] at hrel hc2 hq2 hno
    have hcap' : h'.cap.toNat = max (2 * c) 4 := by
      rw [hcap]
      show max (2 * (BitVec.ofNat 64 c).toNat) 4 = _
      rw [hw hcl]
    have hnew : h'.block 40 = [(h'.ptr, 40 * max (2 * c) 4)] := by
      unfold VecHdr.block
      rw [ite_eq_right fun h ↦ by rw [h] at hcap'; simp at hcap'; omega, hcap']
    rw [hnew] at hlive hmv
    rw [hcap'] at hsz
    have hby' : ∀ i < 40 * c, d2.dmem.get? (h'.ptr + BitVec.ofNat 64 i) = st1.data.dmem.get? (q + BitVec.ofNat 64 i) :=
        fun i hi ↦ by
      have h := hby i (by
        simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
        show i < 40 * (BitVec.ofNat 64 c).toNat
        rwa [hw hcl])
      rw [h]
      have hb := (Hd.apart.2.2 _ (Hd.block (List.mem_append_left _ (hsub (q, 40 * c) (by
        rw [vblk_ne (by omega)]
        exact List.mem_singleton_self _))))).1 i hi
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hb
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      show some ((st1.data.dmem.get? (q + BitVec.ofNat 64 i)).getD 0) = _
      rw [hv]
      rfl
    set g' := gC σs [] [(0, H, jc), (0, H + 8, jp)] (A.envAt k g st.data) d2 with hg'
    have hgc : g' jc = h'.cap := by
      rw [hg']
      unfold gC
      simp only [List.find?_nil, List.find?_cons_of_pos, beq_self_eq_true, hb0]
      rw [ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt hc2 h'.cap.isLt), BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    have hgp : g' jp = h'.ptr := by
      rw [hg']
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simpa using hj), List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      have := ProverAsm.Bus.X64.usizeAt_of_wordAt hq2 h'.ptr.isLt
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [show off (base m0) H + 8#64 = base m0 + BitVec.ofNat 64 H + BitVec.ofNat 64 8 from rfl] at this
      rw [ProverAsm.Bus.X64.word_of_usizeAt this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hgs : ∀ j, j ≠ jc → j ≠ jp → g' j = (sv σs j).eval (A.envAt k g st.data) := fun j h1 h2 ↦ by
      rw [hg']
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simpa using h1.symm), List.find?_cons_of_neg
          (by simpa using h2.symm),
        List.find?_nil]
    have hgk : ∀ j, (σs.lookup j).isNone → j ≠ jc → j ≠ jp → g' j = g j := fun j h h1 h2 ↦ by
      rw [hgs j h1 h2]
      unfold sv
      rw [Option.isNone_iff_eq_none.mp h]
      rfl
    have hgv : ∀ j e, σs.lookup j = some e → j ≠ jc → j ≠ jp → g' j = e.eval (A.envAt k g st.data) :=
        fun j e h h1 h2 ↦ by
      rw [hgs j h1 h2]
      unfold sv
      rw [h]
      rfl
    have hlim : ∀ {a}, InLim (A.envAt k g st.data) [(0, H, H + 16)] a ↔ InRange (off (base m0) H) 16 a :=
      AtB.slot_lim C hA hr hH (by decide)
    refine ⟨σ2, vblk q 40 c, [(h'.ptr, 40 * max (2 * c) 4)], bxr ++ blks nb A g, ⟨?_, hrel.1.1, hdf, hhole, ?_, ?_⟩,
        hsub,
      ?_, ?_, fun hs d' hd' ↦ ?_⟩
    · exact frame_split hrel (fun a h ↦ h.imp_left hlim.mpr) (fun _ h ↦ h) fun a h ho ↦
        absurd ho (hno a (inRegions_one.mpr (hlim.mp h)))
    · by_cases h0 : c = 0
      · have hv : vblk q 40 c = [] := ite_eq_left h0
        rw [hv] at hlive ⊢
        exact ⟨σ.live, .rfl, by rw [hlive]; exact .rfl⟩
      · have hm := Hd.block (List.mem_append_left _ (hsub (q, 40 * c) (by
          rw [vblk_ne h0]
          exact List.mem_singleton_self _)))
        rw [vblk_ne h0] at hlive ⊢
        exact ⟨σ.live.erase (q, 40 * c), List.perm_cons_erase hm, by rw [hlive]; exact .rfl⟩
    · intro b hb a ha
      rcases hmv with h | h
      · exact .inr (.inr ⟨b, h ▸ hb, ha⟩)
      · obtain ⟨i, hi, rfl⟩ := range_offset ha
        exact ((h b hb).2.2 i hi).1
    · rw [← List.append_assoc]
      exact hbx.append_right _
    · refine (hbx' g' hgk).trans ?_
      rw [hgp]
      exact .rfl
    · have hd2 : ∀ b ∈ (g' jp, 40 * max (2 * c) 4) :: bxr, ∀ a, InRange b.1 b.2 a → d'.get? a = d2.dmem.get? a :=
        fun b hb a ha ↦ hd' a ⟨b, hin g' hgk b hb, ha⟩
      refine hP g' d' hgk hgv (by rw [hgc, hcap']) hsz (by rw [hgp]; exact hal) (fun i hi ↦ ?_) fun a ha ↦ ?_
      · rw [hd2 _ List.mem_cons_self _ (inRange_base (by omega)), hgp]
        exact hby' i hi
      · obtain ⟨b, hb, hba⟩ := ha
        rw [hd2 b (List.mem_cons_of_mem _ hb) a hba]
        refine hs a ⟨b, List.mem_append_left _ hb, hba⟩ fun h ↦ ?_
        exact (C.mine (C.slot_mine hH (by decide) (hlim.mp h))).2.1
          (Hd.new b (List.mem_append_left _ (hbx.mem_iff.mpr (List.mem_append_right _ hb))) a hba)

/-- **A call of `bytecode_block`** for the `Block` at slot `H` of the frame and the count at slot `K`. The five words of
the `Block` are the ghosts `jc`, `jq`, `jn`, `jk` and `jr`. -/
theorem AtB.bcBlock (C : Ctx rt S σ0 lb lm rows m0) (hA : AtB k nb rt S σ0 m0 A bx P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call LayoutOf.Bytecode.blockLabel B.i)) (hbc : BcTo Stp rt Sr)
    (hSr : Sr + fsz ≤ S) {H K : Nat} {jc jq jn jk jr : Nat}
    (hok : callOk2 σs [] [(0, H, jc), (0, H + 8, jq), (0, H + 16, jn), (0, H + 24, jk), (0, H + 32, jr)] A B B.rs.length
      Sy lim [(0, H, H + 40)] [] = true)
    (hck : callCk nb A B σs [] [(0, H, jc), (0, H + 8, jq), (0, H + 16, jn), (0, H + 24, jk), (0, H + 32, jr)] Sy lim
      [(0, H, H + 40)] = true)
    (hrdi : Sy.reg .rdi = some (.ptr 0 H)) (hrdx : Sy.reg .rdx = some (.ptr 0 K)) (hH8 : 8 ≤ H) (hHK : H + 40 ≤ K)
    (hK : K + 32 ≤ fsz) (hrsi : (reg st1.data .rsi).toNat = lb) (hj : [jc, jq, jn, jk, jr].Nodup)
    (hbx' : ∀ g' : Nat → BitVec 64, (∀ j, (σs.lookup j).isNone → j ∉ [jc, jq, jn, jk, jr] → g' j = g j) →
      (bx' g' ++ blks nb B g').Perm ((g' jq, 32 * (g' jc).toNat) :: bx g ++ blks nb A g))
    (hin : ∀ g' : Nat → BitVec 64, (∀ j, (σs.lookup j).isNone → j ∉ [jc, jq, jn, jk, jr] → g' j = g j) →
      ∀ b ∈ (g' jq, 32 * (g' jc).toNat) :: bx g, b ∈ bx' g')
    (hP : ∀ (g' : Nat → BitVec 64) (d : DataMem),
      (∀ j, (σs.lookup j).isNone → j ∉ [jc, jq, jn, jk, jr] → g' j = g j) →
      (∀ j e, σs.lookup j = some e → j ∉ [jc, jq, jn, jk, jr] → g' j = e.eval (A.envAt k g st.data)) →
      16 ≤ (g' jc).toNat → 32 * (g' jc).toNat < 2 ^ 63 → Al8 (g' jq) → (g' jn).toNat = 16 → (g' jk).toNat = lb →
      (g' jr).toNat = 2 ^ lb →
      LayoutOf.Bytecode.BlockCoordsAt d (g' jq) (NativeRustcX64.bytesOf st1.data.dmem (off (base m0) K) 32) →
      (∀ a, InRegions (bx g) a → d.get? a = st1.data.dmem.get? a) → P' g' d) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtB k nb rt S σ0 m0 B bx' P' g' st2) ∨ Stp st2) st1 := by
  have hlb : lb ≤ 31 := C.pre.1.2.2.2.2.2.2.1
  have hr : rsOk nb A = true := by
    simp only [callCk, Bool.and_eq_true] at hck
    exact hck.1.1.1.1
  have hb0 : (A.envAt k g st.data).base 0 = base m0 := by
    simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨-, -⟩, h0⟩, -⟩, -⟩, -⟩ := hr
    rw [Env.base_eq (env := A.envAt k g st.data) (b := g 17) (n := fsz + 8)
      (by show (A.regions g)[0]? = _; rw [Cut.regions_get, h0]; rfl), hA.base0]
  have hrp : ∀ {r : Reg64} {o : Nat}, Sy.reg r = some (.ptr 0 o) → reg st1.data r = off (base m0) o := fun h ↦ by
    rw [show reg st1.data _ = _ from hm.regs _ _ h]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0, BitVec.ofInt_natCast]
  have hr1 := hrp hrdi
  have hr2 := hrp hrdx
  have hH : H + 40 ≤ fsz := by omega
  obtain ⟨hs1, hs2, hs3⟩ := C.slot (H := H) (n := 40) hH (by decide)
  obtain ⟨ht1, ht2, ht3⟩ := C.slot (H := K) (n := 32) hK (by decide)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := C.stack
  refine AtB.call C hA hm hpc (fun σ ↦ hbc σ lb (NativeRustcX64.bytesOf st1.data.dmem (off (base m0) K) 32)) hok hck hSr
    (bx' := bx') (P' := P') (fun σ Hd hrt hsp ↦ ?_) fun σ d2 Hd hsp hpost ↦ ?_
  · obtain ⟨hst, hle, hsrc⟩ := C.stackRegion_facts hsp hSr
    have hmap : ∀ {o n : Nat}, o + n ≤ fsz → 0 < n → Mapped st1.data.dmem (off (base m0) o) n := fun h h0 i hi ↦
      Hd.kept (C.mine (C.slot_mine h h0 (inRange_base hi))).2.1
    have hsl : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ fsz → 0 < n → OffStack st1.data Sr (off (base m0) o) n ∧
        (∀ i < n, ¬ σ.own (off (off (base m0) o) i)) ∧ GotApart (off (base m0) o) n := fun h8 h h0 ↦ by
      obtain ⟨h1, h2, -⟩ := C.slot h h0
      refine ⟨⟨h2, ?_⟩, fun i hi ho ↦ (C.mine (C.slot_mine h h0 (inRange_base hi))).2.1 (Hd.own ho), fun l hl i hi hx ↦
        (C.mine (C.slot_mine h h0 hx)).2.2.1 l hl i hi rfl⟩
      unfold Apart
      omega
    refine ⟨hrt, fun i hi ho ↦ ?_, hrsi, by omega, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, Hd.df⟩
    · refine hsrc _ ?_ ?_ (Hd.own ho) <;> rw [hsp, off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] <;> omega
    · simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
    · rw [hr2]
      intro i hi
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hmap hK (by decide) i hi)
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [hv]
      rfl
    · rw [hr1]
      exact hmap hH (by decide)
    · rw [hr2]
      exact hmap hK (by decide)
    · rw [hr1, hr2]
      intro r hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hsl hH8 hH (Nat.succ_pos 39)
      · exact hsl (by omega) hK (Nat.succ_pos 31)
    · rw [hr1, hr2]
      refine List.pairwise_pair.mpr ?_
      unfold Apart
      simp only
      omega
  · obtain ⟨σ2, cap, q, hrel, hng, hhole, hdf, hlive, hhd, h0, h1, h2, hcap, hcs, hq0, hal, h3, h4, hco⟩ := hpost
    rw [hr1] at hrel h0 h1 h2 h3 h4
    set g' := gC σs [] [(0, H, jc), (0, H + 8, jq), (0, H + 16, jn), (0, H + 24, jk), (0, H + 32, jr)]
      (A.envAt k g st.data) d2 with hg'
    have hwd : ∀ {o v : Nat}, UsizeAt d2.dmem (off (off (base m0) H) o) v →
        (NativeRustcX64.word d2.dmem (base m0 + BitVec.ofNat 64 (H + o))).toNat = v := fun {o v} h ↦ by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [ProverAsm.Bus.X64.word_of_usizeAt h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]
    have h0' : UsizeAt d2.dmem (off (off (base m0) H) 0) cap := by
      rw [show off (off (base m0) H) 0 = off (base m0) H from BitVec.add_zero _]
      exact h0
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, -⟩ := hj
    have e0 : (g' jc).toNat = cap := by
      rw [← hwd h0', hg', ← hb0]
      simp [gC]
    have e1 : (g' jq).toNat = q.toNat := by
      rw [← hwd h1, hg', ← hb0]
      simp [gC, n1]
    have e2 : (g' jn).toNat = 16 := by
      rw [← hwd h2, hg', ← hb0]
      simp [gC, n2, n5]
    have e3 : (g' jk).toNat = lb := by
      rw [← hwd h3, hg', ← hb0]
      simp [gC, n3, n6, n8]
    have e4 : (g' jr).toNat = 2 ^ lb := by
      rw [← hwd h4, hg', ← hb0]
      simp [gC, n4, n7, n9, n10]
    have e1' : g' jq = q := BitVec.eq_of_toNat_eq e1
    have hgs : ∀ j, j ∉ [jc, jq, jn, jk, jr] → g' j = (sv σs j).eval (A.envAt k g st.data) := fun j h ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨a1, a2, a3, a4, a5⟩ := h
      rw [hg']
      simp [gC, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5]
    have hgk : ∀ j, (σs.lookup j).isNone → j ∉ [jc, jq, jn, jk, jr] → g' j = g j := fun j h h1 ↦ by
      rw [hgs j h1]
      unfold sv
      rw [Option.isNone_iff_eq_none.mp h]
      rfl
    have hgv : ∀ j e, σs.lookup j = some e → j ∉ [jc, jq, jn, jk, jr] → g' j = e.eval (A.envAt k g st.data) :=
        fun j e h h1 ↦ by
      rw [hgs j h1]
      unfold sv
      rw [h]
      rfl
    have hlim : ∀ {a}, InLim (A.envAt k g st.data) [(0, H, H + 40)] a ↔ InRange (off (base m0) H) 40 a :=
      AtB.slot_lim C hA hr hH (by decide)
    refine ⟨σ2, [], [(q, 32 * cap)], bx g ++ blks nb A g, ⟨?_, hrel.1.1, hdf, hhole,
      ⟨σ.live, .rfl, hlive⟩, ?_⟩, (fun _ h ↦ nomatch h), .rfl, ?_, fun hs d' hd' ↦ ?_⟩
    · exact frame_split hrel (fun a h ↦ .inl (hlim.mpr h)) (fun _ h ↦ h.elim) fun a _ ho ↦ hng a ho
    · intro b hb a ha
      rw [List.mem_singleton] at hb
      subst hb
      obtain ⟨i, hi, rfl⟩ := range_offset ha
      exact (hhd.2.2 i hi).1.imp_right fun h ↦ .inl (h.resolve_right id)
    · refine (hbx' g' hgk).trans ?_
      rw [e1', e0]
      exact .rfl
    · have hin' := hin g' hgk
      rw [e1', e0] at hin'
      have hd2 : ∀ b ∈ (q, 32 * cap) :: bx g, ∀ a, InRange b.1 b.2 a → d'.get? a = d2.dmem.get? a :=
        fun b hb a ha ↦ hd' a ⟨b, hin' b hb, ha⟩
      have hd3 : ∀ {o v : Nat}, o + 8 ≤ 32 * cap → UsizeAt d2.dmem (off q o) v → UsizeAt d' (off q o) v := fun ho h ↦
        ProverAsm.Bus.X64.UsizeAt.of_eq h fun i hi ↦ hd2 _ List.mem_cons_self _ (by
          rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_base (by omega))
      refine hP g' d' hgk hgv (by omega) (by omega) (by rw [e1']; exact hal) e2 e3 e4 ?_ fun a ha ↦ ?_
      · rw [e1']
        obtain ⟨c1, c2, c3, c4, c5⟩ := hco
        have hz : off q 0 = q := BitVec.add_zero _
        refine ⟨?_, hd3 (by omega) c2, hd3 (by omega) c3, fun i hi ↦ ?_, fun s hs' ↦ ⟨hd3 (by omega) (c5 s hs').1,
          hd3 (by omega) (c5 s hs').2⟩⟩
        · have := hd3 (o := 0) (by omega) (by rw [hz]; exact c1)
          rwa [hz] at this
        · rw [← c4 i hi]
          refine hd2 _ List.mem_cons_self _ ?_
          simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
          rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_base (by omega)
      · obtain ⟨b, hb, hba⟩ := ha
        rw [hd2 b (List.mem_cons_of_mem _ hb) a hba]
        refine hs a ⟨b, List.mem_append_left _ hb, hba⟩ fun h ↦ ?_
        exact (C.mine (C.slot_mine hH (by decide) (hlim.mp h))).2.1 (Hd.new b (List.mem_append_left _ hb) a hba)

end

#guard_axioms AtB.grow
#guard_axioms AtB.bcBlock

end ProverAsm.Bus.X64.LayoutOf.Body
