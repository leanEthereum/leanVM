module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Step
public import ProverAsm.Bus.X64.LayoutOf.Body.Calls
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Heavy

/-!
# The growth of a `Vec` that a function holds

- `ResTo`: `do_reserve_and_handle`'s contract for `Vec`s whose new size is below `2^63`, its stops in `Stp`;
  `resTo_alloc`: the only stop is a failed allocation;
- `HeldO.rawPre`: what both `grow_one` and `do_reserve_and_handle` ask of the 16 bytes at RDI and of their block;
- `AtO.grown`: a call of one of them.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive Disjoint stackRegion NotOwned)
open ProverAsm.Bus.X64.LayoutTables (SwapLive)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks SpecTo vblk vblk_ne Al8 frame_split inRegions_append inRegions_perm
  inRegions_one)
open ProverAsm.Runtime.X64.Reserve (newCap reserve_alloc_relabel)
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_sub_of_le)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **`do_reserve_and_handle`'s contract** for elements of `n` bytes aligned to 8, on a `Vec` whose new block has fewer
than `2^63` bytes: its stops are in `Stp`. -/
def ResTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S n : Nat) : Prop :=
  ∀ σ h, SpecTo Stp (Kraken.label! coreReserveSym)
    (fun m ↦ ReservePreFor n 8 true rt S σ h m ∧ (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 64 ∧
      n * newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat n + 8 ≤ 2 ^ 63) (ReservePostFor n 8 rt S σ h)

end

public section

variable [Host]

/-- **Its only stop is a failed allocation.** -/
theorem resTo_alloc {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S Sr n : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hn : 0 < n) : ResTo AllocStop rt S n :=
  fun σ h m ⟨h1, h2, h3⟩ ↦ (reserve_alloc_relabel id (by rwa [map_relabel_id])
    (ProverAsm.Runtime.X64.FinishGrow.fgSpecQ_of_fgSpec (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre
      (S := Sr + 80) (Nat.le_refl _)) (Nat.dvd_refl 8)) rfl (by omega) hn (by decide) σ h m h1 h2 h3).mono
    fun _ hs ↦ hs.imp_right fun ⟨h4, h5⟩ ↦ .inr ⟨h4, h5⟩

variable {z : Pm} {k nb Sc : Nat} {wr : List Nat} {σ : RtState} {A B : Cut2}
  {bl bl' : (Nat → BitVec 64) → List Blk} {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {Sy : SState} {σs : List (Nat × Sym)} {lim clim : List (Nat × Nat × Nat)}

theorem ofNat_toNat' {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem hdr_block {q : BitVec 64} {c n : Nat} (hc : c < 2 ^ 64) :
    (⟨BitVec.ofNat 64 c, q⟩ : VecHdr).block n = vblk q n c := by
  unfold VecHdr.block vblk
  by_cases h0 : c = 0
  · rw [ite_eq_left h0, ite_eq_left (by show BitVec.ofNat 64 c = 0; rw [h0]; rfl)]
  · rw [ite_eq_right h0, ite_eq_right fun h ↦ h0 ((ofNat_toNat' hc).symm.trans (congrArg BitVec.toNat h))]
    simp only [ofNat_toNat' hc]

/-- **What a growth asks** of the `RawVecInner` at `a`, of capacity `c` and pointer `q`, its elements of `n` bytes. -/
theorem HeldO.rawPre {bl op : List Blk} {P : DataMem → Prop} {d : MachineData} (H : HeldO z bl op P σ d) (C : z.Ok)
    (hsp : rspOf d = z.base) (hSc : Sc + z.F ≤ z.S) (hF8 : 8 ≤ z.F) {a q : BitVec 64} {c n : Nat} (hnw : NoWrap a 16)
    (hm : ∀ x, InRange a 16 x → z.Mine x ∧ ¬ scratchRet d Sc x) (hc : UsizeAt d.dmem a c)
    (hq : UsizeAt d.dmem (off a 8) q.toNat) (hbl : ∀ b ∈ vblk q n c, b ∈ bl) :
    RawVecAt d.dmem a ⟨BitVec.ofNat 64 c, q⟩ ∧ BlocksLive σ d.dmem ((⟨BitVec.ofNat 64 c, q⟩ : VecHdr).block n) ∧
      Disjoint ((a, 16) :: stackRegion d Sc :: (⟨BitVec.ofNat 64 c, q⟩ : VecHdr).block n) ∧ NotOwned σ [(a, 16)] ∧
      GotApart a 16 := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have hle : Sc ≤ (rspOf d).toNat := by rw [hsp, s4]; omega
  have hst : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf z.m0).toNat - z.F - Sc := by
    rw [toNat_sub_of_le hle, hsp, s4]
  have hstk : ∀ x : BitVec 64, scratchRet d Sc x ↔
      (rspOf z.m0).toNat - z.F - Sc ≤ x.toNat ∧ x.toNat < (rspOf z.m0).toNat - z.F + 8 := fun x ↦ by
    rw [scratchRet_iff hle (by rw [hsp, s4]; omega), hsp, s4]
  have hlb : ∀ b ∈ vblk q n c, b ∈ σ.live := fun b hb ↦ H.block (hbl b hb)
  have hwb : ∀ b ∈ vblk q n c, NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb ↦
    ⟨(H.apart.2.2 b (hlb b hb)).2.1, (H.apart.2.2 b (hlb b hb)).2.2.2.2.1⟩
  have hws : NoWrap (rspOf d - BitVec.ofNat 64 Sc) (Sc + 8) := by unfold NoWrap; omega
  rw [hdr_block hc.1]
  refine ⟨⟨?_, ?_⟩, fun b hb ↦ ⟨hlb b hb, (H.apart.2.2 b (hlb b hb)).1, (hwb b hb).1⟩, ⟨fun r hr ↦ ?_, ?_⟩,
      fun x hx ho ↦ ?_,
    fun l hl i hi h ↦ (C.mine (hm _ h).1).2.2.1 l hl i hi rfl⟩
  · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 c).toNat
    rw [ofNat_toNat' hc.1]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt hc
  · exact ProverAsm.Bus.X64.wordAt_of_usizeAt hq
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnw
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hws
    · exact (hwb r hr).1
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ?_⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact apart_of_disjoint hnw hws (Nat.succ_pos 15) (Nat.succ_pos _) fun x h1 h2 ↦ (hm x h1).2 h2
      · exact apart_of_disjoint hnw (hwb r hr).1 (Nat.succ_pos 15) (hwb r hr).2 fun x h1 h2 ↦
          (C.mine (hm x h1).1).2.1 (H.block_byte ⟨r, hbl r hr, h2⟩).2.2.2
    · refine apart_of_disjoint hws (hwb r hr).1 (Nat.succ_pos _) (hwb r hr).2 fun x h1 h2 ↦ ?_
      exact (C.stack_byte (C.callee_stack hsp hSc h1)).2.1 (H.block_byte ⟨r, hbl r hr, h2⟩).2.2.2
    · unfold vblk
      split
      · exact .nil
      · exact List.pairwise_singleton _ _
  · exact (C.mine (hm x (inRegions_one.mp hx)).1).2.1 (H.own ho)

/-- **A call that grows a `Vec`** of elements of `n` bytes at `a`, offset `o` of region `r`, of capacity `c` and pointer
`q`: its new capacity and pointer are the ghosts `jc` and `jp`. -/
theorem AtO.grown (C : z.Ok) (hA : AtO z k nb wr A bl P g st) (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {Stp : MachineState → Prop} {n keep c r o jc jp : Nat}
    {q a : BitVec 64} {Pc : Nat → Prop} {Pre : RtState → MachineData → Prop} {rest : List Blk}
    (hspec : ∀ σ, SpecTo Stp (Kraken.label! l) (Pre σ)
      fun m m' ↦ GrownPost n 8 z.rt Sc σ ⟨BitVec.ofNat 64 c, q⟩ Pc keep m m')
    (hok : callOk2 σs [] [(r, o, jc), (r, o + 8, jp)] A B B.rs.length Sy lim clim [] = true)
    (hck : callCk z.F nb wr A B σs [] [(r, o, jc), (r, o + 8, jp)] Sy lim clim = true) (hSc : Sc + z.F ≤ z.S)
    (hj : jc ≠ jp) (hrdi : reg st1.data .rdi = a)
    (ha : (A.envAt k g st.data).base r + BitVec.ofNat 64 o = a)
    (hcl : ∀ x, InLim (A.envAt k g st.data) clim x ↔ InRange a 16 x) (hc : c < 2 ^ 64) (hPc : ∀ x, Pc x → x ≠ 0)
    (hmine : ∀ x, InRange a 16 x → z.Mine x) (hbl : (bl g).Perm (vblk q n c ++ rest))
    (hrest : ∀ x, InRegions (blks nb A g) x → InRegions rest x)
    (hPre : ∀ σ, HeldO z (bl g) (blks nb A g) (P g) σ st1.data → RtPre z.rt Sc σ st1.data →
      rspOf st1.data = z.base → Pre σ st1.data)
    (hbl' : ∀ d2, let g' := gC σs [] [(r, o, jc), (r, o + 8, jp)] (A.envAt k g st.data) d2
      bl' g' = (g' jp, n * (g' jc).toNat) :: rest)
    (hP : ∀ d2 (d : DataMem), let g' := gC σs [] [(r, o, jc), (r, o + 8, jp)] (A.envAt k g st.data) d2
      Pc (g' jc).toNat → n * (g' jc).toNat < 2 ^ 63 → Al8 (g' jp) →
      (∀ i < n * keep, (∀ x ∈ blks nb A g, ¬ InRange x.1 x.2 (g' jp + BitVec.ofNat 64 i)) →
        i < n * (g' jc).toNat → d.get? (g' jp + BitVec.ofNat 64 i) =
          some ((st1.data.dmem.get? (q + BitVec.ofNat 64 i)).getD 0)) →
      (∀ x, InRegions rest x → ¬ InRegions (blks nb A g) x → d.get? x = st1.data.dmem.get? x) → P' g' d) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtO z k nb wr B bl' P' g' st2) ∨ Stp st2) st1 := by
  refine AtO.call C hA hm hpc hspec hok hck hSc hrest hPre (bl' := bl') (P' := P') fun σ d2 H hsp hpost ↦ ?_
  obtain ⟨σ2, h', hrel, ⟨hc2, hq2⟩, hcap, hsz, hal, -, hby, hlive, hmv, hno, -, hhole, hdf⟩ := hpost
  rw [hdr_block hc] at hrel hlive hmv
  rw [hrdi] at hrel hc2 hq2 hno
  have hnew : h'.block n = [(h'.ptr, n * h'.cap.toNat)] := by
    unfold VecHdr.block
    rw [ite_eq_right fun h ↦ hPc _ hcap (by rw [h]; rfl)]
  rw [hnew] at hlive hmv
  set g' := gC σs [] [(r, o, jc), (r, o + 8, jp)] (A.envAt k g st.data) d2 with hg'
  have hgc : g' jc = h'.cap := by
    rw [hg']
    unfold gC
    simp only [List.find?_nil, List.find?_cons_of_pos, beq_self_eq_true, ha]
    rw [ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt hc2 h'.cap.isLt), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hgp : g' jp = h'.ptr := by
    rw [hg']
    unfold gC
    rw [List.find?_nil, List.find?_cons_of_neg (by simpa using hj), List.find?_cons_of_pos (by simp)]
    simp only
    have := ProverAsm.Bus.X64.usizeAt_of_wordAt hq2 h'.ptr.isLt
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha, ProverAsm.Bus.X64.word_of_usizeAt this, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hsub : ∀ b ∈ vblk q n c, b ∈ bl g := fun b hb ↦ hbl.mem_iff.mpr (List.mem_append_left _ hb)
  have hb' : bl' g' = (h'.ptr, n * h'.cap.toNat) :: rest := by rw [hbl' d2, ← hg', hgp, hgc]
  have hpb : (bl' g').Perm ([(h'.ptr, n * h'.cap.toNat)] ++ rest) := by
    rw [hb']
    exact .rfl
  refine ⟨σ2, vblk q n c, [(h'.ptr, n * h'.cap.toNat)], ⟨?_, hrel.1.1, hdf, hhole, ?_, ?_⟩, hbl, hpb,
    fun hs d' hd' ↦ ?_⟩
  · exact frame_split hrel (fun x h ↦ h.imp_left (hcl x).mpr) (fun _ h ↦ h) fun x h ho ↦
      absurd ho (hno x (inRegions_one.mpr ((hcl x).mp h)))
  · by_cases h0 : c = 0
    · have hv : vblk q n c = [] := ite_eq_left h0
      rw [hv] at hlive ⊢
      exact ⟨σ.live, .rfl, by rw [hlive]; exact .rfl⟩
    · have hm := H.block (hsub (q, n * c) (by
        rw [vblk_ne h0]
        exact List.mem_singleton_self _))
      rw [vblk_ne h0] at hlive ⊢
      exact ⟨σ.live.erase (q, n * c), List.perm_cons_erase hm, by rw [hlive]; exact .rfl⟩
  · intro b hb x hx
    rcases hmv with h | h
    · exact .inr (.inr ⟨b, h ▸ hb, hx⟩)
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact ((h b hb).2.2 i hi).1
  · refine hP d2 d' (by rw [← hg', hgc]; exact hcap) (by rw [← hg', hgc]; exact hsz) (by rw [← hg', hgp]; exact hal)
      (fun i hi hn hi' ↦ ?_) fun x hx hn ↦ ?_
    · rw [← hg', hgp] at hn ⊢
      rw [← hg', hgc] at hi'
      rw [hd' _ (by rw [hb']; exact ⟨_, List.mem_cons_self, inRange_base hi'⟩) fun ⟨b, hb, h⟩ ↦ hn b hb h]
      have := hby i (by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi)
      rw [this]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    · rw [hd' x (by rw [hb']; exact inRegions_append (l := [_]).mpr (.inr hx)) hn]
      exact hs x hx fun h ↦ (C.mine (hmine x ((hcl x).mp h))).2.1
        (H.block_byte ((inRegions_perm hbl).mpr (inRegions_append.mpr (.inr hx)))).2.2.2

end

#guard_axioms resTo_alloc
#guard_axioms HeldO.rawPre
#guard_axioms AtO.grown

end ProverAsm.Bus.X64.LayoutOf.Fn
