module

public import X86.Pilot.ExecScalarsRestExec

/-!
# `cpu::execute::execute_scalars`: the frees' base

`RB m sF d0` at the first `free`'s call (`d0`, RSP at `F8`): what the frees, the drop and the return need. The
caller's bytes outside the window, the result and the registry as at the entry, the caller's words, the `Execution`
the model's final state with its blocks (`ob0`) fresh, the blocks to free (`fgL`) owned, pairwise apart, apart from
the `Execution`'s blocks and bytes; the `GPow` accepted with its blocks live. `rb_of`: from the copy (`CpAt`) and the
walk to the call.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.ExecScalarsModel
open X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsFinCopy X86.Pilot.ExecScalarsLiveKit

@[expose] public section

variable [AllocModel]

/-- What the function may change: the window, the result, the registry, bytes that were not data memory. -/
def PostX (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Wn m) nWn q ∨ InRange (outP m) 248 q ∨ InRange base size q ∨ m.dmem.get? q = none

omit [AllocModel] in
/-- The blocks the `Execution` takes are blocks of the representation. -/
theorem ob_sub {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n : Nat) :
    ∀ c ∈ ob0 d F, c ∈ blocks GR d F n := fun c hc => by
  rw [blocks_eq]
  simp only [ob0, List.mem_append, List.mem_cons] at hc
  rcases hc with ((rfl | hc) | rfl | hc) | rfl | hc
  · simp
  · simp [hc]
  · simp
  · simp [hc]
  · simp
  · simp at hc

/-- A block freed, nonempty, is live at its size. -/
theorem fg_live {S : Sem} {GR : GRep S} {m : MachineData} {d : DataMem} {F : BitVec 64} {n ns : Nat}
    (hr : Rep GR m (Wn m) nWn d F n ns) : ∀ b ∈ fgL GR d F n, b.2 ≠ 0 → live d b.1 = some b.2 := by
  have vl : ∀ {v : BitVec 64} {e : Nat}, 0 < e → VecAt d v e → (vblk d v e).2 ≠ 0 →
      live d (vblk d v e).1 = some (vblk d v e).2 := fun {v} {e} he hv h0 => by
    have hc : capAt d v ≠ 0 := fun hc => h0 (by show blkAt _ _ _ = 0; unfold blkAt; simp [hc])
    show live d (ptrAt d v) = some (blkAt d v _)
    unfold blkAt
    simp only [hc, ↓reduceIte]
    exact (hv.own hc).2.1
  intro b hb h0
  simp only [fgL, List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | hb
  · have hm : GPowX.mN d (at' F 296) ≠ 0 := fun e => h0 (by show 24 * _ = 0; rw [e296, e])
    have := (hr.links.tbl hm).2.2.2.2.1
    show live d (GPowX.mP d (at' (at' F 272) 24)) = some (24 * GPowX.mN d (at' (at' F 272) 24))
    rw [e296]
    exact this
  · exact vl (by decide) (by rw [at_add]; exact hr.chains) h0
  · exact vl (by decide) (by rw [at_add]; exact hr.edges) h0
  · exact vl (by decide) hr.next h0
  · exact hr.hints.2.1
  · exact hr.glive b hb h0

variable [XHost]

/-- **The frees' base** at the first `free`'s call `d0`. -/
structure RB {S : Sem} (GR : GRep S) (m : MachineData) (sF : StW S.G) (d0 : MachineData) : Prop where
  hs : Stk (1736 + cStk) m
  out : OutOk m
  rsp : rspOf d0 = F8 m
  df : d0.df = false
  wmap : Mapped d0.dmem (Wn m) nWn
  same : SameOutside m.dmem d0.dmem (PostX m)
  kept : Kept m.dmem d0.dmem
  words : WordsAt d0.dmem (Fr m) (ws m)
  exec : ExecAt (ctx m) sF d0.dmem (outP m)
  oeq : outBlocks d0.dmem (outP m) = ob0 d0.dmem (Fr m)
  ofresh : ∀ c ∈ ob0 d0.dmem (Fr m), ∀ i < c.2, m.dmem.get? (c.1 + BitVec.ofNat 64 i) = none
  oown : ∀ c ∈ ob0 d0.dmem (Fr m), c.2 ≠ 0 → NoWrap c.1 c.2 ∧ Apart c.1 c.2 (Wn m) nWn ∧ Apart c.1 c.2 base size
  own : ∀ b ∈ fgL GR d0.dmem (Fr m) (ctx m).nops, b.2 ≠ 0 → OwnR m d0.dmem b
  ffresh : ∀ b ∈ fgL GR d0.dmem (Fr m) (ctx m).nops, ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none
  pw : List.Pairwise RR (fgL GR d0.dmem (Fr m) (ctx m).nops)
  ob : ∀ x ∈ fgL GR d0.dmem (Fr m) (ctx m).nops, ∀ c ∈ ob0 d0.dmem (Fr m), RR x c
  ofl : ∀ x ∈ fgL GR d0.dmem (Fr m) (ctx m).nops, x.2 ≠ 0 → Apart x.1 x.2 (outP m) 248
  t0 : (tB d0.dmem (Fr m) (ctx m).nops).2 ≠ 0
  rdi : reg d0 .rdi = (tB d0.dmem (Fr m) (ctx m).nops).1
  lcap : word d0.dmem (at' (Fr m) 296) = 0 ↔ (lB d0.dmem (Fr m)).2 = 0
  gok : GR.ok d0.dmem (at' (Fr m) 640)
  glive : ∀ b ∈ GR.blk d0.dmem (at' (Fr m) 640), b.2 ≠ 0 → live d0.dmem b.1 = some b.2

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {st0 st : MachineState}

/-- **The base** from the copy and the walk to the first `free`'s call. -/
theorem rb_of (hX : CpAt GR k m s st0 st) (ho : OutOk m) {d0 : MachineData}
    (hf1 : SameOutside st.data.dmem d0.dmem fun q => WinM m q ∨ InRange (at' (outP m) 24) 8 q ∨
      InRange (at' (outP m) 232) 16 q)
    (hk1 : Kept st.data.dmem d0.dmem) (hdf1 : d0.df = st.data.df) (hr1 : rspOf d0 = F8 m)
    (hrdi : reg d0 .rdi = word st0.data.dmem (Fr m))
    (hw24 : word d0.dmem (at' (outP m) 24) = BitVec.ofNat 64 (npow2 s.mem.used))
    (hw232 : word d0.dmem (at' (outP m) 232) = BitVec.ofNat 64 s.steps)
    (hw240 : word d0.dmem (at' (outP m) 240) = BitVec.ofNat 64 s.mem.used) : RB GR m s d0 := by
  have bd := hX.mx.bd
  have hs := bd.stk
  have hr := bd.rep
  have hOn := ho.nw
  unfold NoWrap at hOn
  have hS0 : SameOutside st0.data.dmem st.data.dmem (X0 m) := hX.same
  have hD : SameOutside st0.data.dmem d0.dmem (X0 m) := (hS0.trans hf1).mono fun q h => by
    rcases h with h | h | h
    · exact h
    · exact .inl h
    · rcases h with h | h
      · exact .inr (.inr (by
          unfold at' at h
          rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
            X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
          rw [X86.Sym.inRange_iff hOn]; omega))
      · exact .inr (.inr (by
          unfold at' at h
          rw [X86.Sym.inRange_iff (by rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega),
            X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
          rw [X86.Sym.inRange_iff hOn]; omega))
  obtain ⟨hex, hoe⟩ := exec0 hX ho hf1 hw24 hw232 hw240
  have hl := live0 hs ho hD
  have eF := fgL_eq hs ho hD hr
  have eO := ob0_eq hs ho hD hr
  have eG := GR.congr st0.data.dmem d0.dmem (at' (Fr m) 640)
    (fr_ag hs ho hD (o := 640) (n := 96) (by decide) (by decide))
    fun b hb => blk_ag hs ho hD hr (mem_g GR _ (Fr m) _ hb)
  have e0 : word d0.dmem (Fr m) = word st0.data.dmem (Fr m) := by
    have := fw0 hs ho hD (o := 0) (by decide) (by decide)
    rwa [at0] at this
  have hkm : Kept m.dmem d0.dmem := fun q h => hk1 q (hX.kept q (bd.cf.kept q h))
  have hfl := fg_live hr
  have hfb : ∀ b ∈ fgL GR st0.data.dmem (Fr m) (ctx m).nops, b ∈ blocks GR st0.data.dmem (Fr m) (ctx m).nops :=
    fun b hb => (fg_sub GR _ _ _).subset hb
  refine ⟨hs, ho, hr1, by rw [hdf1, hX.df, bd.cf.df]; exact hs.df, hs.wMap.of_kept hkm, fun q hq => ?_, hkm,
    bd.cf.words.keep hD fun p hp i hi => ?_, hex, by rw [hoe, eO], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by show 16 * _ ≠ 0; have := bd.pos; omega, by rw [hrdi]; exact e0.symm, ?_, by rw [eG.2.1]; exact hr.g, ?_⟩
  · -- the caller's bytes
    have h1 : ¬InRange (Wn m) nWn q := fun h => hq (.inl h)
    have h2 : ¬InRange base size q := fun h => hq (.inr (.inr (.inl h)))
    have h3 : (m.dmem.get? q).isSome := by
      cases e : m.dmem.get? q
      · exact absurd (.inr (.inr (.inr e))) hq
      · rfl
    refine (hD q fun h => ?_).trans (bd.keep q h1 h2 h3)
    rcases h with h | h | h
    · refine h1 ?_
      have hW := (win_facts hs).1
      unfold WinM at h
      unfold NoWrap nWn at hW
      rw [X86.Sym.inRange_iff (by omega)] at h
      rw [X86.Sym.inRange_iff (by unfold nWn; omega)]
      unfold nWn
      omega
    · obtain ⟨hk, he⟩ := inRange_eq h
      refine h1 ?_
      rw [← he]
      exact fr_win hs (o := 904) (n := 8) (by decide) hk
    · exact hq (.inr (.inl h))
  · -- the caller's words
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact x0_fr hs ho (by simp) (by simp) hi
  · rw [eO]
    exact fun c hc => hr.fresh c (ob_sub GR _ _ _ c hc)
  · rw [eO]
    exact fun c hc h0 => ⟨(hr.own c (ob_sub GR _ _ _ c hc) h0).2, hr.win c (ob_sub GR _ _ _ c hc) h0,
      hr.gh c (ob_sub GR _ _ _ c hc) h0⟩
  · rw [eF]
    intro b hb h0
    have hb' := hfb b hb
    have hlv := hfl b hb h0
    refine ⟨fun e => ?_, h0, by rw [hl]; exact hlv, Agree.mapped (blk_ag hs ho hD hr hb') (hr.own b hb' h0).1,
      (hr.own b hb' h0).2, hr.gh b hb' h0, hr.win b hb' h0⟩
    rw [e, live_null] at hlv
    exact absurd hlv (by simp)
  · rw [eF]
    exact fun b hb => hr.fresh b (hfb b hb)
  · rw [eF]
    exact rr_pw GR _ _ _ hr.apart
  · rw [eF, eO]
    exact rr_ob GR _ _ _ hr.apart
  · rw [eF]
    intro x hx h0
    have := apart_out ho (hr.fresh x (hfb x hx)) (hr.own x (hfb x hx) h0).2 h0 (x := 0) (k := 248) (by decide)
      (by decide)
    rwa [at0] at this
  · -- the links' capacity
    have e1 : word d0.dmem (at' (Fr m) 296) = word st0.data.dmem (at' (Fr m) 296) :=
      fw0 hs ho hD (by decide) (by decide)
    have e2 : GPowX.mN d0.dmem (at' (Fr m) 296) = GPowX.mN st0.data.dmem (at' (Fr m) 296) := by
      unfold GPowX.mN
      rw [(fr_ag hs ho hD (o := 296) (n := 24) (by decide) (by decide)).atR (o := 16) (by decide)]
    show word d0.dmem (at' (Fr m) 296) = 0 ↔ 24 * GPowX.mN d0.dmem (at' (at' (Fr m) 272) 24) = 0
    rw [e296, e1, e2]
    unfold GPowX.mN
    rw [← hr.links.cap]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      apply BitVec.eq_of_toNat_eq
      show _ = 0
      omega
  · rw [eG.2.2]
    intro b hb h0
    rw [hl]
    exact hr.glive b hb h0

end

end

end X86.Pilot.ExecScalarsRest
