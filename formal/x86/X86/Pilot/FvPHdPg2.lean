module

public import X86.Pilot.FvPHdPg

/-!
# `leanvm_fv_prove`'s guest: the program's drop at 556

**`pgIn_of`**: from 512's pending drops (`own_ops`'s order), `Program::from`'s result and the copy to 6152 (the
program's bytes those at 11792), `PgIn` at 556: the program's words (`PgW`), the drops carried (`Own.stable`) with the
stacked words' `free` appended, every block nonempty, the instructions' buffer 8-aligned, the hints' dangling 8.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (szOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- The pending drops at 512, `own_ops`'s order. -/
def l0 (oc op hc hp hn : BitVec 64) : List Pd := optF oc op ++ d4P hp hn :: optF hc hp

theorem pgL_eq (oc op hc hp hn sp : BitVec 64) : FvPPg.pgL oc op hc hp hn sp = l0 oc op hc hp hn ++ [frP sp] := by
  simp [FvPPg.pgL, l0]

theorem l0_mem {oc op hc hp hn : BitVec 64} {p : Pd} (h : p ∈ l0 oc op hc hp hn) :
    (∃ a, p = frP a) ∨ ∃ a n, p = d4P a n := by
  rcases List.mem_append.mp h with h | h
  · exact .inl ⟨_, (FvPPg.optF_eq h).1⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, (FvPPg.optF_eq h).1⟩

/-- **`PgIn` at 556.** -/
theorem pgIn_of (hpre : Pre K Kn M m) {d0 : MachineData} (hk0 : Kept m.dmem d0.dmem) (hdf0 : d0.df = false)
    {oc op hc hp hn : BitVec 64} (eoc : word d0.dmem (fa m 480) = oc) (eop : word d0.dmem (fa m 488) = op)
    (ehc : word d0.dmem (fa m 6384) = hc) (ehp : word d0.dmem (fa m 6392) = hp)
    (ehn : word d0.dmem (fa m 6400) = hn) (hown : Own K m d0 (l0 oc op hc hp hn))
    {ops : List (List Nat)} (hops : OpsAt d0.dmem (fa m 480) ops) (hn0 : ops.length ≠ 0)
    (hn30 : ops.length ≤ 2 ^ 30) {hs : List (Nat × List HintV)} (hhs : HintsAt d0.dmem (fa m 6384) hs)
    {mc : MachineData} (ha : AtFrom m d0.dmem mc) {d' : MachineData} (hpost : IsaFrom.Post mc d')
    {d3 : MachineData}
    (hb3 : ∀ o, 6152 ≤ o → o < 6384 → d3.dmem.get? (fa m o) = d'.dmem.get? (fa m (o + 5640)))
    (hch : SameOutside d0.dmem d3.dmem (fun q => FzW K m q ∨ d0.dmem.get? q = none))
    (hl3 : live d3.dmem = live d'.dmem) (hk3 : Kept d'.dmem d3.dmem) (hdf3 : d3.df = false) :
    FvPPg.PgIn K m d3 oc op hc hp hn (IsaFrom.stP mc d') := by
  obtain ⟨n1, n2, n3, n4, n5, -, -, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  obtain ⟨hcp, h104, -, hnz, hfresh, hlive, -, -, htag, hlvk, -, hsv⟩ := hpost
  have hout : IsaFrom.outOf mc = fa m 11792 := ha.rdi
  have hN : IsaFrom.nOf mc = ops.length := (pn_of ha).2.trans hops.len
  rw [hN] at h104 hfresh hlive
  have hkc : Kept d0.dmem mc.dmem := ha.kept
  have hkm : Kept m.dmem d3.dmem := ((hk0.trans hkc).trans hsv.2.1).trans hk3
  have esp : word d'.dmem (fa m (11792 + 112)) = IsaFrom.stP mc d' := by
    unfold IsaFrom.stP; rw [hout, FvPNode.fa_add]
  generalize IsaFrom.stP mc d' = sp at hnz hfresh hlive esp ⊢
  -- The program's words: `Program::from`'s result.
  have hw3 : ∀ o, o + 8 ≤ 232 → word d3.dmem (fa m (6152 + o)) = word d'.dmem (fa m (11792 + o)) := fun o ho =>
    word_shift fun i hi => by
      rw [FvPNode.fa_add, FvPNode.fa_add, hb3 _ (by omega) (by omega),
        show 6152 + o + i + 5640 = 11792 + o + i by omega]
  have hpw : ∀ j < 13, word d'.dmem (fa m (11792 + 8 * j)) = word mc.dmem (fa m (1920 + 8 * j)) := fun j hj => by
    have := hcp j hj
    rwa [hout, show IsaFrom.compOf mc = fa m 1920 from ha.rsi, FvPNode.fa_add, FvPNode.fa_add] at this
  have pw : FvPPg.PgW d3.dmem (fa m 6152) oc op hc hp hn sp := by
    refine ⟨(hw3 0 (by omega)).trans ((hpw 0 (by omega)).trans (ha.w0.trans eoc)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 8) = op
      rw [FvPNode.fa_add]; exact (hw3 8 (by omega)).trans ((hpw 1 (by omega)).trans (ha.w8.trans eop))
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 24) = hc
      rw [FvPNode.fa_add]; exact (hw3 24 (by omega)).trans ((hpw 3 (by omega)).trans (ha.w24.trans ehc))
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 24 + BitVec.ofNat 64 8) = hp
      rw [FvPNode.fa_add, FvPNode.fa_add]
      exact (hw3 32 (by omega)).trans ((hpw 4 (by omega)).trans (ha.w32.trans ehp))
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 24 + BitVec.ofNat 64 16) = hn
      rw [FvPNode.fa_add, FvPNode.fa_add]
      exact (hw3 40 (by omega)).trans ((hpw 5 (by omega)).trans (ha.w40.trans ehn))
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 48) = 0
      rw [FvPNode.fa_add]; exact (hw3 48 (by omega)).trans ((hpw 6 (by omega)).trans ha.w48)
    · show (word d3.dmem (fa m 6152 + BitVec.ofNat 64 48 + BitVec.ofNat 64 16)).toNat = 0
      rw [FvPNode.fa_add, FvPNode.fa_add, (hw3 64 (by omega)).trans ((hpw 8 (by omega)).trans ha.w64)]
      rfl
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 72) = 0
      rw [FvPNode.fa_add]; exact (hw3 72 (by omega)).trans ((hpw 9 (by omega)).trans ha.w72)
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 104) ≠ 0
      rw [FvPNode.fa_add, hw3 104 (by omega)]
      rw [hout, FvPNode.fa_add] at h104
      rw [h104]
      intro h
      have h1 : (BitVec.ofNat 64 (16 * ops.length)).toNat = 16 * ops.length := Nat.mod_eq_of_lt (by omega)
      have h2 : (0 : BitVec 64).toNat = 0 := rfl
      rw [h, h2] at h1
      omega
    · show word d3.dmem (fa m 6152 + BitVec.ofNat 64 104 + BitVec.ofNat 64 8) = sp
      rw [FvPNode.fa_add, FvPNode.fa_add]
      exact (hw3 112 (by omega)).trans esp
    · show (wordN d3.dmem (fa m 6152 + BitVec.ofNat 64 224) 4).toNat = 3
      rw [hout, FvPNode.fa_add] at htag
      rw [FvPNode.fa_add, wordN_shift (d := d'.dmem) (a := fa m (11792 + 224)) fun i hi => by
        rw [FvPNode.fa_add, FvPNode.fa_add, hb3 _ (by omega) (by omega),
          show 6152 + 224 + i + 5640 = 11792 + 224 + i by omega], htag]
      rfl
  -- The facts at 512.
  have hcap0 : capAt d0.dmem (fa m 480) = oc.toNat := by unfold capAt; rw [eoc]
  have hptr0 : ptrAt d0.dmem (fa m 480) = op := by unfold ptrAt; rw [FvPNode.fa_add]; exact eop
  have hcapH : capAt d0.dmem (fa m 6384) = hc.toNat := by unfold capAt; rw [ehc]
  have hptrH : ptrAt d0.dmem (fa m 6384) = hp := by unfold ptrAt; rw [FvPNode.fa_add]; exact ehp
  have hlenH : lenAt d0.dmem (fa m 6384) = hn.toNat := by unfold lenAt; rw [FvPNode.fa_add, ehn]
  have nz : ∀ {x : BitVec 64}, x ≠ 0 → x.toNat ≠ 0 := fun {x} h e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  have pos0 : ∀ p ∈ l0 oc op hc hp hn, ∀ b ∈ p.C.blk (vm m d0 p), b.2 ≠ 0 := by
    intro p hp' b hb
    rcases List.mem_append.mp hp' with h | h
    · obtain ⟨rfl, hc0⟩ := FvPPg.optF_eq h
      rw [FvPNode.free_blk, List.mem_singleton] at hb
      subst hb
      have hc0' : capAt d0.dmem (fa m 480) ≠ 0 := by rw [hcap0]; exact nz hc0
      have hl := (hops.vec.own hc0').2.1
      rw [hptr0] at hl
      show szOf d0.dmem op ≠ 0
      unfold szOf; rw [hl, Option.getD_some]
      omega
    · rcases List.mem_cons.mp h with rfl | h
      · rw [d4_blk, ← hptrH, ← hlenH, hhs.len] at hb
        exact hhs.pos b hb
      · obtain ⟨rfl, hc0⟩ := FvPPg.optF_eq h
        rw [FvPNode.free_blk, List.mem_singleton] at hb
        subst hb
        have hc0' : capAt d0.dmem (fa m 6384) ≠ 0 := by rw [hcapH]; exact nz hc0
        have hl := (hhs.vec.own hc0').2.1
        rw [hptrH] at hl
        show szOf d0.dmem hp ≠ 0
        unfold szOf; rw [hl, Option.getD_some]
        omega
  have hlmc : live mc.dmem = live d0.dmem := AllocModel.live_congr fun i hi => ha.wr _ fun hw => by
    have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    have h8 := FvPNode.g8_nat hpre
    have f1 := FvPNode.fa_nat hpre (o := 1920) (by omega)
    rw [n4] at n9
    rcases hw with h | h
    · rw [inRange_iff (by rw [h8]; omega), h8, hq] at h; omega
    · rw [inRange_iff (by rw [f1]; omega), f1, hq] at h; omega
  have hbm : ∀ p ∈ l0 oc op hc hp hn, ∀ b ∈ p.C.blk (vm m d0 p), (mc.dmem.get? b.1).isSome := fun p hp' b hb => by
    have hm := (fd_blk (l0_mem hp') (hown.ok p hp') b hb).2.2.1
    have := hm 0 (Nat.pos_of_ne_zero (pos0 p hp' b hb))
    rw [BitVec.add_zero] at this
    exact hkc _ this
  have hl : ∀ p ∈ l0 oc op hc hp hn, ∀ b ∈ p.C.blk (vm m d0 p), live d3.dmem b.1 = live d0.dmem b.1 :=
    fun p hp' b hb => by rw [hl3, hlvk _ (hbm p hp' b hb), hlmc]
  have hf : ∀ p ∈ l0 oc op hc hp hn, ∀ x ∈ p.C.foot (vm m d0 p), ∀ i < x.2,
      d3.dmem.get? (x.1 + BitVec.ofNat 64 i) = d0.dmem.get? (x.1 + BitVec.ofNat 64 i) := fun p hp' x hx i hi => by
    obtain ⟨h1, h2⟩ := fd_foot (l0_mem hp') (hown.ok p hp') x hx i hi
    exact hch _ (safe_keep hpre h2 FvPPg.notIn_zero h1)
  have hdf : d3.df = d0.df := hdf3.trans hdf0.symm
  have hown3 := hown.stable hpre hf hl hkm hdf
  -- The stacked words' `free`.
  have hlv3 : live d3.dmem sp = some (128 * ops.length) := by rw [hl3, hlive]
  have hsz : szOf d3.dmem sp = 128 * ops.length := by unfold szOf; rw [hlv3]; rfl
  have hsfr : ∀ i < 128 * ops.length, mc.dmem.get? (sp + BitVec.ofNat 64 i) = none := hfresh.2.1
  have hok := frP_ok hpre hkm hdf3 hnz hlv3 (by omega) (fun i hi => ByteVecKit.none_of_kept (hk0.trans hkc)
    (hsfr i hi)) (hfresh.2.2.1.of_kept hk3) hfresh.1 hfresh.2.2.2
  have hsep : ∀ p ∈ l0 oc op hc hp hn, PSep m d3 p (frP sp) := fun p hp' => by
    obtain ⟨-, hb, -⟩ := FvPNode.pd_key hpre (hown.ok p hp') (hf p hp') (hl p hp') hkm hdf
    refine ⟨fun b hb' x hx i hi hin => ?_, fun b hb' b' hb'' he => ?_⟩
    · rw [hb] at hb'
      rw [free_foot, List.mem_singleton] at hx
      subst hx
      dsimp only at hi
      rw [hsz] at hi
      have hm := (fd_blk (l0_mem hp') (hown.ok p hp') b hb').2.2.1
      have := in_mapped (hm.of_kept hkc) hin
      rw [hsfr i hi] at this
      cases this
    · rw [hb] at hb'
      rw [FvPNode.free_blk, List.mem_singleton] at hb''
      subst hb''
      have := hbm p hp' b hb'
      dsimp only at he
      rw [he] at this
      have h0 := hsfr 0 (by omega)
      rw [BitVec.add_zero] at h0
      rw [h0] at this
      cases this
  refine ⟨pw, by rw [pgL_eq]; exact Own.snoc hown3 hok hsep, fun p hp' b hb => ?_, fun h0 => ?_, fun h0 => ?_, hdf3,
    hkm⟩
  · rw [pgL_eq] at hp'
    rcases List.mem_append.mp hp' with h | h
    · obtain ⟨-, hb0, -⟩ := FvPNode.pd_key hpre (hown.ok p h) (hf p h) (hl p h) hkm hdf
      rw [hb0] at hb
      exact pos0 p h b hb
    · obtain rfl := List.mem_singleton.mp h
      rw [FvPNode.free_blk, List.mem_singleton] at hb
      subst hb
      show szOf d3.dmem sp ≠ 0
      rw [hsz]
      omega
  · have hc0 : capAt d0.dmem (fa m 480) ≠ 0 := by rw [hcap0]; exact nz h0
    have h1 := hops.al hc0
    have h2 := (hops.vec.own hc0).1
    rw [hptr0] at h1 h2
    have := nz h2
    omega
  · have := hhs.p8 (by rw [hcapH, h0]; rfl)
    rwa [hptrH] at this

end

end

end X86.Pilot.FvPHd
