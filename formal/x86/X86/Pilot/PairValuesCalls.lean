module

public import X86.Pilot.PairValuesWit
public import X86.Pilot.LayerState

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a written block's `Layer::state` (53 to 60)

`e53`: the frame words the written path keeps (the result, the maps, `&Summand`), then `layer.state(segment, g)`;
its precondition from `WrPre` (the element, the block's bounds), its result the block (`blkP`).
-/

namespace X86.Pilot.PairValuesCalls

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs
open X86.Pilot.PairValuesCongr (word_keepW)

@[expose] public section

/-- `Layer::state`'s label. -/
def lsL : Label := "_RNvMNtCs11sAhps5gAM_17stable_keccak_gkr5layerNtB2_5Layer5state"

theorem elem_eq (P : BitVec 64) (g : Nat) :
    P + (BitVec.ofNat 64 g + BitVec.ofNat 64 g * 2) * 8#64 = P + BitVec.ofNat 64 (24 * g) := by
  congr 1
  rw [show (BitVec.ofNat 64 g + BitVec.ofNat 64 g * 2) * 8#64 =
    (BitVec.ofNat 64 g + BitVec.ofNat 64 g * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

section
variable [XHost]

/-- A byte of a read-only object through the steps. -/
theorem byte_keepW {m : MachineData} (hpre : Pre m) {P : BitVec 64} {n : Nat} (h : RO m P n) {d : DataMem}
    (hfr : SameOutside m.dmem d (Wr m)) {a : Nat} (ha : a < n) :
    d.get? (P + BitVec.ofNat 64 a) = m.dmem.get? (P + BitVec.ofNat 64 a) := by
  refine hfr _ fun hw => ?_
  have on := hpre.oNw
  have kn := hpre.kNw
  have rn := hpre.rNw
  have hnw := h.nw
  have ho := h.o
  have hk := h.k
  have hr := h.r
  unfold NoWrap at hnw on kn rn
  unfold Apart at ho hk hr
  have hP : (P + BitVec.ofNat 64 a).toNat = P.toNat + a := toNat_add_ofNat _ _ (by omega)
  rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub, hP] at hw
  · omega
  · by_cases hz : 16 * rowsN m = 0
    · omega
    · omega
  · omega

theorem e53 {k : Nat} (hp : Placed code k) (hls : Spec (Labels.label lsL) LayerState.Pre LayerState.Post)
    {m : MachineData} (hpre : Pre m) (st : MachineState) (hA : At53 k m st) : Eventually (stepX) (B60 k m) st := by
  have hb := hA.base
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  obtain ⟨ht, hs, hg⟩ := hA.ww
  have hW := hpre.wit ht
  have hR := hpre.wr ht hs hg
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  obtain ⟨m1, n1⟩ := hpre.src.part0 hk (n' := 48) (by decide) (by decide)
  obtain ⟨m2, n2⟩ := hW.lay.part0 hk (n' := 16) (by decide) (by decide)
  have a12 : Apart (srcP m) 48 (layP m) 16 := by have := hW.sl; unfold Apart at this ⊢; omega
  let E := Env.ofMachine st.data [(F0 m, 5664), (srcP m, 48), (layP m, 16)] (fun _ => 0)
    (Host.addrOf (k + 60)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (List.Pairwise.cons (by simp [hpre.src.f0 hpre (n' := 48) (by decide), hW.lay.f0 hpre (n' := 16) (by decide)])
      (List.pairwise_pair.mpr a12))
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664), (srcP m, 48), (layP m, 16)])
    (ret := (Host.addrOf (k + 60)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match E (init [5664, 48, 16] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hr0, trivial⟩ trivial trivial trivial
  have hm : Match E S53 st.data := by
    refine ((hm0.withAlign hal).withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .r10 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := srcP m) (n := 48) rfl, hA.r10]
      exact (BitVec.add_zero _).symm
    · show st.data.regs.get64 .r8 = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := layP m) (n := 16) rfl, hA.r8]
      exact (BitVec.add_zero _).symm
  ok_split w53_ok with hsp hcs hcx hsi hkp hww hrg h32 h64 h40 h48 h56
  refine walk_then hp w53 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hw := f0_same hpre hm' hwf rfl hww (by decide)
  have hrg0 : w53.S0.regions[0]? = some 5664 := by rw [hrg]; rfl
  have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
  have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) :=
    (hfr0.trans hw).mono fun _ h => h.elim id fun h => wf_wr hpre (.inl h)
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' hsp).trans (eval_ptr rfl 24)
  have hdi : st'.data.regs.get64 .rdi = l0 m := (X86.Cfg.reg_all hm' hkp (by simp)).trans hA.rdi
  have hdx : st'.data.regs.get64 .rdx = BitVec.ofNat 64 (seg m) := (X86.Cfg.reg_all hm' hkp (by simp)).trans hA.rdx
  have hcx' : st'.data.regs.get64 .rcx = BitVec.ofNat 64 (gI m) := (X86.Cfg.reg_of hm' hcx).trans hA.rax
  have hsi' : st'.data.regs.get64 .rsi = l1 m := (X86.Cfg.reg_of hm' hsi).trans
    ((load_eq (r := 2) rfl m2 (by decide)).trans (word_keepW hfr0 hpre hW.lay (by decide)))
  have hH : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (l0 m + BitVec.ofNat 64 o) = lw m o :=
    fun o ho => word_keepW hfr1 hpre hW.hdr ho
  have hgl : gI m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (m.regs.get64 .rcx).isLt
  have hgw : (BitVec.ofNat 64 (gI m)).toNat < (lw m 48).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgl]
    exact hg
  have hidx : LayerState.idxOf st'.data = BitVec.ofNat 64 (gI m) := by
    unfold LayerState.idxOf LayerState.gOf LayerState.writtenOf LayerState.selfOf
    rw [hcx', hdi, hH 48 (by decide)]
    exact ite_eq_left hgw
  have helem : LayerState.elemOf st'.data = lw m 8 + BitVec.ofNat 64 (24 * gI m) := by
    unfold LayerState.elemOf LayerState.vptrOf LayerState.selfOf
    rw [hidx, hdi, hH 8 (by decide), elem_eq]
  have hE : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (LayerState.elemOf st'.data + BitVec.ofNat 64 o) =
      word m.dmem (lw m 8 + BitVec.ofNat 64 (24 * gI m + o)) := fun o ho => by
    rw [helem, word_keepW hfr1 hpre hR.elem (a := o) ho, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hoff : LayerState.offOf st'.data =
      18446744073709538816#64 + ((BitVec.ofNat 64 (seg m) + 1) * lw m 32 - l1 m) * 12800#64 := by
    unfold LayerState.offOf LayerState.rndOf LayerState.segsOf LayerState.selfOf
    rw [hdx, hsi', hdi, hH 32 (by decide)]
  have hself : LayerState.selfOf st'.data = l0 m := hdi
  have hP : LayerState.Pre st'.data := by
    have hlog : LayerState.logOf st'.data % 64 = lg m := by
      unfold LayerState.logOf
      rw [hself, byte_keepW hpre hW.hdr hfr1 (a := 24) (by decide)]
      rfl
    have hheld : LayerState.heldOf st'.data = nb m := by
      unfold LayerState.heldOf
      rw [hlog]
      rfl
    have hil : LayerState.ilenOf st'.data = word m.dmem (lw m 8 + BitVec.ofNat 64 (24 * gI m + 16)) := hE 16 (by decide)
    have he0 := hR.elem.part0 hk1 (n' := 24) (by decide) (by decide)
    have hs0 := hW.hdr.part0 hk1 (n' := 56) (by decide) (by decide)
    have hf0 := f0_map hpre hk1
    have hef := hR.elem.f0 hpre (n' := 24) (by decide)
    have hhf := hW.hdr.f0 hpre (n' := 56) (by decide)
    have h24 : (F0 m + BitVec.ofNat 64 24).toNat = (F0 m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    have hro := hR.ho
    have hrr := hR.hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold LayerState.gOf
      rw [hcx', hheld, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgl]
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero hW.nb0)
    · unfold LayerState.vlenOf
      rw [hidx, hself, hH 16 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgl]
      exact hR.hi
    · rw [hoff, hil]
      exact hro
    · rw [hoff, hil]
      omega
    · rw [hself]; exact hs0.1
    · rw [hself]; exact hs0.2
    · rw [helem]; exact he0.1
    · rw [helem]; exact he0.2
    · rw [hsp1]; exact hf0.1.shift (by decide)
    · rw [hsp1]; exact hf0.2.shift (by decide) (by decide)
    · rw [hself, hsp1]; unfold Apart at hhf ⊢; rw [h24]; omega
    · rw [helem, hsp1]; unfold Apart at hef ⊢; rw [h24]; omega
  refine call_leaf (env := E) hpc' hls hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hax, -, hd2, hsv2⟩ := hq
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
    (hsv2.1 r hr).trans (X86.Cfg.reg_cs hm' hcs hr)
  have fw2 : ∀ o, fwd m st2.data.dmem o = fwd m st'.data.dmem o := fun o => by unfold fwd; rw [hd2]
  have fw : ∀ o, 32 + o + 8 ≤ 5664 → fwd m st'.data.dmem o = (loadSym w53.S0.mem 0 (32 + o) 8).eval E :=
    fun o ho => fwd_walk hm' hwf rfl hrg0 ho
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  have hw2 : SameOutside st.data.dmem st2.data.dmem (Wf m) :=
    (hw.trans (SameOutside.of_eq hd2 fun _ => False)).mono fun _ h => h.elim Or.inl False.elim
  have hfold : (Sym.load 1 16 8).eval E = foldP m :=
    (load_eq (r := 1) rfl m1 (by decide)).trans (word_keepW hfr0 hpre hpre.src (by decide))
  have c8 : fwd m st2.data.dmem 8 = outP m := by
    rw [fw2, fw 8 (by decide), h40]
    exact hA.r14
  have c16 : fwd m st2.data.dmem 16 = foldP m := by
    rw [fw2, fw 16 (by decide), h48]
    exact hfold
  have c24 : fwd m st2.data.dmem 24 = smP m := by
    rw [fw2, fw 24 (by decide), h56]
    exact hA.rsi
  refine ⟨hpc2, Base.step hpre hb hw2 hsp3 (hcs .rbp rfl) (fun p h => hsv2.2.1 p (hm'.kept hwf p h))
      (hsv2.2.2.trans hm'.df) ((fw2 0).trans (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h32))
      ((fw2 32).trans (fwd_keep hm' hwf rfl m0 hrg0 (by decide) h64)), ⟨⟨ht, hs, hg⟩, c8, c16, c24⟩, ?_⟩
  rw [hax]
  unfold LayerState.iptrOf
  rw [hoff, hE 8 (by decide)]
  show _ = word m.dmem (lw m 8 + (BitVec.ofNat 64 (gI m) + BitVec.ofNat 64 (gI m) * 2) * 8#64 + BitVec.ofNat 64 8) +
    (18446744073709538816#64 + ((BitVec.ofNat 64 (seg m) + 1) * lw m 32 - l1 m) * 12800#64) <<< 3
  rw [elem_eq, BitVec.add_assoc, ← BitVec.ofNat_add]

end

end

end X86.Pilot.PairValuesCalls
