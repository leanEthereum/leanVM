module

public import X86.Pilot.ReplayScTurnD

/-!
# `transcript::replay_sumcheck`: the store's walk

From `St`: the walk `wT` (the store, the rounds' counter), to the head (`H (t + 1)`) or the return.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.PushSiteKit (shl4 elem2)
open X86.Pilot.ReplayScWalks X86.Code.F.Transcript_replay_sumcheck_d20929a6
open X86.Model.Sponge

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
theorem len_val {m : MachineData} {s : Sponge} {o : Nat} {chs : List (List (BitVec 64))} {d : DataMem}
    (hM : Mem m s o chs d) (hv : vOf m ≠ 0) (hr : lenAt d (vOf m) < capAt d (vOf m)) :
    word d (vOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt d (vOf m)) ∧ lenAt d (vOf m) + 1 < 2 ^ 63 := by
  have := (hM.vec hv).vec.capOk
  refine ⟨?_, by omega⟩
  unfold lenAt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The store's walk**: to the head or the return. -/
theorem turnE {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState}
    (hS : St k m t st) : Eventually stepX (fun st' => Ret m st' ∨ H k m (t + 1) st') st := by
  have hv := hS.hv
  have hM := hS.mem
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM
  have hvM := hdr_map hpre hv hM
  obtain ⟨slM, slN, sBA, svA, hs, hpN⟩ := sl_ok hpre hv hM hS.room
  obtain ⟨hlv, hl63⟩ := len_val hM hv hS.room
  have hBv := bv_apart hpre hv
  have vN := hpre.vN hv
  have hwf : (E3 m st.data).WF := Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hvM, vN⟩, ⟨slM, slN⟩, trivial⟩ (by simp [hBv, sBA, svA])
  have hrsp := hS.rsp
  have hr14 := hS.r14
  have hr12 : reg st.data .r12 = BitVec.ofNat 64 (lenAt st.data.dmem (vOf m)) := hS.r12.trans hlv
  have hm : Match (E3 m st.data) ReplayScWalks.ST st.data := by
    match_with using [ReplayScWalks.ST, slotS, E3] [hrsp, hr14] []
    show BinOp.apply .add .W64 ((E3 m st.data).load 1 8 8)
      (BinOp.apply .shl .W64 (reg st.data .r12) (BitVec.ofNat 64 4)) = (E3 m st.data).base 2 + BitVec.ofInt 64 0
    rw [load_eq (r := 1) rfl hvM (by decide), hr12, shl4 (by omega), Env.base_eq (r := 2) rfl,
      show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  ok_split wT_ok with st0 s12 s13 s15 sks ssp st1 sax spop ssp1
  have hn1 : 1 ≤ rndOf m - t := by have := hS.lt; omega
  have hnlt : rndOf m - t < 2 ^ 64 := by have := rnd_lt m; omega
  have hn := n_test (E3 m st.data) hn1 hnlt hS.r15
  -- the store's effect, from a leaf's `stOk`
  have hstore : ∀ {S : SState} {st' : MachineState}, Match (E3 m st.data) S st'.data → stOk S = true →
      Mem m (runRS m (t + 1)).s (runRS m (t + 1)).off (runRS m (t + 1)).chs st'.data.dmem ∧
        WordsAt st'.data.dmem (B m) (ws m) := fun {S st'} hm' hok => by
    simp only [stOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨h16, h0⟩, h8⟩, hww⟩, hrg⟩ := hok
    have hf : SameOutside st.data.dmem st'.data.dmem fun q =>
        InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl st.data.dmem m) 16 q := by
      refine (hm'.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have vN' := vN
      unfold NoWrap at vN'
      rcases hp with rfl | rfl
      · simp only [E3, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        left
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        exact ⟨h1, by omega⟩
      · simp only [E3, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        right
        rw [inRange_iff slN]
        exact ⟨by omega, h2⟩
    have hw16 : word st'.data.dmem (vOf m + BitVec.ofNat 64 16) =
        BinOp.apply .add .W64 (reg st.data .r12) (BitVec.ofNat 64 1) := by
      rw [hm'.word hwf (r := 1) (sz := 24) (by rw [hrg]; rfl) rfl (by decide), h16]
      rfl
    have hlen : lenAt st'.data.dmem (vOf m) = lenAt st.data.dmem (vOf m) + 1 := by
      unfold lenAt
      rw [hw16, hr12, addN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    have hM' := hM.store hpre hv hS.room hf (hm'.kept hwf) hlen
    have hel : elem st'.data.dmem (ptrAt st.data.dmem (vOf m)) 2 (lenAt st.data.dmem (vOf m)) =
        [reg st.data .rbx, reg st.data .rbp] := by
      rw [elem2, show ptrAt st.data.dmem (vOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (vOf m)) =
        sl st.data.dmem m from rfl]
      have w0 := hm'.word hwf (r := 2) (sz := 16) (o := 0) (by rw [hrg]; rfl) rfl (by decide)
      rw [BitVec.add_zero] at w0
      rw [w0, hm'.word hwf (r := 2) (sz := 16) (o := 8) (by rw [hrg]; rfl) rfl (by decide), h0, h8]
      rfl
    rw [hel, ← hS.chs] at hM'
    refine ⟨hM', hS.words.keep hf fun p hp i hi h => ?_⟩
    have hle : 8 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hBn' := hBn
    unfold NoWrap at hBn'
    have hin : InRange (B m) 72 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add hBn (by omega)
    rcases h with h | h
    · refine apart_nin hBv.symm vN hBn hin (Nat.le_refl _) ?_
      have vN' := vN
      unfold NoWrap at vN'
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      rw [inRange_iff vN']
      omega
    · exact apart_nin sBA.symm slN hBn hin (Nat.le_refl _) h
  refine walk_then hp wT hwf (by walk_ret) hS.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- to the head
    have h1 := hc'.1
    dsimp only at h1
    rw [hn] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    obtain ⟨hM', hw'⟩ := hstore hm' st0
    have h13 : reg st'.data .r13 = selfOf m := by
      rw [show reg st'.data .r13 = _ from reg_of hm' s13]
      show (E3 m st.data).load 0 8 8 = _
      rw [load_eq (r := 0) rfl hBm (by decide)]
      exact hS.words (8, selfOf m) (by simp [ws])
    refine ⟨hpc', by omega, hS.ok, ?_, (reg_of hm' s12).trans hS.r13, h13,
      (reg_all hm' sks (by simp)).trans hS.r14, (reg_of hm' ssp).trans (eval_ptr rfl 8), hw',
      hm'.df.trans hS.df, hM'⟩
    rw [show reg st'.data .r15 = _ from reg_of hm' s15, n_dec _ hn1 hS.r15,
      show rndOf m - t - 1 = rndOf m - (t + 1) by omega]
  · -- the return
    have h1 := hc'.1
    dsimp only at h1
    rw [hn] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    obtain ⟨hM', -⟩ := hstore hm' st1
    have hR : rndOf m = t + 1 := by have := hS.lt; omega
    refine exitRet (R := [(B m, 72), (vOf m, 24), (sl st.data.dmem m, 16)]) rfl hBm hS.words hm' spop ssp1 hpc'
      ?_ ?_ (hm'.df.trans hS.df)
    · rw [hR, hS.ok]
      exact reg_of hm' sax
    · rw [hR]; exact hM'

end

end X86.Pilot.ReplaySc
