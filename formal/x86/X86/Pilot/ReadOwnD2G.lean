module

public import X86.Pilot.ReadOwnD2E

/-!
# `Mem::read`, the stronger postcondition: the walk from `cA`, the slot, the store, the contract

`stepBD`: `stepB` with `exitAD`, `leafA1D`, `leafA2D`. `stepGD`: `stepG` carrying the change from `at`'s memory.
`exitDD`: `exitD`, and the store's writes (the length, the slot in the block) added to the change. `specD`: the
contract with `PostD`.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat}

/-- **The walk from `cA`**: the return, or `cG` directly or through `grow_one`, with the change from `at`'s memory. -/
theorem stepBD (hp : Placed code k) (hgo : Spec (Labels.label goL) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4))
    {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st) :
    Eventually stepX (fun st' => QD m st' ∨ ∃ g', AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG2 m) g' st') st := by
  refine AtO.walk hp hA wA (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ?_),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨At2.g' [] cA cG wA.S1 (cA.envAt k g st.data), ?_⟩),
    fun st1 ⟨hm, hc, hpc⟩ => (leafA2D hpre hA hm hpc hgo ?_ ?_).mono fun _ h => .inr ⟨_, h⟩, trivial⟩
  · exact exitAD hpre hA hm hpc (of_decide_eq_true (byte_cond hc.1))
  · exact leafA1D hpre hA hm hpc (fun h => by have := len_cond hc.1; simp [h] at this)
      (fun h => by have := byte_cond hc.2.1; simp [h] at this)
  · have := len_cond hc.1
    simpa using this
  · intro h
    have := byte_cond hc.2.1
    simp [h] at this

/-- **The slot**: `stepG`, the change from `at`'s memory carried. -/
theorem stepGD (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st : MachineState}
    (hG : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cG (FG2 m) g st) :
    Eventually stepX (fun st' => ∃ g', AtO k (m0' m) 48 (allocO (m0' m) 48 328) cD (FD2 m) g' st') st := by
  obtain ⟨dA, hF, hE, hR⟩ := hG.p
  have hG' := hG.congrP FG2.fg
  have hreg := cg_regs hG
  obtain ⟨e5, e17, e18, e20, e24, e25, e23⟩ := gG hG' hF
  refine AtO.walk hp hG wG (by walk_ret)
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨At2.g' σD cG cD wG.S0 (cG.envAt k g st.data), ?_⟩, trivial⟩
  have hdm : st'.data.dmem = st.data.dmem := by
    refine Std.ExtHashMap.ext_getElem? fun a => ?_
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact (hm.sameOutside_within hG.wf inhG.2) a fun ⟨_, h, _⟩ => (by cases h)
  have hdregs : cD.regions (At2.g' σD cG cD wG.S0 (cG.envAt k g st.data)) = rgs m g ++
      [(ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m)), 4)] := by
    show [(_, 56), (_, 144), (_, 21), (_, 4)] = _
    rw [e17, e5, e18, e23, ← hreg]
    rfl
  have hfr := slotFresh hpre hG' hF (hm.kept hG.wf) hdregs
  have hpc' : st'.pc = Host.addrOf (k + cD.i) := hpc
  refine AtO.next (O' := allocO (m0' m) 48 328) (B := cD) hG hm hpc' okG (fun a ⟨_, h, _⟩ => (by cases h))
    (fun a h => .inl h) (fun r hr b n hb o ho => ?_) hG.onw hfr
    (fun r hp b n hb => hnew_of_newDirty ndG r hp b n hb (hfr r hp b n hb).2.1) (alias_D hG' hF hdm)
    ⟨⟨dA, hF.congr e18 e20 e24 e25 hdm, hE.congr hdm, hR⟩, by rw [e23, hdm]⟩
  rw [hdregs, List.getElem?_append_left (by simp [rgs]; omega), ← hreg] at hb
  exact hG.outer r b n hb o ho

/-- **The return after the store**: `exitD`, and the change from `at`'s memory. -/
theorem exitDD {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState}
    (hD : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cD (FD2 m) g st)
    (hm : Match (cD.envAt k g st.data) wD.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (cD.envAt k g st.data))) : QD m st' := by
  have hD' := hD.congrP FD2.fd
  obtain ⟨e1, e2, e3⟩ := exitD hpre hD' hm hpc
  obtain ⟨⟨dA, hF, hE, hR⟩, h23⟩ := hD.p
  have hreg := cd_regs hD
  have R := hF.room
  have hlt := R.lt
  obtain ⟨J, -, hD2⟩ := hD.at2
  have mN := hpre.mN
  have hrv := rv_nat hpre
  unfold NoWrap at mN
  have hb1 : (cD.regions g)[1]? = some (MOf m, 144) := by rw [hreg]; rfl
  have hb2 : (cD.regions g)[2]? = some (g 18, 21) := by rw [hreg]; rfl
  have hb3 : (cD.regions g)[3]? = some (g 23, 4) := by rw [hreg]; rfl
  have hws := hm.sameOutside_within hD.wf exD.2.2.1
  -- the store's writes: the length, the slot in the block
  have hlim : ∀ q, (∃ x ∈ [(1, 120, 128), (3, 0, 4)], ∃ b sz, (cD.envAt k g st.data).regions[x.1]? = some (b, sz) ∧
      b.toNat + x.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + x.2.2) →
      ((MOf m).toNat + 120 ≤ q.toNat ∧ q.toNat < (MOf m).toNat + 128) ∨
        InRange (ptrAt st.data.dmem (RV m)) (capAt st.data.dmem (RV m) * 4) q := by
    rintro q ⟨x, hx, b, sz, hb, q1, q2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · change (cD.regions g)[1]? = some (b, sz) at hb
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨q1, q2⟩
    · change (cD.regions g)[3]? = some (b, sz) at hb
      rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (by simpa using q1) q2
      have hin := slot_in R i hi
      rw [← h23] at hin
      exact .inr hin
  have hhd : ∀ i < 16, st'.data.dmem.get? (RV m + BitVec.ofNat 64 i) =
      st.data.dmem.get? (RV m + BitVec.ofNat 64 i) := by
    intro i hi
    have hq : InRange (MOf m) 144 (RV m + BitVec.ofNat 64 i) := by
      rw [inRange_iff mN, toNat_add_ofNat _ _ (by omega)]
      omega
    refine hws _ fun h => ?_
    rcases hlim _ h with h | h
    · rw [toNat_add_ofNat _ _ (by omega)] at h
      omega
    · exact notSlotM R hq h
  have hw0 : word st'.data.dmem (RV m) = word st.data.dmem (RV m) := word_congr fun i hi => hhd i (by omega)
  have hp' : ptrAt st'.data.dmem (RV m) = ptrAt st.data.dmem (RV m) := word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hhd _ (by omega)
  have hcap' : capAt st'.data.dmem (RV m) = capAt st.data.dmem (RV m) := by unfold capAt; rw [hw0]
  have hrd : InRd st'.data.dmem (RV m) = InRd st.data.dmem (RV m) := by unfold InRd blkAt; rw [hp', hcap']
  have hblk : blkAt st.data.dmem (RV m) 4 = capAt st.data.dmem (RV m) * 4 := by
    unfold blkAt
    simp [show capAt st.data.dmem (RV m) ≠ 0 by omega]
  refine ⟨e1, e2, e3, dA, hF.af, hR, ?_, ?_, ?_, fun h => ?_, fun _ => pushedD hpre hD' hF h23 hm,
    ⟨(hE.fr.trans hws).mono fun q hq => ?_, ?_, fun q n hn hl hmap hout =>
      (live_leaf hD2 (List.mem_append_left _ (reg_memO _ _ _)) hm exD.2.2.1 fitD q).trans
        (hE.live q n hn hl hmap hout)⟩⟩
  · show st'.data.regs.get64 .rax = _
    rw [hm.regs .rax _ exD.1, ← hF.cell]
    exact hF.v0
  · show st'.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ exD.2.1, ← hF.cell]
    exact hF.v1
  · rw [← hF.cell]
    have h := Store.match_wordN hm hD.wf (r := 2) (o := 20) (w := 1) (b := g 18) (sz' := 21)
      (by rw [exD.2.2.2.2.2.2]; rfl) hb2 (by decide) (by decide)
    rw [h, exD.2.2.2.2.2.1]
    show (cD.envAt k g st.data).load 2 20 1 = _
    exact (load_eqN (off := 20) (w := 1) hb2 (fun i hi => hD.wf.mapped 2 _ _ hb2 i hi) (by decide)).trans hF.sb
  · rw [← hF.cell] at h
    exact absurd h hF.nw
  · rcases hq with h | h
    · unfold FrD at h ⊢
      rw [hrd]
      exact h
    · rcases hlim q h with h | h
      · exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))
      · refine .inr (.inr (.inl ?_))
        rw [hrd]
        unfold InRd
        rw [hblk]
        exact h
  · have hb := hE.blk
    unfold BlkD at hb ⊢
    rw [hp', hcap']
    exact hb

/-- **`Mem::read`** with the stronger postcondition: placed anywhere, given `at`'s and `grow_one`'s contracts. -/
theorem specD (hp : Placed code k) (hat : Spec (Labels.label atL) ExecAt.Pre ExecAt.Post)
    (hgo : Spec (Labels.label goL) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4)) :
    Spec (Host.addrOf k) Pre PostD := by
  intro m hpre
  refine (stepA hp hat hpre).bind fun st ⟨g, hA⟩ => (stepBD hp hgo hpre hA).bind fun st' h => ?_
  rcases h with hq | ⟨g', hG⟩
  · exact .done _ hq
  · refine (stepGD hp hpre hG).bind fun st'' ⟨g'', hD⟩ => ?_
    exact AtO.walk hp hD wD (by walk_ret) ⟨fun st3 ⟨hm, _, hpc⟩ => .done _ (exitDD hpre hD hm hpc), trivial⟩

end

end X86.Pilot.ReadOwn
