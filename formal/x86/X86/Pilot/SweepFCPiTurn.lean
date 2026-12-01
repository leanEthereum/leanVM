module

public import X86.Pilot.SweepFCPi
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: a public-input claim

`piCall`: from `At97` at `j` (`w97a`, `w97b`), `push_claim(claims, l, [MEMORY_0, MEMORY_1][j], &pi)`, to `At106`;
`piNext`: `w106a` back to `At97` at 1.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from the public-input claim `j`'s push. -/
structure At106 (k : Nat) (m0 : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 106)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  rbp : reg st.data .rbp = BitVec.ofNat 64 (j + 1)
  r12 : reg st.data .r12 = nvW m0
  r13 : reg st.data .r13 = hv m0
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : j < 2
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) [(16, word st.data.dmem (B m0 + BitVec.ofNat 64 16)),
    (104, reg st.data .rbx), (112, 0), (120, 1)]
  pi : PiOk m0 (reg st.data .rbx) (word st.data.dmem (B m0 + BitVec.ofNat 64 16)) st.data.dmem
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 6 ++ piL m0 (j + 1) ∧
    Mem m0 ps st.data.dmem ∧ ∀ c ∈ ps, c.1.n ≠ 0 →
      Apart (reg st.data .rbx) ((word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16) c.2 (16 * c.1.n)

/-- **A public-input claim's push**, the walk `w` to it given. -/
theorem piCall {k : Nat} (hp : Placed code k) (hspec : Spec (Labels.label pcL) PushClaim.Pre PostQ)
    {m0 : MachineData} (hpre : Pre m0) {j : Nat} {S0 : SState}
    (hw : run code jumps cuts 97 (init [192] [(.rsp, .ptr 0 8), (.rbp, .lit j), (.r13, .ptr 0 24)]) =
      some [⟨[], S0, .call pcL 106⟩]) (hok : piOk S0 (112 + 8 * j) (j + 1) = true) {st : MachineState}
    (hA : At97 k m0 j st) : Eventually (stepX) (At106 k m0 j) st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨ps, hps, hM, hcp⟩ := hA.mem
  have hk := hA.cf.kept
  have hj := hA.lt
  have hpi := hA.pi
  have hwf : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) (Host.addrOf (k + 106)).toBitVec).WF := by
    env_with [⟨fM.of_kept hk, fN⟩] []
  have hrsp := hA.rsp
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 j := hA.rbp
  have hr13 : st.data.regs.get64 .r13 = B m0 + BitVec.ofNat 64 24 := hA.r13
  have hm : Match (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) (Host.addrOf (k + 106)).toBitVec)
      (init [192] [(.rsp, .ptr 0 8), (.rbp, .lit j), (.r13, .ptr 0 24)]) st.data := by
    match_with using [] [hrsp, hrbp, hr13] []
  simp only [piOk, callOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, d1⟩, d2⟩, d3⟩, d4⟩ := hok
  have hcol : word st.data.dmem (B m0 + BitVec.ofNat 64 (112 + 8 * j)) = BitVec.ofNat 64 j := by
    rcases j with _ | _ | j
    · exact hA.wt (112, 0) (by simp)
    · exact hA.wt (120, 1) (by simp)
    · omega
  refine walk_then hp hw hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hcf1, hM1, hwt1⟩ := callWalk hpre (rfl : [(B m0, 192)][0]? = _) hm1 hwf c9 hA.cf hM hA.wt
    (by simp [wordsAvoid])
  have hk1 := hm1.kept hwf
  have hd1 : SameOutside st.data.dmem st1.data.dmem (fun a => (B m0).toNat ≤ a.toNat ∧ a.toNat < (B m0).toNat + 8) :=
    (frR hm1 hwf c9 (r := 0) rfl (by decide)).mono fun a ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact ⟨by omega, by omega⟩
  have hrbx : reg st1.data .rbx = reg st.data .rbx := reg_all hm1 d3 (q := .rbx) (by simp)
  have hcw1 : word st1.data.dmem (B m0 + BitVec.ofNat 64 16) = word st.data.dmem (B m0 + BitVec.ofNat 64 16) :=
    hwt1 (16, word st.data.dmem (B m0 + BitVec.ofNat 64 16)) (by simp)
  have fN' := fN
  unfold NoWrap at fN'
  have pN := hpi.nw
  unfold NoWrap at pN
  have hpf : Apart (reg st.data .rbx) ((word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16) (B m0) 192 :=
    apart_none hpi.fresh hpi.nw fM (by have := hpi.cap; have := hpre.nv1; omega) (by decide)
  unfold Apart at hpf
  have hpk : ∀ i < (word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16,
      st1.data.dmem.get? (reg st.data .rbx + BitVec.ofNat 64 i) =
        st.data.dmem.get? (reg st.data .rbx + BitVec.ofNat 64 i) :=
    fun i hi => hd1 _ fun ⟨h1, h2⟩ => by
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
  have hhd : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (hv m0 + BitVec.ofNat 64 o) =
      word st.data.dmem (hv m0 + BitVec.ofNat 64 o) := fun o ho => hd1.word fun i hi ⟨h1, h2⟩ => by
    unfold hv at h1 h2
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  have hcapE : capAt st1.data.dmem (hv m0) = capAt st.data.dmem (hv m0) := by
    unfold capAt
    have := hhd 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]
  have hptrE : ptrAt st1.data.dmem (hv m0) = ptrAt st.data.dmem (hv m0) := hhd 8 (by decide)
  have hpi1 : PiOk m0 (reg st1.data .rbx) (word st1.data.dmem (B m0 + BitVec.ofNat 64 16)) st1.data.dmem := by
    rw [hrbx, hcw1]
    refine ⟨hpi.cap, hpi.capOk, hpi.nz, hpi.fresh, hpi.mp.of_kept hk1, hpi.nw, hpi.g, ?_, ?_, ?_⟩
    · rw [MallocKit.live_eq hd1 fun i hi h => by
        have fG' := fG
        unfold Apart at fG'
        rw [toNat_add_ofNat _ _ (by omega)] at h
        omega]
      exact hpi.lv
    · rw [show bytesOf st1.data.dmem (reg st.data .rbx) (16 * nvOf m0) =
          bytesOf st.data.dmem (reg st.data .rbx) (16 * nvOf m0) from by
        unfold bytesOf
        exact List.map_congr_left fun i hi => by
          rw [hpk i (by have := List.mem_range.mp hi; have := hpi.cap; omega)]]
      exact hpi.pt
    · intro hz
      rw [hcapE] at hz ⊢
      rw [hptrE]
      exact hpi.av hz
  -- the push
  have hsp1 : rspOf st1.data = B m0 := (hm1.regs .rsp _ c7).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdi : reg st1.data .rdi = hv m0 := (hm1.regs .rdi _ c1).trans (eval_ptr rfl 24)
  have hsi : reg st1.data .rsi = plOf m0 := (hm1.regs .rsi _ c2).trans hA.r14
  have hdx : reg st1.data .rdx = plW m0 := (hm1.regs .rdx _ c3).trans hA.r15
  have hcx : reg st1.data .rcx = BitVec.ofNat 64 j :=
    (hm1.regs .rcx _ c4).trans ((load_eq (r := 0) rfl (fM.of_kept hk) (by omega)).trans hcol)
  have h8 : reg st1.data .r8 = reg st.data .rbx := hm1.regs .r8 _ c5
  have h9 : reg st1.data .r9 = nvW m0 := (hm1.regs .r9 _ c6).trans hA.r12
  have hn9 : (reg st1.data .r9).toNat = nvOf m0 := by rw [h9]; rfl
  have hlen : ps.length ≤ 2 ^ 41 := len_ok (t := 6) (i := 0) (j := j) hpre.bn (by decide) (by decide) (by omega)
    (by rw [hps]; simp [rowL])
  have hcv := hpi.cap
  have nv1 := hpre.nv1
  have nv16 := hpre.nv16
  have hplen := hpre.plen
  refine pushStep hspec hpre hcf1 hM1 hpc1 hsp1 hdi hsi hdx hlen
    (fun _ => by rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [h8, hn9]; exact (hpi.mp.of_kept hk1).mono (by omega)) (by rw [h8, hn9]; exact hpi.nw.mono (by omega))
    (by
      rw [h8, hn9]
      exact apart_none (fun i hi => hpi.fresh i (by omega)) (hpi.nw.mono (by omega)) hpre.wM (by omega) (by omega))
    (by rw [h8, hn9]; exact hpi.g.mono (by omega) (Nat.le_refl _)) (by rw [hn9]; omega)
    fun st2 q hpc2 hsp2 hcf2 hM2 hcs hZ hkl hnb hqf => ?_
  have hce : ceOf m0 st1.data = piC m0 j := by
    have hpt := hpi1.pt
    rw [hrbx] at hpt
    unfold ceOf piC
    rw [hcx, h9, h8, show (nvW m0).toNat = nvOf m0 from rfl, hpt]
  rw [hce] at hM2
  have erb : reg st2.data .rbx = reg st.data .rbx := (hcs .rbx rfl).trans hrbx
  have hwt2 := words_push hpre hcf1.kept hM1 hZ hwt1 (by simp)
  have e16 : word st2.data.dmem (B m0 + BitVec.ofNat 64 16) = word st.data.dmem (B m0 + BitVec.ofNat 64 16) :=
    hwt2 (16, word st.data.dmem (B m0 + BitVec.ofNat 64 16)) (by simp)
  have hpm1 := hpi1.mp
  rw [hrbx, hcw1] at hpm1
  have hav1 := hpi1.av
  rw [hrbx, hcw1] at hav1
  -- the block's bytes miss the old block
  have hpo : ∀ i < (word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16,
      ¬InRange (ptrAt st1.data.dmem (hv m0)) (blkAt st1.data.dmem (hv m0) 32) (reg st.data .rbx + BitVec.ofNat 64 i) :=
    fun i hi hin => by
      unfold blkAt at hin
      split at hin
      · unfold InRange at hin; omega
      · rename_i hz0
        obtain ⟨-, -, -, o4, -, -⟩ := hM1.ok.vec.own hz0
        exact not_inRange_of_apart (hav1 hz0) hpi.nw o4 hi hin
  have hpd : ∀ i < (word st.data.dmem (B m0 + BitVec.ofNat 64 16)).toNat * 16,
      (st1.data.dmem.get? (reg st.data .rbx + BitVec.ofNat 64 i)).isSome := hpm1
  refine .done _ ⟨hpc2, hsp2, (hcs .rbp rfl).trans (hm1.regs .rbp _ d1),
    (hcs .r12 rfl).trans ((reg_all hm1 d3 (q := .r12) (by simp)).trans hA.r12),
    (hcs .r13 rfl).trans ((hm1.regs .r13 _ d2).trans (eval_ptr rfl 24)),
    (hcs .r14 rfl).trans ((reg_all hm1 d3 (q := .r14) (by simp)).trans hA.r14),
    (hcs .r15 rfl).trans ((reg_all hm1 d3 (q := .r15) (by simp)).trans hA.r15), hj, hcf2,
    by rw [e16, erb]; exact hwt2, ?_, ⟨ps ++ [(piC m0 j, q)], by rw [List.map_append, hps, piL_succ]; simp, hM2, ?_⟩⟩
  · rw [erb, e16]
    refine ⟨hpi.cap, hpi.capOk, hpi.nz, hpi.fresh, fun i hi => (hkl _ (hpd i hi) (hpo i hi)).1, hpi.nw, hpi.g, ?_, ?_,
      fun hz0 => ?_⟩
    · have := (hkl _ (by have := hpd 0 (by omega); rwa [BitVec.add_zero] at this)
        (by have := hpo 0 (by omega); rwa [BitVec.add_zero] at this)).2
      rw [this, ← hcw1, ← hrbx]
      exact hpi1.lv
    · rw [hZ.bytesOf fun i hi => notZp hpre (hpi.fresh i (by omega)) (hpd i (by omega))
        (hpi.g.symm.notIn0 base_nw hpi.nw (Nat.le_refl _) (by omega)) (hpo i (by omega))]
      have := hpi1.pt
      rw [hrbx] at this
      exact this
    · obtain ⟨-, -, -, o4, -, -⟩ := hM2.ok.vec.own hz0
      refine apart_of_out hpi.nw (by omega) (by omega) fun i hi hin => ?_
      obtain ⟨j', hj', e⟩ := PushSiteKit.of_inRange hin
      have hd := hpd j' hj'
      have := hnb (ptrAt st2.data.dmem (hv m0) + BitVec.ofNat 64 i) (by
        unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        omega) (by rw [e]; exact hpo j' hj')
      rw [← e, this] at hd
      exact absurd hd (by decide)
  · intro c hc hcn
    rcases List.mem_append.mp hc with hc | hc
    · rw [erb, e16]
      exact hcp c hc hcn
    · rw [List.mem_singleton] at hc
      subst hc
      rw [erb, e16]
      obtain ⟨-, -, qN, -⟩ := (hM2.ok.cps _ (List.mem_append_right _ (List.mem_singleton_self _))).2 hcn
      exact (apart_none (hqf (by rw [hn9]; exact hcn) |> fun h i hi => h i (by rw [hn9]; exact hi)) qN hpm1
        (by omega) (by omega)).symm

/-- **The loop's test after the first public-input claim**: back to the head at 1. -/
theorem piNext {k : Nat} (hp : Placed code k) {m0 : MachineData} (hpre : Pre m0) {st : MachineState}
    (hA : At106 k m0 0 st) : Eventually (stepX) (At97 k m0 1) st := by
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have hk := hA.cf.kept
  have hwf : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0).WF := by
    env_with [⟨fM.of_kept hk, fN⟩] []
  have hrsp := hA.rsp
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1 := hA.rbp
  have hm : Match (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) S106a st.data := by
    match_with using [S106a] [hrsp, hrbp] []
  ok_split w106a_ok with a1 a2 a3 a4
  refine walk_then hp w106a hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a4
  have hrbx : reg st1.data .rbx = reg st.data .rbx := reg_all hm1 a3 (q := .rbx) (by simp)
  have hwt := hA.wt
  have hpi := hA.pi
  obtain ⟨ps, hps, hM, hcp⟩ := hA.mem
  refine .done _ ⟨hpc1, (hm1.regs .rsp _ a2).trans (eval_ptr rfl 8), hm1.regs .rbp _ a1,
    (reg_all hm1 a3 (q := .r12) (by simp)).trans hA.r12, (reg_all hm1 a3 (q := .r13) (by simp)).trans hA.r13,
    (reg_all hm1 a3 (q := .r14) (by simp)).trans hA.r14, (reg_all hm1 a3 (q := .r15) (by simp)).trans hA.r15,
    by decide, ⟨by rw [hd]; exact hA.cf.words, hm1.df.trans hA.cf.df, by rw [hd]; exact hk⟩, ?_, ?_,
    ⟨ps, hps, by rw [hd]; exact hM, ?_⟩⟩
  · rw [hd, hrbx]
    exact hwt
  · rw [hd, hrbx]
    exact hpi
  · rw [hd, hrbx]
    exact hcp

end

end X86.Pilot.SweepFC
