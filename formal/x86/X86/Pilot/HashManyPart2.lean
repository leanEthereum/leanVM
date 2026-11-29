module

public import X86.Pilot.HashManyPart

/-!
# Pilot: `hash_many_from_state_uninit`, a partial word stored

Back from a partial word's `memcpy`: the word stored at 288 + 8 l and the next input's (`ustep`, one walk per `l < 3`,
`wU`), or after the fourth the partial words XORed into lane `w` in YMM0 (`ustep3`, `wU3`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit

@[expose] public section

section
variable [Host]

/-- The walk's start for partial word `l`: its index at the frame's words 48 and 16. -/
theorem su_match {k : Nat} {m : MachineData} (hpre : Pre m) {g l : Nat} {st : MachineState} (hU : U177 k m g l st) :
    Match (Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0) (SU l) st.data := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmG, hnG⟩ := mapG hpre hU.gc.cf.kept (n := 2112) (by decide)
  have hm0 : Match (Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0)
      (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hU.gc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  refine (hm0.withAlign (r := 0) (k := 5) (by align_omega)).withKnownWords fun w hw => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨rfl, G m, 2112, rfl, hmG.shift (show 1072 + 8 ≤ 2112 by decide), hU.w48⟩
  · exact ⟨rfl, G m, 2112, rfl, hmG.shift (show 1040 + 8 ≤ 2112 by decide), hU.w16⟩

/-- **Partial word `l < 3` stored**: to the next input's. -/
theorem ustep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g l : Nat} (hl3 : l < 3)
    (st : MachineState) (hU : U177 k m g l st) : Eventually (step1 Host.exe) (T160 k m g (l + 1)) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hU.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have g0 := hnG
  unfold NoWrap at g0
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  obtain ⟨lf, hfe, hE⟩ := wU_some hl3
  simp only [uLeaf, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hreg⟩, hsp⟩, hrax⟩, hrcx⟩, hkp⟩, hld⟩, hww⟩ := hE
  refine walk_then hp hfe hwf ⟨by show Stop.RetOk E k lf.stop; rw [hstop]; exact trivial, trivial⟩ hU.pc
    (su_match hpre hU)
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  rw [hstop] at hpc'
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hfr := X86.Cfg.frR hm' hwf hww (r := 0) (m := st'.data) rfl rfl
  simp only [List.mem_singleton, exists_eq_left] at hfr
  have hcf' : CallFrame m (SA m) (ws m) st'.data := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
      exact hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc' : CallFrame m (G m) (cs m ++ gw m g) st'.data := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
      exact hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hc2' : CallFrame m (G m) (gw2 m g) st'.data := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
      exact hU.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hkw : ∀ o, o + 8 ≤ 2112 → (o + 8 ≤ 1312 + 8 * l ∨ 1320 + 8 * l ≤ o) →
      word st'.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho h => X86.Cfg.keepW hfr (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hX : ∀ p, (fun q => (G m).toNat + (1312 + 8 * l) ≤ q.toNat ∧ q.toNat < (G m).toNat + (1320 + 8 * l)) p →
      InRange (T m) 3024 p := fun p hp => by
    have := P.t1
    rw [inRange_iff (by omega)]; dsimp only at hp; omega
  have hcs : ∀ o v, (o, v) ∈ cs m ++ gw m g → o + 8 ≤ 2112 → E.load 0 o 8 = v :=
    fun o v h ho => (load_eq (r := 0) rfl hmG ho).trans (hgc.cc.word_at h)
  refine ⟨hpc', GC.step hpre hgc hcf' hcc' ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024))
    (hkq .rbp (by simp)) (hkq .r12 (by simp)) (hkq .r13 (by simp)) (hkq .rbx (by simp)) hfr hX, hc2', by omega,
    hU.pp, (hm'.regs .rax _ hrax).trans (by rw [Nat.mul_succ]; rfl),
    (hm'.regs .rcx _ hrcx).trans (hcs 1048 (BitVec.ofNat 64 (ptOf m)) (by simp [cs, gw]) (by decide)),
    (hkq .r15 (by simp)).trans hU.r15, (hkq .r14 (by simp)).trans hU.r14,
    ⟨(hkw 1056 (by decide) (by omega)).trans hU.pk.w32, fun s hs => (hkw (1216 + 8 * s) (by omega) (by omega)).trans
      (hU.pk.sw s hs), stAtK hU.pk.st hfr fun j hj s hs t ht hin => by
        have := stLo hpre hj hs ht
        rw [fo, ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at hin
        rw [fo, ← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega⟩, fun s hs => ?_⟩
  by_cases hsl : s < l
  · exact (hkw (1312 + 8 * s) (by omega) (by omega)).trans (hU.pws s hsl)
  · have hsl' : s = l := by omega
    subst hsl'
    rw [hm'.word hwf (r := 0) (sz := 2112) (by rw [hreg]; rfl) rfl (by omega), hld]
    exact (load_eq (r := 0) rfl hmG (by decide)).trans hU.w112

/-- **The fourth partial word stored**: the partial words XORed into lane `w`, in YMM0. -/
theorem ustep3 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hU : U177 k m g 3 st) : Eventually (step1 Host.exe) (V251 k m g) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hU.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hld : ∀ o, o + 8 ≤ 2112 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wU3_ok with hsp h14 h15 hkp hv0 h336 hww hr
  refine walk_then hp wU3 hwf (by walk_ret) hU.pc (su_match hpre hU)
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
  have hxor : ∀ a b : BitVec 64, BinOp.apply .xor .W64 a b = a ^^^ b := fun a b => by
    simp only [BinOp.apply, low_W64, ext_W64]
  refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
    (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
    ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
    (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
    hU.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap),
    (hm'.regs .r15 _ h15).trans ((hld 1056 (by decide)).trans hU.pk.w32),
    (hm'.regs .r14 _ h14).trans ((hld 1088 (by decide)).trans (hgc.cc.word_at (by simp [cs, gw]))),
    (hm'.vregs _ _ hv0).trans ?_, stAtK hU.pk.st hf (fun j hj s hs t ht => stLo hpre hj hs ht)⟩
  show L4 (BinOp.apply .xor .W64 (E.load 0 1216 8) (E.load 0 1312 8))
    (BinOp.apply .xor .W64 (E.load 0 1224 8) (E.load 0 1320 8))
    (BinOp.apply .xor .W64 (E.load 0 1232 8) (E.load 0 1328 8))
    (BinOp.apply .xor .W64 (E.load 0 1240 8) (E.load 0 1136 8)) = _
  rw [hld 1216 (by decide), hld 1312 (by decide), hld 1224 (by decide), hld 1320 (by decide), hld 1232 (by decide),
    hld 1328 (by decide), hld 1240 (by decide), hld 1136 (by decide), hU.w112, hxor, hxor, hxor, hxor,
    hU.pk.sw 0 (by decide), hU.pk.sw 1 (by decide), hU.pk.sw 2 (by decide), hU.pk.sw 3 (by decide),
    hU.pws 0 (by decide), hU.pws 1 (by decide), hU.pws 2 (by decide)]
  rfl

/-- **The partial words**: from input `4 g`'s, to the padding. -/
theorem parts {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hT : T160 k m g 0 st) :
    Eventually (step1 Host.exe) (V251 k m g) st :=
  Sym.loop (Q := V251 k m g) (fun j st => ∃ l, j = 4 - l ∧ T160 k m g l st)
    (fun _ st ⟨l, hj, hT⟩ => Eventually.bind (tstep hp hmc hpre st hT) fun st1 hU => by
      by_cases hl : l < 3
      · exact Eventually.mono (ustep hp hpre hl st1 hU) fun st' h => .inr ⟨4 - (l + 1), by omega, l + 1, rfl, h⟩
      · have hl3 : l = 3 := by have := hT.ll; omega
        subst hl3
        exact Eventually.mono (ustep3 hp hpre st1 hU) fun _ h => .inl h)
    ⟨0, rfl, hT⟩

/-- **The tail**: past the blocks, its whole words and its partial words, to the padding. -/
theorem tail {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hC : C107 k m g st) :
    Eventually (step1 Host.exe) (V251 k m g) st := by
  have hB : Eventually (step1 Host.exe) (B147 k m g) st := Eventually.bind (tstart hp hpre st hC) fun st1 h =>
    h.elim (fun hW => twords hp hpre st1 hW) fun hB => .done _ hB
  exact Eventually.bind hB fun st2 hB => Eventually.bind (bstep hp hpre st2 hB) fun st3 h =>
    h.elim (fun hT => parts hp hmc hpre st3 hT) fun hV => .done _ hV

end

end

end X86.Pilot.HashMany
