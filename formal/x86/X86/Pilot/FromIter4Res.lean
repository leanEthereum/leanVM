module

public import X86.Pilot.FromIter4Defs
public meta import X86.Sym

/-!
# `Vec<E>::from_iter` over a slice of `F128`: the join and `reserve`

`AtJ`: the join (31), RAX the buffer `p`. `toR`: the vector `Vec { cap: n, ptr: p, len: 0 }` built, at `reserve`'s
entry (`AtR`). `resPre`: its precondition (no growth). `afterR`: its contract, at its return (`AtD`).
-/

namespace X86.Pilot.FromIter4

open X86.Sym X86.Code.F.From_iter_d085f9ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- At the join (31): RAX the buffer `p`, RCX and R15 the count. -/
structure AtJ (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = p
  rcx : reg st.data .rcx = BitVec.ofNat 64 (cntOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cntOf m)
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = srcOf m
  r12 : reg st.data .r12 = reg m .rdx
  rbp : reg st.data .rbp = reg m .rbp
  o : Own m p st.data

/-- At `reserve(&v, n)`: `v = Vec { cap: n, ptr: p, len: 0 }` in the frame. -/
structure AtR (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Labels.label resL
  ret : retOf st.data = Host.addrOf (k + 39)
  rsp : rspOf st.data = R 80 m
  rdi : reg st.data .rdi = slot m
  rsi : reg st.data .rsi = BitVec.ofNat 64 (cntOf m)
  r13 : reg st.data .r13 = slot m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cntOf m)
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = srcOf m
  r12 : reg st.data .r12 = reg m .rdx
  rbp : reg st.data .rbp = reg m .rbp
  cap : word st.data.dmem (slot m) = BitVec.ofNat 64 (cntOf m)
  ptr : word st.data.dmem (slot m + BitVec.ofNat 64 8) = p
  len : word st.data.dmem (slot m + BitVec.ofNat 64 16) = 0
  o : Own m p st.data

/-- Back from `reserve` (39): the vector as it was. -/
structure AtD (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 39)
  rsp : rspOf st.data = R 80 m + BitVec.ofNat 64 8
  r13 : reg st.data .r13 = slot m
  r15 : reg st.data .r15 = BitVec.ofNat 64 (cntOf m)
  rbx : reg st.data .rbx = outOf m
  r14 : reg st.data .r14 = srcOf m
  r12 : reg st.data .r12 = reg m .rdx
  rbp : reg st.data .rbp = reg m .rbp
  cap : word st.data.dmem (slot m) = BitVec.ofNat 64 (cntOf m)
  ptr : word st.data.dmem (slot m + BitVec.ofNat 64 8) = p
  len : word st.data.dmem (slot m + BitVec.ofNat 64 16) = 0
  o : Own m p st.data

omit [XHostV] in
/-- The block is apart from every range data memory at the entry. -/
theorem Own.apart {m : MachineData} {p : BitVec 64} {d : MachineData} (ho : Own m p d) (h0 : lenOf m ≠ 0)
    {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : 0 < n) (ha : NoWrap a n) : Apart p (lenOf m) a n :=
  AllocZeroed.fresh_apart (ho.own h0).2.1 (by omega) hm hn ha

omit [XHostV] in
/-- Through a walk writing the frame only (`X` within `R 80 m`'s first 40 bytes). -/
theorem Own.walk {m : MachineData} (h : Pre m) {p : BitVec 64} {d d' : MachineData} (ho : Own m p d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → InRange (R 80 m) 40 q)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) : Own m p d' := by
  obtain ⟨hW, hR, hs, hE, -⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have wN := h.wNw
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := live_eq hf fun i hi hx => by
    have := hX _ hx
    exact not_inRange_of_apart (fG.mono (by omega) (Nat.le_refl _)).symm base_nw (fN.mono (by omega)) hi this
  refine ⟨fun hn => ?_, fun hn => ?_, (ho.f.trans hf).mono fun q hq => ?_, ho.cf.keep hf (fun pr hpr i hi hx => ?_)
    hdf hk⟩
  · obtain ⟨a, hF, hA⟩ := ho.own hn
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, by rw [hlv]; exact hA.1,
      fun q hq => (hlv q).trans (hA.2 q hq), hA.3⟩
  · obtain ⟨a, hS⟩ := ho.z hn
    exact ⟨a, fun q => (hlv q).trans (hS q)⟩
  · rcases hq with hq | hq
    · exact hq
    · have := hX q hq
      rw [inRange_iff (fN.mono (by omega)), hR] at this
      exact .inr (.inr ((inRange_iff (wN.mono (by omega))).mpr (by rw [hW]; omega)))
  · have ho' : 40 ≤ pr.1 ∧ pr.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hX _ hx
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (fN.mono (by omega)),
      toNat_add_ofNat _ _ (by unfold NoWrap at fN; omega)] at this
    omega

/-- **The join to `reserve`**: the vector built in the frame. -/
theorem toR {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {p : BitVec 64} {st : MachineState}
    (hJ : AtJ k m p st) : Eventually (stepX) (AtR k m p) st := by
  obtain ⟨hW, hR, hs, hE, -⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hk := hJ.o.cf.kept
  have fM1 := fM.of_kept hk
  let EC := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 39)).toBitVec
  have hwf : EC.WF := Env.wf_of ⟨⟨fM1, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EC SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hJ.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hbx hbp h12 h14 h15 hsi hdi hsp h13 hc16 hc24 hc32 hww hr
  refine walk_then hp wC hwf (by walk_ret) hJ.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hreg : ∀ q s, wC.S0.reg q = some s → reg st'.data q = s.eval EC := fun q s hq => hm'.regs q s hq
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (R 80 m) 40) := by
    have h' := hm'.sameOutside_range hwf hww (r := 0) (sz := 88) (lo := 0) (hi := 40) rfl (fN.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hWd : ∀ o, o + 8 ≤ 88 → word st'.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 0 o 8).eval EC := fun o ho => hm'.word hwf (r := 0) (sz := 88) (by rw [hr]; rfl) rfl ho
  refine ⟨hpc'.1, hpc'.2, (hreg _ _ hsp).trans (ptr0 rfl), (hreg _ _ hdi).trans (eval_ptr rfl 16),
    (hreg _ _ hsi).trans hJ.r15, (hreg _ _ h13).trans (eval_ptr rfl 16), (hreg _ _ h15).trans hJ.r15,
    (hreg _ _ hbx).trans hJ.rbx, (hreg _ _ h14).trans hJ.r14, (hreg _ _ h12).trans hJ.r12,
    (hreg _ _ hbp).trans hJ.rbp, ?_, ?_, ?_, hJ.o.walk h hf (fun _ hq => hq) hm'.df (hm'.kept hwf)⟩
  · rw [show slot m = R 80 m + BitVec.ofNat 64 16 from rfl, hWd 16 (by decide), hc16]
    exact hJ.rcx
  · rw [← hsl m 8, hWd 24 (by decide), hc24]
    exact hJ.rax
  · rw [← hsl m 16, hWd 32 (by decide), hc32]
    rfl

omit [XHostV] in
theorem ws_eq {m : MachineData} (h : Pre m) {d : MachineData} (hsp : rspOf d = R 80 m) : Reserve.W d = W m := by
  obtain ⟨hW, hR, hs, hE, -⟩ := fz h
  have := h.sp
  apply BitVec.eq_of_toNat_eq
  unfold Reserve.W
  rw [hsp, toNat_below (by omega), hR, hW]
  omega

theorem resGrows {k : Nat} {m : MachineData} {p : BitVec 64} {st : MachineState} (hA : AtR k m p st) :
    ¬Reserve.grows st.data := by
  have hc : cntOf m < 2 ^ 64 := by unfold cntOf lenOf; have := (reg m .rdx - reg m .rsi).isLt; omega
  unfold Reserve.grows Reserve.addOf Reserve.selfOf
  rw [hA.rdi, hA.cap, hA.len, hA.rsi,
    show (BitVec.ofNat 64 (cntOf m) - 0 : BitVec 64) = BitVec.ofNat 64 (cntOf m) from BitVec.sub_zero _]
  exact Nat.lt_irrefl _

/-- `reserve`'s precondition at the call. -/
theorem resPre {k : Nat} {m : MachineData} (h : Pre m) {p : BitVec 64} {st : MachineState} (hA : AtR k m p st) :
    Reserve.PreNN 8 16 st.data := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  have h0 := h.sp
  have hal := h.al
  have h63 := h.l63
  have h16 := h.l16
  have hk := hA.o.cf.kept
  have eW := ws_eq h hA.rsp
  have hsl' : Reserve.selfOf st.data = slot m := hA.rdi
  have hc : cntOf m < 2 ^ 64 := by unfold cntOf; omega
  have hcap : Reserve.capOf st.data = cntOf m := by
    unfold Reserve.capOf; rw [hsl', hA.cap, BitVec.toNat_ofNat]; omega
  have hptr : Reserve.ptrOf st.data = p := by unfold Reserve.ptrOf; rw [hsl', hA.ptr]
  obtain ⟨sM, sN, sG, -⟩ := sub h (b := slot m) (k := 24) (by omega) (by omega)
  have hle : stack + 224 ≤ stack + 304 := by omega
  refine ⟨⟨by rw [hcap]; unfold cntOf; omega, by rw [hA.rsp]; omega, by rw [hA.rsp]; omega,
    by rw [eW]; exact (h.wMap.mono hle).of_kept hk, by rw [eW]; exact h.wNw.mono hle,
    by rw [eW]; exact h.wG.mono hle (Nat.le_refl _), by rw [hsl']; exact sM.of_kept hk, by rw [hsl']; exact sN,
    by rw [hsl']; exact sG, by rw [hsl', eW]; unfold Apart; omega, fun hc0 => ?_, hA.o.cf.df.trans h.df⟩,
    fun hg => absurd hg (resGrows hA)⟩
  rw [hcap] at hc0 ⊢
  rw [hptr]
  have hn : lenOf m ≠ 0 := by unfold cntOf at hc0; omega
  have e : cntOf m * 16 = lenOf m := by unfold cntOf; omega
  rw [e]
  obtain ⟨hp0, hF, hA'⟩ := hA.o.own hn
  rw [eW, hsl']
  exact ⟨hp0, hA'.1, hF.2.2.1, hF.1, hF.2.2.2,
    (AllocZeroed.fresh_apart hF (by omega) h.wMap (by omega) h.wNw).mono (Nat.le_refl _) hle,
    AllocZeroed.fresh_apart hF (by omega) sM (by decide) sN⟩

/-- **After `reserve`**: no growth, so the vector and every byte outside its window as they were. -/
theorem afterR {k : Nat} {m : MachineData} (h : Pre m) {p : BitVec 64} {st : MachineState} (hA : AtR k m p st)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + 39)) (hsp2 : rspOf st2.data = rspOf st.data + 8#64)
    (hq : Reserve.Post 8 16 st.data st2.data) : AtD k m p st2 := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have h0 := h.sp
  have wN := h.wNw
  unfold NoWrap at wN
  have eW := ws_eq h hA.rsp
  obtain ⟨hn, -, hsv⟩ := hq
  obtain ⟨hSm, hf⟩ := hn (resGrows hA)
  rw [eW] at hf
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := hsv.1
  have hpo : Reserve.ptrOf st.data = p := by unfold Reserve.ptrOf Reserve.selfOf; rw [hA.rdi, hA.ptr]
  have hos : Reserve.osz 16 st.data ≤ lenOf m := by
    have := h.l16
    have := h.l63
    unfold Reserve.osz Reserve.capOf Reserve.selfOf
    rw [hA.rdi, hA.cap, BitVec.toNat_ofNat]
    split <;> (try unfold cntOf) <;> omega
  have hk2 : Kept st.data.dmem st2.data.dmem := fun q hq => by
    by_cases hx : InRange (W m) (stack + 216) q
    · refine hsv.2.1 q (fun hb => ?_) hq
      rw [hpo] at hb
      have hb' := hb.mono hos
      have hn0 : lenOf m ≠ 0 := by intro h0; rw [h0] at hb'; unfold InRange at hb'; omega
      have pN := (hA.o.own hn0).2.1.1
      have ap : Apart p (lenOf m) (W m) (stack + 304) := hA.o.apart hn0 h.wMap (by omega) h.wNw
      rw [inRange_iff pN] at hb'
      rw [inRange_iff (h.wNw.mono (by omega)), hW] at hx
      unfold Apart at ap
      unfold NoWrap at pN
      omega
    · rw [hf q hx]; exact hq
  have hkw : ∀ o, o + 8 ≤ 88 → 80 ≤ o + 80 →
      word st2.data.dmem (R 80 m + BitVec.ofNat 64 o) = word st.data.dmem (R 80 m + BitVec.ofNat 64 o) :=
    fun o ho _ => hf.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (h.wNw.mono (by omega)),
        toNat_add_ofNat _ _ (by omega), hR, hW] at hx
      omega
  have hlv : ∀ q, live st2.data.dmem q = live st.data.dmem q := hSm
  have hsp2' : rspOf st2.data = R 80 m + BitVec.ofNat 64 8 := by rw [hsp2, hA.rsp]
  refine ⟨hpc2, hsp2', (hreg .r13 rfl).trans hA.r13, (hreg .r15 rfl).trans hA.r15, (hreg .rbx rfl).trans hA.rbx,
    (hreg .r14 rfl).trans hA.r14, (hreg .r12 rfl).trans hA.r12, (hreg .rbp rfl).trans hA.rbp, ?_, ?_, ?_,
    ⟨fun hn => ?_, fun hn => ?_, (hA.o.f.trans hf).mono fun q hq => ?_,
      hA.o.cf.keep hf (fun pr hpr i hi hx => ?_) hsv.2.2 hk2⟩⟩
  · rw [show slot m = R 80 m + BitVec.ofNat 64 16 from rfl, hkw 16 (by decide) (by omega)]; exact hA.cap
  · rw [← hsl m 8, hkw 24 (by decide) (by omega),
      show R 80 m + BitVec.ofNat 64 24 = slot m + BitVec.ofNat 64 8 from hsl m 8]
    exact hA.ptr
  · rw [← hsl m 16, hkw 32 (by decide) (by omega),
      show R 80 m + BitVec.ofNat 64 32 = slot m + BitVec.ofNat 64 16 from hsl m 16]
    exact hA.len
  · obtain ⟨a, hF, hA'⟩ := hA.o.own hn
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk2, hF.2.2.2⟩, by rw [hlv]; exact hA'.1,
      fun q hq => (hlv q).trans (hA'.2 q hq), hA'.3⟩
  · obtain ⟨a, hS'⟩ := hA.o.z hn
    exact ⟨a, fun q => (hlv q).trans (hS' q)⟩
  · rcases hq with hq | hq
    · exact hq
    · exact .inr (.inr (hq.mono (by omega)))
  · have ho' : 40 ≤ pr.1 ∧ pr.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (h.wNw.mono (by omega)),
      toNat_add_ofNat _ _ (by omega), hR, hW] at hx
    omega

end

end

end X86.Pilot.FromIter4
