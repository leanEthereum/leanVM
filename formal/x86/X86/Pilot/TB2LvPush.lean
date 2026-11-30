module

public import X86.Pilot.TB2LvTail

/-!
# `AggregateClaims::to_bytes` with the registry kept: the pushes and the return

`ret106L`, `push96L`, `p112L`: `ret106`, `push96`, `p112` with `MidL`, ending in `PostLv`.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [XHost]

def RetL (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostLv m st.data

/-- **The return after the root**: `out` gets the vector's header, the frame's pops, `ret`. -/
theorem ret106L {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {bs : List UInt8}
    (hbs : bs = enc m) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 106))
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 16) (hM : MidL m bs st.data) (h14 : reg st.data .r14 = outOf m) :
    Eventually (stepX) (RetL m) st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre hk
  have oM := hpre.oMap.of_kept hk
  have oF := out_frame hpre
  unfold Apart at oF
  let E := Env.ofMachine st.data [(B m, 192), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨oM, hpre.oNw⟩] [oF]
  have hm : Match E S106 st.data := by
    match_with using [S106] [hsp, h14] [hal]
  refine walk_then hp w106 hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  ok_split w106_ok with sp pp o0 o8 o16 ww rg
  have hf := frR hm' hwf ww (r := 1) rfl (by decide)
  have hk1 := hm'.kept hwf
  have oN := hpre.oNw
  unfold NoWrap at oN
  have hV : (V m).toNat = (B m).toNat + 24 := by unfold V; rw [toNat_add_ofNat _ _ (by omega)]
  have hX : ∀ q : BitVec 64, (∃ p ∈ [((1 : Nat), (0 : Nat), (24 : Nat))], (outOf m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (outOf m).toNat + p.2.2) → InRange (outOf m) 24 q := fun q hq => by
    obtain ⟨p, hp, h1, h2⟩ := hq
    simp only [List.mem_singleton] at hp
    subst hp
    exact (inRange_iff hpre.oNw).mpr ⟨by simpa using h1, by simpa using h2⟩
  have hhd : ∀ j < 24, ¬InRange (outOf m) 24 (V m + BitVec.ofNat 64 j) := fun j hj hx => by
    rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega), hV] at hx
    omega
  have hf' : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 24) := hf.mono hX
  have hgo : ∀ j < size, ¬InRange (outOf m) 24 (base + BitVec.ofNat 64 j) := fun j hj hx => by
    have := hpre.oG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at this
    rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hv := hM.vec.keep hpre (hk.trans hk1) hk1 hf' hhd (fun q hq => by
      obtain ⟨j, hj, rfl⟩ := of_inRange hq
      exact hpre.oMap j hj) hgo
  have hW1 : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym w106.S0.mem 1 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 192 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM ho
  have hkV : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (V m + BitVec.ofNat 64 o) = word st.data.dmem (V m + BitVec.ofNat 64 o) :=
    fun o ho => hf'.word fun j hj => by rw [← add_ofNat_add]; exact hhd _ (by omega)
  refine ⟨exit_ret (r := 0) rfl fM (o := 184) (by decide) (hM.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl sp (k := 192) (b192 hpre), ⟨post_of hv hbs ((hM.fr.trans hf').mono fun q hq => ?_)
      (hk.trans hk1) (hm'.df.trans hM.cf.df)
      (exit_saved hm' rfl fM pp (pops_ok hM.toMid) fun q hq hq' => (pops_all q hq hq').elim) ?_ ?_ ?_,
      fun q hq => (live_eq hf' hgo q).trans (hM.lv q hq)⟩⟩
  · rcases hq with hq | hq
    · exact .inr hq
    · exact .inl hq
  · have e := hW1 0 (by decide)
    have e' := hkV 0 (by decide)
    simp only [BitVec.add_zero] at e e'
    rw [e, o0, hL 24 (by decide), e']
    rfl
  · unfold outP
    rw [hW1 8 (by decide), o8, hL 32 (by decide)]
    unfold ptrW
    rw [hkV 8 (by decide), V, ← add_ofNat_add]
  · rw [hW1 16 (by decide), o16, hL 40 (by decide)]
    exact len_word hM.vec


/-- **The push of `1`**, the root appended, the return. -/
theorem push96L {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    {m : MachineData} (hpre : Pre m) {bs : List UInt8}
    (hbs : bs ++ [1] ++ bytesOf m.dmem (selfOf m + BitVec.ofNat 64 49) 32 = enc m) (hlen : bs.length + 33 ≤ 2 ^ 60)
    (st : MachineState) (hA : AtTL k m bs 96 st) (hroom : bs.length < capW st.data.dmem (V m))
    (hR : RootAt m st.data.dmem) : Eventually (stepX) (RetL m) st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hA.mid.cf.kept
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre hk
  obtain ⟨fM0, -, -⟩ := frame_ok hpre (Kept.refl m.dmem)
  have hv := hA.mid.vec
  obtain ⟨bM, bN, bF, bB, -, bG, pB, pN, -⟩ := endByte hpre hv hroom
  have b0 := base_nw (self := ‹AllocModel›)
  have bB' := bB
  have pB' := pB
  have fG' := fG
  have bG' := bG
  have pN' := pN
  unfold Apart at bB' pB' fG' bG'
  unfold NoWrap at b0 pN'
  have hV : (V m).toNat = (B m).toNat + 24 := by unfold V; rw [toNat_add_ofNat _ _ (by omega)]
  have he : (ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length).toNat =
      (ptrW st.data.dmem (V m)).toNat + bs.length := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(B m, 192), (ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length, 1)] (fun _ => 0)
    (Host.addrOf (k + 106)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨bM, bN⟩] [bB']
  have h32 : word st.data.dmem (B m + BitVec.ofNat 64 32) = ptrW st.data.dmem (V m) := by
    unfold ptrW V
    rw [← add_ofNat_add]
  have hm : Match E S96 st.data := by
    match_with using [S96] [hA.rsp] [hal]
    show BinOp.apply .add .W64 (E.load 0 32 8) (reg st.data .rbx) = _
    rw [load_eq (r := 0) rfl fM (by decide), h32, hA.rbx, Env.base_eq (b := ptrW st.data.dmem (V m) +
      BitVec.ofNat 64 bs.length) (n := 1) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  refine walk_then hp w96 hwf ⟨rfl, trivial⟩ hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split w96_ok with k14 bx dx si di sp l40 l1 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun q =>
      ((B m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) ∨
      ((B m).toNat + 40 ≤ q.toNat ∧ q.toNat < (B m).toNat + 48) ∨
      ((ptrW st.data.dmem (V m)).toNat + bs.length ≤ q.toNat ∧ q.toNat < (ptrW st.data.dmem (V m)).toNat +
        bs.length + 1)) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ : B m = b ∧ 192 = sz := by simpa +zetaDelta using hb
        exact .inl ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ : B m = b ∧ 192 = sz := by simpa +zetaDelta using hb
        exact .inr (.inl ⟨h1, h2⟩)
      · obtain ⟨rfl, rfl⟩ : ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length = b ∧ 1 = sz := by
          simpa +zetaDelta using hb
        rw [he] at h1 h2
        exact .inr (.inr ⟨h1, h2⟩)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hk1' : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hhd : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (V m + BitVec.ofNat 64 o) =
      word st.data.dmem (V m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj hx => by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega), hV] at hx
    omega
  have hc : word st1.data.dmem (V m) = word st.data.dmem (V m) := by
    have := hhd 0 (by decide)
    simpa only [BitVec.add_zero] using this
  have hpw : ptrW st1.data.dmem (V m) = ptrW st.data.dmem (V m) := hhd 8 (by decide)
  have hW1 : ∀ o, o + 8 ≤ 192 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w96.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 192) (by rw [rg]; rfl) rfl ho
  have hl : word st1.data.dmem (V m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (bs.length + 1) := by
    rw [V, ← add_ofNat_add, hW1 40 (by decide), l40]
    show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
    rw [hA.rbx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hbuf : ∀ i < bs.length, st1.data.dmem.get? (ptrW st.data.dmem (V m) + BitVec.ofNat 64 i) =
      st.data.dmem.get? (ptrW st.data.dmem (V m) + BitVec.ofNat 64 i) := fun i hi => hf1 _ fun hx => by
    simp only at hx
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hb := byte_walk hm1 hwf (r := 1) rfl (by decide) l1
  have hlive : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun j hj hx => by
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hv1 : VecOk m st1.data.dmem (bs ++ [1]) := hv.push hpre hk1' hk1 hroom hc hpw hl hbuf hb hlive
  have hM1 : MidL m (bs ++ [1]) st1.data := hA.mid.step hpre hf1 (fun q hq => by
      rcases hq with hq | hq | hq
      · exact .inl ((inRange_iff (hpre.wNw.mono (by omega_only []))).mpr (by omega))
      · exact .inl ((inRange_iff (hpre.wNw.mono (by omega_only []))).mpr (by omega))
      · refine .inr (.inr ?_)
        have e : q = ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 0 := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by omega), he]
          omega
        rw [e]
        exact bF 0 (by decide))
    hk1' (hm1.df.trans hA.mid.cf.df) hv1 hlive
  obtain ⟨cM, cN, cW, cV, cG⟩ := scratch_ok hpre (o := 48) (n := 32) (by decide) (by decide) (by decide)
  refine extCallL (src := B m + BitVec.ofNat 64 48) (n := 32) hpre hse hpc1 hM1
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) ((reg_of hm1 di).trans (eval_ptr rfl 24))
    ((reg_of hm1 si).trans (eval_ptr rfl 48))
    ((reg_of hm1 dx).trans ((eval_ptr rfl 80).trans (add_ofNat_add _ 48 32))) (by decide) cM cN cW cV cG
    (by simp only [List.length_append, List.length_singleton]; omega) fun st2 hpc2 hsp2 hM2 hcs2 => ?_
  have hroot : bytesOf st1.data.dmem (B m + BitVec.ofNat 64 48) 32 =
      bytesOf m.dmem (selfOf m + BitVec.ofNat 64 49) 32 := by
    refine (bytesOf_congr hf1 fun i hi hx => ?_).trans hR
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  rw [hroot, hbs] at hM2
  exact ret106L hp hpre rfl st2 hpc2 hsp2 hM2 ((hcs2 .r14 rfl).trans ((reg_all hm1 k14 (q := .r14) (by simp)).trans
    hA.r14))

/-- **The push of `0`**, `out` written, the return. -/
theorem p112L {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {bs : List UInt8}
    (hbs : bs ++ [0] = enc m) (hlen : bs.length + 1 ≤ 2 ^ 60) (st : MachineState) (hA : AtTL k m bs 112 st)
    (hroom : bs.length < capW st.data.dmem (V m)) : Eventually (stepX) (RetL m) st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hA.mid.cf.kept
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre hk
  have hv := hA.mid.vec
  obtain ⟨bM, bN, bF, bB, bO, bG, pB, pN, pO⟩ := endByte hpre hv hroom
  have oM := hpre.oMap.of_kept hk
  have oF := out_frame hpre
  have oN := hpre.oNw
  have oG := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  have bB' := bB
  have bO' := bO
  have pB' := pB
  have fG' := fG
  have bG' := bG
  have pN' := pN
  have pO' := pO
  unfold Apart at bB' bO' pB' fG' bG' oF oG pO'
  unfold NoWrap at b0 pN' oN
  have hV : (V m).toNat = (B m).toNat + 24 := by unfold V; rw [toNat_add_ofNat _ _ (by omega)]
  have he : (ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length).toNat =
      (ptrW st.data.dmem (V m)).toNat + bs.length := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(B m, 192), (ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length, 1),
    (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨bM, bN⟩, ⟨oM, hpre.oNw⟩] [bB', oF, bO']
  have h32 : word st.data.dmem (B m + BitVec.ofNat 64 32) = ptrW st.data.dmem (V m) := by
    unfold ptrW V
    rw [← add_ofNat_add]
  have hm : Match E S112 st.data := by
    match_with using [S112] [hA.rsp, hA.r14] [hal]
    show BinOp.apply .add .W64 (E.load 0 32 8) (reg st.data .rbx) = _
    rw [load_eq (r := 0) rfl fM (by decide), h32, hA.rbx, Env.base_eq (b := ptrW st.data.dmem (V m) +
      BitVec.ofNat 64 bs.length) (n := 1) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  refine walk_then hp w112 hwf ⟨trivial, trivial⟩ hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  ok_split w112_ok with sp pp o0 o8 o16 l40 l1 ww rg
  have hf1 : SameOutside st.data.dmem st'.data.dmem (fun q =>
      ((B m).toNat + 40 ≤ q.toNat ∧ q.toNat < (B m).toNat + 48) ∨
      ((ptrW st.data.dmem (V m)).toNat + bs.length ≤ q.toNat ∧ q.toNat < (ptrW st.data.dmem (V m)).toNat +
        bs.length + 1) ∨ ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 24)) :=
    (hm'.sameOutside_within hwf ww).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ : B m = b ∧ 192 = sz := by simpa +zetaDelta using hb
        exact .inl ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ : ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length = b ∧ 1 = sz := by
          simpa +zetaDelta using hb
        rw [he] at h1 h2
        exact .inr (.inl ⟨h1, h2⟩)
      · obtain ⟨rfl, rfl⟩ : outOf m = b ∧ 24 = sz := by simpa +zetaDelta using hb
        exact .inr (.inr ⟨by simpa using h1, by simpa using h2⟩)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hk1' : Kept m.dmem st'.data.dmem := hk.trans hk1
  have hhd : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (V m + BitVec.ofNat 64 o) =
      word st.data.dmem (V m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj hx => by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega), hV] at hx
    omega
  have hc : word st'.data.dmem (V m) = word st.data.dmem (V m) := by
    have := hhd 0 (by decide)
    simpa only [BitVec.add_zero] using this
  have hpw : ptrW st'.data.dmem (V m) = ptrW st.data.dmem (V m) := hhd 8 (by decide)
  have hW0 : ∀ o, o + 8 ≤ 192 →
      word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w112.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 192) (by rw [rg]; rfl) rfl ho
  have hW2 : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym w112.S0.mem 2 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [rg]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 192 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM ho
  have hinc : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval E = BitVec.ofNat 64 (bs.length + 1) := by
    show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
    rw [hA.rbx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hl : word st'.data.dmem (V m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (bs.length + 1) := by
    rw [V, ← add_ofNat_add, hW0 40 (by decide), l40, hinc]
  have hbuf : ∀ i < bs.length, st'.data.dmem.get? (ptrW st.data.dmem (V m) + BitVec.ofNat 64 i) =
      st.data.dmem.get? (ptrW st.data.dmem (V m) + BitVec.ofNat 64 i) := fun i hi => hf1 _ fun hx => by
    simp only at hx
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hb := byte_walk hm' hwf (r := 1) rfl (by decide) l1
  have hlive : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf1 fun j hj hx => by
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hv1 : VecOk m st'.data.dmem (bs ++ [0]) := hv.push hpre hk1' hk1 hroom hc hpw hl hbuf hb hlive
  refine ⟨exit_ret (r := 0) rfl fM (o := 184) (by decide) (hA.mid.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl sp (k := 192) (b192 hpre), ⟨post_of hv1 hbs ((hA.mid.fr.trans hf1).mono fun q hq => ?_)
      hk1' (hm'.df.trans hA.mid.cf.df)
      (exit_saved hm' rfl fM pp (pops_ok hA.mid.toMid) fun q hq hq' => (pops_all q hq hq').elim) ?_ ?_ ?_,
      fun q hq => (hlive q).trans (hA.mid.lv q hq)⟩⟩
  · rcases hq with hq | hq | hq | hq
    · exact .inr hq
    · exact .inr (.inl ((winR hpre).mpr (by omega)))
    · refine .inr (.inr (.inr ?_))
      have e : q = ptrW st.data.dmem (V m) + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 0 := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega), he]
        omega
      rw [e]
      exact bF 0 (by decide)
    · exact .inl ((inRange_iff hpre.oNw).mpr hq)
  · have e := hW2 0 (by decide)
    simp only [BitVec.add_zero] at e
    rw [e, o0, hL 24 (by decide), hc]
    rfl
  · unfold outP
    rw [hW2 8 (by decide), o8, hL 32 (by decide), hpw, h32]
  · rw [hW2 16 (by decide), o16, hinc, List.length_append, List.length_singleton]

end

end

end X86.Pilot.ToBytes2
