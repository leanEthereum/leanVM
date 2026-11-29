module

public import X86.Pilot.ToBytes2Tail

/-!
# `AggregateClaims::to_bytes`: the pushes and the return

`post_of`: the postcondition from the vector holding `enc m` and `out` holding its header. `ret106`: after the root's
`spec_extend`, `out` written and the return. `push96`: `1` pushed, the root appended, `ret106`. `p112`: `0` pushed,
`out` written and the return.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

/-- One byte a walk writes as a literal. -/
theorem byte_walk [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : E.regions[r]? = some (b, sz)) (hsz : 1 ≤ sz) {v : Nat}
    (hv : loadSym S.mem r 0 1 = .lit v) : bytesOf d.dmem b 1 = [byteOf (BitVec.ofNat 64 v) 0] := by
  have h1 := hm.bytesOf hwf (o := 0) (n := 1) hb (by omega)
  have h2 := hm.byteOf_loadSym hwf (o := 0) (n := 1) hb (by omega) (by decide) (t := 0) (by decide)
  rw [hv] at h2
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
  rw [h1]
  simp only [List.range_one, List.map_cons, List.map_nil]
  rw [← h2]
  rfl

theorem enc_ne (m : MachineData) : enc m ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [enc, encC, le8] at this

section
variable [AllocModel]

/-- **The postcondition** from the vector holding `enc m`, `out` its header, the frame and what is kept. -/
theorem post_of {m d : MachineData} {bs : List UInt8} (hv : VecOk m d.dmem bs) (hbs : bs = enc m)
    (hfr : SameOutside m.dmem d.dmem (fun q => InRange (outOf m) 24 q ∨ Xf m q)) (hk : Kept m.dmem d.dmem)
    (hdf : d.df = m.df) (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r)
    (hc : word d.dmem (outOf m) = word d.dmem (V m)) (hp : outP m d = ptrW d.dmem (V m))
    (hl : word d.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 bs.length) : Post m d := by
  subst hbs
  have hd := hv.hdr
  have hL := hv.len
  have hle := hd.lenle
  have hco := hd.capOk
  have hC : outC m d = capW d.dmem (V m) := by unfold outC capW; rw [hc]
  have hpos : (enc m).length ≠ 0 := fun h0 => enc_ne m (List.eq_nil_of_length_eq_zero h0)
  have hc0 : capW d.dmem (V m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hd.own hc0
  simp only [Nat.mul_one] at o2 o3 o4 o5
  refine ⟨hl, by rw [hp]; exact hv.bytes, by rw [hC]; omega, by rw [hC]; omega, by rw [hp]; exact o1,
    by rw [hp, hC]; exact o2, by rw [hp, hC]; exact o3, by rw [hp, hC]; exact o4, by rw [hp, hC]; exact o5,
    by rw [hp, hC]; exact hv.fresh, hfr.mono fun q hq => ?_, hcs, hk, hdf⟩
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

/-- `out` apart from region 0. -/
theorem out_frame {m : MachineData} (h : Pre m) : Apart (outOf m) 24 (B m) 192 := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have oW := h.oW
  have h0 := h.sp
  unfold Apart at oW ⊢
  omega

end

section
variable [AllocModel] [Host]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

omit [Host] in
theorem b192 {m : MachineData} (h : Pre m) : B m + BitVec.ofNat 64 192 = rspOf m + 8#64 := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have h0 := h.sp
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hB]
  omega

omit [Host] in
/-- The pops: the caller's callee-saved registers. -/
theorem pops_ok {m d : MachineData} {bs : List UInt8} (hM : Mid m bs d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 192 ∧ word d.dmem (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hM.cf.word_at (by simp [ws])⟩

omit [AllocModel] [Host] in
theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hq'
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq' (by simp [pops])

/-- **The return after the root**: `out` gets the vector's header, the frame's pops, `ret`. -/
theorem ret106 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {bs : List UInt8}
    (hbs : bs = enc m) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 106))
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 16) (hM : Mid m bs st.data) (h14 : reg st.data .r14 = outOf m) :
    Eventually (step1 Host.exe) (Ret m) st := by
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
  have hv := hM.vec.keep hpre (hk.trans hk1) hk1 hf' hhd (fun q hq => by
      obtain ⟨j, hj, rfl⟩ := of_inRange hq
      exact hpre.oMap j hj)
    (fun j hj hx => by
      have := hpre.oG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      unfold Apart at this
      rw [inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega)] at hx
      omega)
  have hW1 : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym w106.S0.mem 1 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 192 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM ho
  have hkV : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (V m + BitVec.ofNat 64 o) = word st.data.dmem (V m + BitVec.ofNat 64 o) :=
    fun o ho => hf'.word fun j hj => by rw [← add_ofNat_add]; exact hhd _ (by omega)
  refine ⟨exit_ret (r := 0) rfl fM (o := 184) (by decide) (hM.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl sp (k := 192) (b192 hpre), post_of hv hbs ((hM.fr.trans hf').mono fun q hq => ?_)
      (hk.trans hk1) (hm'.df.trans hM.cf.df)
      (exit_saved hm' rfl fM pp (pops_ok hM) fun q hq hq' => (pops_all q hq hq').elim) ?_ ?_ ?_⟩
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

end

end

end X86.Pilot.ToBytes2
