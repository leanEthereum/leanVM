module

public import X86.Pilot.RoundDefs
public import X86.Pilot.RoundWalks
public import X86.Pilot.AddScalarAbs
public import X86.Pilot.AddScalarStore
public import X86.Cfg.Tac2Kit

/-!
# `Sumcheck::round`: the points between calls and the frame's kit

`Pr`: after the prologue; `Hi`: back from `inv`; `Arp`: at the call to `add_round_poly`, the coefficients in the
frame (`wsC`). The frame's words (`ws`, the saved `ps` in `wsI`), their bytes, and the stack windows below `B`.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.RoundWalks

@[expose] public section

def invL : Label := X86.Code.F.Inv_26c87f07.sym
def mulL : Label := X86.Code.F.Field_mul_34eb0621.sym
def arpL : Label := X86.Code.F.Add_round_poly_7884dce4.sym
def smpL : Label := X86.Code.F.Sample_373eccbb.sym
def peL : Label := X86.Code.F.Multilinear_poly_eval_b6010970.sym

section
variable [AllocModel]

/-- The pushes with the saved `ps`. -/
def wsI (m : MachineData) : List (Nat × BitVec 64) := (8, psOf m) :: ws m

variable [XHostV]

/-- The coefficients' words. -/
def coefWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, z0 m), (24, z1 m), (32, c1lo m), (40, c1hi m), (48, i0 m), (56, i1 m)]

/-- The pushes with the coefficients. -/
def wsC (m : MachineData) : List (Nat × BitVec 64) := ws m ++ coefWs m

/-- After the prologue. -/
structure Pr (m : MachineData) (st : MachineState) : Prop where
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = z1 m
  r13 : reg st.data .r13 = z0 m
  r14 : reg st.data .r14 = psOf m
  r15 : reg st.data .r15 = i0 m
  rcx : reg st.data .rcx = i1 m
  r8 : reg st.data .r8 = oneP m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (W 760 m) (stack + 760))

/-- Back from `inv`, `one` `None`. -/
structure Hi (m : MachineData) (st : MachineState) : Prop where
  none : someOf m = false
  rax : reg st.data .rax = (invR m).1
  rdx : reg st.data .rdx = (invR m).2
  rbp : reg st.data .rbp = v0 m ^^^ z0 m
  r14 : reg st.data .r14 = v1 m ^^^ z1 m
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = z1 m
  r13 : reg st.data .r13 = z0 m
  r15 : reg st.data .r15 = i0 m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (wsI m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (W 760 m) (stack + 760))

/-- At the call to `add_round_poly`, the return address pushed. -/
structure Arp (m : MachineData) (st : MachineState) : Prop where
  rdi : reg st.data .rdi = psOf m
  rsi : reg st.data .rsi = B m + BitVec.ofNat 64 16
  rdx : reg st.data .rdx = BitVec.ofNat 64 3
  rcx : reg st.data .rcx = BitVec.ofNat 64 1
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = B m + BitVec.ofNat 64 16
  r14 : reg st.data .r14 = psOf m
  rsp : rspOf st.data = B m
  cf : CallFrame m (B m) (wsC m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (W 760 m) (stack + 760))

end

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem rsp_eq (m : MachineData) : rspOf m = B m + BitVec.ofNat 64 112 := (r_add 112 m).symm

omit [AllocModel] [XHostV] in
theorem B_hi (m : MachineData) (j : Nat) : B m + BitVec.ofNat 64 (112 + j) = rspOf m + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← rsp_eq]

/-- A byte of the frame as a number. -/
theorem B_byte {m : MachineData} (hpre : Pre m) {o j : Nat} (h : o + j < 144) :
    (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B m).toNat + (o + j) := by
  obtain ⟨hB, -, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, h])]

/-- The frame below the return address lies in the stack window. -/
theorem B_in {m : MachineData} (hpre : Pre m) {o n : Nat} (hon : o + n ≤ 112) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 o) n q) : InRange (W 760 m) (stack + 760) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  refine AddScalar.in_below (o := stack + 648 + o) ?_ (by omega_only [hon]) h
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, w0, hon])]
  omega_only [hB, hW, h0]

/-- A window below `B` misses a frame byte. -/
theorem below_out {m : MachineData} (hpre : Pre m) {K o j : Nat} (hK : K ≤ (B m).toNat) (h : o + j < 144) :
    ¬InRange (B m - BitVec.ofNat 64 K) K (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have e := B_byte hpre h
  have hb := (B m).isLt
  rw [inRange_iff (by rw [toNat_below hK]; omega_only [hK, hb]), toNat_below hK, e]
  omega_only [hK]

omit [AllocModel] [XHostV] in
/-- The words of a list lie at offsets `[lo, hi]`. -/
theorem offs {L : List (Nat × BitVec 64)} {p : Nat × BitVec 64} (hp : p ∈ L) {lo hi : Nat}
    (h : (L.map Prod.fst).all (fun o => decide (lo ≤ o) && decide (o ≤ hi)) = true) : lo ≤ p.1 ∧ p.1 ≤ hi := by
  have := List.all_eq_true.mp h p.1 (List.mem_map_of_mem hp)
  simpa using this

omit [AllocModel] [XHostV] in
theorem ws_fst (m : MachineData) : (ws m).map Prod.fst = [64, 72, 80, 88, 96, 104, 112] := rfl
omit [AllocModel] [XHostV] in
theorem wsI_fst (m : MachineData) : (wsI m).map Prod.fst = [8, 64, 72, 80, 88, 96, 104, 112] := rfl
omit [AllocModel] in
theorem wsC_fst (m : MachineData) :
    (wsC m).map Prod.fst = [64, 72, 80, 88, 96, 104, 112, 16, 24, 32, 40, 48, 56] := rfl

/-- A callee's window below `B` misses the frame's words. -/
theorem words_below {m : MachineData} (hpre : Pre m) {L : List (Nat × BitVec 64)}
    (hL : (L.map Prod.fst).all (fun o => decide (0 ≤ o) && decide (o ≤ 112)) = true) {K : Nat}
    (hK : K ≤ (B m).toNat) : ∀ p ∈ L, ∀ j < 8, ¬InRange (B m - BitVec.ofNat 64 K) K
      (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := fun p hp j hj =>
  below_out hpre hK (by have := (offs hp hL).2; omega_only [this, hj])

omit [AllocModel] [XHostV] in
/-- The pushes' words, from a walk's state. -/
theorem pushes_words [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF)
    {b : BitVec 64} (hr0 : S.regions[0]? = some 144) (hb : E.regions[0]? = some (b, 144)) (hp : pushesOk S = true) :
    word d.dmem (b + BitVec.ofNat 64 64) = E.regs .rbx ∧ word d.dmem (b + BitVec.ofNat 64 72) = E.regs .r12 ∧
      word d.dmem (b + BitVec.ofNat 64 80) = E.regs .r13 ∧ word d.dmem (b + BitVec.ofNat 64 88) = E.regs .r14 ∧
      word d.dmem (b + BitVec.ofNat 64 96) = E.regs .r15 ∧ word d.dmem (b + BitVec.ofNat 64 104) = E.regs .rbp ∧
      word d.dmem (b + BitVec.ofNat 64 112) = E.load 0 112 8 := by
  unfold pushesOk at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm.word hwf hr0 hb (by decide), h1]; rfl
  · rw [hm.word hwf hr0 hb (by decide), h2]; rfl
  · rw [hm.word hwf hr0 hb (by decide), h3]; rfl
  · rw [hm.word hwf hr0 hb (by decide), h4]; rfl
  · rw [hm.word hwf hr0 hb (by decide), h5]; rfl
  · rw [hm.word hwf hr0 hb (by decide), h6]; rfl
  · rw [hm.word hwf hr0 hb (by decide), h7]; rfl

omit [AllocModel] [XHostV] in
/-- The pushes' words as `ws`. -/
theorem ws_of {m : MachineData} {d : DataMem} (h1 : word d (B m + BitVec.ofNat 64 64) = reg m .rbx)
    (h2 : word d (B m + BitVec.ofNat 64 72) = reg m .r12) (h3 : word d (B m + BitVec.ofNat 64 80) = reg m .r13)
    (h4 : word d (B m + BitVec.ofNat 64 88) = reg m .r14) (h5 : word d (B m + BitVec.ofNat 64 96) = reg m .r15)
    (h6 : word d (B m + BitVec.ofNat 64 104) = reg m .rbp)
    (h7 : word d (B m + BitVec.ofNat 64 112) = word m.dmem (rspOf m)) : WordsAt d (B m) (ws m) := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

omit [AllocModel] in
/-- The coefficients' words. -/
theorem coef_of {m : MachineData} {d : DataMem} (h1 : word d (B m + BitVec.ofNat 64 16) = z0 m)
    (h2 : word d (B m + BitVec.ofNat 64 24) = z1 m) (h3 : word d (B m + BitVec.ofNat 64 32) = c1lo m)
    (h4 : word d (B m + BitVec.ofNat 64 40) = c1hi m) (h5 : word d (B m + BitVec.ofNat 64 48) = i0 m)
    (h6 : word d (B m + BitVec.ofNat 64 56) = i1 m) : WordsAt d (B m) (coefWs m) := by
  intro p hp
  simp only [coefWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- The words of a list some of whose entries a walk writes, the rest kept. -/
theorem words_keepB {m : MachineData} (hpre : Pre m) {d d' : DataMem} {L : List (Nat × BitVec 64)}
    (h : WordsAt d (B m) L) {lo hi : Nat} (hf : SameOutside d d' (InRange (B m + BitVec.ofNat 64 lo) (hi - lo)))
    (hL : (L.map Prod.fst).all (fun o => decide (hi ≤ o) && decide (o ≤ 136)) = true) (hlo : lo ≤ hi) :
    WordsAt d' (B m) L := by
  refine h.keep hf fun p hp j hj hin => ?_
  have ho := offs hp hL
  have e := B_byte (o := p.1) (j := j) hpre (by omega_only [ho, hj])
  have hl : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo := by
    have := B_byte (o := lo) (j := 0) hpre (by omega_only [ho, hlo])
    rwa [BitVec.add_zero, Nat.add_zero] at this
  obtain ⟨hB, -, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  rw [inRange_iff (by omega_only [hl, hB, h0, w0, ho, hlo]), e, hl] at hin
  omega_only [hin, ho, hj]

end

end X86.Pilot.Round
