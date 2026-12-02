module

public import NativeRustcX64.Code.Xmss.LayerRead.Names
public import NativeRustcX64.XmssVerify.Parse
public import NativeRustc.Digest

/-!
# `xmss_verify`: from the entry to the parsed layers (x86-64)

`parse`: block 0 (the prologue, the key's copy, the leaf index, the slice descriptor) and the
first call of `LayerSignature::read`, block 1 and the second call, to `Parsed` at block 2. The
parser reads the caller's signature bytes in place: its input is a read-only buffer apart from
the stack, with nothing asked of it against the GOT slots.
-/

namespace NativeRustcX64.Xmss.XmssVerify

open NativeRustcX64.Sym LeanVM.Protocol.KeccakHash NativeRustc.Xmss

set_option Elab.async false

public section

section
variable [Labels] {w : Inputs} {m₀ m : MachineData}

@[expose] def ReadR (m₀ m : MachineData) (o oc : Nat) (p : BitVec 64) : Prop :=
  InRange (ad m₀ (fr + o)) 1200 p ∨ InRange (ad m₀ (fr + oc)) 16 p ∨
    InRange (stackBelow m layerReadStack) layerReadStack p

theorem not_readR (P : Pre w m₀) (hrsp : rspOf m = ad m₀ (fr + 16)) {o oc x : Nat}
    (ho : o + 1200 ≤ 3368) (hoc : oc + 16 ≤ 3368) (hx16 : 16 ≤ x) (hx : x < 3368)
    (h1 : x < o ∨ o + 1200 ≤ x) (h2 : x < oc ∨ oc + 16 ≤ x) :
    ¬ReadR m₀ m o oc (ad m₀ (fr + x)) := by
  rintro (hp | hp | hp)
  · exact P.not_inRange_ad (by fro) (by fro) (by omega) hp
  · exact P.not_inRange_ad (by fro) (by fro) (by omega) hp
  · exact not_stack P hrsp (by decide) hx16 hx hp

theorem keep_readR (P : Pre w m₀) (hrsp : rspOf m = ad m₀ (fr + 16)) {o oc : Nat}
    (ho : o + 1200 ≤ 3368) (hoc : oc + 16 ≤ 3368) {d d' : DataMem}
    (hsame : SameOutside d d' (ReadR m₀ m o oc)) {x : Nat} {bs : List UInt8}
    (h : BytesAt d (ad m₀ (fr + x)) bs) (hx16 : 16 ≤ x) (hx : x + bs.length ≤ 3368)
    (h1 : x + bs.length ≤ o ∨ o + 1200 ≤ x) (h2 : x + bs.length ≤ oc ∨ oc + 16 ≤ x) :
    BytesAt d' (ad m₀ (fr + x)) bs :=
  keep_ad hsame h fun t ht => by
    rw [Nat.add_assoc]
    exact not_readR P hrsp ho hoc (by omega) (by omega) (by omega) (by omega)

theorem Common.readR (P : Pre w m₀) (C : Common m₀ m) {m' : MachineData} (hs : Saved m m')
    (hrsp : rspOf m = ad m₀ (fr + 16)) {o oc : Nat} (ho : o + 1200 ≤ 3312)
    (hoc : oc + 16 ≤ 3312) (hsame : SameOutside m.dmem m'.dmem (ReadR m₀ m o oc)) :
    Common m₀ m' :=
  C.call hs hsame
    (fun p hp => by
      rcases hp with hp | hp | hp
      · exact P.inRange_lo (by fro) hp
      · exact P.inRange_lo (by fro) hp
      · rw [stackBelow_at hrsp (by decide)] at hp
        exact P.inRange_lo (by decide) hp)
    fun x hx hx' => by
      have := not_readR P hrsp (x := x - fr) (o := o) (oc := oc) (by omega) (by omega) (by fro)
        (by fro) (by fro) (by fro)
      rwa [show fr + (x - fr) = x by omega] at this

omit [Labels] in
theorem slice_input {oc : Nat} {b : BitVec 64} (hsi : reg m .rsi = ad m₀ (fr + oc))
    (hc : BytesAt m.dmem (ad m₀ (fr + oc)) (wordBytes (UInt64.ofBitVec b))) :
    LayerReadPre.input m = b := by
  have hb := hc.bytesOf
  rw [NativeRustc.length_wordBytes] at hb
  unfold LayerReadPre.input
  rw [hsi, hb, leNat_wordBytes]
  exact BitVec.ofNat_toNat 64 _

omit [Labels] in
theorem slice_length {oc n : Nat} (hsi : reg m .rsi = ad m₀ (fr + oc))
    (hc : BytesAt m.dmem (ad m₀ (fr + oc + 8)) (wordBytes n.toUInt64)) (hn : n < 2 ^ 64) :
    LayerReadPre.remaining m = n := by
  have hb := hc.bytesOf
  rw [NativeRustc.length_wordBytes] at hb
  unfold LayerReadPre.remaining
  rw [hsi, ad_add, hb, leNat_wordBytes]
  simpa [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- A part of the signature, in the caller's memory. -/
abbrev sigAt (m₀ : MachineData) (c : Nat) : BitVec 64 := reg m₀ .rdx + BitVec.ofNat 64 c

/-- **`LayerSignature::read`'s precondition**: the output and the descriptor in the frame, the
input 1200 bytes of the caller's signature from its byte `c`. -/
theorem layerReadPre (P : Pre w m₀) (C : Common m₀ m) (hrsp : rspOf m = ad m₀ (fr + 16))
    {o oc c n : Nat} (h0 : reg m .rdi = ad m₀ (fr + o)) (h1 : reg m .rsi = ad m₀ (fr + oc))
    (hinput : LayerReadPre.input m = sigAt m₀ c) (hlen : LayerReadPre.remaining m = n)
    (ho : 24 ≤ o) (hoc : 24 ≤ oc) (hc : c + 1200 ≤ 2404)
    (h : o + 1200 ≤ 3368) (hc' : oc + 16 ≤ 3368)
    (hd1 : o + 1200 ≤ oc ∨ oc + 16 ≤ o) (hn : 1200 ≤ n) (hn' : n < 2 ^ 64) :
    LayerReadPre m := by
  have hbuf : ∀ {x s : Nat}, 24 ≤ x → x + s ≤ 3368 → 0 < s →
      LayerReadPre.Buf m (ad m₀ (fr + x)) s := fun hx hs hs0 =>
    ⟨C.mapped P (by fro), P.ad_nw (by fro),
      apart_at P hrsp (by decide) (by fro) (by omega) (by fro) hs0⟩
  have hsigm : Mapped m.dmem (sigAt m₀ c) 1200 := fun i hi => by
    have := (P.sig_at C.same).mapped (c + i) (by rw [P.sigLen]; omega)
    rwa [← addr_add_addr] at this
  have hsignw : NoWrap (sigAt m₀ c) 1200 := P.sigNW.sub (by omega)
  have hsiga : ∀ {x s : Nat}, x + s ≤ 7400 → 0 < s → Apart (sigAt m₀ c) 1200 (ad m₀ x) s :=
    fun hx hs => P.input_apart P.sigNW P.sigApart (by omega) hx (by omega) hs
  unfold LayerReadPre
  rw [h0, h1, hinput, hlen]
  refine ⟨stackOk_at P C hrsp (by omega) (by decide), hn, hn',
    hbuf ho h (by omega), hbuf hoc hc' (by omega), ⟨hsigm, hsignw, ?_⟩,
    P.apart_ad (by omega) (by fro) (by fro) (by omega) (by omega),
    (hsiga (by fro) (by omega)).symm, (hsiga (by fro) (by omega)).symm, ?_⟩
  · rw [stackBelow_at hrsp (by decide), show layerReadStack = 1936 from rfl]
    exact hsiga (by fro) (by omega)
  · apply gotAt_at P C hrsp (by omega) (by decide) (by decide)
    intro l hl a ha
    have hl' : l ∈ ["memcpy", "memset"] := by
      simp only [List.mem_singleton] at hl
      simp [hl]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact got_apart P hl' (by fro) (by dsimp; decide)
    · exact got_apart P hl' (by fro) (by dsimp; decide)

/-- The entry's regions: the frame, the key and the signature. -/
abbrev entryRs (m₀ : MachineData) : List (BitVec 64 × Nat) :=
  [frR m₀, (reg m₀ .rdi, 32), (reg m₀ .rdx, 2404)]

/-- The entry's environment: the key and the signature read-only. -/
abbrev entryEnv (m₀ : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m₀ (entryRs m₀) (fun _ => 0) ret with roRegions := [1, 2] }

/-- The entry's environment is well formed: the frame apart from the key and from the signature,
which are only read and may overlap one another. -/
theorem entry_wf (P : Pre w m₀) {ret : BitVec 64} : (entryEnv m₀ ret).WFRo := by
  refine Env.wf_of_ro ⟨⟨P.mapped.sub (i := fr) (k := 3368) (by fro), P.ad_nw (by fro)⟩,
    ⟨by simpa [P.pkLen] using P.pk.mapped, P.pkNW⟩,
    ⟨by simpa [P.sigLen] using P.sig.mapped, P.sigNW⟩, trivial⟩ ?_
  intro i j b b' n n' hro hne hi hj
  change (entryRs m₀)[i]? = some (b, n) at hi
  change (entryRs m₀)[j]? = some (b', n') at hj
  have hj3 : j < 3 := by simpa using (List.getElem?_eq_some_iff.mp hj).1
  have hi0 : i = 0 := by
    change i ∉ [1, 2] at hro
    have hi3 : i < 3 := by simpa using (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
    omega
  subst hi0
  simp only [entryRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  interval_cases j <;>
    simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj
  · exact absurd rfl hne
  · have := P.input_apart P.pkNW P.pkApart (i := 0) (n := 32) (o := fr) (s := 3368) (by omega)
      (by fro) (by omega) (by omega)
    simpa using this.symm
  · have := P.input_apart P.sigNW P.sigApart (i := 0) (n := 2404) (o := fr) (s := 3368)
      (by omega) (by fro) (by omega) (by omega)
    simpa using this.symm

theorem match_st0 {ret : BitVec 64} : Match (entryEnv m₀ ret) st0 m₀ := by
  unfold st0
  apply match_ofMachine_ro
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · exact ⟨(sp_eq m₀).symm.trans (ad_int m₀ 3360).symm, by simp [Sym.eval, Env.base],
      by simp [Sym.eval, Env.base], trivial⟩
  · exact trivial
  · exact trivial
  · exact trivial

/-- `Common` after block 0. -/
theorem common_b0 (P : Pre w m₀) {m : MachineData} {ret : BitVec 64}
    (hm : Match (entryEnv m₀ ret) (after b0 st0) m) : Common m₀ m := by
  have hwf := entry_wf P (ret := ret)
  obtain ⟨-, -, -, -, -, -, -, -, hw⟩ := st0_facts
  refine ⟨fun j hj => ?_, ?_, hm.kept_ro hwf⟩
  · have := hm.bytesAt_write (r := 0) (b := ad m₀ fr) (sz := 3368) rfl (by omega) (st0_save j hj)
    rw [show fr + 3312 + 8 * j = fr + (3312 + 8 * j) by omega, ← ad_add]
    exact this
  · refine (hm.sameOutside_below_ro hwf hw).mono fun p ⟨rb, hrb, b, sz, hb, hin⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrb
    subst hrb
    obtain ⟨rfl, rfl⟩ : ad m₀ fr = b ∧ 3368 = sz := by
      simpa using hb
    exact P.inRange_lo (by fro) hin

/-- The leaf index a block loaded from the signature's first four bytes. -/
theorem load_li (P : Pre w m₀) {ret : BitVec 64} :
    (entryEnv m₀ ret).load 2 0 4 = (w8 w).toBitVec := by
  have hb : BytesAt m₀.dmem (reg m₀ .rdx + BitVec.ofNat 64 0) ((sigB w).take 4) := by
    intro i hi
    simp only [List.length_take] at hi
    rw [addr_add_addr, P.sig (0 + i) (by rw [P.sigLen]; omega)]
    simp
  rw [Env.load_of_bytesAt (bs := (sigB w).take 4) (by simp [P.sigLen]) hb, ofBytes_eq_leNat]
  have hlt : NativeRustc.leNat ((sigB w).take 4) < 2 ^ 32 := by
    have := NativeRustc.leNat_lt ((sigB w).take 4)
    simpa [P.sigLen] using this
  apply BitVec.eq_of_toNat_eq
  simp only [w8, li, NativeRustc.u32Of, List.take_take, Nat.min_self, BitVec.toNat_ofNat,
    UInt64.toNat_toBitVec, UInt32.toNat_toUInt64, UInt32.toNat_ofNat']
  omega

end

variable [ElfHost] {w : Inputs} {m₀ : MachineData}

/-- **The prologue and the two layers**: from the entry to `Parsed` at block 2. -/
theorem parse {sec k : Nat} (hp : PlacedIn code sec k)
    (hread : ElfSpec (label NativeRustcX64.Xmss.LayerRead.entryLabel) LayerReadPre LayerReadPost)
    (P : Pre w m₀) {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = ElfHost.addrOf sec (k + b2Offset) → Parsed w m₀ st'.data →
      Eventually (elfStep1 ElfHost.exe) R st') :
    Eventually (elfStep1 ElfHost.exe) R ⟨m₀, ElfHost.addrOf sec k⟩ := by
  let env := entryEnv m₀ (ElfHost.addrOf sec (k + b1Offset)).toBitVec
  have hwf : env.WFRo := entry_wf P
  obtain ⟨h0, h1, hsp, h15, hbp, h12, h13, hbx, hw⟩ := st0_facts
  refine call_step_elf_ro (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b0 hwf rfl
    (by rw [b0Offset, Nat.add_zero]) match_st0 fun st₁ hpc₁ hm₁ => ?_
  change Match env (after b0 st0) st₁.data at hm₁
  have C₁ := common_b0 P hm₁
  have hr0 : env.regions[0]? = some (ad m₀ fr, 3368) := rfl
  have hx : ∀ {r : Reg64} {o : Nat}, (after b0 st0).reg r = some (.ptr 0 o) →
      reg st₁.data r = ad m₀ (fr + o) := fun hr => (hm₁.regs _ _ hr).trans (ad_int m₀ _)
  have hrsp₁ : rspOf st₁.data = ad m₀ (fr + 16) := hx hsp
  have hcur₁ : BytesAt st₁.data.dmem (ad m₀ (fr + 136))
      (wordBytes (UInt64.ofBitVec (sigAt m₀ 4))) := by
    have hc := hm₁.bytesAt_write hr0 (by omega) st0_cursor
    have he : (Sym.ptr 2 4).eval env = sigAt m₀ 4 := by
      simp [Sym.eval, Env.base, env, sigAt]
    rw [ad_add] at hc
    change BytesAt _ _ (regBytes ((Sym.ptr 2 4).eval env)) at hc
    rw [he, regBytes_eq_wordBytes] at hc
    exact hc
  have hlen₁ : BytesAt st₁.data.dmem (ad m₀ (fr + 144)) (wordBytes (2400 : Nat).toUInt64) := by
    have hl := hm₁.bytesAt_write hr0 (by omega) st0_length
    rw [ad_add] at hl
    rw [← regBytes_eq_wordBytes]
    exact hl
  have hinput₁ := slice_input (hx h1) hcur₁
  have hremaining₁ := slice_length (hx h1) hlen₁ (by decide)
  have hpk₁ : BytesAt st₁.data.dmem (ad m₀ (fr + 40)) (pkB w) := by
    intro t ht
    rw [P.pkLen] at ht
    have hg := hm₁.get?_load hr0 (show 40 + t < 3368 by omega) (st0_pk t ht) (Nat.mod_lt _ (by omega))
      (le_refl 8)
    rw [ad_add, show fr + 40 + t = fr + (40 + t) by omega, ← ad_add, hg,
      show 8 * (t / 8) + t % 8 = t by omega]
    have := P.pk t (by rw [P.pkLen]; exact ht)
    simp only [Env.base, env, Env.ofMachine_regions, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Env.ofMachine_mem0]
    rw [this]
    rfl
  have hsig₁ := P.sig_at C₁.same
  have hpre₁ : LayerReadPre st₁.data :=
    layerReadPre P C₁ hrsp₁ (o := 908) (oc := 136) (c := 4)
      (hx h0) (hx h1) hinput₁ hremaining₁
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  refine call_then_elf hpc₁ hread hpre₁ fun st₂ hpc₂ hrsp₂ hpost₂ => ?_
  obtain ⟨hout₂, hcur₂, hlen₂, hsame₂, hs₂⟩ := hpost₂
  simp only [LayerReadPre.bytes, hinput₁, hremaining₁, hx h0, hx h1] at hout₂ hcur₂ hlen₂ hsame₂
  have hsb := bytesOf_slice hsig₁ (c := 4) (n := 1200) (by rw [P.sigLen]; omega)
  rw [hsb, takeLayer_slice] at hout₂
  change SameOutside _ _ (ReadR m₀ st₁.data 908 136) at hsame₂
  have C₂ := C₁.readR P hs₂ hrsp₁ (by decide) (by decide) hsame₂
  have hk₂ : ∀ {x : Nat} {bs : List UInt8}, BytesAt st₁.data.dmem (ad m₀ (fr + x)) bs →
      24 ≤ x → x + bs.length ≤ 908 → (x + bs.length ≤ 136 ∨ 152 ≤ x) →
      BytesAt st₂.data.dmem (ad m₀ (fr + x)) bs :=
    fun hb h24 hx1 hx2 => keep_readR P hrsp₁ (by decide) (by decide) hsame₂ hb (by omega)
      (by omega) (Or.inl hx1) hx2
  have hpk₂ := hk₂ hpk₁ (by omega) (by rw [P.pkLen]; omega) (by rw [P.pkLen]; omega)
  have hrsp₂' : rspOf st₂.data = ad m₀ (fr + 24) := by rw [hrsp₂, hrsp₁, ad_add]
  let env₃ := Env.ofMachine st₂.data (frameRs m₀) (fun _ => 0)
    (ElfHost.addrOf sec (k + b1Offset + b1.length)).toBitVec
  have hwf₃ : env₃.WF := frameG_wf P C₂.kept
  have hm₃ : Match env₃ st1 st₂.data := match_stG P C₂.same hrsp₂'
    ⟨(hs₂.1 .r15 rfl).trans ((hx h15).trans (eval_ptr0 _).symm), trivial⟩
  obtain ⟨g0, g1, gsp, gk, gw⟩ := st1_facts
  refine call_step_elf (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b1 hwf₃ rfl
    (hpc₂.trans rfl) hm₃ fun st₃ hpc₃ hm₃' => ?_
  change Match _ (after b1 st1) st₃.data at hm₃'
  have C₃ := Common.block P C₂ hwf₃ hm₃' gw
  have hy : ∀ {r : Reg64} {o : Nat}, (after b1 st1).reg r = some (.ptr 0 o) →
      reg st₃.data r = ad m₀ (fr + o) := fun hr => (hm₃'.regs _ _ hr).trans (eval_ptr0 _)
  have hrsp₃ : rspOf st₃.data = ad m₀ (fr + 16) := hy gsp
  have hk₃ : ∀ {x : Nat} {bs : List UInt8}, BytesAt st₂.data.dmem (ad m₀ (fr + x)) bs →
      24 ≤ x → x + bs.length ≤ 3368 → BytesAt st₃.data.dmem (ad m₀ (fr + x)) bs :=
    fun hb h24 hle => frame_keep P hwf₃ hm₃' gw hb h24 hle
  have hcur₂' : BytesAt st₂.data.dmem (ad m₀ (fr + 136))
      (wordBytes (UInt64.ofBitVec (sigAt m₀ 1204))) := by
    have e : sigAt m₀ 4 + 1200#64 = sigAt m₀ 1204 := by
      simp only [sigAt]
      rw [BitVec.add_assoc]
      rfl
    rwa [e] at hcur₂
  have hcur₃ := hk₃ (x := 136) hcur₂' (by omega) (by rw [NativeRustc.length_wordBytes]; omega)
  have hlen₃ := hk₃ (x := 144) (by simpa [ad_add] using hlen₂) (by omega)
    (by rw [NativeRustc.length_wordBytes]; omega)
  have hinput₃ := slice_input (oc := 136) (hy g1) hcur₃
  have hremaining₃ := slice_length (oc := 136) (n := 1200) (hy g1) hlen₃ (by decide)
  have hsig₃ := P.sig_at C₃.same
  have hpre₃ : LayerReadPre st₃.data :=
    layerReadPre P C₃ hrsp₃ (o := 2108) (oc := 136) (c := 1204)
      (hy g0) (hy g1) hinput₃ hremaining₃
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
  refine call_then_elf hpc₃ hread hpre₃ fun st₄ hpc₄ hrsp₄ hpost₄ => cont st₄ (hpc₄.trans rfl) ?_
  obtain ⟨hout₄, -, -, hsame₄, hs₄⟩ := hpost₄
  simp only [LayerReadPre.bytes, hinput₃, hy g0, hy g1] at hout₄ hsame₄
  have hsb₃ := bytesOf_slice hsig₃ (c := 1204) (n := 1200) (by rw [P.sigLen])
  rw [hsb₃, takeLayer_slice] at hout₄
  change SameOutside _ _ (ReadR m₀ st₃.data 2108 136) at hsame₄
  have C₄ := C₃.readR P hs₄ hrsp₃ (by decide) (by decide) hsame₄
  have hk₄ : ∀ {x : Nat} {bs : List UInt8}, BytesAt st₂.data.dmem (ad m₀ (fr + x)) bs →
      24 ≤ x → x + bs.length ≤ 2108 → (x + bs.length ≤ 136 ∨ 152 ≤ x) →
      BytesAt st₄.data.dmem (ad m₀ (fr + x)) bs :=
    fun hb h24 hx1 hx2 => keep_readR P hrsp₃ (by decide) (by decide) hsame₄
      (hk₃ hb h24 (by omega)) (by omega) (by omega) (Or.inl hx1) hx2
  have hreg : ∀ r ∈ [Reg64.rbp, .r12, .r13, .rbx], reg st₄.data r = reg st₂.data r := by
    intro r hr
    have hr' := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hcs : calleeSaved r = true := by rcases hr' with rfl | rfl | rfl | rfl <;> rfl
    exact (hs₄.1 r hcs).trans (hm₃'.regs _ _ (gk r hr))
  refine ⟨C₄, ?_, ?_, ?_, ?_, ?_,
    hk₄ hpk₂ (by omega) (by rw [P.pkLen]; omega) (by rw [P.pkLen]; omega),
    hk₄ hout₂ (by omega) (by rw [bottomL, length_memBytes (by rw [P.sigLen]; omega)])
      (by rw [bottomL, length_memBytes (by rw [P.sigLen]; omega)]; omega), hout₄⟩
  · rw [hrsp₄, hrsp₃, ad_add]
  · exact (hreg .rbp (by simp)).trans ((hs₂.1 .rbp rfl).trans (hx hbp))
  · exact (hreg .r12 (by simp)).trans ((hs₂.1 .r12 rfl).trans (hx h12))
  · exact (hreg .r13 (by simp)).trans ((hs₂.1 .r13 rfl).trans
      ((hm₁.regs _ _ h13).trans (load_li P)))
  · exact (hreg .rbx (by simp)).trans ((hs₂.1 .rbx rfl).trans (hm₁.regs _ _ hbx))

end

end NativeRustcX64.Xmss.XmssVerify
