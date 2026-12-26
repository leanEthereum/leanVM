module

public import ProverAsm.Commit.X64.Finish.FinLoop
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Finish.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish

/-!
# `MerkleBuilder::finish`: the flags' loop head

At `h` (`fh_step`): a flag left, to `l`; every flag read, the nodes' `Vec` shrunk to its length:
its buffer kept when its capacity is its length (the result written and the tail call,
`fh_tail`), else `realloc` through the GOT, to `rv`. (A length of zero, the path that frees the
buffer, cannot be: the tree has a node.)
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderFinish
open ProverAsm.Bus.X64.Coarsen (load_usize df_leaf usize_leaf eq64 add64 and64)

set_option Elab.async false

@[expose] public section

sym_walk wfH := run code (jumpTable code) cuts fH.i fH.S

/-- The edge from `h` to `l`: the flag at RAX + RDX. -/
def σfL : List (Nat × Sym) := [(22, .bin .add .W64 (.var 19) (.var 21))]

/-- The edge from `h` to `rv` through `realloc`: the builder's words. -/
def σfR : List (Nat × Sym) :=
  [(24, .load 2 240 8), (25, .bin .shl .W64 (.load 2 240 8) (.lit 5)), (26, .load 2 232 8),
    (27, .load 2 320 8), (28, .load 2 256 8)]

theorem ult_or_eq {x y : BitVec 64} :
    (CmpOp.apply .ult .W64 x y || CmpOp.apply .eq .W64 x y) = decide (x.toNat ≤ y.toNat) := by
  have he : (x == y) = decide (x.toNat = y.toNat) := by
    by_cases he : x = y
    · simp [he]
    · simp [he, show x.toNat ≠ y.toNat from fun h => he (BitVec.eq_of_toNat_eq h)]
  rw [ProverAsm.Bus.X64.Coarsen.ult64, eq64, he]
  by_cases h1 : x.toNat < y.toNat <;> by_cases h2 : x.toNat = y.toNat <;> simp [h1, h2] <;> omega

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}

/-- The builder's words at `h`. -/
theorem h_words (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S) {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtR k m0 64 σ0 S (Xf st np) fH
      (PFh rt σ0 st np fp m0) g s) :
    ∃ cap, (fH.envAt k g s.data).load 2 224 8 = BitVec.ofNat 64 cap ∧ lenOf st ≤ cap ∧
      (fH.envAt k g s.data).load 2 232 8 = BitVec.ofNat 64 np.toNat ∧
      (fH.envAt k g s.data).load 2 240 8 = BitVec.ofNat 64 (lenOf st) ∧
      (fH.envAt k g s.data).load 2 256 8 = BitVec.ofNat 64 st.numLeaves ∧
      (fH.envAt k g s.data).load 2 320 8 = BitVec.ofNat 64 st.cut ∧
      np ≠ 0 ∧ np.toNat % 8 = 0 ∧ lenOf st < 2 ^ 63 ∧ NoWrap np (32 * lenOf st) ∧
      st.numLeaves < 2 ^ 64 ∧ st.cut < 2 ^ 64 := by
  obtain ⟨-, -, -, -, ⟨cap, c0, c8, c16, hle, hcap, hp0, hp8⟩, -, h256, -, -, h320, hnw, -⟩ := fpre_b h
  rw [off_off] at c8 c16
  rw [show off (reg m0 .rsi) 224 = off (reg m0 .rsi) (224 + 0) from rfl] at c0
  refine ⟨cap, fload_p h hS hA (by decide) rfl (by decide) c0, hle,
    fload_p h hS hA (by decide) rfl (by decide) c8, fload_p h hS hA (by decide) rfl (by decide) c16,
    fload_p h hS hA (by decide) rfl (by decide) h256, fload_p h hS hA (by decide) rfl (by decide) h320,
    hp0, hp8, Nat.lt_of_le_of_lt hle hcap, hnw, h256.1, h320.1⟩

/-- The regions of `h`. -/
theorem h_regOk (h : FinishPre rt S lanes σ0 st np up ups fp m0) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtR k m0 64 σ0 S (Xf st np) fH (PFh rt σ0 st np fp m0) g s)
    {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (fH.envAt k g d).regions[r]? = some (b, n)) :
    RegOk σ0 S m0 (Xf st np) 64 b n :=
  fregion_h h hA rfl rfl (regions_lt (B := fH.toCut) hb) hb

/-- Every flag set: the model's `finish` gives a tree, for a batch width between `1` and `512`. -/
theorem flags_done (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    {g : Nat → BitVec 64} {d : MachineData}
    (hP : PFh rt σ0 st np fp m0 g d) (he : g 20 = g 21) : ∃ t, st.finish = some t := by
  obtain ⟨-, -, -, hfp, -, hset⟩ := hP
  have := fpre_flags h hl0 hl (g 19) (g 20).toNat hfp fun i hi => by rw [he] at hi; exact hset i hi
  exact Option.isSome_iff_exists.mp this

/-- The bytes of the tree's nodes, in the nodes' buffer at a state of `h`'s leaves. -/
theorem np_bytes (h : FinishPre rt S lanes σ0 st np up ups fp m0) {d : MachineData}
    (hsame : NpSame st np m0 d) {t : CutTree} (hf : st.finish = some t) :
    BytesAt d.dmem np ((levelsOf t (Nat.log2 t.numLeaves + 1 - t.cut)).flatMap digestBytes) := by
  obtain ⟨hl, hb⟩ := nodes_at (fpre_b h) hf
  intro i hi
  have hi' : i < 32 * lenOf st := by
    have := hi; rw [length_flatMap_digest, hl] at this; exact this
  rw [hsame i hi']
  exact hb i hi

/-- The nodes' buffer is live at the entry. -/
theorem np_live (h : FinishPre rt S lanes σ0 st np up ups fp m0) : (np, 32 * lenOf st) ∈ σ0.live :=
  fpre_live h _ (by simp [builderRegions]) (by have := (lenOf_pos (fpre_b h)).1; simp only; omega)

omit [Host] in
/-- A byte of the `n` bytes from `b`, apart from the `n'` bytes from `b'`, is apart from them. -/
theorem apart_byte {b b' : BitVec 64} {n n' : Nat} (hnw : NoWrap b n) (hap : Apart b n b' n') {i : Nat}
    (hi : i < n) : Apart (b + BitVec.ofNat 64 i) 1 b' n' := by
  unfold NoWrap at hnw; unfold Apart at hap ⊢
  rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- **The flag `i`, new at `l`** (region 4). -/
theorem fresh_flag (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S) {f : BitVec 64}
    {nf : Nat} (hfp : fp = some (f, nf)) {g' : Nat → BitVec 64}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 64) (h5 : g' 5 = reg m0 .rdi) (h4 : g' 4 = reg m0 .rsi)
    {i : Nat} (hi : i < nf) (h22 : g' 22 = f + BitVec.ofNat 64 i) {d : MachineData}
    (hk : KeptRel (RelF σ0 (Xf st np)) m0.dmem d.dmem) : Fresh2 m0 d (OutF σ0 S 64 m0 (Xf st np)) fL g' 4 := by
  have hrt := fpre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hmapf := (bAt_some (hfp ▸ fpre_b h)).2.2.2
  have hmine := f_mine h hfp hmapf hi
  have hmem : (f, nf) ∈ fRs m0 st np up ups fp := by subst hfp; simp [builderRegions]
  obtain ⟨⟨hnwf, hapf⟩, -⟩ := fRs_off h hmem
  have hq := (fRs_pw h).1 (f, nf) (by subst hfp; simp [builderRegions])
  have hp := (fRs_pw h).2.1 (f, nf) (by subst hfp; simp)
  intro r hr b n hb
  have hr4 : r = 4 := by
    have := regions_lt (B := fL.toCut) hb
    have : fL.rs.length = 5 := rfl
    omega
  subst hr4
  have hb' : (some (g' 22, 1) : Option (BitVec 64 × Nat)) = some (b, n) := hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [h22]
  have hnw1 : NoWrap (f + BitVec.ofNat 64 i) 1 := NoWrap.shift hnwf (by omega) (by omega)
  refine ⟨fun j hj => by
      obtain rfl : j = 0 := by omega
      simpa using hk.getRt (p := f + BitVec.ofNat 64 i) hmine.not_relF (by simpa using hmine.1), hnw1,
    fun r2 b2 n2 hne hb2 hro => ?_, fun _ j hj => by
      rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hmine.not_out hrt, fun h => by simp [fL] at h⟩
  match r2, hb2 with
  | 0, hb2 =>
    have : (some (g' 17, 72) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [h17]
    have := apart_byte hnwf hapf hi
    dsimp only at this
    unfold Apart at this ⊢
    rw [toNat_sub_ofNat hS0] at this
    rw [toNat_sub_ofNat (by omega)]
    omega
  | 1, hb2 =>
    have : (some (g' 5, 40) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [h5]; exact apart_byte hnwf (apart_symm hq) hi
  | 2, hb2 =>
    have : (some (g' 4, 328) : Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [h4]; exact apart_byte hnwf (apart_symm hp) hi
  | 3, _ => exact absurd hro (by simp [fL])
  | 4, _ => exact absurd rfl hne
  | r2 + 5, hb2 => simp [Cut.regions_get, fL, rsH] at hb2

/-- **At `h`**: a flag left, to `l`; every flag set, the tail call with the buffer kept, or
`realloc`, to `rv`. -/
theorem fh_step (hp : Placed code k) (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hl0 : 0 < lanes)
    (hl : lanes ≤ 512) {Sr : Nat}
    (hreal : ReallocSpec rt Sr) (hSr : Sr + 64 ≤ S) (hdrop : DropSpec rt S) {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtR k m0 64 σ0 S (Xf st np) fH (PFh rt σ0 st np fp m0) g s) :
    Eventually (step1 Host.exe) (fun s' => FDone rt S σ0 st np up ups fp m0 s' ∨
      (∃ g', AtR k m0 64 σ0 S (Xf st np) fRv (PFrv rt σ0 st np fp m0) g' s') ∨
      (∃ g', AtR k m0 64 σ0 S (Xf st np) fL (PFl rt σ0 st np fp m0) g' s' ∧ g' 20 = g 20 ∧
        g' 21 = g 21)) s := by
  have hS : 64 ≤ S := by omega
  have hrt := fpre_rt h
  have hX : ∀ a, Xf st np a → ¬scratchRet m0 S a := fun a => xf_off h
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (fH.envAt k g s.data).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xf st np) 64 b sz :=
    fun r b sz hb => h_regOk h hA hb
  have hP := hA.p
  obtain ⟨hdf, hσ, hsame, hfp, hle, hset⟩ := id hP
  obtain ⟨cap, l224, hcap, l232, l240, l256, l320, hp0, hp8, hlen63, hnw, hN64, hc64⟩ := h_words h hS hA
  have hlen := lenOf_pos (fpre_b h)
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hb1 : (fH.envAt k g s.data).regions[1]? = some (reg m0 .rdi, 40) := by
    show some (g 5, 40) = _; rw [h5]
  have hb2 : (fH.envAt k g s.data).regions[2]? = some (reg m0 .rsi, 328) := by
    show some (g 4, 328) = _; rw [h4]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wfH ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun s' ⟨hm, hc, hpc⟩ => ?_, fun s' ⟨hm, hc, hpc⟩ => ?_, fun s1 ⟨hm, hc, hpc⟩ => ?_,
    fun s' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- every flag set, the capacity the length: the tail call
    have he : g 20 = g 21 := by
      have := hc.2.1; simp only [SBool.eval, Sym.eval, eq64, beq_iff_eq] at this; exact this
    obtain ⟨t, hft⟩ := flags_done h hl0 hl hP he
    obtain ⟨f, nf, hfpf⟩ : ∃ f nf, fp = some (f, nf) := ⟨_, _, hfp⟩
    obtain ⟨e1, e2, e3, e4⟩ := At2.tail_rt hA hm (lim := [(0, 8, 16), (1, 0, 40)]) (by decide +kernel)
    have hso := fso_tail h hS hA rfl rfl (by decide) e4
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := [(0, 8, 16), (1, 0, 40)]) (by decide +kernel)
      (by decide +kernel) (got_not_res h hS hA rfl rfl (by decide)) hσ
    have u0 := usize_leaf (off := 0) (v := .load 2 240 8) hm hb1 (by decide) (by decide +kernel)
    have u8 := usize_leaf (off := 8) (v := .load 2 232 8) hm hb1 (by decide) (by decide +kernel)
    have u16 := usize_leaf (off := 16) (v := .load 2 240 8) hm hb1 (by decide) (by decide +kernel)
    have u24 := usize_leaf (off := 24) (v := .load 2 320 8) hm hb1 (by decide) (by decide +kernel)
    have u32 := usize_leaf (off := 32) (v := .load 2 256 8) hm hb1 (by decide) (by decide +kernel)
    simp only [Sym.eval, l240, l232, l320, l256, BitVec.toNat_ofNat] at u0 u8 u16 u24 u32
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at u0
    have hrdi : reg s'.data .rdi = off (reg m0 .rsi) 272 := by
      rw [show reg s'.data .rdi = _ from hm.regs .rdi (.ptr 2 272) rfl]
      show (fH.envAt k g s.data).base 2 + BitVec.ofInt 64 272 = _
      rw [Env.base_eq hb2]; rfl
    refine Eventually.mono (ftail_done h hdrop hpc e1 e2 e3 ((df_leaf hm).trans hdf) hso hσ' ⟨rfl, rfl⟩
      (fun b hb _ => hb) (np_live h) (fun b hb => .inl hb) hrdi hfpf hft ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ hnw hp0
      hp8 (fun i hi => hX _ (xf_mem hi (nb_lt h))) (fun i hi => .inr (.inr (xf_mem hi (nb_lt h))))
      (fun x hx _ => (dblk h hfpf hx).2.2.1))
      fun _ h => .inl h
    · rwa [Nat.mod_eq_of_lt (by omega)] at u0
    · rwa [Nat.mod_eq_of_lt np.isLt] at u8
    · rwa [Nat.mod_eq_of_lt (by omega)] at u16
    · rwa [Nat.mod_eq_of_lt hc64] at u24
    · rwa [Nat.mod_eq_of_lt hN64] at u32
    · intro i hi
      have hb := np_bytes h hsame hft i hi
      have hi' : i < 32 * lenOf st := by
        have := hi; rw [length_flatMap_digest, (nodes_at (fpre_b h) hft).1] at this; exact this
      rw [np_leaf h hS hA rfl rfl hm (lim := [(0, 8, 16), (1, 0, 40)]) (by decide +kernel) (by decide) hi']
      exact hb
  · -- a length of zero: not this one
    have := hc.1
    simp only [SBool.eval, Sym.eval, l240, and64, eq64, beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · -- `realloc`
    have he : g 20 = g 21 := by
      have := hc.2.2.1; simp only [SBool.eval, Sym.eval, eq64, beq_iff_eq] at this; exact this
    have hfin : st.finish.isSome := by
      obtain ⟨t, ht⟩ := flags_done h hl0 hl hP he; rw [ht]; rfl
    have hk1 : Kept s.data.dmem s1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (RelF σ0 (Xf st np)) m0.dmem s1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 64 := by
      rw [show rspOf s1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (fH.envAt k g s.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := fH.envAt k g s.data) (b := g 17) (n := 72) rfl, base17 hA]
      exact BitVec.add_zero _
    have hrdi : reg s1.data .rdi = np := by
      rw [show reg s1.data .rdi = _ from hm.regs .rdi (.load 2 232 8) rfl]
      show (fH.envAt k g s.data).load 2 232 8 = np
      rw [l232, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hnb := nb_lt h
    have hrsi : (reg s1.data .rsi).toNat = 32 * lenOf st := by
      rw [show reg s1.data .rsi = _ from hm.regs .rsi (.bin .shl .W64 (.load 2 240 8) (.lit 5)) rfl]
      show (BinOp.apply .shl .W64 ((fH.envAt k g s.data).load 2 240 8) (BitVec.ofNat 64 5)).toNat = _
      have hshl : ∀ x : BitVec 64, BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = x <<< 5 := by
        intro x; simp [BinOp.apply, low, ext, shiftCount, shiftMask]
      rw [l240, hshl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show lenOf st < 2 ^ 64 by omega), show (2 : Nat) ^ 5 = 32 from rfl]
      omega
    have hσ1 := rtIn_leaf hrt hS hX hA hreg hm (lim := [(0, 0, 16)]) (by decide +kernel) (by decide +kernel)
      (got_not_frame hrt hS hA rfl (by decide)) hσ
    have hPc := callee_rtPre_rt hrt hX hSr hrsp hk0 hσ1
    have hmapnp : Mapped s1.data.dmem np (32 * lenOf st) := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hm', -⟩ := fpre_b h
      intro i hi
      rw [np_leaf h hS hA rfl rfl hm (lim := [(0, 0, 16)]) (by decide +kernel) (by decide)
        (by omega), hsame i (by omega)]
      exact hm' i hi
    have hXf : ∀ a, InRange np (32 * lenOf st) a → Xf st np a := fun _ h => h
    refine Eventually.mono (At2.call hA hm hpc (hreal σ0 (32 * lenOf st))
      ⟨hPc, hrdi ▸ np_live h, hrdi ▸ hmapnp, hrdi ▸ hnw,
        by rw [hrdi]; exact fun i hi hs => hX _ (xf_mem hi hnb) (callee_stack hrt hSr hrsp hs).1,
        by rw [hrsi]; omega, (df_leaf hm).trans hdf⟩ rfl
      (σ := σfR) (res := [(.rax, 23)]) (resM := []) (p := 3) (lim := [(0, 0, 16)]) (clim := [])
      (cp := []) (B := fRv)
      (Rc := fun a => σ0.own a ∨ scratch s1.data Sr a ∨ InRange np (32 * lenOf st) a ∨
        (s1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun s2 h => .inr (.inl ⟨_, h⟩)
    intro s2 ⟨⟨σ1, hal⟩, hdf2⟩
    simp only [hrdi, hrsi] at hal
    have hpost : RtPostFree rt Sr σ0 σ1 (InRange np (32 * lenOf st)) s1.data s2.data := by
      rcases hal with ⟨-, hp1, -⟩ | ⟨-, hp1, -⟩
      · exact (hp1.mono_rt fun _ h => h.elim).toFree
      · exact hp1
    refine ⟨CallEff.of_rt_free hpost hk0 (fun a h => .inl (.inl h)) (fun a h => relF_out h)
        (fun a h => .inl (callee_out (X := Xf st np) hrt hSr hrsp h).1)
        (fun a h => .inl (.inr (hXf a h)))
        (fun r b sz hr i hi => hk1 _ (hA.wf.mapped r b sz hr i hi))
        (fun r b sz hr i hi => (hreg r b sz hr).call_apart hrt hSr hX hσ hrsp hXf hi),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 23)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    have hg : ∀ q, q ≠ 23 → gC σfR [(.rax, 23)] [] (fH.envAt k g s.data) s2.data q =
        (sv σfR q).eval (fH.envAt k g s.data) := fun q hq => by
      unfold gC
      rw [List.find?_eq_none.mpr (by
        intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        simp only [beq_iff_eq]
        exact fun h => hq h.symm)]
      rfl
    have e24 : gC σfR [(.rax, 23)] [] (fH.envAt k g s.data) s2.data 24 = BitVec.ofNat 64 (lenOf st) :=
      (hg 24 (by decide)).trans l240
    have e26 : gC σfR [(.rax, 23)] [] (fH.envAt k g s.data) s2.data 26 = np :=
      (hg 26 (by decide)).trans (by rw [show (sv σfR 26).eval _ = _ from l232, BitVec.ofNat_toNat,
        BitVec.setWidth_eq])
    have e27 : gC σfR [(.rax, 23)] [] (fH.envAt k g s.data) s2.data 27 = BitVec.ofNat 64 st.cut :=
      (hg 27 (by decide)).trans l320
    have e28 : gC σfR [(.rax, 23)] [] (fH.envAt k g s.data) s2.data 28 = BitVec.ofNat 64 st.numLeaves :=
      (hg 28 (by decide)).trans l256
    have e23 : gC σfR [(.rax, 23)] [] (fH.envAt k g s.data) s2.data 23 = reg s2.data .rax := rfl
    unfold PFrv
    refine ⟨hdf2, by rw [e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], e26,
      by rw [e27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64],
      by rw [e28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN64], hfin, ⟨_, _, hfp⟩, σ1,
      ⟨hpost.inv, hpost.apart, hpost.got, fun a ha => ?_⟩, hpost.2.2.2.2.2.2, ?_⟩
    · rcases hpost.owns a ha with h | h | h
      · exact .inl h
      · exact (hk0.isNoneRt h).elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h)
      · exact .inr (.inr h)
    · rw [e23]
      rcases hal with ⟨h0, -, hl⟩ | ⟨h0, -, hH, hal16, hby, hl⟩
      · exact .inl ⟨h0, hl⟩
      · refine .inr ⟨h0, hl, ?_, hH.2.1, hal16 4 (by decide) (by omega), fun i hi => ?_⟩
        · rw [Nat.min_self] at hby
          intro i hi
          have hi1 : i < 32 * lenOf st := by simpa [NativeRustcX64.bytesOf] using hi
          rw [hby i (by simpa [NativeRustcX64.bytesOf] using hi1)]
          simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
          rw [np_leaf h hS hA rfl rfl hm (lim := [(0, 0, 16)]) (by decide +kernel) (by decide) hi1,
            hsame i hi1]
        · rcases (hH.2.2 i hi).1 with h | h | h
          · exact .inl h
          · exact (hk0.isNoneRt h).elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h)
          · exact .inr (.inr h)
  · -- a flag left
    have hne : g 20 ≠ g 21 := by
      have := hc.1; simp only [SBool.eval, Sym.eval, eq64, beq_eq_false_iff_ne] at this; exact this
    have hlt : (g 21).toNat < (g 20).toNat := by
      have : (g 21).toNat ≠ (g 20).toNat := fun he => hne (BitVec.eq_of_toNat_eq he).symm
      omega
    have hk : KeptRel (RelF σ0 (Xf st np)) m0.dmem s'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e22 : gOf σfL (fH.envAt k g s.data) 22 = g 19 + BitVec.ofNat 64 (g 21).toNat := by
      show BinOp.apply .add .W64 (g 19) (g 21) = _
      rw [add64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) (by decide +kernel) (by decide) (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    refine .done _ (.inr (.inr ⟨_, hA.next (B := fL) hm hpc (σ := σfL) (p := 4) (lim := [])
      (by decide +kernel)
      (fresh_flag h hS hfp (gOf_low rfl |>.trans (base17 hA)) (gOf_low rfl |>.trans h5)
        (gOf_low rfl |>.trans h4) hlt e22 hk)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(df_leaf hm).trans hdf, hσ', fun i hi => (np_leaf h hS hA rfl rfl hm (lim := []) (by decide +kernel)
          (by decide) hi).trans (hsame i hi), hfp, hle, hset⟩, hlt, ?_⟩, rfl, rfl⟩))
    · simp only [fL, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (gOf σfL (fH.envAt k g s.data) 19) (gOf σfL (fH.envAt k g s.data) 21) =
        (fL.envAt k (gOf σfL (fH.envAt k g s.data)) s'.data).base 4 + BitVec.ofInt 64 0
      rw [Env.base_eq (env := fL.envAt k (gOf σfL (fH.envAt k g s.data)) s'.data)
        (b := gOf σfL (fH.envAt k g s.data) 22) (n := 1) rfl]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show gOf σfL (fH.envAt k g s.data) 22 = gOf σfL (fH.envAt k g s.data) 19 + gOf σfL (fH.envAt k g s.data) 21
      rw [e22, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

end

end

end ProverAsm.Commit.X64.Finish

