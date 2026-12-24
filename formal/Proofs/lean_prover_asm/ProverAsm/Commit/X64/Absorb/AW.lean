module

public import ProverAsm.Commit.X64.Absorb.AM

/-!
# `MerkleBuilder::absorb`: after a level, after a chunk's tops

From `cK`, after a level of chunk `k`'s climb: the next level, or the tops into the tree (`cK_next`). From
`cM`, after chunk `k`'s tops: a whole chunk left goes to the loop's head with chunk `k + 1`, else the cut tree
calls `complete(cut, first >> cut, n >> cut)` on its tops, each return in `complete`'s contract at `cC`
(`cM_next`, `IntoComplete`). The model's
`absorb` of a cut block is that `complete` of the builder after its chunks (`cut_complete`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

@[expose] public section

/-- A cut block's first leaf and size from the cut: `2^(b - cut)` nodes from `(first >> b) 2^(b - cut)`. -/
theorem block_shift {st : Builder} {first : Nat} {g : Nat → BitVec 64} (hbl : Block st first g) {b : Nat}
    (hb : (g 25).toNat = b) (hcb : st.cut ≤ b) (hfirst : first = (first >>> b) * 2 ^ b) :
    first >>> st.cut = (first >>> b) * 2 ^ (b - st.cut) ∧ (g 20).toNat >>> st.cut = 2 ^ (b - st.cut) := by
  refine ⟨?_, by rw [hbl.1, hb, Nat.shiftRight_eq_div_pow, Nat.pow_div hcb (by decide)]⟩
  conv => lhs; rw [hfirst]
  rw [Nat.shiftRight_eq_div_pow (first >>> b * 2 ^ b), two_pow_mul_div hcb]

/-- The bytes left after chunk `k` of `m` chunks of `x` bytes: below a chunk's exactly after the last. -/
theorem chunks_left {m k x : Nat} (hx : 0 < x) (hk : k + 1 ≤ m) :
    m * x - (k + 1) * x < x ↔ k + 1 = m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = k + 1 + r := ⟨m - (k + 1), by omega⟩
  rw [Nat.add_mul, Nat.add_sub_cancel_left]
  rcases r with _ | r
  · simp [hx]
  · have : x ≤ (r + 1) * x := Nat.le_mul_of_pos_left x (Nat.succ_pos r)
    constructor <;> intro h <;> omega

/-- **The last chunk**: after chunk `k`, its bytes left `8 |xs| - (k + 1) C` below a chunk's `C` exactly when
`k + 1` is the block's `n / c` chunks. -/
theorem last_chunk {st : Builder} {xs : List K} {g : Nat → BitVec 64} (hsh : Shape st xs g) (hc0 : st.cut ≠ 0)
    (hrb : 0 < st.leaves.rowBytes) (h31 : (g 31).toNat = st.leaves.rowBytes * (g 23).toNat) {kc : Nat}
    (hkn : kc + 1 ≤ (g 20).toNat / (g 23).toNat)
    (h45 : (g 45).toNat = 8 * xs.length - (kc + 1) * (g 31).toNat) :
    (g 45).toNat < (g 31).toNat ↔ kc + 1 = (g 20).toNat / (g 23).toNat := by
  obtain ⟨-, -, -, h23, hmul, hcs⟩ := hsh
  obtain ⟨hpos, hdvd⟩ := hcs hc0
  have hn : 0 < (g 20).toNat := by
    rw [Nat.shiftRight_eq_div_pow] at hpos
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_div] at hpos; omega
  have hc : 0 < (g 23).toNat := by rw [h23]; omega
  have h8 : 8 * xs.length = (g 20).toNat / (g 23).toNat * (g 31).toNat := by
    rw [← hmul, h31]
    conv => lhs; rw [← Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)]
    rw [Nat.mul_assoc, Nat.mul_comm (g 23).toNat]
  rw [h45, h8]
  exact chunks_left (by rw [h31]; exact Nat.mul_pos hrb hc) hkn

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **A cut block's `absorb`**: the model's `absorb` is `complete(cut, first >> cut, n >> cut)` of the builder
after the block's `n / c` chunks (`hashedSt`), which keeps every written node and is safe (`HashedOk`). -/
theorem cut_complete (hC : HashedOk st first xs) {g : Nat → BitVec 64} (hsh : Shape st xs g) (hc0 : st.cut ≠ 0) :
    absorbSt st first xs = Builder.complete keccakF1600 64
        (cutSt st first xs (g 23).toNat ((g 20).toNat / (g 23).toNat)) st.cut (first >>> st.cut)
        ((g 20).toNat >>> st.cut) ∧
      Grows (cutSt st first xs (g 23).toNat ((g 20).toNat / (g 23).toNat))
        (Builder.complete keccakF1600 64 (cutSt st first xs (g 23).toNat ((g 20).toNat / (g 23).toNat)) st.cut
          (first >>> st.cut) ((g 20).toNat >>> st.cut)) ∧
      CompleteOk keccakF1600 64 (cutSt st first xs (g 23).toNat ((g 20).toNat / (g 23).toNat)) st.cut
        (first >>> st.cut) ((g 20).toNat >>> st.cut) := by
  obtain ⟨-, -, -, h23, -, -⟩ := id hsh
  have e : hashedSt st first xs = cutSt st first xs (g 23).toNat ((g 20).toNat / (g 23).toNat) := by
    unfold hashedSt
    rw [ite_eq_right hc0, rows_length hsh, show min (g 20).toNat scratchLeaves = (g 23).toNat by rw [h23]]
  obtain ⟨hg, hok⟩ := hC
  rw [e, rows_length hsh] at hg hok
  exact ⟨(absorb_hashed st first xs).trans (by rw [e, rows_length hsh]), hg, hok⟩

/-- **The tops' `complete`'s arguments**: `n >> cut` a power of two, `first >> cut` a multiple of it, both
inside level `cut`. -/
theorem cut_args (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {g : Nat → BitVec 64}
    (hsh : Shape st xs g) (hbl : Block st first g) :
    (∃ e, (g 20).toNat >>> st.cut = 2 ^ e) ∧ (first >>> st.cut) % ((g 20).toNat >>> st.cut) = 0 ∧
      first >>> st.cut + (g 20).toNat >>> st.cut ≤ st.numLeaves >>> st.cut := by
  obtain ⟨-, ⟨K, hK, -⟩, -⟩ := apre_b h
  have hcb := cut_le_block hsh hbl
  generalize hb : (g 25).toNat = b at hcb
  obtain ⟨hbK, hfirst, hgK⟩ := block_facts hbl hK hb
  obtain ⟨e2, e3⟩ := block_shift hbl hb hcb hfirst
  have e4 : st.numLeaves >>> st.cut = 2 ^ (K - b) * 2 ^ (b - st.cut) := by
    rw [hK, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide), ← Nat.pow_add]; congr 1; omega
  rw [e2, e3, e4]
  refine ⟨⟨_, rfl⟩, Nat.mul_mod_left _ _, ?_⟩
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hgK

end

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **After a level of chunk `k`'s climb**: from `cK`, the next level below the cut, or the tops into the
tree; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cK_nextR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sm : Nat} (hSm : Sm + fsz ≤ S) (hmc : MemcpyR σ0 S m0 st np first xs tr Sm) {kc t : Nat} {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cK
      (PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g s0) :
    Eventually tr (fun s => (∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cI
      (PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc (t + 1)) g' s) ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cM
        (PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g' s) s0 :=
  At2.walkR hlift hp hA (cut_in h hS hA rfl rfl rfl) (cuts := cuts) (jt := jumpTable code) wK ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => Eventually.monoR (cI_next h hS hA hm hc.1 hpc) fun _ h => .inl h,
      fun _ ⟨hm, hc, hpc⟩ => Eventually.monoR (cM_topsR h hS hSm hmc hA hm hc.1 hpc) fun _ h => .inr h, trivial⟩

/-- **After a level of chunk `k`'s climb** (`cK_nextR`). -/
theorem cK_next (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sm : Nat} (hSm : Sm + fsz ≤ S) (hmc : MemcpySpec Sm) {kc t : Nat} {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cK
      (PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g s0) :
    Eventually (step1 Host.exe) (fun s => (∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cI
      (PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc (t + 1)) g' s) ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cM
        (PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g' s) s0 :=
  cK_nextR lift_step1 hp h hS hSm hmc.toR hA

/-- **After chunk `k`'s tops**: from `cM`, the next chunk's head, or the cut tree's call of `complete`, at its
entry with every return in its contract at `cC`, or a stop; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cM_nextR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    {kc : Nat} {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cM
      (PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g s0) :
    Eventually tr (fun s => AtStop s ∨ (∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs (kc + 1)) g' s) ∨
      IntoComplete Sc lanes (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hPB, ⟨h46, h47, h45⟩, hkn⟩ := id hA.p
  obtain ⟨hd, h24f, hdf, hsh, hbl, ⟨hc0, -, -, h31, h36, -⟩, hon, hkx, hB⟩ := id hPB
  have hlast := last_chunk hsh hc0 (apre_leaf h).1 h31 hkn h45
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cM.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cM.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cM = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wM ⟨rfl, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last chunk: the cut tree's `complete(cut, first >> cut, n >> cut)`
    have hcond := hc.1
    simp only [SBool.eval, Sym.eval] at hcond
    change ((!CmpOp.apply .ult .W64 (g 31) (g 45)) && !CmpOp.apply .eq .W64 (g 31) (g 45)) = true at hcond
    rw [chunkTest_apply, decide_eq_true_iff] at hcond
    rw [hlast.mp hcond] at hkx hB
    obtain ⟨hst, hgrow, hok⟩ := cut_complete hC hsh hc0
    obtain ⟨hpow', hal', hfn'⟩ := cut_args h hsh hbl
    generalize cutSt st first xs (g 23).toNat ((g 20).toNat / (g 23).toNat) = stF at hkx hB hst hgrow hok
    have hfs := Builder.absorb_fields (π := keccakF1600) st first (rowsOf st.leaves.rowBytes xs)
    have hFN : (absorbSt st first xs).numLeaves = st.numLeaves := hfs.1
    have hFc : (absorbSt st first xs).cut = st.cut := hfs.2.2.1
    rw [hst] at hFN hFc
    have hcN : stF.numLeaves = st.numLeaves := by rw [← hFN]; simp
    have hcc : stF.cut = st.cut := by rw [← hFc]; simp
    obtain ⟨σ, fl, hσ, -, hol0, -, -, hnone, hsome, -⟩ := id hon
    have hpos : 0 < fl.2 := flags_pos h hbl h24f (fun h0 => (hnone h0).1) hsome
    have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eCM_ww
    have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem s1.data.dmem := hA.kept.trans hk1
    have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
        s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno =>
      (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb => hno (once_of_lt hnwP hb))
    have hol1 : OnceLockAt s1.data.dmem (off (reg m0 .rdi) 288) (some fl) :=
      onceLockAt_of_agree hol0 (fun i hi => hleafS _ (once_off h i hi)) hk1
    have hB1 : BuilderAt s1.data.dmem (reg m0 .rdi) lanes stF np up ups (some fl) :=
      builderAt_of_same h hcN hcc (hB fl hol0) hol0 hleafS hk1
    -- the call's arguments
    obtain ⟨-, -, -, -, -, -, -, -, -, u320, -⟩ := apre_b h
    have hcut8 : st.cut ≤ 8 := (apre_flags h).1
    have l320 : (cM.envAt k g s0.data).load 1 320 8 = BitVec.ofNat 64 st.cut :=
      load_mineB hrt hS hA hDB hb1 hnwP (o := 320) (by omega) (.inr (by omega)) u320 (p_mine8 h (by omega))
    have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
      rw [show rspOf s1.data = _ from hm.regs .rsp _ wM_call_regs.2.2.2.2]
      exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
    have hrdi : reg s1.data .rdi = reg m0 .rdi := by
      rw [show reg s1.data .rdi = _ from hm.regs .rdi _ wM_call_regs.1]
      exact (eval_ptr hb1 0).trans (BitVec.add_zero _)
    have hrsi : (reg s1.data .rsi).toNat = st.cut := by
      rw [show reg s1.data .rsi = _ from hm.regs .rsi _ wM_call_regs.2.1]
      show ((cM.envAt k g s0.data).load 1 320 8).toNat = _
      rw [l320, BitVec.toNat_ofNat]; omega
    have hrdx : (reg s1.data .rdx).toNat = first >>> st.cut := by
      rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wM_call_regs.2.2.1]
      show (BinOp.apply .shr .W64 (g 4) (BinOp.apply .and .W32
        (UnOp.apply .trunc .W32 ((cM.envAt k g s0.data).load 1 320 8)) (BitVec.ofNat 64 63))).toNat = _
      rw [l320, shr_toNat _ _ (by rw [and63_apply hcut8]; omega), and63_apply hcut8,
        show g 4 = reg m0 .rsi from hA.fixed.regs .rsi, apre_first h]
    have hrcx : (reg s1.data .rcx).toNat = (g 20).toNat >>> st.cut := by
      rw [show reg s1.data .rcx = _ from hm.regs .rcx _ wM_call_regs.2.2.2.1]; exact h36
    have hPc : CompletePre Sc lanes stF np up ups (some fl) st.cut (first >>> st.cut) ((g 20).toNat >>> st.cut)
        s1.data :=
      completePre h hSc ((df_leaf hm).trans hdf) hk0 hrsp hmine hcN hcc hB1 (fun h0 => (hnone h0).2) hsome hpos
        hrdi hrsi hrdx hrcx (by rw [hcc]) hpow' hal' (by simpa [Builder.width, hcN] using hfn') hok
    -- the runtime at the call
    have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
    have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cM.envAt k g s0.data).regions[r]? = some (b, n) →
        RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
      rw [hreg] at hr
      exact aregs_ok h (List.mem_of_getElem? hr)
    have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
      rtIn_leaf hrt hS hX hA hregOk hm eCM_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
        ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho => (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
    have hW : ∀ a, BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a → Xn m0 st np up ups a :=
      fun a hw => builderWrites_xn h (by rw [hst]; exact hFN) (by rw [hst]; exact hFc) hw
    rw [← hst] at hgrow
    have hKw := backW_of_call hA hm hreg eCM_ok
      (fun _ _ h => covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eCM_cov h) hpc.2
    refine .done _ (.inr (.inr ⟨hpc.1, ⟨_, _, _, _, _, _, _, _, hPc, fun s2 hpc2 hsp2 hq => ⟨_,
      At2.call_result hA hm (B := cC) rfl (σ := []) (res := []) (resM := []) (p := 3) (lim := limF) (clim := [])
      (cp := []) (H' := fun _ _ => False)
      (P' := PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs)
      (Rc := fun a => scratch s1.data Sc a ∨ BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a)
      eCM_ok (hpc2.trans hpc.2) hsp2 hq ?_⟩⟩, hKw⟩))
    rintro st2 ⟨hB2, hdf2, hfr, hsv⟩
    rw [hrdi, ← hst] at hB2 hfr
    refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha), fun a ha => ha.elim
        (fun hs => .inl (callee_out hrt hSc hrsp hs).1) (fun hw => .inl (.inr (.inr (xn_xa (hW a hw))))),
        fun r b nr hr i hi hrc => (hregOk r b nr hr).call_apart hrt hSc hX hσ1 hrsp
          (G := BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs))
          (fun a h => xn_xa (hW a h)) hi (hrc.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h))), hsv.2, hsv.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eCM_cov h))
        (fun h => .inr (.inl h)), ?_⟩
    -- at `cC`
    rw [show gC [] [] [] (cM.envAt k g s0.data) st2.data = g from funext fun _ => rfl]
    exact pc_of_complete h hSc hrsp hd h24f hdf2 hsh hbl (hon.of_same hrt hleafS hk1 (once_off h) rfl)
      (fun a ha hm0 hno => (hleafS a (xa_off h (xn_xa ha))).trans
        (hkx a ha hm0 fun hw => hno (builderWrites_mono hgrow (hfs.1.trans hcN.symm)
          (hfs.2.2.1.trans hcc.symm) hw)))
      hfr hsv.2 hol1 hB2
  · -- a whole chunk left: chunk `kc + 1`'s head
    have hcond := hc.1
    simp only [SBool.eval, Sym.eval] at hcond
    change ((!CmpOp.apply .ult .W64 (g 31) (g 45)) && !CmpOp.apply .eq .W64 (g 31) (g 45)) = false at hcond
    rw [chunkTest_apply, decide_eq_false_iff_not] at hcond
    have hlt : kc + 1 < (g 20).toNat / (g 23).toNat := Nat.lt_of_le_of_ne hkn fun he => hcond (hlast.mpr he)
    have hso := same_leaf hrt hS hA rfl hm eH_ww
    have hσ : ∀ j, j ≠ 33 → j ≠ 34 → j ≠ 35 → gOf σH (cM.envAt k g s0.data) j = g j := fun j h1 h2 h3 => by
      unfold gOf sv
      rw [show σH.lookup j = none by
        simp only [σH, List.lookup]
        rw [show (j == 33) = false by simpa using h1, show (j == 34) = false by simpa using h2,
          show (j == 35) = false by simpa using h3]]
      rfl
    refine .done _ (.inr (.inl ⟨_, hA.nextF (B := cH) hm hpc (k0 := 18) (σ := σH) (p := 3) (lim := limF) eH_ok
      (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eH_cov h)) .inr) ?_⟩))
    have hk1 : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
    refine ⟨?_, ⟨h46, ?_, ?_⟩, ?_⟩
    · rw [hσ 23 (by decide) (by decide) (by decide)]
      exact PB.of_same h (by simp) (by simp) hPB hso hk1 ((df_leaf hm).trans hdf)
        fun j hj => hσ j (by omega) (by omega) (by omega)
    · rw [hσ 31 (by decide) (by decide) (by decide)]; exact h47
    · rw [hσ 31 (by decide) (by decide) (by decide)]; exact h45
    · rw [hσ 20 (by decide) (by decide) (by decide), hσ 23 (by decide) (by decide) (by decide)]; exact hlt

/-- **After chunk `k`'s tops** (`cM_nextR`). -/
theorem cM_next (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    {kc : Nat} {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cM
      (PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g s0) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨ (∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs (kc + 1)) g' s) ∨
      IntoComplete Sc lanes (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 :=
  cM_nextR lift_step1 hp h hC hS hSc hA

end

end

end ProverAsm.Commit.X64.Absorb
