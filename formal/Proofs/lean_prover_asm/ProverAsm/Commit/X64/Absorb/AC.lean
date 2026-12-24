module

public import ProverAsm.Commit.X64.Absorb.AComplete
public import ProverAsm.Commit.X64.Absorb.CU

/-!
# `MerkleBuilder::absorb`: the uncut tree's `complete`

From `cU` to `complete`'s entry (`cU_into`): an uncut tree completes the block's leaves, `complete(0, first, n)`,
and each return of the call in `complete`'s contract is at `cC` (`IntoComplete`). At `cC` the builder holds
the model's `absorb` of the block (`PC`), and the nodes and the counters are as at the entry but the bytes the
model's `absorb` writes.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Contract.Commit (length_flatMap_toBytes)
open LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

@[expose] public section

/-- The builder after `absorb`: the model's `absorb` of the block's rows. -/
abbrev absorbSt (st : Builder) (first : Nat) (xs : List K) : Builder :=
  st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs)

/-- At `cC`, after `complete`: the block's flag was clear, the entry's flags (if any) are the blocks' count,
the direction flag is clear, the shape, the block, the flags `done` with the block's set; the nodes and the
counters `Y` as at the entry but the bytes the model's `absorb` writes (`BuilderWrites` of `absorbSt`); the
builder of `absorbSt` with whatever flags its `OnceLock` holds. -/
def PC [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  done (first >>> (g 25).toNat) = false ∧ (∀ f, fp = some f → f.2 = (g 24).toNat) ∧ d.df = false ∧
    Shape st xs g ∧ Block st first g ∧
    OnceAt rt S σ0 m0 X fp (fun i => done i || i == first >>> (g 25).toNat) g d ∧
    (∀ a, Y a → (m0.dmem.get? a).isSome → ¬BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a →
      d.dmem.get? a = m0.dmem.get? a) ∧
    ∀ fp', OnceLockAt d.dmem (off (reg m0 .rdi) 288) (some fp') →
      BuilderAt d.dmem (reg m0 .rdi) lanes (absorbSt st first xs) np up ups (some fp')

/-- The rows' count, `n`. -/
theorem rows_length {st : Builder} {xs : List K} {g : Nat → BitVec 64} (hsh : Shape st xs g) :
    (rowsOf st.leaves.rowBytes xs).length = (g 20).toNat := by
  simp only [rowsOf, List.length_map, List.length_range, length_flatMap_toBytes, hsh.2.2.1]

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- The flags in the `OnceLock` are a byte at least: `N >> b`, the entry's or fresh ones. -/
theorem flags_pos (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {g : Nat → BitVec 64}
    (hbl : Block st first g) (h24f : ∀ f, fp = some f → f.2 = (g 24).toNat) {fl : BitVec 64 × Nat}
    (hnone : fp = none → fl.2 = (g 24).toNat) (hsome : ∀ f, fp = some f → fl = f) : 0 < fl.2 := by
  obtain ⟨-, ⟨K, hK, -⟩, -⟩ := apre_b h
  obtain ⟨hcK, -, -⟩ := block_facts hbl hK rfl
  have hfl24 : fl.2 = (g 24).toNat := by
    rcases hfp : fp with _ | f0
    · exact hnone hfp
    · rw [hsome f0 hfp]; exact h24f f0 hfp
  rw [hfl24, hbl.2.2.2.2, hK, Nat.shiftRight_eq_div_pow, Nat.pow_div hcK (by decide)]
  exact Nat.two_pow_pos _

/-- **At `cC` after `complete`** returned the builder of `absorbSt` and wrote only on its stack and in the bytes
`absorbSt` may write: the flags `fl` at the call, the nodes and the counters `Y` as at the entry but those
bytes. -/
theorem pc_of_complete (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sc : Nat}
    (hSc : Sc + fsz ≤ S) {g : Nat → BitVec 64} {d1 d2 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hd : done (first >>> (g 25).toNat) = false)
    (h24f : ∀ f, fp = some f → f.2 = (g 24).toNat) (hdf : d2.df = false) (hsh : Shape st xs g)
    (hbl : Block st first g)
    (hon : OnceAt rt S σ0 m0 (Xa m0 st np up ups fp) fp (fun i => done i || i == first >>> (g 25).toNat) g d1)
    (hY : ∀ a, Xn m0 st np up ups a → (m0.dmem.get? a).isSome →
      ¬BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a → d1.dmem.get? a = m0.dmem.get? a)
    (hfr : SameOutside d1.dmem d2.dmem
      (fun a => scratch d1 Sc a ∨ BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a))
    (hk : Kept d1.dmem d2.dmem) {fl : BitVec 64 × Nat}
    (hol : OnceLockAt d1.dmem (off (reg m0 .rdi) 288) (some fl))
    (hB : BuilderAt d2.dmem (reg m0 .rdi) lanes (absorbSt st first xs) np up ups (some fl)) :
    PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs g d2 := by
  have hrt := apre_rt h
  obtain ⟨hN, -, hc, -⟩ := Builder.absorb_fields (π := keccakF1600) st first (rowsOf st.leaves.rowBytes xs)
  have hW : ∀ a, BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a → Xn m0 st np up ups a :=
    fun a hw => builderWrites_xn h hN hc hw
  have hst2 : ∀ a, ¬scratchRet m0 S a → ¬BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a →
      d2.dmem.get? a = d1.dmem.get? a := fun a hs hw =>
    hfr a fun h' => h'.elim (fun h' => hs (callee_stack hrt hSc hrsp (scratchRet_of_scratch h')).1) hw
  have hnotW : ∀ i < 328, ¬BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs)
      (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi hw => xn_not_builder h hi (hW _ hw)
  have hnotO : ∀ i < 24, ¬BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs)
      (off (reg m0 .rdi) 288 + BitVec.ofNat 64 i) := fun i hi => by
    simp only [off]; rw [addr_add]; exact hnotW _ (by omega)
  refine ⟨hd, h24f, hdf, hsh, hbl, ?_, fun a ha hm0 hno => (hst2 a (xa_off h (xn_xa ha)) hno).trans
    (hY a ha hm0 hno), fun fp' hol' => ?_⟩
  · -- the flags
    exact hon.of_sameR hrt (R := BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs))
      (hfr.mono fun a ha => ha.elim (fun h' => .inl (callee_stack hrt hSc hrsp (scratchRet_of_scratch h')).1) .inr)
      hk (fun i hi => ⟨once_off h i hi, hnotO i hi⟩) (fun a ha => ⟨xn_not_own h (hW a ha), xn_mapped h (hW a ha)⟩)
      (fun l hl i hi hr => xn_not_got h hl hi (hW _ hr))
      (fun σ' fl' hn hs i hi hr => xn_not_flag h hn hs (hW _ hr) (xn_mapped h (hW _ hr)) hi rfl) rfl
  · -- the builder of `absorbSt`
    have hol2 : OnceLockAt d2.dmem (off (reg m0 .rdi) 288) (some fl) :=
      onceLockAt_of_agree hol (fun i hi => hst2 _ (once_off h i hi) (hnotO i hi)) hk
    rw [← onceLockAt_some_unique hol2 hol']
    exact hB

/-- **`HashedOk` from the entry's flags**, at the claimed block (`PS`): the flags' `Stage` for the block's size
(`stage_of_flags`, `hashedOk_of_stage`). -/
theorem hashedOk_of_flags (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hF : FlagsAt m0.dmem st fp done) (hl0 : 0 < lanes) (hl : lanes ≤ 512) {X Y : BitVec 64 → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PS rt S σ0 m0 X Y st fp done first xs g d) :
    HashedOk st first xs := by
  obtain ⟨hd, h24f, -, hsh, hbl, -⟩ := hP
  obtain ⟨hpow, -, -, -, h24⟩ := id hbl
  obtain ⟨hlanes, ⟨K, hK, hK62⟩, -⟩ := apre_b h
  have hcb := cut_le_block hsh hbl
  obtain ⟨hbK, hfirst, hgK⟩ := block_facts hbl hK rfl
  have hS := stage_of_flags hF hK hK62 hbK hcb (hlanes ▸ hl0) (hlanes ▸ hl) fun f hf => by rw [h24f f hf, h24]
  rw [hfirst]
  exact hashedOk_of_stage hK (hlanes ▸ hl0) (hlanes ▸ hl) hcb hF.1 hbK ((rows_length hsh).trans hpow) hS hd hgK

/-- **The uncut tree's call of `complete`**: from `cU`, `complete(0, first, n)` of the block's leaves, at its
entry with every return in its contract at `cC`, or a stop; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cU_intoR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
      (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0) :
    Eventually tr (fun s => AtStop s ∨ IntoComplete Sc lanes (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hcut, hd, h24f, hdf, hsh, hbl, hon, hkx, hB⟩ := hA.p
  obtain ⟨hpow, -, hal, hfn, h24⟩ := id hbl
  obtain ⟨hlanes, ⟨K, hK, hK62⟩, -⟩ := apre_b h
  have hf4 : (g 4).toNat = first := by rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact apre_first h
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cU.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cU.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cU = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  -- the model: the block `first >> c` of `n = 2^c` leaves
  generalize hc : (g 25).toNat = c at hpow hd hon h24
  generalize hn : (g 20).toNat = n at hpow hal hfn hkx
  have hlen : (rowsOf st.leaves.rowBytes xs).length = n := (rows_length hsh).trans hn
  obtain ⟨hcK, hfirst, hgK⟩ := block_facts hbl hK hc
  obtain ⟨hgrow, hok⟩ := hC
  simp only [hashedSt, hcut, ↓reduceIte, Nat.shiftRight_zero, hlen] at hgrow hok
  have hst : absorbSt st first xs = Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n := by
    show st.absorb keccakF1600 first _ = _
    rw [Builder.absorb_eq (π := keccakF1600), ite_eq_left hcut, hlen]
  -- the flags and the builder at `cU`
  obtain ⟨σ, fl, hσ, -, hol0, -, -, hnone, hsome, -⟩ := id hon
  have hpos : 0 < fl.2 := flags_pos h hbl h24f (fun h0 => (hnone h0).1) hsome
  have hB0 := hB fl hol0
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wU ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eC_ww
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem s1.data.dmem := hA.kept.trans hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno =>
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb => hno (once_of_lt hnwP hb))
  have hnN : (leavesSt st first xs).numLeaves = st.numLeaves := by simp
  have hnc : (leavesSt st first xs).cut = st.cut := by simp
  have hcN : (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n).numLeaves = st.numLeaves := by simp
  have hcc : (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n).cut = st.cut := by simp
  -- the builder at the call
  have hol1 : OnceLockAt s1.data.dmem (off (reg m0 .rdi) 288) (some fl) :=
    onceLockAt_of_agree hol0 (fun i hi => hleafS _ (once_off h i hi)) hk1
  have hB1 : BuilderAt s1.data.dmem (reg m0 .rdi) lanes (leavesSt st first xs) np up ups (some fl) :=
    builderAt_of_same h hnN hnc hB0 hol0 hleafS hk1
  -- the call's arguments
  have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s1.data = _ from hm.regs .rsp _ wU_call_regs.2.2.2.2]
    exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
  have hrdi : reg s1.data .rdi = reg m0 .rdi := by
    rw [show reg s1.data .rdi = _ from hm.regs .rdi _ wU_call_regs.1]
    exact (eval_ptr hb1 0).trans (BitVec.add_zero _)
  have hrsi : (reg s1.data .rsi).toNat = 0 := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi _ wU_call_regs.2.1]; rfl
  have hrdx : (reg s1.data .rdx).toNat = first := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wU_call_regs.2.2.1]; exact hf4
  have hrcx : (reg s1.data .rcx).toNat = n := by
    rw [show reg s1.data .rcx = _ from hm.regs .rcx _ wU_call_regs.2.2.2.1]; exact hn
  have hPc : CompletePre Sc lanes (leavesSt st first xs) np up ups (some fl) 0 first n s1.data :=
    completePre h hSc ((df_leaf hm).trans hdf) hk0 hrsp hmine hnN hnc hB1 (fun h0 => (hnone h0).2) hsome hpos
      hrdi hrsi hrdx hrcx (by simp [hcut]) ⟨c, hpow⟩ hal (by simpa [Builder.width] using hfn) hok
  -- the runtime at the call
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cU.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
    rtIn_leaf hrt hS hX hA hregOk hm eC_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho => (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
  have hW : ∀ a, BuilderWrites (reg m0 .rdi) np up ups
      (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n) a → Xn m0 st np up ups a :=
    fun a hw => builderWrites_xn h hcN hcc hw
  have hKw := backW_of_call hA hm hreg eC_ok
    (fun _ _ h => covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eC_cov h) hpc.2
  refine .done _ (.inr ⟨hpc.1, ⟨_, _, _, _, _, _, _, _, hPc, fun s2 hpc2 hsp2 hq => ⟨_, At2.call_result hA hm
    (B := cC) rfl (σ := []) (res := []) (resM := []) (p := 3) (lim := limF) (clim := []) (cp := [])
    (H' := fun _ _ => False)
    (P' := PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs)
    (Rc := fun a => scratch s1.data Sc a ∨ BuilderWrites (reg m0 .rdi) np up ups
      (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n) a) eC_ok (hpc2.trans hpc.2) hsp2 hq
    ?_⟩⟩, hKw⟩)
  rintro st2 ⟨hB2, hdf2, hfr, hsv⟩
  rw [hrdi] at hB2 hfr
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha), fun a ha => ha.elim
      (fun hs => .inl (callee_out hrt hSc hrsp hs).1) (fun hw => .inl (.inr (.inr (xn_xa (hW a hw))))),
      fun r b nr hr i hi hrc => (hregOk r b nr hr).call_apart hrt hSc hX hσ1 hrsp
        (G := BuilderWrites (reg m0 .rdi) np up ups (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n))
        (fun a h => xn_xa (hW a h)) hi (hrc.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h))), hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eC_cov h))
      (fun h => .inr (.inl h)), ?_⟩
  -- at `cC`
  rw [show gC [] [] [] (cU.envAt k g s0.data) st2.data = g from funext fun _ => rfl]
  rw [← hst] at hB2 hfr
  refine pc_of_complete h hSc hrsp (by rw [hc]; exact hd) h24f hdf2 hsh hbl
    (by rw [hc]; exact hon.of_same hrt hleafS hk1 (once_off h) rfl) (fun a ha hm0 hno => ?_) hfr hsv.2 hol1 hB2
  -- the nodes and the counters but the bytes `absorb` writes
  rw [hst] at hno
  refine (hleafS a (xa_off h (xn_xa ha))).trans (hkx a ha hm0 fun hin => hno (.inl ?_))
  -- a leaf's slot is one of the written nodes'
  obtain ⟨hout, hnwO, -⟩ := out_facts h (n := n) (by rw [hpow]; exact Nat.two_pow_pos _) (leaves_fit h hcut hfn)
  have hnw' : (np + BitVec.ofNat 64 (32 * first)).toNat + 32 * n ≤ 2 ^ 64 := hnwO
  rw [inRange_iff hnwO, hout] at hin
  obtain ⟨q, hq, rfl⟩ := addr_of_range (b := np + BitVec.ofNat 64 (32 * first)) (a := a) (n := 32 * n) (by rw [hout]; omega)
    (by rw [hout]; omega)
  refine ⟨0, first + q / 32, by simp [hcut], Nat.zero_le _, by simp [Builder.width]; omega,
    hgrow 0 _ ((Builder.hashLeaves_written (π := keccakF1600) st first _).2 _ (by omega) (by rw [hlen]; omega)), ?_⟩
  rw [hcc, hcut, Nat.sub_self, Nat.zero_add]
  have e : np + BitVec.ofNat 64 (32 * first) + BitVec.ofNat 64 q =
      off np (32 * (first + q / 32)) + BitVec.ofNat 64 (q % 32) := by
    simp only [off]; rw [addr_add, addr_add]; congr 2; omega
  rw [e]
  exact Runtime.inRange_add (Nat.mod_lt _ (by decide))

/-- **The uncut tree's call of `complete`** (`cU_intoR`). -/
theorem cU_into (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
      (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨ IntoComplete Sc lanes (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s)
        (BackW k m0 σ0 S (Xa m0 st np up ups fp)) s)
      s0 :=
  cU_intoR lift_step1 hp h hC hS hSc hA

end

end

end ProverAsm.Commit.X64.Absorb
