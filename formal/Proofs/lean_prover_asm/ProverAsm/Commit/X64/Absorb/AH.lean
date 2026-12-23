module

public import ProverAsm.Commit.X64.Absorb.ALoop

/-!
# `MerkleBuilder::absorb`: a chunk's leaves

From `cH` to `cL` (`cL_step`): `LeafHasher::hash` of chunk `k`'s rows into the scratch's first half, the
model's leaves of the chunk (`leaf_chunk`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement (BufAt stackOf TableAt tableRegions)
open ProverAsm.Statement.Keccak (LeafHashPre LeafHashPost LeafHashSpec leafHashStack hashManyTables chunk
  spongeFrom leafImage)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

set_option Elab.async false

@[expose] public section

/-- **Leaf `j` of the rows**, read `rb` bytes at a time from `k` chunks of `c` rows in: row `k c + i`. -/
theorem chunk_rows {d : DataMem} {a : BitVec 64} {R rb c k i : Nat} (hR : (k + 1) * (rb * c) ≤ R) (hi : i < c) :
    chunk (NativeRustcX64.bytesOf d (a + BitVec.ofNat 64 (k * (rb * c))) (rb * c)) rb i =
      chunk (NativeRustcX64.bytesOf d a R) rb (k * c + i) := by
  rw [chunk_bytesOf _ _ (by rw [Nat.mul_comm rb c]; exact Nat.mul_le_mul_right _ hi),
    chunk_bytesOf _ _ (show (k * c + i + 1) * rb ≤ R by
      calc (k * c + i + 1) * rb ≤ (k * c + c) * rb := Nat.mul_le_mul_right _ (by omega)
        _ = (k + 1) * (rb * c) := by rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm c rb, Nat.mul_comm (k * c) rb,
              Nat.mul_left_comm, Nat.mul_comm k]
        _ ≤ R := hR)]
  rw [addr_add]
  congr 2
  congr 1
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm]

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **Chunk `k`'s leaves**: from `cH`, `LeafHasher::hash` of its rows into the scratch's first half, to
`cL`; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cL_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sl : Nat} (hSl : leafHashStack Sl + fsz ≤ S) (hspec : LeafR σ0 S m0 st np first xs tr Sl) {kc : Nat}
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g s0) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cL
      (PL rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g' s)
      s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hPB, ⟨h33, h34, h35⟩, hkn⟩ := id hA.p
  obtain ⟨hd, h24f, hdf, hsh, hbl, ⟨hc0, h32, h30, h31, h36, h37⟩, hon, hkx, hB⟩ := id hPB
  obtain ⟨h22, h21, h20, h23, hmul, -⟩ := id hsh
  have hrb : 0 < st.leaves.rowBytes := (apre_leaf h).1
  have hL := apre_lenB h
  generalize hc : (g 23).toNat = c at h23 h31 h37 hkn hPB
  generalize hn : (g 20).toNat = n at h20 h23 hmul hkn hPB
  have hc0' : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.div_zero] at hkn; omega
    · exact h0
  have hc256 : c ≤ 256 := by rw [h23]; exact Nat.min_le_right _ _
  have hkc : (kc + 1) * c ≤ n := by
    have := Nat.div_mul_le_self n c
    have : (kc + 1) * c ≤ n / c * c := Nat.mul_le_mul_right _ hkn
    omega
  have hR : (kc + 1) * (st.leaves.rowBytes * c) ≤ 8 * xs.length := by
    rw [← hmul, Nat.mul_comm st.leaves.rowBytes c, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hkc
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cH.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cH.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cH = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  refine At2.walkR hlift hp hA (cut_in h hS hA rfl rfl rfl) (cuts := cuts) (jt := jumpTable code) wH ⟨rfl, trivial⟩
    ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eL_ww
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem s1.data.dmem := hA.kept.trans hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno =>
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb => hno (once_of_lt hnwP hb))
  -- the call's arguments
  have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s1.data = _ from hm.regs .rsp _ wH_call_regs.2.2.2.2.2]
    exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
  have hrdi : reg s1.data .rdi = reg m0 .rdi := by
    rw [show reg s1.data .rdi = _ from hm.regs .rdi _ wH_call_regs.1]
    exact (eval_ptr hb1 0).trans (BitVec.add_zero _)
  have hrsi : reg s1.data .rsi = reg m0 .rdx + BitVec.ofNat 64 (kc * (st.leaves.rowBytes * c)) := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi _ wH_call_regs.2.1, ← h31]
    exact h34
  have hrdx : (reg s1.data .rdx).toNat = st.leaves.rowBytes * c := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wH_call_regs.2.2.1]
    exact h31
  have hrcx : reg s1.data .rcx = frameAt m0 96 := by
    rw [show reg s1.data .rcx = _ from hm.regs .rcx _ wH_call_regs.2.2.2.1]
    exact eval_ptr hb0' 96
  have hr8 : (reg s1.data .r8).toNat = c := by
    rw [show reg s1.data .r8 = _ from hm.regs .r8 _ wH_call_regs.2.2.2.2.1]
    exact hc
  have hPmem : (reg m0 .rdi, builderBytes) ∈ aRs m0 st np up ups fp xs := by simp [aRs, builderRegions]
  have hBT : ∀ t ∈ hashManyTables, t ∈ absorbTables := fun t ht => by
    unfold absorbTables; exact List.mem_cons_of_mem _ ht
  have hlenS : 96 + 32 * c ≤ fsz + 8 := by show 96 + 32 * c ≤ 16528 + 8; omega
  have hPc : LeafHashPre Sl s1.data :=
    leafPre h hSl ((df_leaf hm).trans hdf) hk0 hrsp hmine (o := kc * (st.leaves.rowBytes * c))
      (len := st.leaves.rowBytes * c) (cnt := c) (out := frameAt m0 96) hrdi hrsi hrdx
      (by rw [Nat.succ_mul] at hR; omega) (Nat.mul_comm _ _) hrcx hr8 hc0' (by omega)
      (frame_buf hrt (by omega) hk0 hrsp (by omega) hlenS (by omega))
      (frame_apart hrt hS hlenS (by omega) (aRs_off h hPmem).1)
      (frame_apart hrt hS hlenS (by omega) (aRs_off h (r := (reg m0 .rdx, 8 * xs.length)) List.mem_cons_self).1)
      (fun t ht => frame_apart hrt hS hlenS (by omega) (apre_tables h t (hBT t ht)).2.2)
      (fun l hl => by
        obtain ⟨-, hnw, hap, -⟩ := (apre_got h).1.1 l hl
        exact apart_symm (frame_apart hrt hS hlenS (by omega) ⟨hnw, hap⟩))
  -- the runtime at the call
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cH.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  obtain ⟨σ, fpp, hσ, -⟩ := id hon
  have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
    rtIn_leaf hrt hS hX hA hregOk hm eL_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho => (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
  have hfr0 : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hacc := leaf_acc h hSl hrsp hrdi hrsi hrdx (by rw [Nat.succ_mul] at hR; omega) fun q hq => by
    rw [hrcx, hr8] at hq
    have hfA := frameAt_toNat hrt hS (o := 96) (by omega)
    rw [inRange_iff (by omega), hfA] at hq
    exact .inl (frame_scratch_of hrt hS (by omega) (by omega))
  refine Eventually.monoR (At2.callR hA hm hpc hspec ⟨hPc, hacc⟩ rfl (B := cL) (σ := []) (res := []) (resM := []) (p := 3)
    (lim := limF) (clim := climS) (cp := []) (H' := fun _ _ => False)
    (P' := PL rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc)
    (Rc := fun a => scratch s1.data (leafHashStack Sl) a) eL_ok ?_)
    fun s hs => ⟨_, hs⟩
  intro st2 hpost
  obtain ⟨hdig, ⟨hfr, hsv⟩, hdf2⟩ := hpost
  rw [hrdi, hrsi, hrcx, hr8, hrdx] at hdig
  rw [hrcx, hr8] at hfr
  have hfA := frameAt_toNat hrt hS (o := 96) (by omega)
  have hscr : ∀ a, InRange (frameAt m0 96) (32 * c) a → InLim (cH.envAt k g s0.data) climS a := fun a ha => by
    rw [inRange_iff (by omega), hfA] at ha
    exact ⟨_, List.mem_singleton_self _, _, _, hb0', by rw [hfr0]; dsimp only; omega, by rw [hfr0]; dsimp only; omega⟩
  refine ⟨⟨hfr.mono fun a ha => ha.elim (fun ho => .inl (hscr a ho)) (fun hs => .inr (.inl hs)),
      fun a hs => .inl (callee_out hrt hSl hrsp hs).1,
      fun r b n hr i hi hrc => (hregOk r b n hr).call_apart hrt hSl hX hσ1 hrsp (G := fun _ => False)
        (fun a h => h.elim) hi (.inr (.inl hrc)), hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eL_cov h))
      (fun h => .inr (.inl h)), ?_⟩
  -- at `cL`
  rw [show gC [] [] [] (cH.envAt k g s0.data) st2.data = g from funext fun _ => rfl]
  have hs2 : SameOutside s1.data.dmem st2.data.dmem (scratchRet m0 S) := hfr.mono fun a ha => ha.elim
    (frame_scratch hrt hS hlenS (by omega)) (fun h' => (callee_stack hrt hSl hrsp (scratchRet_of_scratch h')).1)
  refine ⟨⟨?_, ⟨h33, h34, h35⟩, by rw [hn, hc]; exact hkn⟩, ?_⟩
  · rw [hc]
    exact PB.of_same h (by simp) (by simp) hPB (fun a ha => (hs2 a ha).trans (hleafS a ha)) (hk1.trans hsv.2)
      hdf2 fun _ _ => rfl
  -- the leaves
  obtain ⟨-, -, -, hleaf, -⟩ := apre_b h
  have hnotO : ∀ i < 328, (i < 288 ∨ 312 ≤ i) →
      ¬InRange (off (reg m0 .rdi) 288) 24 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi hi' => by
    unfold off
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨hst, hstate⟩ := leafHasherAt_stmt (leafHasherAt_tr (d' := s1.data.dmem)
    (fun i hi hi' => hmine _ (p_mine h hi) (hnotO i hi hi')) hleaf)
  have hd1 := hdig _ _ _ hst
  rw [hstate, lanesOf_stateBytes] at hd1
  have hrows := rows_bytesOf h hmine
  have hlen : (rowsOf st.leaves.rowBytes xs).length = n := (rows_length hsh).trans hn
  rw [hc]
  intro i hi
  have hd2 := bytesAt_flatMap_range (w := 32) (fun _ => length_digestBytes _) hd1 hi
  have hj : kc * c + i < (rowsOf st.leaves.rowBytes xs).length := by
    rw [hlen]; have := Nat.mul_le_mul_right c (show kc + 1 ≤ n / c by omega)
    rw [Nat.succ_mul] at hkc; omega
  rw [chunk_rows hR hi, hrows, leafDigest_row _ _ hj] at hd2
  refine ⟨_, ?_, hd2⟩
  rw [cutSt_nodes0, hashLeaves_nodes]
  split
  · rw [show first + kc * c + i - first = kc * c + i by omega]
  · rename_i hno
    exact absurd ⟨rfl, by omega, by omega⟩ hno

/-- **Chunk `k`'s leaves** (`cL_stepR`). -/
theorem cL_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sl : Nat} (hSl : leafHashStack Sl + fsz ≤ S) (hspec : LeafHashSpec Sl) {kc : Nat}
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g s0) :
    Eventually (step1 Host.exe) (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cL
      (PL rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g' s)
      s0 :=
  cL_stepR lift_step1 hp h hS hSl hspec.toR hA

end

end

end ProverAsm.Commit.X64.Absorb
