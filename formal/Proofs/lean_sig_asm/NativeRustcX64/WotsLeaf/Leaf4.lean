module

public import NativeRustcX64.WotsLeaf.Leaf3

/-!
# The leaf: the address and the ends absorbed, the digest (x86-64)

`stage_update`: a block of the leaf that calls `Hasher::update(hasher, frame bytes, n)`. `stage4`
(`b45`): the address; `stage5` (`b46`): the ends; `stage6` (`b47`): `Hasher::finalize` into `1528`.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

section
variable [Host] {r : Run}

/-- **A block of the leaf calling `Hasher::update(1560, b, n)`** on the frame's bytes `D`. -/
theorem stage_update (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {b : List Directive} {j j' : Nat} (hb : b.IsInfixAt Sphincs.WotsLeaf.code j) (hne : b ≠ [])
    (hnext : j + b.length = j') {S : SState} {x : Exit}
    (hx : exec b leafS = some (S, x)) (hxc : x = .call NativeRustcX64.Common.Update.entryLabel)
    {x' E : List UInt8} {m : MachineData} (hF : r.Frame m) (hR : r.LeafR x' E m)
    {o n : Nat} (hrsi : S.reg .rsi = some (.ptr 0 (o : Int))) (hrdx : S.reg .rdx = some (.lit n))
    (hrdi : S.reg .rdi = some (.ptr 0 1560)) (hon : o + n ≤ 1560) (hn : n < 2 ^ 64)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (hw : Run.frameWrites S = true)
    (hk : keepW S = true)
    (hbx : S.reg .rbx = some (.ptr 0 528)) (h15 : S.reg .r15 = some (.ptr 0 1560))
    (hn1 : Run.noWriteIn S 1328 22 = true) (hn2 : Run.noWriteIn S 528 800 = true)
    (hn3 : Run.noWriteIn S o n = true) (hn4 : Run.noWriteIn S 1560 344 = true) {D A : List UInt8} (hD : BytesAt m.dmem (r.off o) D)
    (hDl : D.length = n) (hH : Keccak.HasherHolds (bytesOf m.dmem (r.off 1560) 344) A) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + j') ∧ r.Frame st.data ∧ r.LeafR x' E st.data ∧
        Keccak.HasherHolds (bytesOf st.data.dmem (r.off 1560) 344) (A ++ D))
      ⟨m, Host.addrOf (r.k + j)⟩ := by
  subst hxc
  refine leaf_block r hp hpre hb hne hx hF
    ⟨hR.rbx.trans (eval_ptr' 528).symm, hR.r15.trans (eval_ptr' 1560).symm,
      trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 hsp hw
  have hR1 := hR.of_block hpre hm1 hwf1 hk hbx h15 hn1 hn2
  have h0 : Run.RegIs st1.data .rdi (r.off 1560) := (hm1.regs .rdi _ hrdi).trans (eval_ptr' 1560)
  have h1 : Run.RegIs st1.data .rsi (r.off o) := (hm1.regs .rsi _ hrsi).trans (eval_ptr' o)
  have h2 : (reg st1.data .rdx).toNat = n := regIs_toNat' (hm1.regs .rdx _ hrdx) hn
  have hmap := (r.frame_mapped hpre hF.2.2.2 (a := 1560) (n := 344) (by native_decide)).1
  have hH1 : Keccak.HasherHolds (bytesOf st1.data.dmem (r.off 1560) 344) A := by
    have := bytesOf_eq (r.bytesAt_kept hpre hm1 hwf1 (by rw [Hasher.length_bytesOf]; native_decide)
      (Hasher.bytesAt_bytesOf hmap) (by rw [Hasher.length_bytesOf]; exact hn4))
      (Hasher.length_bytesOf _ _ _)
    rw [this]
    exact hH
  have hD1 : BytesAt st1.data.dmem (r.off o) D :=
    r.bytesAt_kept hpre hm1 hwf1 (by omega) hD (by rw [hDl]; exact hn3)
  refine Eventually.bind (Spec.apply hc.2.2.1 hpc1.1
    (r.update_pre hpre hc1 h0 h1 h2 (by native_decide) (by omega) (Or.inr (by omega)) ⟨_, hH1⟩))
    fun st2 h' ↦ ?_
  obtain ⟨hU, hout, hS⟩ := r.update_out h0 h1 h2 h'.2.2
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by native_decide) (by native_decide) hout,
    hR1.of_call hpre hc1 hS (by native_decide) (by native_decide) (by native_decide) (by native_decide) (Or.inl (by native_decide)) hout,
    ?_⟩
  · rw [h'.1, hpc1.2, ← hnext]
    exact pc_after' rfl
  · have := hU _ hH1
    rwa [bytesOf_eq hD1 hDl] at this

end

section
variable [Host] {r : Run}

/-- **`b45`**: the hasher absorbs the address. -/
theorem stage4 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E A : List UInt8} {m : MachineData} (hF : r.Frame m) (hR : r.LeafR x E m)
    (hH : Keccak.HasherHolds (bytesOf m.dmem (r.off 1560) 344) A) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b46Offset) ∧ r.Frame st.data ∧
        r.LeafR x E st.data ∧
        Keccak.HasherHolds (bytesOf st.data.dmem (r.off 1560) 344) (A ++ r.key.adrs 1 0 0))
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b45Offset)⟩ :=
  stage_update hp hc hpre Sphincs.WotsLeaf.b45_in_code (List.cons_ne_nil _ _)
    Sphincs.WotsLeaf.b45_next run_b45 rfl hF hR rfl rfl rfl (o := 1328) (n := 22) (by native_decide)
    (by native_decide) rfl (by native_decide) (by native_decide) rfl rfl (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) hR.adrs (length_keyAdrs _ _ _ _) hH

/-- **`b46`**: the hasher absorbs the ends. -/
theorem stage5 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E A : List UInt8} {m : MachineData} (hF : r.Frame m) (hR : r.LeafR x E m)
    (hH : Keccak.HasherHolds (bytesOf m.dmem (r.off 1560) 344) A) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b47Offset) ∧ r.Frame st.data ∧
        r.LeafR x E st.data ∧
        Keccak.HasherHolds (bytesOf st.data.dmem (r.off 1560) 344) (A ++ E))
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b46Offset)⟩ :=
  have := hR.elen
  stage_update hp hc hpre Sphincs.WotsLeaf.b46_in_code (List.cons_ne_nil _ _)
    Sphincs.WotsLeaf.b46_next run_b46 rfl hF hR rfl rfl rfl (o := 528) (n := 800) (by native_decide)
    (by native_decide) rfl (by native_decide) (by native_decide) rfl rfl (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) hR.ends hR.elen hH

end

end

end NativeRustcX64.WotsLeafProof
