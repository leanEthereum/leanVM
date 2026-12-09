module

public import NativeRustcX64.WotsLeaf.Leaf2

/-!
# The leaf: the hasher absorbs `PK.seed`, the address and the ends (x86-64)

`Run.LeafR`: what the leaf's calls keep from `b44` to `b47` besides the frame. `stage3` (`b44`):
`update(hasher, PK.seed, 18)`; `stage4` (`b45`): the address; `stage5` (`b46`): the ends.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Keccak LeanVM.Protocol.KeccakHash NativeRustcX64.Sym
  NativeRustc.Sphincs

public section

theorem ptrWord (b : BitVec 64) : b.toNat.toUInt64.toBitVec = b := by
  simp [Nat.toUInt64]

section
variable (r : Run) [Labels]

/-- What the calls from `b44` to `b47` keep besides the frame and `LeafK`: RBX, R15, the ends
at `1048`, the address at `816`. -/
structure Run.LeafR (x E : List UInt8) (m : MachineData) : Prop where
  keep : r.LeafK x m
  rbx : Run.RegIs m .rbx (r.off 1048)
  r15 : Run.RegIs m .r15 (r.off 2344)
  elen : E.length = 1296
  ends : BytesAt m.dmem (r.off 1048) E
  adrs : BytesAt m.dmem (r.off 816) (r.key.adrs 1 0 0)

/-- `PK.seed` in memory, in a state of the frame. -/
theorem Run.seed_bytes (hpre : r.Pre) {d : DataMem} (hs : SameOutside r.m0.dmem d r.StackArea) :
    bytesOf d r.seedPtr 18 = r.seed := by
  obtain ⟨hm, hn, hA⟩ := r.pre_seed hpre
  have hb : BytesAt r.m0.dmem r.seedPtr r.seed := Hasher.bytesAt_bytesOf hm
  have hl : r.seed.length = 18 := Hasher.length_bytesOf _ _ _
  exact bytesOf_eq (r.bytesAt_entry hpre hs hb (by rw [hl]; exact hA)
    (by rw [hl]; exact hn)) hl

end

section
variable {r : Run} [Labels]

theorem Run.LeafR.of_block (hpre : r.Pre) {x E : List UInt8} {m m' : MachineData}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (h : r.LeafR x E m)
    (hm : Match (r.env m vars ret) S m') (hwf : (r.env m vars ret).WF) (hk : keepW S = true)
    (h12 : S.reg .r12 = some (.label "memcpy")) (hbx : S.reg .rbx = some (.ptr 0 1048))
    (h15 : S.reg .r15 = some (.ptr 0 2344)) (hn1 : Run.noWriteIn S 816 22 = true)
    (hn2 : Run.noWriteIn S 1048 1296 = true) : r.LeafR x E m' :=
  ⟨h.keep.of_block hpre hm hwf hk h12, (hm.regs _ _ hbx).trans (eval_ptr' 1048),
    (hm.regs _ _ h15).trans (eval_ptr' 2344), h.elen,
    r.bytesAt_kept hpre hm hwf (by have := h.elen; omega) h.ends (by rw [h.elen]; exact hn2),
    r.bytesAt_kept hpre hm hwf (by rw [length_keyAdrs]; omega) h.adrs
      (by rw [length_keyAdrs]; exact hn1)⟩

theorem Run.LeafR.of_call (hpre : r.Pre) {x E : List UInt8} {m m' : MachineData}
    (h : r.LeafR x E m) (hc : r.AtCall m) (hS : Saved m m') {a n N : Nat} (ha : 816 ≤ a)
    (han : a + n ≤ 3688) (hN : N ≤ finalizeStack) (h1 : 838 ≤ a) (h2 : 2344 ≤ a ∨ a + n ≤ 1048)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : r.LeafR x E m' :=
  ⟨h.keep.of_call hpre hc hS ha han hN hout, regIs_of_saved' rfl h.rbx hS,
    regIs_of_saved' rfl h.r15 hS, h.elen,
    r.bytesAt_of_call hpre hc han hN hout (by rw [h.elen]; omega) (by rw [h.elen]; omega) h.ends,
    r.bytesAt_of_call hpre hc han hN hout (by rw [length_keyAdrs]; omega)
      (by rw [length_keyAdrs]; omega) h.adrs⟩

end

section
variable [Host] {r : Run}

/-- **`Hasher::update(hasher, PK.seed, 18)`'s precondition**. -/
theorem update_pre_seed (hpre : r.Pre) {m : MachineData} (hc : r.AtCall m)
    (h0 : Run.RegIs m .rdi (r.off 2344)) (h1 : Run.RegIs m .rsi r.seedPtr)
    (h2 : (reg m .rdx).toNat = 18)
    (hh : ∃ x, Keccak.HasherHolds (bytesOf m.dmem (r.off 2344) 344) x) : UpdatePre m := by
  simp only [UpdatePre]
  rw [h2, show reg m .rdi = r.off 2344 from h0, show reg m .rsi = r.seedPtr from h1]
  have hN : updateStack ≤ finalizeStack := by decide
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hc.2.2.2 (a := 2344) (n := 344) (by decide)
  obtain ⟨sm, snw, sA⟩ := r.pre_seed hpre
  refine ⟨r.stackOk hpre hc hN, r.rcAt hpre hc hN, hh, m1, w1, fun i hi ↦ hc.2.2.2 _ (sm i hi),
    snw, r.apart_off_ext hpre (a := 2344) (n := 344) (by decide) sA,
    r.apart_off_below hpre hc (a := 2344) (n := 344) (by decide) hN,
    r.apart_below hpre hc hN sA, r.apart_rc hpre (a := 2344) (n := 344) (by decide), ?_⟩
  apply r.gotAt hpre hc hN (by decide)
  intro l hl p hp
  have hl' : l ∈ ["memcpy", "memset"] := by
    simp only [List.mem_singleton] at hl
    simp [hl]
  simp only [List.mem_singleton] at hp
  subst hp
  exact r.got_apart_off hpre hl' (a := 2344) (n := 344) (by decide)

omit [Host] in
/-- **After `Hasher::update(hasher, PK.seed, 18)`**. -/
theorem update_out_seed {m m' : MachineData} (h0 : Run.RegIs m .rdi (r.off 2344))
    (h1 : Run.RegIs m .rsi r.seedPtr) (h2 : (reg m .rdx).toNat = 18) (h : UpdatePost m m') :
    (∀ x, Keccak.HasherHolds (bytesOf m.dmem (r.off 2344) 344) x →
      Keccak.HasherHolds (bytesOf m'.dmem (r.off 2344) 344) (x ++ bytesOf m.dmem r.seedPtr 18)) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m 2344 344 updateStack) ∧ Saved m m' := by
  simp only [UpdatePost] at h
  rw [h2, show reg m .rdi = r.off 2344 from h0, show reg m .rsi = r.seedPtr from h1] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **`b44`**: the hasher absorbs `PK.seed`. -/
theorem stage3 (hp : Placed Sphincs.WotsLeaf.code r.k) (hc : Callees) (hpre : r.Pre)
    {x E : List UInt8} {m : MachineData} (hF : r.Frame m) (hR : r.LeafR x E m)
    (hH : Keccak.HasherHolds (bytesOf m.dmem (r.off 2344) 344) []) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b45Offset) ∧ r.Frame st.data ∧
        r.LeafR x E st.data ∧
        Keccak.HasherHolds (bytesOf st.data.dmem (r.off 2344) 344) r.seed)
      ⟨m, Host.addrOf (r.k + NativeRustcX64.Sphincs.WotsLeaf.b44Offset)⟩ := by
  refine leaf_block r hp hpre Sphincs.WotsLeaf.b44_in_code (List.cons_ne_nil _ _) run_b44 hF
    ⟨hR.keep.r12, hR.rbx.trans (eval_ptr' 1048).symm, hR.r15.trans (eval_ptr' 2344).symm,
      trivial⟩ fun st1 hwf1 hm1 hpc1 ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm1 hwf1 rfl rfl
  have hR1 := hR.of_block hpre hm1 hwf1 (by decide) rfl rfl rfl (by decide) (by decide)
  have h0 : Run.RegIs st1.data .rdi (r.off 2344) := (hm1.regs .rdi _ rfl).trans (eval_ptr' 2344)
  have h1 : Run.RegIs st1.data .rsi r.seedPtr :=
    ((hm1.regs .rsi _ rfl).trans (load_word' hR.keep.seed)).trans (ptrWord _)
  have h2 : (reg st1.data .rdx).toNat = 18 := regIs_toNat' (hm1.regs .rdx _ rfl) (by decide)
  have hH1 : Keccak.HasherHolds (bytesOf st1.data.dmem (r.off 2344) 344) [] := by
    have hmap := (r.frame_mapped hpre hF.2.2.2 (a := 2344) (n := 344) (by decide)).1
    have := bytesOf_eq (r.bytesAt_kept hpre hm1 hwf1 (by rw [Hasher.length_bytesOf]; decide)
      (Hasher.bytesAt_bytesOf hmap) (by rw [Hasher.length_bytesOf]; decide)) (Hasher.length_bytesOf _ _ _)
    rw [this]
    exact hH
  refine Eventually.bind (Spec.apply hc.2.2.1 hpc1.1
    (update_pre_seed hpre hc1 h0 h1 h2 ⟨_, hH1⟩)) fun st2 h' ↦ ?_
  obtain ⟨hU, hout, hS⟩ := update_out_seed h0 h1 h2 h'.2.2
  refine .done _ ⟨?_, r.frame_of_call hpre hc1 hS h'.2.1 (by decide) (by decide) hout,
    hR1.of_call hpre hc1 hS (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) hout, ?_⟩
  · rw [h'.1, hpc1.2]
    exact pc_after' NativeRustcX64.Sphincs.WotsLeaf.b44_next
  · have := hU _ hH1
    rwa [List.nil_append, r.seed_bytes hpre hc1.2.2.1] at this

end

end

end NativeRustcX64.WotsLeafProof
