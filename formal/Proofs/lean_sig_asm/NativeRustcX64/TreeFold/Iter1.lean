module

public import NativeRustcX64.TreeFold.Step
public import NativeRustcX64.TreeFold.Prologue
public import NativeRustcX64.TreeFold.Words
public import NativeRustcX64.TreeFold.B1Bytes
public import NativeRustcX64.Callees

/-!
# One level of `tree_fold`, first part: the loop head and `memset` (x86-64)

`b1` copies the running value, orders the children by bit `z` of the leaf index, writes the address
and the children into the frame (offsets 42 and 88) and calls `memset` on the hasher (RBP).
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

public section

variable [Host] {k : Nat}

/-- **The loop head and `memset`**: from `Inv m0 z z cur` at `b1`, the address, the children and a
zeroed hasher at `b2`, `Inv m0 z (z + 1) cur`. -/
theorem b1_spec (hp : Placed code k)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost)
    {m0 m : MachineData} (hpre : TreeFoldPre m0) {z : Nat} {cur : List UInt8}
    (hz : z < nOf m0) (hinv : Inv m0 z z cur m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 z (z + 1) cur st.data ∧
        BytesAt st.data.dmem (fr m0 + 42#64) (levelAdrs (keyOf m0) z) ∧
        BytesAt st.data.dmem (fr m0 + 88#64) (childrenOf (keyOf m0) cur (sibOf m0 z) z) ∧
        Keccak.HasherHolds (bytesOf st.data.dmem (fr m0 + 200#64) 344) [])
      ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have hpre' := hpre
  have g := geo_of hpre
  have hf := fr_toNat g
  have hnLe := g.nLe
  have hz' : z < (reg m0 .r9).toNat := hz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmp, hnp, -, -, -, -, -, -, -, -, hgot⟩ := hpre'
  have hk := hinv.kept
  have hmapF : Mapped m.dmem (fr m0) 600 := fun i hi => hk _ (mapped_frame hpre i hi)
  have hPz : (pAt m0 + BitVec.ofNat 64 (20 * z)).toNat = (pAt m0).toNat + 20 * z :=
    toNat_add_ofNat' (by have := g.p; omega)
  have hmapP : Mapped m.dmem (pAt m0 + BitVec.ofNat 64 (20 * z)) 20 := fun i hi => by
    apply hk
    rw [add_ofNat_add]
    exact hmp _ (by omega)
  have hmapG : Mapped m.dmem (gotAddr "memset") 8 := fun i hi =>
    hk _ ((hgot.mapped (by simp)) i hi)
  have hFnw : (fr m0).toNat + 600 ≤ 2 ^ 64 := by have := g.s8; have := g.s; omega
  have hFP : Apart (fr m0) 600 (pAt m0 + BitVec.ofNat 64 (20 * z)) 20 := by
    unfold Apart; have := g.pst; have := g.s; omega
  have hFG : Apart (fr m0) 600 (gotAddr "memset") 8 := by
    unfold Apart; have := got_key hpre g (l := "memset") (by simp); have := g.s; omega
  let env : Env := { Env.ofMachine m [(fr m0, 600), (pAt m0 + BitVec.ofNat 64 (20 * z), 20),
      (gotAddr "memset", 8)] (fun _ => 0) (Host.addrOf (k + b1Offset + b1.length)).toBitVec with
      roRegions := [1, 2] }
  have hwf : env.WFRo := wfRo3 (m := m) (vs := fun _ => 0)
    (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec) ⟨hmapF, hFnw⟩
    ⟨hmapP, by unfold NoWrap; have := g.p; omega⟩
    ⟨hmapG, by have := got_nowrap hpre (l := "memset") (by simp); exact this⟩ hFP hFG
  have hm : Match env headS m := by
    have h0 := match_ofMachine_ro (m := m)
      (regions := [(fr m0, 600), (pAt m0 + BitVec.ofNat 64 (20 * z), 20), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec)
      (ro := [1, 2]) (sregions := [600, 20, 8])
      (known := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 200), (.r14, .ptr 0 108), (.r15, .ptr 1 0)])
      (labels := []) (bounds := []) (aliases := [(.label "memset@GOTPCREL", 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨hinv.rsp, hinv.rbp, hinv.r14, hinv.r15.trans (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "memset") ?_
    intro i hi
    have h1 := hgot.byte (l := "memset") (by simp) hi
    rw [show env.mem0 = m.dmem from rfl, show env.base 2 = gotAddr "memset" from rfl, Nat.zero_add]
    rw [same_of_apart g hinv.same (a := gotAddr "memset") (n := 8)
      (by have := got_key hpre g (l := "memset") (by simp); omega) (got_nowrap hpre (by simp)) hi]
    exact h1
  refine exec_then_ro (hb1 hp) run_b1 hwf (fun _ _ => rfl) hm fun st hm1 hpc1 => ?_
  have hb0r : env.regions[0]? = some (fr m0, 600) := rfl
  have hmem : env.mem0 = m.dmem := rfl
  have hbase0 : env.base 0 = fr m0 := rfl
  have hbase1 : env.base 1 = pAt m0 + BitVec.ofNat 64 (20 * z) := rfl
  have hreg : ∀ r, env.regs r = reg m r := fun _ => rfl
  have hWr : ∀ p, Written env (after b1 headS) p → Stk m0 p ∧ ¬InvSlot m0 p := by
    intro p hw
    obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => o + n ≤ 15 ∨
      (42 ≤ o ∧ o + n ≤ 64) ∨ (88 ≤ o ∧ o + n ≤ 200)) b1_zones hw
    exact zone_ok g (lo := o) (hi := o + n) ⟨h1, by omega⟩ (by omega) (by omega)
  rw [after_eq run_b1] at hWr
  have hsame1 : SameOutside m.dmem st.data.dmem (fun p => Stk m0 p ∧ ¬InvSlot m0 p) :=
    fun p hp => hm1.get?_mem0_ro hwf fun hw => hp (hWr p hw)
  have hkst : Kept m.dmem st.data.dmem := hm1.kept_ro hwf
  have hk0 : Kept m0.dmem st.data.dmem := fun p hp => hkst p (hinv.kept p hp)
  have hs0 : SameOutside m0.dmem st.data.dmem (Stk m0) := fun p hp => by
    rw [hsame1 p fun h => hp h.1]; exact hinv.same p hp
  have hrsp : reg st.data .rsp = fr m0 := by
    refine (hm1.regs .rsp (.ptr 0 0) rfl).trans ?_
    show fr m0 + BitVec.ofInt 64 0 = _
    exact BitVec.add_zero _
  have hrdi : reg st.data .rdi = fr m0 + 200#64 := hm1.regs .rdi (.ptr 0 200) rfl
  have hrdx : reg st.data .rdx = 344#64 := hm1.regs .rdx (.lit 344) rfl
  have hrsi : reg st.data .rsi = 0#64 := hm1.regs .rsi (.lit 0) rfl
  have hwrite : ∀ {o n : Nat} {v : Sym}, o + n ≤ 600 →
      (∀ i < n, findWrite 0 (o + i) (after b1 headS).mem = some (v, i)) →
      BytesAt st.data.dmem (fr m0 + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
    fun hle hw => by
      rw [after_eq run_b1] at hw
      exact hm1.bytesAt_write hb0r hle hw
  have hadr := adr_bytes hinv (by omega) hmem hbase0 hreg hwrite
  have hsib : bytesOf m.dmem (pAt m0 + BitVec.ofNat 64 (20 * z)) 20 = sibOf m0 z :=
    bytesOf_congr fun i hi => same_of_apart g hinv.same (a := pAt m0 + BitVec.ofNat 64 (20 * z))
      (n := 20) (by have := g.pst; have := g.s; omega) (by have := g.p; omega) hi
  have hch := children_bytes hinv (by omega) hmem hbase0 hbase1 hreg hsib (length_bytesOf ..) hwrite
  have hmpre : MemsetPre st.data := memset_pre hpre g hk0 hrsp hrdi hrdx
  refine call_then hpc1 hmemset hmpre fun st' hpc' hrsp' hpost => ?_
  obtain ⟨-, hbytes, hsame2, hsaved⟩ := hpost
  have hrdx' : (reg st.data .rdx).toNat = 344 := by rw [hrdx]; rfl
  have hh2 : (fr m0 + 200#64).toNat = (fr m0).toNat + 200 := toNat_add_ofNat' (by omega)
  have hrsi' : (reg st.data .rsi).toNat = 0 := by rw [hrsi]; rfl
  have hoff : b1Offset + b1.length = b2Offset := by decide +kernel
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc', Nat.add_assoc, hoff]
  · refine Inv.call g hinv (R := InRange (reg st.data .rdi) (reg st.data .rdx).toNat) hWr
      (fun p hp => callee_R_ok g hrsp (n' := 0) (by omega) (a := reg st.data .rdi)
        (len := (reg st.data .rdx).toNat) (lo := 200)
        (by rw [hrdi]; exact hh2) (by omega) (by omega) p (Or.inl hp))
      (hm1.sameOutside_ro hwf) hkst hsame2 hsaved ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hrsp']; exact congrArg (· + 8#64) hrsp
    · exact (hm1.regs .rbp (.ptr 0 200) rfl).trans hinv.rbp.symm
    · exact (hm1.regs .r14 (.ptr 0 108) rfl).trans hinv.r14.symm
    · exact (hm1.regs .r15 (.ptr 1 0) rfl).trans ((BitVec.add_zero _).trans hinv.r15.symm)
    · refine (hm1.regs .r13 (.bin .add .W64 (.reg .r13) (.lit 1)) rfl).trans ?_
      show BinOp.apply .add .W64 (env.regs .r13) (BitVec.ofNat 64 1) = _
      rw [hreg, hinv.r13, ofNat_add_one]
    · exact hm1.regs .rbx (.reg .rbx) rfl
    · exact hm1.regs .r12 (.reg .r12) rfl
  · refine bytesAt_mono hadr fun i hi => hsame2 _ (not_inRange_hasher g hrdi hrdx' (c := 42) ?_)
    rw [length_levelAdrs] at hi; omega
  · refine bytesAt_mono hch fun i hi => hsame2 _ (not_inRange_hasher g hrdi hrdx' (c := 88) ?_)
    rw [length_childrenOf _ hinv.curlen (show (sibOf m0 z).length = 20 from length_bytesOf ..)] at hi; omega
  · have h := bytesOf_of_bytesAt hbytes
    rw [List.length_replicate, hrdi, hrdx', hrsi'] at h
    rw [h]
    exact Keccak.holds_new

end

end NativeRustcX64.TreeFold
