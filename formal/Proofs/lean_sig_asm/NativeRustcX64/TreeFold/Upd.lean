module

public import NativeRustcX64.TreeFold.Step
public import NativeRustcX64.TreeFold.Prologue
public import NativeRustcX64.Callees

/-!
# `tree_fold`'s calls of `Hasher::update` (x86-64)

`upd_step`: a block that sets up `update(hasher, d, len)` and calls it. The hasher (RBP, the frame's
offset 200) holds `a`, and holds `a ++ D` after, `D` the `len` bytes at `d`. The loop's state, and
the frame's bytes between offsets 8 and 200, are as before.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

public section

variable [Host] {k : Nat}

/-- **A call of `Hasher::update`** on the hasher at the frame's offset 200. -/
theorem upd_step {lbl : Label}
    (hupdate : Spec (Labels.label lbl) UpdatePre UpdatePost) {m0 m : MachineData}
    (hpre : TreeFoldPre m0) {z w : Nat} {cur : List UInt8} (hinv : Inv m0 z w cur m)
    {a D : List UInt8} (hh : Keccak.HasherHolds (bytesOf m.dmem (fr m0 + 200#64) 344) a)
    {b : List Directive} {off off' : Nat} (hb : b.IsInfixAt Host.prog (k + off))
    (hoff : off + b.length = off') {S' : SState}
    (hx : exec b midS = some (S', .call lbl))
    (hmem0 : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 8)
    (hrbp : S'.reg .rbp = some (.ptr 0 200)) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hrdi : S'.reg .rdi = some (.ptr 0 200)) {len : Nat} (hrdx : S'.reg .rdx = some (.lit len))
    (hlen : len ≤ 40) {rsiSym : Sym} (hrsi : S'.reg .rsi = some rsiSym)
    (hat : S'.reg .rbx = some (.reg .rbx) ∧ S'.reg .r12 = some (.reg .r12) ∧
      S'.reg .r13 = some (.reg .r13) ∧ S'.reg .r14 = some (.reg .r14) ∧
      S'.reg .r15 = some (.reg .r15))
    {d : BitVec 64}
    (hd : ∀ {env : Env}, env.base 0 = fr m0 → env.mem0 = m.dmem → rsiSym.eval env = d)
    (hdm : Mapped m.dmem d len) (hdn : d.toNat + len ≤ 2 ^ 64)
    (hdz : (d.toNat + len + 1264 ≤ (rspOf m0).toNat ∨ (rspOf m0).toNat + 8 ≤ d.toNat) ∨
      ((fr m0).toNat + 8 ≤ d.toNat ∧ d.toNat + len ≤ (fr m0).toNat + 200))
    (hdata : bytesOf m.dmem d len = D) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + off') ∧ Inv m0 z w cur st.data ∧
        Keccak.HasherHolds (bytesOf st.data.dmem (fr m0 + 200#64) 344) (a ++ D) ∧
        ∀ p, (fr m0).toNat + 8 ≤ p.toNat → p.toNat < (fr m0).toNat + 200 →
          st.data.dmem.get? p = m.dmem.get? p)
      ⟨m, Host.addrOf (k + off)⟩ := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := fr_toNat g
  have hk := hinv.kept
  have hmapF : Mapped m.dmem (fr m0) 600 := fun i hi => hk _ (mapped_frame hpre i hi)
  have hFnw : (fr m0).toNat + 600 ≤ 2 ^ 64 := by have := g.s8; have := g.s; omega
  let env : Env := Env.ofMachine m [(fr m0, 600)] (fun _ => 0)
    (Host.addrOf (k + off + b.length)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmapF, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env midS m := by
    refine match_ofMachine (m := m) (regions := [(fr m0, 600)]) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + off + b.length)).toBitVec) (sregions := [600])
      (known := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 200)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, trivial⟩ ⟨hinv.rsp, hinv.rbp, trivial⟩ trivial trivial trivial
  refine exec_then hb hx hwf (fun _ _ => rfl) hm fun st hm1 hpc1 => ?_
  have hb0r : env.regions[0]? = some (fr m0, 600) := rfl
  have hmem : env.mem0 = m.dmem := rfl
  have hbase0 : env.base 0 = fr m0 := rfl
  have hWr : ∀ p, Written env S' p → Stk m0 p ∧ ¬InvSlot m0 p := by
    intro p hw
    obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => o + n ≤ 8) hmem0 hw
    exact zone_ok g (lo := o) (hi := o + n) ⟨h1, by omega⟩ (by omega) (by omega)
  have hsame1 : SameOutside m.dmem st.data.dmem (Written env S') := hm1.sameOutside hwf
  have hkst : Kept m.dmem st.data.dmem := hm1.kept hwf
  have hk0 : Kept m0.dmem st.data.dmem := fun p hp => hkst p (hinv.kept p hp)
  have hs0 : SameOutside m0.dmem st.data.dmem (Stk m0) := fun p hp => by
    rw [hsame1 p fun h => hp (hWr p h).1]; exact hinv.same p hp
  have hrsp' : reg st.data .rsp = fr m0 := by
    refine (hm1.regs .rsp _ hrsp).trans ?_
    show fr m0 + BitVec.ofInt 64 0 = _
    exact BitVec.add_zero _
  have hrdi' : reg st.data .rdi = fr m0 + 200#64 := hm1.regs .rdi _ hrdi
  have hrdx' : reg st.data .rdx = BitVec.ofNat 64 len := hm1.regs .rdx _ hrdx
  have hrsi' : reg st.data .rsi = d := (hm1.regs .rsi _ hrsi).trans (hd hbase0 hmem)
  have hh2 : (fr m0 + 200#64).toNat = (fr m0).toNat + 200 := toNat_add_ofNat' (by omega)
  have hdata' : bytesOf st.data.dmem d len = D := by
    rw [← hdata]
    refine bytesOf_congr fun i hi => hsame1 _ fun hw => ?_
    obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => o + n ≤ 8) hmem0 hw
    have := toNat_add_ofNat' (a := d) (i := i) (by omega)
    have := g.s
    omega
  have hha : Keccak.HasherHolds (bytesOf st.data.dmem (fr m0 + 200#64) 344) a := by
    rw [bytesOf_congr (d := m.dmem) (fun i hi => hsame1 _ fun hw => ?_)]
    · exact hh
    · obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => o + n ≤ 8) hmem0 hw
      rw [add_ofNat_add, toNat_add_ofNat' (by omega)] at h2
      omega
  have hupre : UpdatePre st.data :=
    update_pre hpre g gr hk0 hs0 hrsp' hrdi' (d := d) (len := len) hrsi' hrdx' hlen
      (fun i hi => hkst _ (hdm i hi)) hdn hdz ⟨a, hha⟩
  refine call_then hpc1 hupdate hupre fun st' hpc' hrspR hpost => ?_
  obtain ⟨-, hholds, hsame2, hsv⟩ := hpost
  have hdn' : (reg st.data .rdx).toNat = len := by rw [hrdx']; exact toNat_ofNat_lt (by omega)
  have hrR : ∀ p, (InRange (reg st.data .rdi) 344 p ∨
      InRange (stackBelow st.data updateStack) updateStack p) → Stk m0 p ∧ ¬InvSlot m0 p :=
    callee_R_ok g hrsp' (n' := updateStack) (by native_decide) (a := reg st.data .rdi) (len := 344)
      (lo := 200) (by rw [hrdi', hh2]) (by omega) (by omega)
  obtain ⟨hat1, hat2, hat3, hat4, hat5⟩ := hat
  refine Eventually.done _ ⟨?_, ?_, ?_, ?_⟩
  · rw [hpc']; simp [hoff, Nat.add_assoc]
  · refine Inv.call g hinv hWr hrR hsame1 hkst hsame2 hsv ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hrspR]; exact congrArg (· + 8#64) hrsp'
    · exact (hm1.regs .rbp _ hrbp).trans hinv.rbp.symm
    · exact hm1.regs .r14 _ hat4
    · exact hm1.regs .r15 _ hat5
    · exact (hm1.regs .r13 _ hat3).trans hinv.r13
    · exact hm1.regs .rbx _ hat1
    · exact hm1.regs .r12 _ hat2
  · have := hholds _ (by rw [hrdi']; exact hha)
    rw [hrdi', hrsi', hdn', hdata'] at this
    exact this
  · intro p hp1 hp2
    have hn2 : ¬(InRange (reg st.data .rdi) 344 p ∨
        InRange (stackBelow st.data updateStack) updateStack p) := fun hr => by
      have := callee_R_bounds g hrsp' (n' := updateStack) (by native_decide) (a := reg st.data .rdi)
        (len := 344) (lo := 200) (by rw [hrdi', hh2]) (by omega) hr
      omega
    have hn1 : ¬Written env S' p := fun hw => by
      obtain ⟨o, n, hq, h1, h2⟩ := written_region0 hb0r (Q := fun o n => o + n ≤ 8) hmem0 hw
      omega
    rw [hsame2 p hn2, hsame1 p hn1]

end

end NativeRustcX64.TreeFold
