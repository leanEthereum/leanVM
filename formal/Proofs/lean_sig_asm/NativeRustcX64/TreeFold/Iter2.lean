module

public import NativeRustcX64.TreeFold.Upd
public import NativeRustcX64.TreeFold.B1Bytes

/-!
# One level of `tree_fold`, second part: the three `update` calls (x86-64)

`Mid m0 z cur a m`: the loop's state during level `z` (R13 is `z + 1`), with the address and the
children in the frame and the hasher holding `a`. `b2`, `b3`, `b4` absorb `PK.seed`, the address
and the children.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

@[expose] public section

/-- The state during a level, the hasher holding `a`. -/
structure Mid [Kraken.Labels] (m0 : MachineData) (z : Nat) (cur a : List UInt8) (m : MachineData) : Prop where
  inv : Inv m0 z (z + 1) cur m
  adr : BytesAt m.dmem (fr m0 + 42#64) (levelAdrs (keyOf m0) z)
  ch : BytesAt m.dmem (fr m0 + 88#64) (childrenOf (keyOf m0) cur (sibOf m0 z) z)
  hold : Keccak.HasherHolds (bytesOf m.dmem (fr m0 + 200#64) 344) a

end

public section

variable [Host] {k : Nat}

/-- **An `update` call during a level** keeps the address and the children, and the hasher holds
`a ++ D`. -/
theorem mid_update {lbl : Label} (hupdate : Spec (Kraken.Labels.label! lbl) UpdatePre UpdatePost)
    {m0 m : MachineData} (hpre : TreeFoldPre m0) {z : Nat} {cur a D : List UInt8}
    (hmid : Mid m0 z cur a m)
    {b : List Directive} {off off' : Nat} (hb : b.IsInfixAt Host.prog (k + off))
    (hoff : off + b.length = off') {S' : SState} (hx : exec b midS = some (S', .call lbl))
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
      (fun st => st.pc = Host.addrOf (k + off') ∧ Mid m0 z cur (a ++ D) st.data)
      ⟨m, Host.addrOf (k + off)⟩ := by
  have g := geo_of hpre
  have hf := fr_toNat g
  refine Eventually.mono (upd_step hupdate hpre hmid.inv hmid.hold hb hoff hx hmem0 hrbp hrsp hrdi
    hrdx hlen hrsi hat hd hdm hdn hdz hdata) fun st ⟨hpc, hinv, hh, hfr⟩ => ⟨hpc, hinv, ?_, ?_, hh⟩
  · refine bytesAt_mono hmid.adr fun i hi => hfr _ ?_ ?_
    · rw [length_levelAdrs] at hi
      rw [show (42#64) = BitVec.ofNat 64 42 from rfl, slot_toNat g (by omega)]; omega
    · rw [length_levelAdrs] at hi
      rw [show (42#64) = BitVec.ofNat 64 42 from rfl, slot_toNat g (by omega)]; omega
  · refine bytesAt_mono hmid.ch fun i hi => hfr _ ?_ ?_
    · rw [length_childrenOf _ hmid.inv.curlen (show (sibOf m0 z).length = 20 from length_bytesOf ..)]
        at hi
      rw [show (88#64) = BitVec.ofNat 64 88 from rfl, slot_toNat g (by omega)]; omega
    · rw [length_childrenOf _ hmid.inv.curlen (show (sibOf m0 z).length = 20 from length_bytesOf ..)]
        at hi
      rw [show (88#64) = BitVec.ofNat 64 88 from rfl, slot_toNat g (by omega)]; omega

/-- **`b2`**: `update(hasher, PK.seed, 20)`. -/
theorem u2_spec (hp : Placed code k)
    (hupdate : Spec (Kraken.Labels.label! NativeRustcX64.Common.Update.entryLabel) UpdatePre UpdatePost)
    {m0 m : MachineData} (hpre : TreeFoldPre m0) {z : Nat} {cur a : List UInt8}
    (hmid : Mid m0 z cur a m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b3Offset) ∧ Mid m0 z cur (a ++ seedOf m0) st.data)
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, hms, -⟩ := hpre'
  refine mid_update hupdate hpre hmid (hb2 hp) (by decide +kernel) run_b2 ?_ rfl rfl rfl rfl
    (by decide) rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (d := sAt m0) ?_
    (fun i hi => hmid.inv.kept _ (hms i hi)) g.sd (Or.inl g.sst) ?_
  · have h := b2_mem
    rwa [after_eq run_b2] at h
  · intro env hb0 hmem
    show env.load 0 72 8 = _
    exact load_of_wordAt (by rw [hb0, hmem]; exact hmid.inv.seedP)
  · exact bytesOf_congr fun i hi => same_of_apart g hmid.inv.same (a := sAt m0) (n := 20)
      (by have := g.sst; omega) g.sd hi

/-- **`b3`**: `update(hasher, address, 22)`. -/
theorem u3_spec (hp : Placed code k)
    (hupdate : Spec (Kraken.Labels.label! NativeRustcX64.Common.Update.entryLabel) UpdatePre UpdatePost)
    {m0 m : MachineData} (hpre : TreeFoldPre m0) {z : Nat} {cur a : List UInt8}
    (hmid : Mid m0 z cur a m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b4Offset) ∧
        Mid m0 z cur (a ++ levelAdrs (keyOf m0) z) st.data)
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have g := geo_of hpre
  have hf := fr_toNat g
  have h42 : (fr m0 + 42#64).toNat = (fr m0).toNat + 42 := toNat_add_ofNat' (by have := g.s8; omega)
  refine mid_update hupdate hpre hmid (hb3 hp) (by decide +kernel) run_b3 ?_ rfl rfl rfl rfl
    (by decide) rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (d := fr m0 + 42#64) ?_
    (mapped_of_stack hpre g hmid.inv.kept (by omega) (by omega)) (by have := g.s8; omega)
    (Or.inr ⟨by omega, by omega⟩) ?_
  · have h := b3_mem
    rwa [after_eq run_b3] at h
  · intro env hb0 hmem
    show env.base 0 + BitVec.ofInt 64 42 = _
    rw [hb0]; rfl
  · have := bytesOf_of_bytesAt hmid.adr
    rwa [length_levelAdrs] at this

/-- **`b4`**: `update(hasher, children, 40)`. -/
theorem u4_spec (hp : Placed code k)
    (hupdate : Spec (Kraken.Labels.label! NativeRustcX64.Common.Update.entryLabel) UpdatePre UpdatePost)
    {m0 m : MachineData} (hpre : TreeFoldPre m0) {z : Nat} {cur a : List UInt8}
    (hmid : Mid m0 z cur a m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b5Offset) ∧
        Mid m0 z cur (a ++ childrenOf (keyOf m0) cur (sibOf m0 z) z) st.data)
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have g := geo_of hpre
  have hf := fr_toNat g
  have h88 : (fr m0 + 88#64).toNat = (fr m0).toNat + 88 := toNat_add_ofNat' (by have := g.s8; omega)
  have hl := length_childrenOf (keyOf m0) hmid.inv.curlen
    (show (sibOf m0 z).length = 20 from length_bytesOf ..) z
  refine mid_update hupdate hpre hmid (hb4 hp) (by decide +kernel) run_b4 ?_ rfl rfl rfl rfl
    (by decide) rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (d := fr m0 + 88#64) ?_
    (mapped_of_stack hpre g hmid.inv.kept (by omega) (by omega)) (by have := g.s8; omega)
    (Or.inr ⟨by omega, by omega⟩) ?_
  · have h := b4_mem
    rwa [after_eq run_b4] at h
  · intro env hb0 hmem
    show env.base 0 + BitVec.ofInt 64 88 = _
    rw [hb0]; rfl
  · have := bytesOf_of_bytesAt hmid.ch
    rwa [hl] at this

end

end NativeRustcX64.TreeFold
