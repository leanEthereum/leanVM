module

public import ProverAsm.Bus.X64.Sort.Median3B.Steps
public import ProverAsm.Heavy

/-!
# `median3_rec<&LeafBlock>`'s contract

`md_step`: from the median's block, the blocks' `offset`s of `*a`, `*b`, `*c` are regions at their addresses (`ms`).
`x_step`: from `ms` the function returns `a`, `b` or `c` (`ret_post`). `median3_lt`: given the contract for runs shorter
than `N` with `S'` bytes of stack, the code meets it for runs shorter than `8 N` with `S' + 64`. `median3_spec`: by
induction, the contract (`Median3BSpec`) with `1408` bytes of stack, for any run (`n < 2^64 ≤ 8^22`).
-/

namespace ProverAsm.Bus.X64.Sort.Median3B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Runtime.LibcWitness (GotSlots.frame)
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure0

set_option Elab.async false

@[expose] public section

/-- Where a run of `median3_rec` ends: its return with `Median3BPost`, or a stop entry. -/
def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : BitVec 64) (ps : List Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Median3BPost rt S σ v ps m0 st.data) ∨ AtStop st

section
variable [Host] {rt : Runtime} {S S' N : Nat} {σ : RtState} {v : BitVec 64} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {k : Nat}

/-- The pointer at the slice's word `i`, read from a region at it. -/
theorem load_idx (hpre : Median3BPre rt S σ v ps key m0) {env : Env} {r i : Nat} (hi : i < ps.length)
    (hr : env.regions[r]? = some (off v (8 * i), 8)) (hk : Keeps σ S m0 env.mem0) :
    env.load r 0 8 = BitVec.ofNat 64 (ps.getD i 0) := by
  refine Coarsen.load_usize hr ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  exact src_of hpre hk i hi

omit [Host] in
theorem getD_mem {i : Nat} (hi : i < ps.length) : ps.getD i 0 ∈ ps := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- **From the median's block to the blocks' `offset`s.** -/
theorem md_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : Median3BPre rt S σ v ps key m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ v ps.length) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 64 (Out σ S m0) NoH ms (PMd rt σ v ps.length) g' st' (rtRel σ.own)) st := by
  obtain ⟨hdf, hinv, ⟨ia, hia, ha⟩, ⟨ib, hib, hb⟩, ⟨ic, hic, hcc⟩⟩ := id hA.p
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have hkA := keeps_at hpre hS hA frameCut_md
  let E := md.envAt k g st.data
  have La : E.load 1 0 8 = BitVec.ofNat 64 (ps.getD ia 0) :=
    load_idx hpre (by omega) (show some (g 19, 8) = _ by rw [ha]) hkA
  have Lb : E.load 2 0 8 = BitVec.ofNat 64 (ps.getD ib 0) :=
    load_idx hpre (by omega) (show some (g 20, 8) = _ by rw [hb]) hkA
  have Lc : E.load 3 0 8 = BitVec.ofNat 64 (ps.getD ic 0) :=
    load_idx hpre (by omega) (show some (g 21, 8) = _ by rw [hcc]) hkA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMd ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hkeep := keeps_leaf hpre hS hA frameCut_md hm wwMd
  set g' := gOf σMS E with hg'
  have e22 : g' 22 = off (BitVec.ofNat 64 (ps.getD ia 0)) 32 := by
    show BinOp.apply .add .W64 (E.load 1 0 8) (BitVec.ofNat 64 32) = _
    rw [Coarsen.add64, La]
  have e23 : g' 23 = off (BitVec.ofNat 64 (ps.getD ib 0)) 32 := by
    show BinOp.apply .add .W64 (E.load 2 0 8) (BitVec.ofNat 64 32) = _
    rw [Coarsen.add64, Lb]
  have e24 : g' 24 = off (BitVec.ofNat 64 (ps.getD ic 0)) 32 := by
    show BinOp.apply .add .W64 (E.load 3 0 8) (BitVec.ofNat 64 32) = _
    rw [Coarsen.add64, Lc]
  refine .done _ ⟨_, hA.nextF (B := ms) hm hpc (k0 := 18) (σ := σMS) (p := 4) (lim := [(0, 0, 64)]) okMdMs ?_ ?_
    (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) (h.elim id False.elim)))
    ⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf hpre hS hA rfl hm wwMd hinv, ⟨ia, hia, ha⟩, ⟨ib, hib, hb⟩,
      ⟨ic, hic, hcc⟩⟩⟩
  · refine fresh_mine hpre hS hk rfl (fun r hr bb n hbb => ?_) (fun r b2 n2 hb2 hro => ?_)
    · rw [Cut.regions_get] at hbb
      match r, hr, hbb with
      | 4, _, hbb =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
        have := key_mine hpre (getD_mem hia)
        exact ⟨by decide, by decide, by show NoWrap (g' 22) 8; rw [e22]; exact this.1,
          fun j hj => by show Mine σ S m0 (g' 22 + _); rw [e22]; exact this.2 j hj⟩
      | 5, _, hbb =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
        have := key_mine hpre (getD_mem hib)
        exact ⟨by decide, by decide, by show NoWrap (g' 23) 8; rw [e23]; exact this.1,
          fun j hj => by show Mine σ S m0 (g' 23 + _); rw [e23]; exact this.2 j hj⟩
      | 6, _, hbb =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbb).symm
        have := key_mine hpre (getD_mem hic)
        exact ⟨by decide, by decide, by show NoWrap (g' 24) 8; rw [e24]; exact this.1,
          fun j hj => by show Mine σ S m0 (g' 24 + _); rw [e24]; exact this.2 j hj⟩
      | r + 7, _, hbb => cases hbb
    · rw [Cut.regions_get] at hb2
      match r, hb2, hro with
      | 0, hb2, _ =>
        rw [← Option.some.inj hb2]
        exact congrArg (·, 72) (by show g 17 = _; rw [← hA.fixed.base]; simp)
      | 1, _, hro => exact absurd (by decide) hro
      | 2, _, hro => exact absurd (by decide) hro
      | 3, _, hro => exact absurd (by decide) hro
      | 4, _, hro => exact absurd (by decide) hro
      | 5, _, hro => exact absurd (by decide) hro
      | 6, _, hro => exact absurd (by decide) hro
      | r + 7, hb2, _ => cases hb2
  · intro q hq
    simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show (ms.envAt k g' st'.data).load 1 0 8 = g' 22 + BitVec.ofInt 64 (-32)
      rw [load_idx hpre hia (show some (g 19, 8) = _ by rw [ha]) hkeep, e22]; exact off32_back _
    · show (ms.envAt k g' st'.data).load 2 0 8 = g' 23 + BitVec.ofInt 64 (-32)
      rw [load_idx hpre hib (show some (g 20, 8) = _ by rw [hb]) hkeep, e23]; exact off32_back _
    · show (ms.envAt k g' st'.data).load 3 0 8 = g' 24 + BitVec.ofInt 64 (-32)
      rw [load_idx hpre hic (show some (g 21, 8) = _ by rw [hcc]) hkeep, e24]; exact off32_back _

/-- **A return from `ms`** with a word of the slice in RAX: `Median3BPost`. -/
theorem ret_post (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH ms P g st (rtRel σ.own)) (hdf : st.data.df = false)
    (hinv : rt.Inv σ st.data.dmem) (hm : Match (ms.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (ms.envAt k g st.data)))
    (hok : exitOk 64 ms.toCut Sy (.var 16) [(0, 0, 64)] = true)
    (hw : writesWithin Sy [(0, 0, 64)] = true) (hrax : Elem v ps.length (reg st'.data .rax)) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Median3BPost rt S σ v ps m0 st'.data := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 64)]) hok
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
  have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hkeep := keeps_leaf hpre hS hA frameCut_ms hm hw
  refine ⟨e1, e2, ⟨rtPost_saved e3 fun _ h => h, inv_leaf hpre hS hA rfl hm hw hinv, hpre.1.2.2.1.kept_rt hk,
    e4.mono fun a h => ?_, fun a h => .inl h,
    GotSlots.frame hpre.1.2.2.2.2.1 fun l hl i hi => hkeep _ ⟨(hpre.1.2.2.2.2.1.1 l hl).1.1 i hi,
      (hpre.1.2.2.2.2.1.1 l hl).2.2 i hi, hpre.1.2.2.2.2.2 l hl i hi⟩, rfl, rfl⟩, hrax, (Coarsen.df_leaf hm).trans hdf⟩
  rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
  · simp only [ms, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    have key : ∀ {b : BitVec 64} {sz : Nat}, (ms.envAt k g st.data).regions[0]? = some (b, sz) →
        b.toNat + 0 ≤ a.toNat → a.toNat < b.toNat + 64 → scratch m0 S a := fun hb h1 h2 => by
      have hb' : (ms.regions g)[0]? = some (g 17, 72) := rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))
      rw [e17, rsp_sub (by omega)] at h1 h2
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    rcases hq with rfl | rfl <;> exact .inr (.inl (key hb h1 h2))
  · exact h.elim
  · rcases h with h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
      omega
  · exact .inr (.inr (.inr h))

/-- **From `ms` to the return.** -/
theorem x_step (hp : Placed code k) (hS : 64 ≤ S) (hpre : Median3BPre rt S σ v ps key m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 64 (Out σ S m0) NoH ms (PMd rt σ v ps.length) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done rt S σ v ps m0) st := by
  obtain ⟨hdf, hinv, e19, e20, e21⟩ := id hA.p
  let E := ms.envAt k g st.data
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  obtain ⟨b, b', rax⟩ := raxMs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMs ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  refine .done _ (.inl (ret_post hpre hS hA hdf hinv hm hpc okX wwMs ?_))
  rw [show reg st'.data .rax = _ from hm.regs .rax _ rax]
  show Elem v ps.length (if b.eval E then E.base 1 + BitVec.ofInt 64 0 else
    if b'.eval E then E.base 3 + BitVec.ofInt 64 0 else E.base 2 + BitVec.ofInt 64 0)
  rw [z0, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]
  split
  · exact e19
  · split
    · exact e21
    · exact e20

/-- **One level of the recursion**: the contract for runs shorter than `N` with `S'` bytes of stack gives it for runs
shorter than `8 N` with `S' + 64`. -/
theorem median3_lt (hp : Placed code k) (hrec : Median3BSpecLt rt S' N) (hS' : S' + 64 ≤ S) :
    Median3BSpecLt rt S (8 * N) := by
  intro σ v ps key m0 ⟨hpre, hN⟩
  have hS : 64 ≤ S := by omega
  have hl : Kraken.label! median3Label = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  have tail : ∀ st, (∃ g, At2 k m0 64 (Out σ S m0) NoH md (PMd rt σ v ps.length) g st (rtRel σ.own)) →
      Eventually (step1 Host.exe) (Done rt S σ v ps m0) st := fun st ⟨_, hA⟩ =>
    Eventually.bind (md_step hp hS hpre hA) fun _ ⟨_, hA'⟩ => x_step hp hS hpre hA'
  refine Eventually.bind (e_step hp hrec hS' hpre hN) fun st h => ?_
  rcases h with h | ⟨_, hA⟩ | h
  · exact tail st h
  · refine Eventually.bind (k1_step hp hrec hS' hpre hN hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | h
    · refine Eventually.bind (k2_step hp hrec hS' hpre hN hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | h
      · exact Eventually.bind (k3_step hp hS hpre hA) tail
      · exact .done _ (.inr h)
    · exact .done _ (.inr h)
  · exact .done _ (.inr h)

/-- **The recursion's depth**: runs shorter than `8^d` with `64 d` bytes of stack. -/
theorem median3_pow (hp : Placed code k) : ∀ d S, 64 * d ≤ S → Median3BSpecLt rt S (8 ^ d)
  | 0, _, _ => fun _ _ _ _ _ ⟨hpre, hN⟩ => absurd hpre.2.2.2.1 (by rw [Nat.pow_zero] at hN; omega)
  | d + 1, S, hS => by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact median3_lt hp (median3_pow hp d (S - 64) (by omega)) (by omega)

/-- **`median3_rec<&LeafBlock>` meets its contract**, with `1408` bytes of stack. -/
theorem median3_spec (hp : Placed code k) (hS : 1408 ≤ S) : Median3BSpec rt S :=
  fun σ v ps key m hpre => median3_pow hp 22 S (by omega) σ v ps key m
    ⟨hpre, Nat.lt_of_lt_of_le (reg m .rcx).isLt (by norm_num)⟩

end

end

#guard_axioms median3_spec

end ProverAsm.Bus.X64.Sort.Median3B
