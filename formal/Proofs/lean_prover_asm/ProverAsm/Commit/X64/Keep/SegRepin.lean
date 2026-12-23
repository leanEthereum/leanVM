module

public import ProverAsm.Commit.X64.Keep.SegOwn

/-!
# `complete`'s call pinned again, after an arrival that fills its unit

After a `lock xadd` that fills its unit, other claims change memory before the claim climbs on, so the call of
`complete` from the `lock xadd` (`Complete.PA`, against the builder at the call's entry) no longer holds. The
machine is still at `complete`'s cut `cXa`, its frame unchanged; memory represents the model (`Rep`), where the
claim's task stands at the unit's group. `repin`: the call made again at the memory there, from the model's
builder, with the flags in memory (`completePreC` from `absorb`'s precondition at that memory), is at `cXa` with
`PA` (`At2.reanchorAt`; its template reads no memory). The group's facts are the model's (`groupOk_of_rep`), and
its unit counts the group (`units_of_node`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
  ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle LeanVM.Semantics

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64}
  {ups : List (BitVec 64)} {N cut : Nat} {Arena Free : BitVec 64 → Prop} {d0 : DataMem} {first0 : Nat}

/-- **The call `C` of `complete` made again** at memory `M`, from the builder `B` with the flags `fl`, its nodes
at `np` and counters at `up` and `ups`, on the group `n` nodes of `L` from `F`, pinned to `B`. -/
def repinCall (C : Complete.Call) (M : DataMem) (B : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fl : BitVec 64 × Nat) (L F n : Nat) : Complete.Call :=
  ⟨C.S, C.S0, { C.m0 with dmem := M }, B, np, up, ups, some fl, L, F, n, (· = B)⟩

/-- **`complete`'s call pinned again after an arrival that fills its unit**: at `complete`'s `cXa` in the call
`C` with only the direction flag known (`hA`), the return address unchanged (`hret`), `absorb`'s precondition at
the memory there for the model's builder `x.1` with the flags `fl` (`hpre`, entered at `m1`, from which `C`
was called: `hrsp`, `hrdi`), and a run's configuration `x` (`hR`, of any memory) where the claim's task stands at the unit's group
the ghosts name, with less than the first stage's fuel (`hls`, `hf`), and the ghosts' facts the `lock xadd` left,
the unit filled (`hfill`): the call made again there (`repinCall`) meets `PreC` and is at `cXa` with `PA`. -/
theorem repin {kq : Nat} {m1 : MachineData} {dn : Nat → Bool} {first : Nat} {xs : List K} {C : Complete.Call}
    (hp : Complete.PreC C) {Out : BitVec 64 → Prop} {Hc : (Nat → BitVec 64) → BitVec 64 → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 kq C.m0 Complete.fsz Out Hc Complete.cXa (fun _ d => d.df = false) g st)
    (hret : word st.data.dmem (rspOf C.m0) = g 16)
    (hrsp : rspOf C.m0 = rspOf m1 - BitVec.ofNat 64 Absorb.fsz) (hrdi : reg C.m0 .rdi = reg m1 .rdi)
    (hSc : C.S + Absorb.fsz ≤ S) {x : Conf} {fl : BitVec 64 × Nat}
    (hpre : Absorb.AbsorbPreW rt S 4 σ x.1 np up ups (some fl) dn first xs { m1 with dmem := st.data.dmem })
    (hpos : 0 < fl.2) {e : DataMem} {ls : Claim → MLoc}
    (hR : Rep cx p np uptr N cut d0 Arena Free first0 (e, ls) x) (hπ : cx.π = keccakF1600)
    {c : Claim} {t fuel : Nat}
    (hls : ls c t = some (.node fuel (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat)) (hf : fuel < 64)
    (h42 : g 42 = BitVec.ofNat 64 N) (h24 : cut ≤ (g 24).toNat ∧ (g 24).toNat ≤ Nat.log2 N)
    (h31 : (g 31).toNat = min unitNodes (N >>> (g 24).toNat)) (h32 : (g 32).toNat = (g 24).toNat)
    (h33 : (g 33).toNat < N >>> (g 24).toNat) (h41 : (g 41).toNat = (g 33).toNat % (g 31).toNat)
    (h64 : (g 44).toNat + (g 38).toNat < 2 ^ 64) (hfill : (g 44).toNat + (g 38).toNat = (g 31).toNat) :
    Complete.PreC (repinCall C st.data.dmem x.1 np up ups fl (g 24).toNat ((g 33).toNat - (g 41).toNat)
        (g 31).toNat) ∧
      At2 kq (repinCall C st.data.dmem x.1 np up ups fl (g 24).toNat ((g 33).toNat - (g 41).toNat)
          (g 31).toNat).m0 Complete.fsz
        (repinCall C st.data.dmem x.1 np up ups fl (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat).Out
        (repinCall C st.data.dmem x.1 np up ups fl (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat).Hx
        Complete.cXa
        (repinCall C st.data.dmem x.1 np up ups fl (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat).PA
        g st := by
  obtain ⟨d, pc⟩ := st
  simp only at hA hret hpre hR ⊢
  -- the call's entry facts, from `absorb`'s precondition at this memory
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := Absorb.completePreC hpre hSc
    (d1 := { C.m0 with dmem := d.dmem }) hp.df (fun _ h => h) hrsp (fun _ _ _ => rfl) rfl rfl
    (Absorb.apre_b hpre) (σ := σ) (d := C.m0) (fun h => by cases h) (fun _ hf => Option.some.inj hf) hpos hrdi
  have hpC : Complete.PreC (repinCall C d.dmem x.1 np up ups fl (g 24).toNat ((g 33).toNat - (g 41).toNat)
      (g 31).toNat) := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hp.stack⟩
  refine ⟨hpC, ?_⟩
  -- the model at the group
  have hx : x.2 t = .node fuel (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat :=
    (hR.2.2.2.2.1.1 c t _ hls).2.1
  obtain ⟨B0, Cc, B, φ, hrun⟩ := hR.2.2.2.2.2
  have hun := units_of_node hrun hx hf
  have hG := groupOk_of_rep hR hx
  rw [hπ] at hG
  have hN : x.1.numLeaves = N := hR.1.numLeaves_eq
  have hcut : x.1.cut = cut := hR.1.cut_eq
  have hfl := fuel_le_of_rep hR (.inl hx)
  obtain ⟨-, hfu, hcL, hpw, hal, hin, hmore⟩ := hG
  obtain ⟨-, hok⟩ := hmore 64 hfl
  have h17 : g 17 = rspOf C.m0 - BitVec.ofNat 64 Complete.fsz := hA.fixed.base_eq
  have h5 : g 5 = reg C.m0 .rdi := hA.fixed.regs .rdi
  have hreg : ∀ r, (Complete.cXa.regions g)[r]? =
      (Complete.rs2[r]?).map fun q : Nat × Nat => (g q.1, q.2) := Cut.regions_get _ _
  have hfac := (Complete.PreC.entry_facts hpC).1
  refine At2.reanchorAt hA cXa_memFree (fun _ h => h) (fun _ h => h) (fun _ _ => rfl) (fun _ _ _ _ => rfl) hret
    (fun r b n hb _ i hi => ?_) (fun r hr => by simp [Complete.cXa] at hr) ?_
  · rw [hreg] at hb
    match r, hb with
    | 0, hb =>
      simp only [Complete.rs2, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h17]
      exact (hfac (rspOf C.m0 - BitVec.ofNat 64 Complete.fsz, Complete.fsz + 8) List.mem_cons_self).2.2 i hi
    | 1, hb =>
      simp only [Complete.rs2, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h5]
      exact (hfac (reg C.m0 .rdi, 328) (List.mem_cons_of_mem _ List.mem_cons_self)).2.2 i hi
    | r + 2, hb => simp [Complete.rs2] at hb
  · -- `PA` at the model's builder
    have e : ((g 33).toNat - (g 41).toNat) / (g 31).toNat = (g 33).toNat / (g 31).toNat := by
      rw [h41]; exact Nat.div_eq_sub_mod_div.symm
    refine ⟨hA.p, by show g 42 = BitVec.ofNat 64 x.1.numLeaves; rw [hN]; exact h42,
      by show x.1.cut ≤ _; rw [hcut]; exact h24.1, by show _ ≤ Nat.log2 x.1.numLeaves; rw [hN]; exact h24.2,
      by show _ = min unitNodes (x.1.numLeaves >>> _); rw [hN]; exact h31, h32,
      by show _ < x.1.numLeaves >>> _; rw [hN]; exact h33, h41, h64, x.1, rfl,
      by rw [hfill, ← e]; exact hun, (Complete.PreC.mem0 hpC).1, fun _ _ => rfl, fun h => absurd hfill h,
      fun _ hne => ⟨64, rfl, hok, ?_, by show x.1.cut ≤ _; rw [hcut]; exact hcL, hpw, hal,
        by show _ ≤ x.1.numLeaves >>> _; rw [hN]; exact hin, hne, rfl⟩, fun _ hw => ?_⟩
    · unfold Complete.Fuel at hfu ⊢
      show Nat.log2 x.1.numLeaves - _ + 1 + _ ≤ 64
      rw [hN]
      omega
    · -- the whole level: `complete` climbs it to the root
      have hw' : (g 31).toNat = x.1.width (g 24).toNat := hw
      have hF0 : (g 33).toNat - (g 41).toNat = 0 := by
        have : (g 33).toNat - (g 41).toNat + (g 31).toNat ≤ N >>> (g 24).toNat := hin
        rw [hw', Builder.width, hN] at this
        omega
      refine ⟨?_, hw, by show x.1.cut ≤ _; rw [hcut]; exact hcL,
        by show _ ≤ Nat.log2 x.1.numLeaves; rw [hN]; exact h24.2, fun i hi => ?_, rfl⟩
      · show _ = complete keccakF1600 (63 + 1) x.1 (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat
        rw [complete, ite_eq_left hw']
      · rw [CompleteOk] at hok
        exact hok.1 i (by omega) (by omega)

end

end

#guard_axioms repin

end ProverAsm.Commit.X64.Keep
