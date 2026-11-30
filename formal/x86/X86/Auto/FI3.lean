module

public import X86.Auto.FI3Cuts
public import X86.Auto.Frame
public import X86.Auto.Vc
public import X86.Pilot.FI3
public meta import X86.Auto.FI3Cuts
public meta import X86.Sym

/-!
# `Vec<Coord>::from_iter` by autoproof: the entry

`X86.Pilot.FI3`'s contract over `FI3Cuts`' inferred cuts. The outer ranges are the allocator's window below the frame
(`coord`'s deepest stack, `cw`) and the registry; bytes `coord` allocates join them (`At2H.callFresh`). The entry
returns the empty `Vec` (`n = 0`), traps on overflow (refuted by the contract's bound) or calls `__rust_alloc`, its
block the buffer (`InvA`).
-/

namespace X86.Auto.FI3

open X86 X86.Sym X86.Cfg X86.Code.F.From_iter_1798d114 X86.Pilot.FI3 X86.Pilot.CoordModel X86.Alloc X86.AllocModel
  X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

sym_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S

variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- The window below the frame: `coord`'s deepest stack. -/
noncomputable abbrev cw (m : MachineData) : Nat := 112 * dM m + 144

/-- The outer ranges: the window, the registry. -/
noncomputable abbrev OF (m : MachineData) : List (BitVec 64 × Nat) := allocO m 128 (cw m)

omit [XHost] in
theorem winF : winBase m 128 (cw m) = F m := by
  unfold winBase F nF cw
  rw [show stack + (112 * dM m + 144) + 128 = 112 * dM m + stack + 272 by omega]

theorem win (hpre : Pre m) : AllocWin m 128 (cw m) := by
  have hn : stack + cw m + 128 = nF m := by unfold nF cw; omega
  refine ⟨by rw [hn]; exact hpre.kLo, ?_, ?_, ?_, hpre.df⟩
  · rw [winF]
    exact fun i hi => hpre.kMap i (by omega)
  · rw [winF, hn]
    exact hpre.kNw
  · rw [winF, hn]
    exact hpre.kG

/-- After `__rust_alloc`: the count, the slice, the closure, the buffer fresh at the entry. -/
def InvA (m : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  (g 19).toNat = nOf m ∧ g 20 = qOf m ∧ g 21 = cpOf m ∧ 0 < nOf m ∧
    ∀ i < 32 * nOf m, X86.Pilot.Coord.Yf m (g 22 + BitVec.ofNat 64 i)

/-! ## The entry -/

theorem entryA (hpre : Pre m) :
    At2H k m 128 (OF m) cE (fun _ _ => True) (entryG m 128 []) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3⟩ := geo hpre
  have h272 : 272 ≤ nF m := by unfold nF; omega
  have hw : (F m).toNat + (stack + cw m) = (B m).toNat := by unfold nF cw at *; omega
  have := hpre.kLo
  have := hpre.iF
  have := hpre.oF
  have := hpre.io
  have := hpre.iG
  have := hpre.oG
  have := hpre.kG
  have := hpre.iNw
  have := hpre.oNw
  have := base_nw (self := ‹AllocModel›)
  unfold Apart NoWrap at *
  refine entryO (Env.wf_of ⟨⟨kmap hpre (Kept.refl _), (by unfold NoWrap; omega : NoWrap (B m) 136)⟩,
    ⟨hpre.iMap, hpre.iNw⟩, ⟨hpre.oMap, hpre.oNw⟩, trivial⟩ (by
      show List.Pairwise _ [(B m, 136), (itOf m, 24), (outOf m, 24)]
      refine .cons (fun e he => ?_) (.cons (fun e he => ?_) (.cons (fun _ h => absurd h List.not_mem_nil) .nil))
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      all_goals rcases he with rfl | rfl <;> (unfold Apart; dsimp only; omega))) (fun r b n hb o ho => ?_)
    (win hpre).onw
  simp only [OF, allocO, winF, List.mem_cons, List.not_mem_nil, or_false] at ho
  have hb' : [(B m, 136), (itOf m, 24), (outOf m, 24)][r]? = some (b, n) := hb
  unfold Apart
  rcases r with _ | _ | _ | r <;> simp at hb' <;> obtain ⟨rfl, rfl⟩ := hb' <;> rcases ho with rfl | rfl <;>
    (try dsimp only) <;> omega

theorem ldE (hpre : Pre m) {o : Nat} (ho : o + 8 ≤ 24) :
    (Sym.load 1 o 8).eval (cE.envAt k (entryG m 128 []) m) = word m.dmem (itOf m + BitVec.ofNat 64 o) :=
  ev_load rfl hpre.iMap ho

/-- The slice's bytes, `24 n`. -/
theorem lenE (hpre : Pre m) : (lenS.eval (cE.envAt k (entryG m 128 []) m)).toNat = 24 * nOf m := by
  show (BinOp.apply .sub .W64 _ _).toNat = _
  rw [ap_sub, ldE hpre (o := 8) (by decide), ldE hpre (o := 0) (by decide)]
  rw [show itOf m + BitVec.ofNat 64 0 = itOf m from BitVec.add_zero _]
  exact len24 hpre.d24

/-- **The entry**: the empty `Vec` for `n = 0`, else `__rust_alloc`'s block (the overflow trap refuted). -/
theorem entry (hp : Placed code k)
    (hra : Spec (Labels.label allocL) X86.Pilot.RustAlloc.Pre (NonNull X86.Pilot.RustAlloc.Post)) (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ ∃ g, At2H k m 128 (OF m) cA (InvA m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE : At2H k m 128 (OF m) cE _ _ _ := entryA hpre
  have hl := lenE (k := k) hpre
  refine hE.walk hp wE (by walk_ret) ?_
  auto_leaves
    (refine leafRetW hE (ws := [2]) (by decide +kernel) fun st' hm hc h1 h2 h3 h4 => .inl ⟨h1, h2, ?_⟩
     have hn : nOf m = 0 := (eC_iff hl hc.1).mp rfl
     have hlen := hpre.len
     have hw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
         (loadSym wE.S0.mem 2 o 8).eval (cE.envAt k (entryG m 128 []) m) := fun o ho =>
       Sym.Match.word hm hE.wf rfl rfl ho
     refine ⟨?_, ?_, ?_, h4.mono fun a h => ?_, h3⟩
     · rw [← BitVec.add_zero (outOf m), ← show BitVec.ofNat 64 0 = 0#64 from rfl, hw 0 (by decide), hn]
       rfl
     · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hw 16 (by decide), hn]
       rfl
     · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hw 8 (by decide)]
       exact ⟨fun _ => rfl, by unfold NoWrap; rw [hn, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _),
         fun i hi => absurd hi (by omega),
         fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega)⟩
     · rcases h with h | ⟨r, hr, b, n, hb, h⟩
       · rcases foot_allocO0 (win hpre) h with h | h | ⟨o, ho, _⟩
         · rw [winF, show stack + cw m + 128 = nF m by unfold nF cw; omega] at h
           exact .inr (.inl h)
         · exact .inr (.inr (.inl h))
         · exact absurd ho List.not_mem_nil
       · rw [List.mem_singleton] at hr
         subst hr
         have hb' : some (outOf m, 24) = some (b, n) := hb
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
         exact .inl h)
    (exact leafNo fun hc => absurd ((eC_iff hl hc.1).mpr ((zC_iff hl hpre.n32 hc.2.1).mp rfl)) (by decide))
    (refine fun st1 ⟨hm, hc, hpc⟩ => Eventually.mono (At2H.rustAlloc hE (win hpre) (by unfold cw; omega)
       (relinE_match named cE.toCut cA.toCut hm) hpc hra (σ0 := named) (res := [(.rax, 22)]) (resM := [])
       (lim := limOf wE.S2) rfl (by decide +kernel) (by decide +kernel) ?_ fun st2 hq => ?_) fun st2 h => .inr ⟨_, h⟩
     · rw [X86.Pilot.RustAlloc.alignOf, reg, hm.regs .rsi (.lit 8) (by decide +kernel), ev_lit]
       rfl
     · have hn0 : 0 < nOf m := Nat.pos_of_ne_zero fun h0 => absurd ((zC_iff hl hpre.n32 hc.1).mpr h0) (by decide)
       have hsz : X86.Pilot.RustAlloc.sizeOf st1.data = 32 * nOf m := by
         have := hpre.n32
         rw [X86.Pilot.RustAlloc.sizeOf, reg, hm.regs .rdi s32 (by decide +kernel), s32_eval hl, BitVec.toNat_ofNat]
         omega
       obtain ⟨⟨-, hok2, -⟩, h0⟩ := hq
       obtain ⟨⟨hnw, hnone, hmap, hreg⟩, -, -, -⟩ := hok2 h0
       rw [hsz] at hnw hnone hmap hreg
       simp only [reg] at hnw hnone hmap hreg
       have hk1 := hE.kept.trans (hm.kept hE.wf)
       have h0 : (Sym.load 1 0 8).eval (cE.envAt k (entryG m 128 []) m) = qOf m := by
         rw [ldE hpre (by decide), show itOf m + BitVec.ofNat 64 0 = itOf m from BitVec.add_zero _]
         rfl
       have h8 : (Sym.load 1 8 8).eval (cE.envAt k (entryG m 128 []) m) = eOf m := ldE hpre (by decide)
       have h16 : (Sym.load 1 16 8).eval (cE.envAt k (entryG m 128 []) m) = cpOf m := ldE hpre (by decide)
       refine ⟨?_, aliases_var (by decide +kernel) _ _ _, ?_⟩
       · rw [show cA.heap.drop cE.heap.length = [buf] by decide +kernel, hsz]
         have := hpre.n32
         auto_vc [heapOf, buf, reg, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, h0, h8, nOf]
       · auto_vc [InvA, h0, h8, h16, nOf]
         intro i hi
         refine ⟨?_, fun hin => not_in_apart hnw base_nw hreg ?_ hin⟩
         · cases h : m.dmem.get? (st2.data.regs.get64 .rax + BitVec.ofNat 64 i) with
           | none => rfl
           | some v =>
             have := hk1 _ (by rw [h]; rfl)
             rw [hnone i (by omega)] at this
             cases this
         · have := hpre.n32
           show (_ + BitVec.ofNat 64 i - _).toNat < _
           auto_bv)
    (exact leafNo fun hc => absurd (hc.1.symm.trans (ovf_true hl hpre.n32)) (by decide))

end

end X86.Auto.FI3
