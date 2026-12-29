module

public import ProverAsm.Bus.X64.LayoutTables.Tables.HFacts

/-!
# `tables`' phase H: `malloc` for JUMP's padding

From `h343` the code moves JUMP's flushes from the frame's 280 to 440 and calls `malloc(24 · len)` for JUMP's
padding, `len` JUMP's column count, `14` (`h343_step`): at `hMal` the block is null or a new live block of 336
bytes. (`len = 0`, the code's other path, cannot be.)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- After `malloc` for JUMP's padding: the length (ghost 24) `14`, the bytes (25) `336`; the block (23) null, or
a new live block of 336 bytes, 8-aligned; JUMP's flushes at the frame's 440. -/
def PMal [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => g 24 = 14 ∧ g 25 = 336 ∧ ((g 23 = 0 ∧ HFacts rt σ0 m0 440 [] g d) ∨
    (g 23 ≠ 0 ∧ (g 23).toNat % 8 = 0 ∧ HFacts rt σ0 m0 440 [(g 23, 336)] g d))

theorem padBytes_eval [Kraken.Labels] {env : Env} (h : env.load 0 888 8 = 14) : padBytes.eval env = 336 := by
  simp only [padBytes, Sym.eval, h]
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **RSP 8 into the frame is 16-aligned**: `alignedH`'s facts at a cut whose frame is the entry's. -/
theorem aligned_ok (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {c : Cut2} (hc : Std0 c = true)
    {g : Nat → BitVec 64} {d : MachineData} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 2064) :
    ∀ q ∈ alignedH, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h16 := (pre_parts hpre).2.1
  have hb : (c.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 2064 := by
    rw [Env.base_eq (region_get (k := k) (g := g) (d := d) hc (i := 0) (by decide))]
    exact h17
  have hlo := rsp_sub (x := rspOf m0) (n := 2064) (by omega)
  intro q hq
  simp only [alignedH, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 ((16 * j + 8 : Nat) : Int))
    (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, hb, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
  omega

/-- **From `h343` to `hMal`**: JUMP's flushes moved, `malloc(336)` for JUMP's padding. -/
theorem h343_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 h343 (HFacts rt σ0 m0 280 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 hMal (PMal rt σ0 m0) g' st') st := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hdf, ⟨h22, h22a⟩, σ, s, hrt, hperm, hnb, ht⟩ := hA.p
  have hstd : Std0 h343 = true := by decide
  have h17 := (base0 hA hstd).1
  set E0 := h343.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 2064, 2072) := frame_region hA hstd
  -- JUMP's column count, the frame's 888
  have hu : UsizeAt st.data.dmem (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 888) 14 := by
    have := ht.2.2.2.2.2.1.1.2.2.1
    rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hlen : E0.load 0 888 8 = 14 := by
    have hmap : Mapped E0.mem0 (E0.base 0 + BitVec.ofNat 64 888) 8 := fun i hi => by
      show (st.data.dmem.get? _).isSome = true
      rw [Env.base_eq hb0, bytes_of_usizeAt hu i hi]
      rfl
    rw [load_word hmap, Env.base_eq hb0]
    exact word_of_usizeAt hu
  have hlive : ∀ x ∈ hBlocks g s, x ∈ σ.live := fun x hx => hperm.mem_iff.mpr (by simp [hx])
  have h6 : (h343.regions g)[6]? = some (g 22, 624) := rfl
  have hblk : ∀ r, 6 ≤ r → ∀ b n, (h343.regions g)[r]? = some (b, n) →
      ∃ x ∈ σ.live, ∀ i < n, InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
    intro r hr b n hb
    have hr7 : r < 7 := by
      have := regions_lt (B := h343.toCut) (g' := g) hb
      have : h343.rs.length = 7 := rfl
      omega
    obtain rfl : r = 6 := by omega
    rw [h6, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨(g 22, 624), hlive _ (by simp [hBlocks]), fun i hi => inRange_add hi⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wH343 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no columns: JUMP has fourteen
    exfalso
    have h0 : E0.load 0 888 8 = 0 := (zero_test (.load 0 888 8) hc.1).mp rfl
    rw [hlen] at h0
    exact absurd h0 (by decide)
  · have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 2064 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) h343_regs.1]
      show E0.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hw : writesWithin wH343.S1 [(0, 0, 2064)] = true := callOk2_within h343_call
    have hs1 := hm.sameOutside_within hA.wf hw
    have hrt1 : RtOk rt σ0 m0 σ st1.data :=
      RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha =>
        lim_safe hpre hS hA hstd hrt (lim := [(0, 0, 2064)]) (by decide) hblk ha
    have hPc := rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt1
    refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by
        rw [show reg st1.data .rdi = _ from hm.regs .rdi padBytes h343_regs.2.1, padBytes_eval hlen]; decide,
      hm.df.trans hdf⟩ rfl
      (σ := σHMal) (res := [(.rax, 23)]) (resM := []) (p := 7) (lim := [(0, 0, 2064)]) (clim := []) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      h343_call ?_) fun st2 h => ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    have hk2 : KeptRel (rtRel σ.own) st1.data.dmem st2.data.dmem := hpost.keep
    have hrdi : (reg st1.data .rdi).toNat = 336 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi padBytes h343_regs.2.1, padBytes_eval hlen]
      rfl
    rw [hrdi] at hal
    have hL : ∀ x ∈ hBlocks g s, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx =>
      (hnb x (by simpa using hx)).kept hk1
    have hnotMine : ∀ {p}, InRegions s.blocks p → ¬Mine σ0 S m0 p := fun hp =>
      (newBlk_byte (S := S) (fun x hx => hnb x (by simp [hBlocks, hx])) hp).2.2.1
    -- the leaf: JUMP's flushes copied from 280 to 440, the other records left alone
    have hwr := h343_writes
    simp only [Bool.and_eq_true, List.all_eq_true] at hwr
    obtain ⟨hcp, hun⟩ := hwr
    have hmap : Mapped E0.mem0 (E0.base 0 + BitVec.ofNat 64 280) (8 * 6) := fun i hi => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 (280 + i) (by omega)
    have hf := copy_same hm hb0 (by decide) hcp hmap
    rw [Env.base_eq hb0] at hf
    have ht1 : HTables st1.data.dmem (rspOf m0 - BitVec.ofNat 64 2064) 440 s :=
      ht.move (fun p hp => hs1 p fun hl => hnotMine hp (frame_lim hpre hS hA hstd (by decide) hl))
        (fun q hq => untouched_same hm hb0 (by
          simp only [recsH, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (hun q hq)) hf
    -- the call
    have hR := fun {a} h => rc_apart hpre hSr hrsp hk0 hrt1 hL (fun x hx => hlive x hx) (a := a) h
    have ht2 := HTables.keep hpre hS ht1 (by decide) hpost.frame fun a h =>
      ⟨(hR h).1, fun hp => (hR h).2 (by obtain ⟨x, hx, hxa⟩ := hp; exact ⟨x, List.mem_cons_of_mem _ hx, hxa⟩)⟩
    have hown2 : ∀ a, σ1.own a → σ.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
      rcases hpost.owns a h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim
    have hrt2 := RtOk.of_post_rt hk0 hpost hal.2.2 hrt1
    have hold : ∀ x ∈ hBlocks g s, NewBlk σ0 m0 σ1 st2.data x.1 x.2 := fun x hx =>
      (hL x hx).step_rt hk2 hown2 fun i hi => ((hL x hx).2.2 i hi).2
    refine ⟨CallEff.of_rt hpost hk0 hrt1.2 (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_out hpre hSr hrsp h).1) (fun a h => h.elim)
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      aligned_ok hpre hS (c := hMal) (by decide) (show g 17 = _ from h17),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 23)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)),
      show E0.load 0 888 8 = 14 from hlen, padBytes_eval hlen, ?_⟩
    · -- the callee's footprint misses the regions
      have hr7 : r < 7 := by
        have := regions_lt (B := h343.toCut) (g' := g) hr
        have : h343.rs.length = 7 := rfl
        omega
      rcases Nat.lt_or_ge r 6 with h6' | h6'
      · exact (hR (Or.imp_right (fun h => Or.imp_right .inl h) h)).1 (reg_mine hpre hS hA hstd h6' hr i hi)
      · obtain rfl : r = 6 := by omega
        rw [show E0.regions[6]? = some (g 22, 624) from h6, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact (hR (Or.imp_right (fun h => Or.imp_right .inl h) h)).2
          ⟨(g 22, 624), by simp [hBlocks], inRange_add hi⟩
    · -- the block: null, or a new live block
      have hB : ∀ s, hBlocks (gC σHMal [(.rax, 23)] [] (h343.envAt k g st.data) st2.data) s = hBlocks g s :=
        fun _ => rfl
      have h23 : gC σHMal [(.rax, 23)] [] (h343.envAt k g st.data) st2.data 23 = reg st2.data .rax := rfl
      simp only [HFacts, Stage, hB, h23]
      rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
      · refine .inl ⟨h0, hdf2, ⟨h22, h22a⟩, σ1, s, hrt2, ?_, fun x hx => hold x (by simpa using hx), ht2⟩
        rw [hl2]
        exact hperm
      · refine .inr ⟨h0, hal8 3 (by decide) (by decide), hdf2, ⟨h22, h22a⟩, σ1, s, hrt2, ?_, fun x hx => ?_, ht2⟩
        · rw [hl2]
          exact (by simpa using hperm.cons (reg st2.data .rax, 336))
        · rcases List.mem_append.mp hx with hx | hx
          · rw [List.mem_singleton] at hx
            subst hx
            refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
            rcases (hH.2.2 i hi).1 with h | h | h
            · exact hrt1.2 _ h
            · exact hk0.isNoneRt h
            · exact h.elim
          · exact hold x hx

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
