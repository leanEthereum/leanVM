module

public import ProverAsm.Bus.X64.LayoutOf.Body.SegB
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the framework's blocks, closed

`step294`: the last pull written, the six blocks that the code wrote become `frameworkPush` and `frameworkPull` in
closed blocks. `frame_run`: the whole of this part.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout (Coord Block frameworkPush frameworkPull bytecodeBlock)

set_option Elab.async false

@[expose] public section

/-- The heap blocks once the framework's blocks are there. -/
def bxF (g : Nat → BitVec 64) : List Blk := hbP g ++ hbQ g ++ [(g 44, 160), (g 47, 160), (g 42, 48)]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr lb lm : Nat} {σ0 : RtState} {rows : Vector Nat 6} {m0 : MachineData}
  {Stp : MachineState → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem bxF_perm (g : Nat → BitVec 64) : (bxF g ++ []).Perm ([(g 86, 32 * (g 85).toNat), (g 81, 32 * (g 80).toNat),
    (g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160), (g 48, 192), (g 76, 192)]) := by
  have h : [3, 7, 1, 5, 8, 0, 4, 6, 2].Perm [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  exact h.map fun i ↦ [(g 86, 32 * (g 85).toNat), (g 81, 32 * (g 80).toNat), (g 42, 48), (g 41, 96), (g 44, 160),
    (g 45, 96), (g 47, 160), (g 48, 192), (g 76, 192)].getD i (0, 0)

omit [Host] in
/-- **The framework's blocks from their words.** -/
theorem fw_of {d : DataMem} (hG : GhB rows lb lm g) (h3' : (g 3).toNat = lm) (hP : BcP lb g d) (hQ : BcQ lb g d)
    (hne : ∀ b ∈ bxF g, b.1 ≠ 0) {ev : Sym → BitVec 64}
    (hl : ∀ n : Nat, n < 2 ^ 64 → (ev (.lit n)).toNat = n) (hv : ∀ j, ev (.var j) = g j)
    (h13 : ev (.ptr 13 0) = g 41) (h15 : ev (.ptr 15 0) = g 45) (h17 : ev (.ptr 17 0) = g 48)
        (h18 : ev (.ptr 18 0) = g 76)
    (W13 : ∀ o v, (⟨13, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off (g 41) o) (ev v).toNat)
    (W14 : ∀ o v, (⟨14, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off (g 44) o) (ev v).toNat)
    (W15 : ∀ o v, (⟨15, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off (g 45) o) (ev v).toNat)
    (W16 : ∀ o v, (⟨16, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off (g 47) o) (ev v).toNat)
    (W17 : ∀ o v, (⟨17, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off (g 48) o) (ev v).toNat)
    (W18 : ∀ o v, (⟨18, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off (g 76) o) (ev v).toNat) :
    Fw rows lb lm (hbP g) (hbQ g) g d := by
  obtain ⟨⟨hT, hal, hc⟩, hpw⟩ := hG
  obtain ⟨⟨p0, p1, p2, p3, p4, p5⟩, hpc⟩ := hP
  obtain ⟨⟨q0, q1, q2, q3, q4, q5⟩, hqc⟩ := hQ
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have h49 : (g 49).toNat = 2 ^ lm := hc (49, 2 ^ lm) (by simp)
  -- the words, by kind
  have L : ∀ {b : BitVec 64} {r : Nat}, (∀ o v, (⟨r, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off b o) (ev v).toNat) →
      ∀ (o n : Nat), (⟨r, o, 8, .lit n⟩ : Write) ∈ wsE → n < 2 ^ 64 → UsizeAt d (off b o) n := fun h o n hm hn ↦ by
    have := h o _ hm
    rwa [hl n hn] at this
  have V : ∀ {b : BitVec 64} {r : Nat}, (∀ o v, (⟨r, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off b o) (ev v).toNat) →
      ∀ (o j : Nat), (⟨r, o, 8, .var j⟩ : Write) ∈ wsE → UsizeAt d (off b o) (g j).toNat := fun h o j hm ↦ by
    have := h o _ hm
    rwa [hv] at this
  have hst : ∀ {b : BitVec 64} {r : Nat} {v : Sym} {c : LeanVM.Parameters.K},
      (∀ o v, (⟨r, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d (off b o) (ev v).toNat) → (∀ w ∈ stW r v, w ∈ wsE) →
      c.lane = (ev v).toNat.toUInt64 →
      LCoordsAt d b [.const LeanVM.Protocol.Verifier.sepState.c0, .const c, .const 1] := fun {b r v c} h hm hcv ↦ by
    refine lcoordsAt_of fun i hi ↦ ?_
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ =>
      rw [hz]
      have h0 := L h 0 0 (hm _ (by simp [stW, coW])) (by decide)
      rw [hz] at h0
      exact constAt h0 (L h 8 1 (hm _ (by simp [stW, coW])) (by decide)) (by decide +kernel)
    | 1, _ => exact constAt (L h 32 0 (hm _ (by simp [stW, coW])) (by decide)) (by
        rw [off_off]
        exact h 40 v (hm _ (by simp [stW, coW]))) hcv
    | 2, _ => exact constAt (L h 64 0 (hm _ (by simp [stW, coW])) (by decide)) (by
        rw [off_off]
        exact L h 72 1 (hm _ (by simp [stW, coW])) (by decide)) (by decide +kernel)
  have c17 : LCoordsAt d (g 48) [.const LeanVM.Protocol.Verifier.sepMem.c0, .index, .const 1, .col 0, .col 1, .col 2] :=
      by
    refine lcoordsAt_of fun i hi ↦ ?_
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ =>
      rw [hz]
      have h0 := L W17 0 0 (by simp [wsE, mpW, coW]) (by decide)
      rw [hz] at h0
      exact constAt h0 (L W17 8 2 (by simp [wsE, mpW, coW]) (by decide)) (by decide +kernel)
    | 1, _ => exact indexAt (L W17 32 4 (by simp [wsE, mpW]) (by decide))
    | 2, _ => exact constAt (L W17 64 0 (by simp [wsE, mpW, coW]) (by decide)) (by
        rw [off_off]
        exact L W17 72 1 (by simp [wsE, mpW, coW]) (by decide)) (by decide +kernel)
    | 3, _ => exact colAt (L W17 96 1 (by simp [wsE, mpW, coW]) (by decide)) (by
        rw [off_off]
        exact L W17 104 0 (by simp [wsE, mpW, coW]) (by decide))
    | 4, _ => exact colAt (L W17 128 1 (by simp [wsE, mpW, coW]) (by decide)) (by
        rw [off_off]
        exact L W17 136 1 (by simp [wsE, mpW, coW]) (by decide))
    | 5, _ => exact colAt (L W17 160 1 (by simp [wsE, mpW, coW]) (by decide)) (by
        rw [off_off]
        exact L W17 168 2 (by simp [wsE, mpW, coW]) (by decide))
  have c18 : LCoordsAt d (g 76) [.const LeanVM.Protocol.Verifier.sepMem.c0, .index, .col 3, .col 0, .col 1, .col 2] :=
      by
    refine lcoordsAt_of fun i hi ↦ ?_
    simp only [List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ =>
      rw [hz]
      have h0 := L W18 0 0 (by simp [wsE, mqW, coW]) (by decide)
      rw [hz] at h0
      exact constAt h0 (L W18 8 2 (by simp [wsE, mqW, coW]) (by decide)) (by decide +kernel)
    | 1, _ => exact indexAt (L W18 32 4 (by simp [wsE, mqW]) (by decide))
    | 2, _ => exact colAt (L W18 64 1 (by simp [wsE, mqW, coW]) (by decide)) (by
        rw [off_off]
        exact L W18 72 3 (by simp [wsE, mqW, coW]) (by decide))
    | 3, _ => exact colAt (L W18 96 1 (by simp [wsE, mqW, coW]) (by decide)) (by
        rw [off_off]
        exact L W18 104 0 (by simp [wsE, mqW, coW]) (by decide))
    | 4, _ => exact colAt (L W18 128 1 (by simp [wsE, mqW, coW]) (by decide)) (by
        rw [off_off]
        exact L W18 136 1 (by simp [wsE, mqW, coW]) (by decide))
    | 5, _ => exact colAt (L W18 160 1 (by simp [wsE, mqW, coW]) (by decide)) (by
        rw [off_off]
        exact L W18 168 2 (by simp [wsE, mqW, coW]) (by decide))
  -- a `Block` from its words
  have B : ∀ {a q : BitVec 64} {b : Block} {c : Nat}, UsizeAt d a c → UsizeAt d (off a 8) q.toNat →
      UsizeAt d (off a 16) b.coords.length → UsizeAt d (off a 24) b.kappa → UsizeAt d (off a 32) b.rows →
      b.coords.length ≤ c → 32 * c < 2 ^ 63 → 0 < b.coords.length → q ≠ 0 → Al8 q → b.coords.all flatC = true →
      LCoordsAt d q b.coords → BlkAt d a b [(q, 32 * c)] := fun h0 h1 h2 h3 h4 hc hc' hp hq hal hf hco ↦
    blkAt_flat h0 h1 h2 h3 h4 hc (by omega) (by omega) hq hal hf hco
  refine ⟨hT, hc (43, 4) (by simp), hc (46, 4) (by simp), hal 44 (by simp), hal 47 (by simp), ?_, ?_⟩
  · refine ⟨[(g 41, 96)], [(g 48, 192), (g 81, 32 * (g 80).toNat)], rfl, ?_, [(g 48, 192)], [(g 81, 32 * (g 80).toNat)],
        rfl,
      ?_, blksAt_one ?_⟩
    · have h0 := L W14 0 3 (by simp [wsE, sbW, blW]) (by decide)
      rw [hz] at h0
      have h1 := W14 8 _ (show (⟨14, 8, 8, .ptr 13 0⟩ : Write) ∈ wsE by simp [wsE, sbW, blW])
      rw [h13] at h1
      exact B (c := 3) h0 h1 (L W14 16 3 (by simp [wsE, sbW, blW]) (by decide))
        (L W14 24 0 (by simp [wsE, sbW, blW]) (by decide)) (L W14 32 1 (by simp [wsE, sbW, blW]) (by decide))
            (Nat.le_refl 3)
        (by decide) (Nat.succ_pos 2) (hne (g 41, 96) (by simp [bxF, hbP])) (hal 41 (by simp)) rfl
        (hst W13 (v := .lit 1) (fun w hw ↦ by simp [wsE, hw]) (by rw [hl 1 (by decide)]; rfl))
    · have h1 := W14 48 _ (show (⟨14, 48, 8, .ptr 17 0⟩ : Write) ∈ wsE by simp [wsE, mbW, blW])
      rw [h17] at h1
      have h3 := V W14 64 3 (by simp [wsE, mbW, blW])
      have h4 := V W14 72 49 (by simp [wsE, mbW, blW])
      rw [h49] at h4
      rw [h3'] at h3
      exact B (c := 6) (L W14 40 6 (by simp [wsE, mbW, blW]) (by decide)) (by rw [off_off]; exact h1)
        (by rw [off_off]; exact L W14 56 6 (by simp [wsE, mbW, blW]) (by decide)) (by rw [off_off]; exact h3)
        (by rw [off_off]; exact h4) (Nat.le_refl 6) (by decide) (Nat.succ_pos 5) (hne (g 48, 192) (by simp [bxF, hbP]))
        (hal 48 (by simp)) rfl c17
    · rw [off_off]
      have h0 := V W14 80 80 (by simp [wsE, blW])
      have h1 := V W14 88 81 (by simp [wsE, blW])
      have h2 := V W14 96 82 (by simp [wsE, blW])
      have h3 := V W14 104 83 (by simp [wsE, blW])
      have h4 := V W14 112 84 (by simp [wsE, blW])
      rw [p3] at h2
      rw [p4] at h3
      rw [p5] at h4
      exact B h0 (by rw [off_off]; exact h1) (by rw [off_off]; exact h2) (by rw [off_off]; exact h3)
        (by rw [off_off]; exact h4) p0 p1 (Nat.succ_pos 15)
            (hne (g 81, 32 * (g 80).toNat) (by simp [bxF, hbP])) p2 rfl hpc
  · refine ⟨[(g 45, 96)], [(g 76, 192), (g 86, 32 * (g 85).toNat)], rfl, ?_, [(g 76, 192)], [(g 86, 32 * (g 85).toNat)],
        rfl,
      ?_, blksAt_one ?_⟩
    · have h0 := L W16 0 3 (by simp [wsE, sbW, blW]) (by decide)
      rw [hz] at h0
      have h1 := W16 8 _ (show (⟨16, 8, 8, .ptr 15 0⟩ : Write) ∈ wsE by simp [wsE, sbW, blW])
      rw [h15] at h1
      exact B (c := 3) h0 h1 (L W16 16 3 (by simp [wsE, sbW, blW]) (by decide))
        (L W16 24 0 (by simp [wsE, sbW, blW]) (by decide)) (L W16 32 1 (by simp [wsE, sbW, blW]) (by decide))
            (Nat.le_refl 3)
        (by decide) (Nat.succ_pos 2) (hne (g 45, 96) (by simp [bxF, hbQ])) (hal 45 (by simp)) rfl
        (hst W15 (v := .var 51) (fun w hw ↦ by simp [wsE, hw])
            (by rw [hv, ← hpw, ProverAsm.Bus.X64.toUInt64_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl))
    · have h1 := W16 48 _ (show (⟨16, 48, 8, .ptr 18 0⟩ : Write) ∈ wsE by simp [wsE, mbW, blW])
      rw [h18] at h1
      have h3 := V W16 64 3 (by simp [wsE, mbW, blW])
      have h4 := V W16 72 49 (by simp [wsE, mbW, blW])
      rw [h49] at h4
      rw [h3'] at h3
      exact B (c := 6) (L W16 40 6 (by simp [wsE, mbW, blW]) (by decide)) (by rw [off_off]; exact h1)
        (by rw [off_off]; exact L W16 56 6 (by simp [wsE, mbW, blW]) (by decide)) (by rw [off_off]; exact h3)
        (by rw [off_off]; exact h4) (Nat.le_refl 6) (by decide) (Nat.succ_pos 5) (hne (g 76, 192) (by simp [bxF, hbQ]))
        (hal 76 (by simp)) rfl c18
    · rw [off_off]
      have h0 := V W16 80 85 (by simp [wsE, blW])
      have h1 := V W16 88 86 (by simp [wsE, blW])
      have h2 := V W16 96 87 (by simp [wsE, blW])
      have h3 := V W16 104 88 (by simp [wsE, blW])
      have h4 := V W16 112 89 (by simp [wsE, blW])
      rw [q3] at h2
      rw [q4] at h3
      rw [q5] at h4
      exact B h0 (by rw [off_off]; exact h1) (by rw [off_off]; exact h2) (by rw [off_off]; exact h3)
        (by rw [off_off]; exact h4) q0 q1 (Nat.succ_pos 15)
            (hne (g 86, 32 * (g 85).toNat) (by simp [bxF, hbQ])) q2 rfl hqc

/-- The end of this part. -/
theorem step294 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0)
    (hA : AtB k 13 rt S σ0 m0 b294 (fun g ↦ [(g 86, 32 * (g 85).toNat), (g 81, 32 * (g 80).toNat), (g 42, 48)])
      (fun g d ↦ GhB rows lb lm g ∧ BcP lb g d ∧ BcQ lb g d) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtB k 13 rt S σ0 m0 d305 bxF
      (fun g d ↦ Fw rows lb lm (hbP g) (hbQ g) g d) g st) st := by
  obtain ⟨-, -, h3, -⟩ := C.lbE hA
  obtain ⟨σ, H⟩ := hA.p
  have hG := (H.box _ fun _ _ ↦ rfl).1.1
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v294 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, AtB.edge (B := d305) (σs := _) (bx' := bxF)
        (P' := fun g d ↦ Fw rows lb lm (hbP g) (hbQ g) g d) C hA hm hpc ok294 ck294 fun σ H ↦ ?_⟩,
      fun st1 ⟨hm, hc, hpc⟩ ↦ (cap_dead (env := b294.envAt k g st.data) (hG.2.2 (46, 4) (by simp)) (by decide)
        hc.1).elim, trivial⟩
  have hb : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (b294.regions g)[r]? = some (b, n) →
      (Sym.ptr r 0).eval (b294.envAt k g st.data) = b := fun {r b n} h ↦ by
    show (b294.envAt k g st.data).base r + BitVec.ofInt 64 0 = b
    rw [Env.base_eq (env := b294.envAt k g st.data) h]
    exact BitVec.add_zero _
  have hgg : gOf [(44, .ptr 14 0), (47, .ptr 16 0)] (b294.envAt k g st.data) = g := by
    funext j
    by_cases h1 : j = 44
    · subst h1
      exact hb (r := 14) rfl
    by_cases h2 : j = 47
    · subst h2
      exact hb (r := 16) rfl
    unfold gOf sv
    rw [List.lookup_cons, beq_false_of_ne h1, List.lookup_cons, beq_false_of_ne h2]
    rfl
  rw [hgg]
  have hpm := bxF_perm g
  refine H.move hpm fun d' hd' ↦ ?_
  have hsub : ∀ b ∈ [(g 86, 32 * (g 85).toNat), (g 81, 32 * (g 80).toNat), (g 42, 48)] ++ blks 13 b294 g, b ∈ bxF g :=
    fun b hb ↦ by
      have := hpm.mem_iff.mpr hb
      rwa [List.append_nil] at this
  obtain ⟨hG, hP, hQ⟩ := H.box d' fun a ⟨b, hb, ha⟩ ↦ hd' a ⟨b, hsub b (List.mem_append_left _ hb), ha⟩
  have W : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (b294.regions g)[r]? = some (b, n) → (b, n) ∈ blks 13 b294 g →
      (wsE.all fun w ↦ w.r != r || decide (w.off + 8 ≤ n)) = true →
      ∀ o v, (⟨r, o, 8, v⟩ : Write) ∈ wsE → UsizeAt d' (off b o) (v.eval (b294.envAt k g st.data)).toNat :=
        fun {r b n} hr hm' hle o v hw ↦ by
    have h := leafWord (st := st) hm (List.all_eq_true.mp wd294 _ hw) hr
    have h1 := List.all_eq_true.mp hle _ hw
    simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h1
    refine ProverAsm.Bus.X64.UsizeAt.of_eq h fun i hi ↦ hd' _ ⟨(b, n), hsub _ (List.mem_append_right _ hm'), ?_⟩
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base (by omega)
  have hmem : ∀ i, ∀ b, (blks 13 b294 g)[i]? = some b → b ∈ blks 13 b294 g := fun _ _ h ↦ List.mem_of_getElem? h
  refine fw_of hG h3 hP hQ (fun b hb ↦ (H.apart.2.2 b (H.block (hpm.mem_iff.mp (List.mem_append_left _ hb)))).2.2.1)
    (ev := fun v ↦ v.eval (b294.envAt k g st.data)) (fun n hn ↦ Nat.mod_eq_of_lt hn) (fun _ ↦ rfl) (hb (r := 13) rfl)
    (hb (r := 15) rfl) (hb (r := 17) rfl) (hb (r := 18) rfl) (W (r := 13) rfl (hmem 0 _ rfl) (by decide +kernel))
    (W (r := 14) rfl (hmem 1 _ rfl) (by decide +kernel)) (W (r := 15) rfl (hmem 2 _ rfl) (by decide +kernel))
    (W (r := 16) rfl (hmem 3 _ rfl) (by decide +kernel)) (W (r := 17) rfl (hmem 4 _ rfl) (by decide +kernel))
    (W (r := 18) rfl (hmem 5 _ rfl) (by decide +kernel))

/-- **The framework's blocks.** -/
theorem frame_run (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hst : ∀ st, AllocStop st → Stp st)
    (hmal : MallocSpec rt Sr) (hgr : GrowTo Stp rt Sr) (hbc : BcTo Stp rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 a90 (fun g ↦ [(g 42, 48)]) (fun g _ ↦ Al8 (g 41) ∧ Taus rows g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtB k 13 rt S σ0 m0 d305 bxF
      (fun g d ↦ Fw rows lb lm (hbP g) (hbQ g) g d) g st) ∨ Stp st) st := by
  refine Eventually.bind (step090 hp C hgr hSr hA) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (step103 hp C hst hmal hSr hA) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (step115 hp C hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bind (step169 hp C hgr hSr hA) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (step183 hp C hst hmal hSr hA) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (step219 hp C hst hmal hSr hA) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (step258 hp C hbc hSr hA) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (step281 hp C hbc hSr hA) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  exact (step294 hp C hA).mono fun _ h ↦ .inl h

end

#guard_axioms frame_run

end ProverAsm.Bus.X64.LayoutOf.Body
