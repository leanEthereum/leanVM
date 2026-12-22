module

public import ProverAsm.Commit.X64.StandardTablesRow

/-!
# `standard`'s tables' loop: its calls

Every call of the tables' loop is from the frame, with RSP at `frameLo`, after a block whose writes are the frame's
first 448 bytes (the return address and words below the buffer).

- `TRow.call_traj`: the run at the call;
- `TRow.memset_pre`, `TRow.memset_post`: `memset` of `n` bytes of the buffer from word `u`: the row's state kept,
  the frame's words outside the bytes it writes kept, the bytes it writes zero;
- `TRow.memcpy_pre`, `TRow.memcpy_post`: `memcpy` of the buffer to row `i` of the tables: the tables of rows up to
  `i` (`TablesIn`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Commit.X64

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}
  {B P T : BitVec 64}

/-- **The run at a call** after a block that writes the frame's first 448 bytes only. -/
theorem TRow.call_traj (c : Env0 rt S σ0 dim m0) {i : Nat} {d0 d : MachineData} (h : TRow rt S σ0 dim m0 σ B P T i d0)
    (hs : SameOutside d0.dmem d.dmem (InRange (frameLo m0) 448)) (hk : Kept d0.dmem d.dmem) :
    Traj rt S σ0 m0 σ d.dmem :=
  traj_write h.traj c.entry hs hk fun _ hp => .inl (low_scratch c hp)

/-- A heap word is none of the frame's first 448 bytes. -/
theorem Blk.not_low (c : Env0 rt S σ0 dim m0) {p : BitVec 64} {N : Nat} (hb : Blk σ0 m0 σ p N) {o : Nat}
    (ho : o + 8 ≤ N) : ∀ j < 8, ¬ InRange (frameLo m0) 448 (p + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj hin
  obtain ⟨t, ht, he⟩ := addr_of_inRange hin
  rw [addr_add] at he
  exact fresh_not_frame c (hb.fresh _ (by omega)) (j := t) (by omega) he

/-- Across the block before a call: the vector's words and the tables' kept. -/
theorem TRow.call_words (c : Env0 rt S σ0 dim m0) {i : Nat} {d0 d : MachineData} (h : TRow rt S σ0 dim m0 σ B P T i d0)
    (hs : SameOutside d0.dmem d.dmem (InRange (frameLo m0) 448)) :
    Scaled d.dmem P dim dim 0 ∧ TablesIn d.dmem T dim i := by
  have hl := c.dim_le
  have hlt := h.lt
  refine ⟨h.sc.keep (by omega) fun n hn x hx => W_keep hx hs (h.blkP.not_low c (by omega)),
    fun j hj x hx => W_keep (h.tab j hj x hx) hs (h.blkT.not_low c (by omega))⟩

/-- `memset`'s precondition and the stack, at a call of `memset` of `n` bytes of the buffer from word `u`. -/
theorem TRow.memset_pre (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) {i : Nat} {d0 d : MachineData}
    (h : TRow rt S σ0 dim m0 σ B P T i d0) (hs : SameOutside d0.dmem d.dmem (InRange (frameLo m0) 448))
    (hk : Kept d0.dmem d.dmem) (hrsp : rspOf d = frameLo m0) {u n : Nat} (hun : 8 * u + n ≤ 6144)
    (hdi : reg d .rdi = fbase m0 + BitVec.ofNat 64 (440 + 8 * u)) (hdx : (reg d .rdx).toNat = n) (hdf : d.df = false) :
    MemsetPre d ∧ StackOk d Sc ∧ d.df = false := by
  have ht := h.call_traj c hs hk
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have hfr := (c.frame_ok ht).1
  refine ⟨⟨(rtPre_call ht c.entry (S' := 0) (c := 6640) (by omega) (by omega) hrsp).1, ?_, ?_, ?_⟩,
    (rtPre_call ht c.entry (S' := Sc) (c := 6640) (by omega) (by omega) hrsp).1, hdf⟩
  · intro j hj
    rw [hdx] at hj
    rw [hdi, addr_add, ← frame_addr]
    exact hfr _ (by omega)
  · show (reg d .rdi).toNat + (reg d .rdx).toNat ≤ 2 ^ 64
    rw [hdi, hdx, Sym.toNat_add_ofNat _ _ (by omega)]; omega
  · show (reg d .rdi).toNat + (reg d .rdx).toNat ≤ (rspOf d).toNat ∨ (rspOf d).toNat + 8 ≤ (reg d .rdi).toNat
    rw [hdi, hdx, hrsp, Sym.toNat_add_ofNat _ _ (by omega)]; omega

/-- **After `memset`** of `n > 0` bytes of the buffer from word `u`: the row's state, the frame's words outside the
bytes written, the words written zero, the callee-saved registers. -/
theorem TRow.memset_post (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) {i : Nat} {d0 d d' : MachineData}
    (h : TRow rt S σ0 dim m0 σ B P T i d0) (hs : SameOutside d0.dmem d.dmem (InRange (frameLo m0) 448))
    (hk : Kept d0.dmem d.dmem) (hdim : W d.dmem (fbase m0 + BitVec.ofNat 64 0) (BitVec.ofNat 64 dim))
    (hsl : Slots d.dmem m0 trOffs (trVals dim B P T (reg m0 .rdi) i)) (hrsp : rspOf d = frameLo m0) {u n : Nat}
    (hun : 8 * u + n ≤ 6144) (hn : 0 < n) (hdi : reg d .rdi = fbase m0 + BitVec.ofNat 64 (440 + 8 * u))
    (hdx : (reg d .rdx).toNat = n) (hsi : reg d .rsi = 0) (hq : UpToScratch Sc MemsetPost d d')
    (hrsp' : rspOf d' = fbase m0) (hdf' : d'.df = false) :
    TRow rt S σ0 dim m0 σ B P T i d' ∧
      (∀ o, o + 8 ≤ 6640 → (o + 8 ≤ 440 + 8 * u ∨ 440 + 8 * u + n ≤ o) → ∀ x,
        W d.dmem (fbase m0 + BitVec.ofNat 64 o) x → W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x) ∧
      (∀ v, u ≤ v → 8 * v + 8 ≤ 8 * u + n → W d'.dmem (fbase m0 + BitVec.ofNat 64 (440 + 8 * v)) 0) ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  have ht := h.call_traj c hs hk
  have hl := c.dim_le
  have hlt := h.lt
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  obtain ⟨⟨dx, hpost, hsx⟩, hk'⟩ := hq
  set A := fbase m0 + BitVec.ofNat 64 (440 + 8 * u) with hA
  have hAn : A.toNat = (rspOf m0).toNat - 6632 + (440 + 8 * u) := by rw [hA, Sym.toNat_add_ofNat _ _ (by omega), hf]
  have hW : SameOutside d.dmem d'.dmem (fun p => InRange A n p ∨ scratch d Sc p) := fun p hp => by
    rw [hsx p fun h' => hp (.inr h')]
    have := hpost.2.2.1 p
    rw [hdi, hdx] at this
    exact this fun h' => hp (.inl h')
  have hnotA : ∀ o, o + 8 ≤ 6640 → (o + 8 ≤ 440 + 8 * u ∨ 440 + 8 * u + n ≤ o) → ∀ j < 8,
      ¬ (InRange A n (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        scratch d Sc (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
    intro o ho ho' j hj hin
    have e1 : (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 6632 + (o + j) := by
      rw [addr_add, Sym.toNat_add_ofNat _ _ (by omega), hf]
    rcases hin with hin | hin
    · rw [inRange_iff (by omega), e1, hAn] at hin
      omega
    · refine not_scratch_of_ge (by rw [hrsp]; omega) ?_ hin
      rw [hrsp, e1]; omega
  have kf : ∀ o, o + 8 ≤ 6640 → (o + 8 ≤ 440 + 8 * u ∨ 440 + 8 * u + n ≤ o) → ∀ x,
      W d.dmem (fbase m0 + BitVec.ofNat 64 o) x → W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x :=
    fun o ho ho' x hx => W_keep hx hW (hnotA o ho ho')
  have kh : ∀ {p : BitVec 64} {N o : Nat}, Blk σ0 m0 σ p N → o + 8 ≤ N → ∀ x,
      W d0.dmem (p + BitVec.ofNat 64 o) x → W d'.dmem (p + BitVec.ofNat 64 o) x := by
    intro p N o hb ho x hx
    refine W_keep (W_keep hx hs (hb.not_low c ho)) hW fun j hj hin => ?_
    have hfr := hb.fresh (o + j) (by omega)
    rw [addr_add] at hin
    rcases hin with hin | hin
    · obtain ⟨t, ht', he⟩ := addr_of_inRange hin
      exact fresh_not_frame c hfr (j := 448 + 8 * u + t) (by omega) (he.trans (by
        rw [hA, fbase_eq, addr_add, addr_add]; exact congrArg (frameLo m0 + BitVec.ofNat 64 ·) (by omega)))
    · exact fresh_not_scratch c hrsp hSc hfr hin
  refine ⟨{ rsp := hrsp'
            traj := traj_write ht c.entry hW hk' fun p hp => .inl (by
              rcases hp with hp | hp
              · rw [inRange_iff (by omega), hAn] at hp
                exact scratch_of_sub hr.1 (by omega) (by omega)
              · exact scratch_sub (S' := Sc) (c := 6640) (by omega) (by omega) hrsp hr.1 hp)
            hdim := by simpa using kf 0 (by omega) (.inl (by omega)) _ hdim
            pushed := Pushed.keep (by
              exact ⟨W_keep h.pushed.rbx hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r12 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r13 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r14 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r15 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.rbp hs (low_out c (by omega) (by omega))⟩) fun o h1 h2 x hx =>
              kf o h2 (.inr (by omega)) x hx
            df := hdf'
            blkB := h.blkB
            blkP := h.blkP
            blkT := h.blkT
            live := h.live
            sl := fun p hp => by
              have ho := (List.of_mem_zip hp).1
              simp only [trOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
              exact kf p.1 (by omega) (.inl (by omega)) _ (hsl p hp)
            sc := h.sc.keep (by omega) fun n' hn' x hx => kh h.blkP (by omega) x hx
            tab := fun j hj x hx => by
              have := kh h.blkT (o := 8 * (768 * j + x)) (by omega) _ (h.tab j hj x hx)
              exact this
            lt := h.lt }, kf, fun v hv hv' => ?_, fun r hr' => hpost.2.2.2.1 r hr'⟩
  intro j hj
  have hbyte := hpost.2.1
  rw [hdi, hdx, hsi] at hbyte
  have e : fbase m0 + BitVec.ofNat 64 (440 + 8 * v) + BitVec.ofNat 64 j = A + BitVec.ofNat 64 (8 * (v - u) + j) := by
    rw [hA, addr_add, addr_add]; exact congrArg (fbase m0 + BitVec.ofNat 64 ·) (by omega)
  rw [e, hsx _ fun hsc => not_scratch_of_ge (by rw [hrsp]; omega) (by
      rw [hrsp, Sym.toNat_add_ofNat _ _ (by omega)]; omega) hsc,
    hbyte _ (by simp; omega)]
  simp [byteOf]

omit [Kraken.Labels] in
/-- Row `i`'s window of the tables' block. -/
theorem tab_window {i : Nat} (hi : i < dim) : 6144 * i + 6144 ≤ 6144 * dim := by
  have : i + 1 ≤ dim := hi
  calc 6144 * i + 6144 = 6144 * (i + 1) := by ring
    _ ≤ 6144 * dim := Nat.mul_le_mul_left _ this

/-- `memcpy`'s precondition and the stack, at the copy of the buffer to row `i` of the tables. -/
theorem TRow.memcpy_pre (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) {i : Nat} {d0 d : MachineData}
    (h : TRow rt S σ0 dim m0 σ B P T i d0) (hs : SameOutside d0.dmem d.dmem (InRange (frameLo m0) 448))
    (hk : Kept d0.dmem d.dmem) (hrsp : rspOf d = frameLo m0) (hdi : reg d .rdi = T + BitVec.ofNat 64 (6144 * i))
    (hsi : reg d .rsi = fbase m0 + BitVec.ofNat 64 440) (hdx : (reg d .rdx).toNat = 6144) (hdf : d.df = false) :
    MemcpyPre d ∧ StackOk d Sc ∧ d.df = false := by
  have ht := h.call_traj c hs hk
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have hfr := (c.frame_ok ht).1
  have hTw := h.blkT.nowrap
  unfold NoWrap at hTw
  have hw := tab_window h.lt
  have hTi : (T + BitVec.ofNat 64 (6144 * i)).toNat = T.toNat + 6144 * i := Sym.toNat_add_ofNat _ _ (by omega)
  have hfresh : ∀ j < 6144, σ0.own (T + BitVec.ofNat 64 (6144 * i) + BitVec.ofNat 64 j) ∨
      (m0.dmem.get? (T + BitVec.ofNat 64 (6144 * i) + BitVec.ofNat 64 j)).isNone := fun j hj => by
    rw [addr_add]; exact h.blkT.fresh _ (by omega)
  refine ⟨⟨(rtPre_call ht c.entry (S' := 0) (c := 6640) (by omega) (by omega) hrsp).1, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (rtPre_call ht c.entry (S' := Sc) (c := 6640) (by omega) (by omega) hrsp).1, hdf⟩
  · intro j hj
    rw [hdx] at hj
    rw [hdi, addr_add]
    exact h.blkT.mapped ht _ (by omega)
  · intro j hj
    rw [hdx] at hj
    rw [hsi, addr_add, ← frame_addr]
    exact hfr _ (by omega)
  · show (reg d .rdi).toNat + (reg d .rdx).toNat ≤ 2 ^ 64
    rw [hdi, hdx, hTi]; omega
  · show (reg d .rsi).toNat + (reg d .rdx).toNat ≤ 2 ^ 64
    rw [hsi, hdx, Sym.toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hdi, hsi, hdx]
    refine Or.symm (apart_fresh (by unfold NoWrap; omega) (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)
      (by decide) (by decide) hfresh fun j hj => ?_)
    rw [addr_add, ← frame_addr]
    exact c.frame_byte (by omega)
  · rw [hdi, hdx, hrsp]
    refine Or.symm (apart_fresh (by unfold NoWrap; omega) (by unfold NoWrap; omega) (by decide) (by decide) hfresh
      fun j hj => c.frame_byte (by omega))

/-- **After the copy** of the buffer to row `i` of the tables: the row's state, the tables of rows up to `i`, the
frame's words, the callee-saved registers. -/
theorem TRow.memcpy_post (c : Env0 rt S σ0 dim m0) {Sc : Nat} (hSc : 6648 + Sc ≤ S) {i : Nat} {d0 d d' : MachineData}
    (h : TRow rt S σ0 dim m0 σ B P T i d0) (hs : SameOutside d0.dmem d.dmem (InRange (frameLo m0) 448))
    (hk : Kept d0.dmem d.dmem) (hdim : W d.dmem (fbase m0 + BitVec.ofNat 64 0) (BitVec.ofNat 64 dim))
    (hsl : Slots d.dmem m0 trOffs (trVals dim B P T (reg m0 .rdi) i)) (hbuf : Buf d.dmem m0 dim i 768)
    (hrsp : rspOf d = frameLo m0) (hdi : reg d .rdi = T + BitVec.ofNat 64 (6144 * i))
    (hsi : reg d .rsi = fbase m0 + BitVec.ofNat 64 440) (hdx : (reg d .rdx).toNat = 6144)
    (hq : UpToScratch Sc MemcpyPost d d') (hrsp' : rspOf d' = fbase m0) (hdf' : d'.df = false) :
    TRow rt S σ0 dim m0 σ B P T i d' ∧ TablesIn d'.dmem T dim (i + 1) ∧
      (∀ o, o + 8 ≤ 6640 → ∀ x, W d.dmem (fbase m0 + BitVec.ofNat 64 o) x → W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x) ∧
      (∀ r, calleeSaved r = true → reg d' r = reg d r) := by
  have ht := h.call_traj c hs hk
  have hl := c.dim_le
  have hlt := h.lt
  have hr := c.rsp
  have hS := c.hS
  have hlo := c.frameLo_toNat
  have hf := c.fbase_toNat
  have hTw := h.blkT.nowrap
  unfold NoWrap at hTw
  have hw := tab_window h.lt
  obtain ⟨⟨dx, hpost, hsx⟩, hk'⟩ := hq
  set A := T + BitVec.ofNat 64 (6144 * i) with hA
  have hW : SameOutside d.dmem d'.dmem (fun p => InRange A 6144 p ∨ scratch d Sc p) := fun p hp => by
    rw [hsx p fun h' => hp (.inr h')]
    have := hpost.2.2.1 p
    rw [hdi, hdx] at this
    exact this fun h' => hp (.inl h')
  have hfrA : ∀ {p}, InRange A 6144 p → σ0.own p ∨ (m0.dmem.get? p).isNone := fun hp => by
    obtain ⟨t, ht', rfl⟩ := addr_of_inRange hp
    rw [hA, addr_add]; exact h.blkT.fresh _ (by omega)
  have kf : ∀ o, o + 8 ≤ 6640 → ∀ x,
      W d.dmem (fbase m0 + BitVec.ofNat 64 o) x → W d'.dmem (fbase m0 + BitVec.ofNat 64 o) x := by
    intro o ho x hx
    refine W_keep hx hW fun j hj hin => ?_
    have e1 : fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j = frameLo m0 + BitVec.ofNat 64 (8 + o + j) := by
      rw [addr_add, ← frame_addr, Nat.add_assoc]
    rcases hin with hin | hin
    · exact fresh_not_frame c (hfrA hin) (j := 8 + o + j) (by omega) e1
    · refine not_scratch_of_ge (by rw [hrsp]; omega) ?_ hin
      rw [hrsp, e1, Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have kh : ∀ {p : BitVec 64} {N o : Nat}, Blk σ0 m0 σ p N → o + 8 ≤ N →
      (∀ j < 8, ¬ InRange A 6144 (p + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) → ∀ x,
      W d0.dmem (p + BitVec.ofNat 64 o) x → W d'.dmem (p + BitVec.ofNat 64 o) x := by
    intro p N o hb ho hA' x hx
    refine W_keep (W_keep hx hs (hb.not_low c ho)) hW fun j hj hin => ?_
    rcases hin with hin | hin
    · exact hA' j hj hin
    · rw [addr_add] at hin
      exact fresh_not_scratch c hrsp hSc (hb.fresh (o + j) (by omega)) hin
  have hPA : ∀ {o}, o + 8 ≤ 8 * nOf dim → ∀ j < 8, ¬ InRange A 6144 (P + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    intro o ho j hj hin
    have hap : Apart T (6144 * dim) P (8 * nOf dim) := by
      have := ht.live.2.1
      unfold LiveDisjoint at this
      rw [h.live] at this
      exact List.rel_of_pairwise_cons this (List.mem_cons_self)
    have hPw := h.blkP.nowrap
    unfold NoWrap at hPw
    rw [addr_add] at hin
    rw [hA, inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega),
      Sym.toNat_add_ofNat _ _ (by omega)] at hin
    unfold Apart at hap
    omega
  have hcopy : BytesAt d'.dmem A (NativeRustcX64.bytesOf d.dmem (fbase m0 + BitVec.ofNat 64 440) 6144) := by
    have := hpost.2.1
    rw [hdi, hsi, hdx] at this
    intro t ht'
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at ht'
    rw [hsx _ (fresh_not_scratch c hrsp hSc (hfrA (inRange_add ht' (by omega))))]
    exact this t (by simpa [NativeRustcX64.bytesOf] using ht')
  refine ⟨{ rsp := hrsp'
            traj := traj_write ht c.entry hW hk' fun p hp => by
              rcases hp with hp | hp
              · exact .inr (.inr ⟨hfrA hp, _, h.blkT.live, by
                  obtain ⟨t, ht', rfl⟩ := addr_of_inRange hp
                  rw [hA, addr_add]; exact inRange_add (by omega) (by omega)⟩)
              · exact .inl (scratch_sub (S' := Sc) (c := 6640) (by omega) (by omega) hrsp hr.1 hp)
            hdim := by simpa using kf 0 (by omega) _ hdim
            pushed := Pushed.keep (by
              exact ⟨W_keep h.pushed.rbx hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r12 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r13 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r14 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.r15 hs (low_out c (by omega) (by omega)),
                W_keep h.pushed.rbp hs (low_out c (by omega) (by omega))⟩) fun o h1 h2 x hx => kf o h2 x hx
            df := hdf'
            blkB := h.blkB
            blkP := h.blkP
            blkT := h.blkT
            live := h.live
            sl := fun p hp => by
              have ho := (List.of_mem_zip hp).1
              simp only [trOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
              exact kf p.1 (by omega) _ (hsl p hp)
            sc := h.sc.keep (by omega) fun n' hn' x hx => kh h.blkP (by omega) (hPA (by omega)) x hx
            tab := fun j hj x hx => kh h.blkT (o := 8 * (768 * j + x)) (by omega) (fun t ht' hin => by
              rw [addr_add, hA, inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega),
                Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hin
              omega) _ (h.tab j hj x hx)
            lt := h.lt }, fun j hj x hx => ?_, kf, fun r hr' => hpost.2.2.2.1 r hr'⟩
  rcases Nat.lt_or_ge j i with hji | hji
  · exact kh h.blkT (o := 8 * (768 * j + x)) (by omega) (fun t ht' hin => by
      rw [addr_add, hA, inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega),
        Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hin
      omega) _ (h.tab j hji x hx)
  · obtain rfl : j = i := by omega
    have := W_copy hcopy (o := 8 * x) (by omega) (by rw [addr_add]; exact hbuf x hx)
    rwa [hA, addr_add, show 6144 * j + 8 * x = 8 * (768 * j + x) by ring] at this

end

end

end ProverAsm.Commit.X64.Standard
