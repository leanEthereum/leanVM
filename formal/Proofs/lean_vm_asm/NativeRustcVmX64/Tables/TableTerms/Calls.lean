module

public import NativeRustcVmX64.Tables.TableTerms.Iter

/-!
# Table terms block and call framing

Each block maintains the function's frame and write footprint. Calls may write a local result
slot or an external output; the current frame words are preserved exactly outside that result.
-/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeRustcVm (wordOf ewsOf)

public section

/-- A part of an output. -/
theorem outOk_sub [Kraken.Labels] {m : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {x : BitVec 64}
    {n N o k : Nat} (h : OutOk m t a x n N) (hk : o + k ≤ n) :
    OutOk m t a (x + BitVec.ofNat 64 o) k N :=
  ⟨NativeRustcVm.Mapped.sub h.1 hk, NativeRustcVm.NoWrap.sub h.2.1 hk, apart_sub h.2.1 h.2.2.1 hk,
    apart_sub h.2.1 h.2.2.2.1 hk, apart_sub h.2.1 h.2.2.2.2.1 hk, apart_sub h.2.1 h.2.2.2.2.2 hk⟩

theorem okWord_toNat' (b : Bool) : (okWord b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

/-- `test %al, %al` of an `Option<()>` in AL: zero exactly when it is `None`. -/
theorem cAl_eval [Kraken.Labels] {env : Env} {b : Bool}
    (h : (env.regs .rax).toNat % 256 = (okWord b).toNat) :
    cAl.eval env = !b := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .rax) (env.regs .rax))
    (BitVec.ofNat 64 0) = !b
  rw [testAl_eq, h, okWord_toNat']
  cases b <;> rfl

/-- A property of every offset of a list of frame words, checked on the offsets alone. -/
theorem offs_of {P : Nat → Prop} [DecidablePred P] {L : List (Nat × UInt64)}
    (h : (L.map Prod.fst).all (fun o ↦ decide (P o)) = true) : ∀ p ∈ L, P p.1 := fun p hp ↦
  of_decide_eq_true (List.all_eq_true.mp h p.1 (List.mem_map_of_mem hp))

theorem frame_wd {L : List (Nat × UInt64)} {p : Nat × UInt64} (hp : p ∈ L)
    (hL : ∀ p ∈ L, 8 ≤ p.1 ∧ p.1 + 8 ≤ 280) : 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 := hL p hp

variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {forms : Array (Array FormW)}
  {m0 : MachineData}

/-- **A block of the body**, its writes in the frame and the regions `outs` of outputs. -/
theorem blockB (h : TableTermsPre a s heights forms m0) {d d' : MachineData} {o o' : Nat}
    (hb : Bd m0 272 N slots (outs m0) o d) {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {Sy : SState} (hwf : (E m0 d rest ret).WF) (hm : Match (E m0 d rest ret) Sy d')
    (hmid : MidOk 272 o' slots Sy = true) {os : List Nat} (hW : WrOk Sy os = true)
    (hR : ∀ r ∈ os, ∀ x, rest[r - 1]? = some x → ∀ q, NativeRustcVm.InRange x.1 x.2 q → outs m0 q) :
    Bd m0 272 N slots (outs m0) o' d' ∧
      NativeRustcVm.SameOutside d.dmem d'.dmem
        (fun q ↦ NativeRustcVm.InRange (stackBelow m0 N) N q ∨
          ∃ r ∈ os, ∃ x, rest[r - 1]? = some x ∧ NativeRustcVm.InRange x.1 x.2 q) := by
  refine ⟨hb.step (Pre.stack h) (by rw [N_eq]; omega) hwf hm hmid (fun p hp ↦ (slots_le p hp).2)
    hW hR, ?_⟩
  refine NativeRustcVm.SameOutside.mono (same_block hwf hm (writesIn_of_mid hmid)
    (belowRet_of_mid hmid) hW (X := fun q ↦ ∃ r ∈ os, ∃ x, rest[r - 1]? = some x ∧
      NativeRustcVm.InRange x.1 x.2 q) fun r hr x hx q hq ↦ ⟨r, hr, x, hx, hq⟩) fun q hq ↦ ?_
  rcases hq with hq | hq
  · exact .inl (fr_stack h hq)
  · exact .inr hq

/-- The frame's words a block left alone (`missO`). -/
theorem fw_block {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {Sy : SState} (hwf : (E m0 d rest ret).WF) (hm : Match (E m0 d rest ret) Sy d')
    (hin : writesIn Sy = true) {L : List (Nat × UInt64)} (hL : ∀ p ∈ L, p.1 + 8 ≤ 280)
    (hmiss : missO Sy (L.map Prod.fst) = true) (hfw : FW m0 d L) : FW m0 d' L :=
  FW.block hwf hm hin hL hmiss hfw


/-- A word a block wrote, at its offset in the frame. -/
theorem fw_wrote {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {Sy : SState} (hm : Match (E m0 d rest ret) Sy d') {o : Nat} (hle : o + 8 ≤ 280) {v : Sym}
    (hw : WordW 0 o v Sy) {w : UInt64} (hv : v.eval (E m0 d rest ret) = w.toBitVec) :
    FW m0 d' [(o, w)] := fun p hp ↦ by
  rw [List.mem_singleton] at hp; subst hp; exact wroteW hm hle hw hv

omit [Kraken.Labels] in
theorem FW.append {d : MachineData} {L L' : List (Nat × UInt64)} (h : FW m0 d L)
    (h' : FW m0 d L') : FW m0 d (L ++ L') := fun p hp ↦ by
  rcases List.mem_append.mp hp with hp | hp
  · exact h p hp
  · exact h' p hp

omit [Kraken.Labels] in
theorem FW.left {d : MachineData} {L L' : List (Nat × UInt64)} (h : FW m0 d (L ++ L')) :
    FW m0 d L := fun p hp ↦ h p (List.mem_append_left _ hp)

omit [Kraken.Labels] in
theorem FW.right {d : MachineData} {L L' : List (Nat × UInt64)} (h : FW m0 d (L ++ L')) :
    FW m0 d L' := fun p hp ↦ h p (List.mem_append_right _ hp)

omit [Kraken.Labels] in
theorem FW.of_dmem {d d' : MachineData} {L : List (Nat × UInt64)} (hd : d'.dmem = d.dmem)
    (h : FW m0 d L) : FW m0 d' L := fun p hp ↦ by rw [hd]; exact h p hp

/-- **A call changing outputs** keeps the frame's words. -/
theorem fw_callO (h : TableTermsPre a s heights forms m0) {d d' : MachineData}
    (hb : Bd m0 272 N slots (outs m0) 0 d) {Nc : Nat} (hle : 272 + Nc ≤ N)
    {Ro : BitVec 64 → Prop}
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ Ro q ∨ NativeRustcVm.InRange (stackBelow d Nc) Nc q))
    (hRo : ∀ q, Ro q → outs m0 q) {L : List (Nat × UInt64)}
    (hL : ∀ p ∈ L, 8 ≤ p.1 ∧ p.1 + 8 ≤ 280) (hfw : FW m0 d L) : FW m0 d' L :=
  FW.call hb (Pre.stack h) hle hso hL (fun p hp i hi hq ↦ outs_not_frame h (hRo _ hq)
    (frame_in_280 h (by have := hL p hp; omega))) hfw
where
  frame_in_280 (h : TableTermsPre a s heights forms m0) {j : Nat} (hj : j < 280) :
      NativeRustcVm.InRange (fb m0) 280 (off (fb m0) j) :=
    inRange_off_self hj (by norm_num)

/-- A frame slice used by a callee is mapped and does not overlap its stack. -/
theorem frameSlice (h : TableTermsPre a s heights forms m0) {d : MachineData}
    (hb : Bd m0 272 N slots (outs m0) 0 d) {Nc : Nat} (hc : 272 + Nc ≤ N)
    {j l : Nat} (hj : 8 ≤ j) (hj' : j < 280) (hl : j + l ≤ 280) :
    Readable d (off (fb m0) j) l ∧ OffStack d (off (fb m0) j) l Nc := by
  have hw := frame_noWrap (F := 272) (Pre.stack h) (by rw [N_eq]; omega)
  have hm := Mapped.keeps (frame_mapped (F := 272) (Pre.stack h)
    (by rw [N_eq]; omega)) hb.fr.kept
  have hA := frame_apart_callee hb (Pre.stack h) (by rw [N_eq]; omega) (by omega)
    (by simpa using hc) hj (l := max 1 l) (by omega) (by omega)
  change OffStack d (off (fb m0) j) (max 1 l) Nc at hA
  exact ⟨⟨NativeRustcVm.Mapped.sub hm hl, NativeRustcVm.NoWrap.sub hw hl⟩,
    NativeRustcVm.Apart.mono hA le_rfl (by omega) le_rfl le_rfl⟩

/-- Read-only input kept by the caller, with the callee's shorter stack bound. -/
theorem readSlice (h : TableTermsPre a s heights forms m0) {d : MachineData}
    (hb : Bd m0 272 N slots (outs m0) 0 d) {Nc : Nat} (hc : 272 + Nc ≤ N)
    {p : BitVec 64} {l : Nat} (hr : Readable m0 p l) (ha : OffStack m0 p l N) :
    Readable d p l ∧ OffStack d p l Nc :=
  ⟨⟨Mapped.keeps hr.1 hb.fr.kept, hr.2⟩,
    hb.apart_at (Pre.stack h) (by omega) (by simpa using hc) ha⟩

/-- The subregion used for a return value lies below all saved registers. -/
theorem localCover (h : TableTermsPre a s heights forms m0) {j l : Nat} (hl : j + l ≤ 272)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (off (fb m0) j) l q) :
    NativeRustcVm.InRange (stackBelow m0 N) N q :=
  fr_stack h (NativeRustcVm.InRange.of_sub hq
    (NativeRustcVm.NoWrap.mono (frame_noWrap (F := 272) (Pre.stack h) (by rw [N_eq]; omega))
      (by omega)) hl)

/-- A call returning to a local buffer preserves the frame and the external write footprint. -/
theorem callL (h : TableTermsPre a s heights forms m0) {d d' : MachineData}
    (hb : Bd m0 272 N slots (outs m0) 0 d) {Nc : Nat} (hc : 272 + Nc ≤ N)
    (hs : Saved d d') (hrsp : rspOf d' = rspOf d + 8#64)
    {j l : Nat} (hl : j + l ≤ 224)
    (hso : Changes d d' Nc (off (fb m0) j) l) : Bd m0 272 N slots (outs m0) 8 d' := by
  have hS := Pre.stack h
  have hnw : (fb m0).toNat + 280 ≤ 2 ^ 64 := frame_noWrap (F := 272) hS (by rw [N_eq]; omega)
  have miss : ∀ t, 224 ≤ t → t < 280 →
      ¬ (NativeRustcVm.InRange (off (fb m0) j) l (off (fb m0) t) ∨
        NativeRustcVm.InRange (stackBelow d Nc) Nc (off (fb m0) t)) := by
    rintro t ht ht' (hq | hq)
    · rw [inRange_off_iff (by omega) (by omega)] at hq
      omega
    · have hnot := (hb.callee_in hS (Nat.zero_le _) (by simpa using hc) hq).2
      exact hnot (by rw [off_zero]; exact inRange_off_self ht' (by omega))
  refine hb.call_at hs hrsp hso (fun q hq ↦ .inr (hq.elim (localCover h (by omega)) (callee_stack h hb hc)))
    (fun p hp i hi ↦ ?_) (fun i hi ↦ miss _ (by omega) (by omega))
  have hp' := slots_le p hp
  exact miss _ (by omega) (by omega)

/-- Local calls only change stack bytes, even though their results are outside their own stack. -/
theorem localSame (h : TableTermsPre a s heights forms m0) {d d' : MachineData}
    (hb : Bd m0 272 N slots (outs m0) 0 d) {Nc : Nat} (hc : 272 + Nc ≤ N)
    {j l : Nat} (hl : j + l ≤ 272) (hso : Changes d d' Nc (off (fb m0) j) l) :
    NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow m0 N) N) :=
  NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.elim (localCover h hl) (callee_stack h hb hc)

/-- A local result does not overwrite the listed words when their offsets miss the result. -/
theorem fw_callL (h : TableTermsPre a s heights forms m0) {d d' : MachineData}
    (hb : Bd m0 272 N slots (outs m0) 0 d) {Nc : Nat} (hc : 272 + Nc ≤ N)
    {j l : Nat} (hj : j + l ≤ 272) (hso : Changes d d' Nc (off (fb m0) j) l)
    {L : List (Nat × UInt64)}
    (hL : ∀ p ∈ L, 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 ∧ (p.1 + 8 ≤ j ∨ j + l ≤ p.1))
    (hfw : FW m0 d L) : FW m0 d' L := by
  have hnw : (fb m0).toNat + 280 ≤ 2 ^ 64 := frame_noWrap (F := 272) (Pre.stack h)
    (by rw [N_eq]; omega)
  refine FW.call hb (Pre.stack h) hc hso (fun p hp ↦ ⟨(hL p hp).1, (hL p hp).2.1⟩)
    (fun p hp i hi hq ↦ ?_) hfw
  have hp' := hL p hp
  change NativeRustcVm.InRange (off (fb m0) j) l (off (fb m0) (p.1 + i)) at hq
  rw [inRange_off_iff (by omega) (by omega)] at hq
  omega

/-- A block without external stores only changes the stack. -/
theorem blockL (h : TableTermsPre a s heights forms m0) {d d' : MachineData} {o o' : Nat}
    (hb : Bd m0 272 N slots (outs m0) o d) {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {Sy : SState} (hwf : (E m0 d rest ret).WF) (hm : Match (E m0 d rest ret) Sy d')
    (hmid : MidOk 272 o' slots Sy = true) (hW : WrOk Sy [] = true) :
    Bd m0 272 N slots (outs m0) o' d' ∧
      NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (stackBelow m0 N) N) := by
  have ⟨hb', hs⟩ := blockB h hb hwf hm hmid hW nofun
  exact ⟨hb', NativeRustcVm.SameOutside.mono hs (by rintro _ (h | ⟨r, hr, _⟩); exact h; cases hr)⟩

end

end NativeRustcVmX64.Tables.TableTerms
