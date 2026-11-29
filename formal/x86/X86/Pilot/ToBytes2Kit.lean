module

public import X86.Pilot.ToBytes2Defs
public import X86.Cfg.Tac2

/-!
# `AggregateClaims::to_bytes`: the vector through its calls

Bytes as words (`bytes8`, `bytes32`); a buffer whose bytes were not data memory at the entry misses everything that
was (`fresh_not`); `Mid.step`: `Mid` through a change inside the callees' window, the header, the registry and bytes
that were not data memory. `extCall`: a call to `spec_extend` appends the slice's bytes; `growCall`: a call to
`grow_one` on a full vector leaves room; `VecOk.push`: a byte written at the end.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit

@[expose] public section

/-! ## Bytes -/

theorem byteOf_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {t : Nat} (ht : t < 8) :
    byteOf (word d a) t = (d.get? (a + BitVec.ofNat 64 t)).getD 0 := by
  have hl := loadInt_of_get? d a 8 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) (fun i hi => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hy]
    rfl)
  have hlt := natOfBytes_lt ((List.range 8).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simp only [List.length_map, List.length_range, Nat.reduceMul] at hlt
  unfold word
  rw [hl, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast, byteOf_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, natOfBytes_div _ t (by simp only [List.length_map, List.length_range]; omega)]
  simp

theorem bytes8 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) : bytesOf d a 8 = le8 (word d a) := by
  unfold bytesOf le8
  exact List.map_congr_left fun i hi => (byteOf_word hm (List.mem_range.mp hi)).symm

theorem bytesOf_length (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesOf d a n).length = n := by
  simp [bytesOf]

theorem bytesOf_append (d : DataMem) (a : BitVec 64) (x y : Nat) :
    bytesOf d a (x + y) = bytesOf d a x ++ bytesOf d (a + BitVec.ofNat 64 x) y := by
  simp only [bytesOf, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

theorem bytesOf_congr {d d' : DataMem} {R : BitVec 64 → Prop} (hf : SameOutside d d' R) {a : BitVec 64} {n : Nat}
    (hR : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : bytesOf d' a n = bytesOf d a n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [hf _ (hR i (List.mem_range.mp hi))]

/-- Thirty-two bytes as four words. -/
theorem bytes32 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 32) :
    bytesOf d a 32 = le8 (word d a) ++ le8 (word d (a + BitVec.ofNat 64 8)) ++
      le8 (word d (a + BitVec.ofNat 64 16)) ++ le8 (word d (a + BitVec.ofNat 64 24)) := by
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, bytesOf_append, bytesOf_append, bytesOf_append]
  simp only [← add_ofNat_add, Nat.reduceAdd, List.append_assoc]
  rw [bytes8 (hm.mono (by decide)), bytes8 (hm.shift (o := 8) (by decide)), bytes8 (hm.shift (o := 16) (by decide)),
    bytes8 (hm.shift (o := 24) (by decide))]

/-- Equal words, equal bytes. -/
theorem bytes32_eq {d d' : DataMem} {a a' : BitVec 64} (hm : Mapped d a 32) (hm' : Mapped d' a' 32)
    (h : ∀ o ∈ [0, 8, 16, 24], word d (a + BitVec.ofNat 64 o) = word d' (a' + BitVec.ofNat 64 o)) :
    bytesOf d a 32 = bytesOf d' a' 32 := by
  have h0 := h 0 (by simp)
  simp only [BitVec.add_zero] at h0
  rw [bytes32 hm, bytes32 hm', h0, h 8 (by simp), h 16 (by simp), h 24 (by simp)]

/-! ## Buffers that were not data memory -/

theorem of_inRange {p x : BitVec 64} {n : Nat} (h : InRange p n x) : ∃ j < n, x = p + BitVec.ofNat 64 j :=
  ⟨(x - p).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem fresh_not {d : DataMem} {p x : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hx : (d.get? x).isSome) : ¬InRange p n x := fun h => by
  obtain ⟨j, hj, rfl⟩ := of_inRange h
  rw [hf j hj] at hx
  exact absurd hx (by decide)

theorem none_of_in {d : DataMem} {p x : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (h : InRange p n x) : d.get? x = none := by
  obtain ⟨j, hj, rfl⟩ := of_inRange h
  exact hf j hj

theorem apart_out {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n', ¬InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold NoWrap at ha
  unfold Apart
  by_cases h1 : a.toNat + n ≤ b.toNat
  · exact .inl h1
  by_cases h2 : b.toNat + n' ≤ a.toNat
  · exact .inr h2
  exfalso
  by_cases hab : a.toNat ≤ b.toNat
  · have := h 0 hn'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)] at this
    omega
  · have := h (a.toNat - b.toNat) (by omega)
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)] at this
    omega

theorem fresh_apart {d : DataMem} {p a : BitVec 64} {n k : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hp : NoWrap p n) (hm : Mapped d a k) (hn : 0 < n) (hk : 0 < k) : Apart p n a k :=
  apart_out hp hn hk fun i hi => fresh_not hf (hm i hi)

theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

section
variable [AllocModel]

/-- What the callees and the pushes change: the callees' window and the header (`stack + 288` bytes from `Wc`), the
registry, bytes that were not data memory. -/
def Xc (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Wc m) (stack + 288) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- The frame's words miss `Xc`. -/
theorem ws_not {m : MachineData} (h : Pre m) : ∀ p ∈ ws m, ∀ j < 8,
    ¬Xc m (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  intro p hp j hj hx
  obtain ⟨hW, hB, hE, -⟩ := geo h
  obtain ⟨fM, fN, fG⟩ := frame_ok h (Kept.refl m.dmem)
  have ho : 80 ≤ p.1 ∧ p.1 ≤ 184 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have ha : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have h0 := h.sp
  have b0 := base_nw (self := ‹AllocModel›)
  have g := fG
  unfold NoWrap at b0 fN
  unfold Apart at g
  rcases hx with hx | hx | hx
  · rw [inRange_iff (h.wNw.mono (by omega)), ha] at hx
    omega
  · rw [inRange_iff b0, ha] at hx
    omega
  · have := fM (p.1 + j) (by omega)
    rw [← add_ofNat_add] at hx
    rw [hx] at this
    exact absurd this (by decide)

theorem xc_xf {m : MachineData} {q : BitVec 64} (hq : Xc m q) : Xf m q := by
  rcases hq with hq | hq | hq
  · exact .inl (hq.mono (by omega))
  · exact .inr (.inl hq)
  · exact .inr (.inr hq)

/-- **`Mid` through a change inside `Xc`** that keeps the entry's data memory and DF, the vector now `bs'`. -/
theorem Mid.step {m d d' : MachineData} {bs bs' : List UInt8} (h : Pre m) (hM : Mid m bs d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → Xc m q) (hk : Kept m.dmem d'.dmem) (hdf : d'.df = m.df)
    (hv : VecOk m d'.dmem bs') : Mid m bs' d' :=
  ⟨⟨hM.cf.words.keep hf fun p hp j hj hx => ws_not h p hp j hj (hX _ hx), hdf, hk⟩, hv,
    (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => xc_xf (hX q hq)⟩

/-- The header in the window: data memory at the entry. -/
theorem hdr_mapped {m : MachineData} (h : Pre m) : Mapped m.dmem (V m) 24 := by
  obtain ⟨fM, -, -⟩ := frame_ok h (Kept.refl m.dmem)
  exact fM.shift (o := 24) (by decide)

/-- The header's place. -/
theorem vN {m : MachineData} (h : Pre m) : (V m).toNat = (Wc m).toNat + stack + 264 := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  have h0 := h.sp
  unfold V
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The header's bytes in `Xc`. -/
theorem hdr_xc {m : MachineData} (h : Pre m) {q : BitVec 64} (hq : InRange (V m) 24 q) : Xc m q := by
  have e := vN h
  have hn := h.wNw
  unfold NoWrap at hn
  rw [inRange_iff (by omega_only [e, hn])] at hq
  exact .inl ((inRange_iff (h.wNw.mono (by omega_only []))).mpr ⟨by omega_only [e, hq], by omega_only [e, hq]⟩)

/-- The old buffer's bytes were not data memory. -/
theorem old_none {m : MachineData} {d : DataMem} {bs : List UInt8} (hv : VecOk m d bs) {q : BitVec 64}
    (hq : InRange (ptrW d (V m)) (oszW 1 d (V m)) q) : m.dmem.get? q = none := by
  unfold oszW at hq
  split at hq
  · exact absurd hq (Nat.not_lt_zero _)
  · exact none_of_in hv.fresh (by rwa [Nat.mul_one] at hq)

/-- A new buffer's bytes were not data memory: each in the old one or not data memory before. -/
theorem new_fresh {m : MachineData} {d : DataMem} {bs : List UInt8} (hv : VecOk m d bs) (hk : Kept m.dmem d)
    {p : BitVec 64} {n : Nat} (h : ∀ i < n, ¬InRange (ptrW d (V m)) (oszW 1 d (V m)) (p + BitVec.ofNat 64 i) →
      d.get? (p + BitVec.ofNat 64 i) = none) :
    ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none := by
  intro i hi
  by_cases hin : InRange (ptrW d (V m)) (oszW 1 d (V m)) (p + BitVec.ofNat 64 i)
  · exact old_none hv hin
  · exact none_of_kept hk (h i hi hin)

/-- The vector's header and buffer, its length and capacity, at a new state. -/
theorem vecOk_of {m : MachineData} {d d' : DataMem} {bs : List UInt8} (h : Pre m) (hv : VecOk m d bs)
    (hk : Kept m.dmem d') {L : Nat} (hlen : lenW d' (V m) = L) (hle : L ≤ capW d' (V m))
    (hcap : capW d' (V m) < 2 ^ 63)
    (hbuf : capW d' (V m) ≠ 0 → ptrW d' (V m) ≠ 0 ∧ live d' (ptrW d' (V m)) = some (capW d' (V m)) ∧
      Mapped d' (ptrW d' (V m)) (capW d' (V m)) ∧ NoWrap (ptrW d' (V m)) (capW d' (V m)) ∧
      Apart (ptrW d' (V m)) (capW d' (V m)) base size)
    (hfr : ∀ i < capW d' (V m), m.dmem.get? (ptrW d' (V m) + BitVec.ofNat 64 i) = none) {bs' : List UInt8}
    (hl : bs'.length = L) (hb : bytesOf d' (ptrW d' (V m)) L = bs') : VecOk m d' bs' := by
  have hd := hv.hdr
  have hsM := hdr_mapped h
  have hwM : Mapped m.dmem (Wc m) (stack + 256) := h.wMap.mono (by omega)
  refine ⟨⟨hsM.of_kept hk, hd.sNw, hd.sG, hd.sW, by omega, by omega, fun hc => ?_⟩, by omega,
    by rw [hl]; exact hb, hfr⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hbuf hc
  have hc0 : 0 < capW d' (V m) := Nat.pos_of_ne_zero hc
  simp only [Nat.mul_one]
  exact ⟨a1, a2, a3, a4, a5, fresh_apart hfr a4 hwM hc0 (by omega), fresh_apart hfr a4 hsM hc0 (by decide)⟩

end

section
variable [AllocModel]

/-- **A byte pushed**: the header's capacity and pointer kept, its length one more, the byte at the end, the old bytes
and the registry kept. -/
theorem VecOk.push {m : MachineData} {d d' : DataMem} {bs : List UInt8} (h : Pre m) (hv : VecOk m d bs)
    (hk : Kept m.dmem d') (hk2 : Kept d d') (hlt : bs.length < capW d (V m)) (hc : word d' (V m) = word d (V m))
    (hp : ptrW d' (V m) = ptrW d (V m))
    (hl : word d' (V m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (bs.length + 1))
    (hbuf : ∀ i < bs.length,
      d'.get? (ptrW d (V m) + BitVec.ofNat 64 i) = d.get? (ptrW d (V m) + BitVec.ofNat 64 i))
    {b : UInt8} (hb : bytesOf d' (ptrW d (V m) + BitVec.ofNat 64 bs.length) 1 = [b])
    (hlive : ∀ q, live d' q = live d q) : VecOk m d' (bs ++ [b]) := by
  have hd := hv.hdr
  have hcap : capW d' (V m) = capW d (V m) := by unfold capW; rw [hc]
  have hco := hd.capOk
  refine vecOk_of h hv hk (L := bs.length + 1) (by unfold lenW; rw [hl, BitVec.toNat_ofNat]; omega)
    (by rw [hcap]; omega) (by rw [hcap]; omega) (fun h0 => ?_) (by rw [hcap, hp]; exact hv.fresh)
    (by simp) ?_
  · rw [hcap] at h0 ⊢
    rw [hp, hlive]
    obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hd.own h0
    simp only [Nat.mul_one] at o2 o3 o4 o5
    exact ⟨o1, o2, o3.of_kept hk2, o4, o5⟩
  · have hkeep : bytesOf d' (ptrW d (V m)) bs.length = bytesOf d (ptrW d (V m)) bs.length := by
      unfold bytesOf
      exact List.map_congr_left fun j hj => by rw [hbuf j (List.mem_range.mp hj)]
    rw [hp, bytesOf_append, hkeep, hv.bytes, hb]

end

section
variable [AllocModel] [Host]

/-- **A call to `spec_extend`** at the frame's base, `self` the frame's vector, the slice data memory at the entry and
apart from the callee's window, the header and the registry: the vector holds the slice's bytes appended. -/
theorem extCall {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {bs : List UInt8} (hpre : Pre m) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.Post)
    (hpc : Stop.Ok env k st (.call seL i)) (hM : Mid m bs st.data) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st.data .rdi = V m) {src : BitVec 64} {n : Nat} (hsi : reg st.data .rsi = src)
    (hdx : reg st.data .rdx = src + BitVec.ofNat 64 n) (hn : 0 < n) (hsM : Mapped m.dmem src n)
    (hsN : NoWrap src n) (hsW : Apart src n (Wc m) (stack + 256)) (hsV : Apart src n (V m) 24)
    (hsG : Apart src n base size) (hlen : bs.length + n ≤ 2 ^ 60)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      Mid m (bs ++ bytesOf st.data.dmem src n) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hM.cf.kept
  have hV := hM.vec
  have hd := hV.hdr
  have hL := hV.len
  have hrsp : (rspOf st.data).toNat = (B m).toNat + 8 := by rw [hsp]; exact bN hpre (by decide)
  have hWS : SpecExtend.WS st.data = Wc m := by
    unfold SpecExtend.WS
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), hrsp, hW, hB]
    omega
  have hself : SpecExtend.selfOf st.data = V m := hdi
  have hsrc : SpecExtend.srcOf st.data = src := hsi
  have hnB : SpecExtend.nOf st.data = n := by
    unfold SpecExtend.nOf SpecExtend.nB
    rw [hdx, hsi, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hlenO : SpecExtend.lenOf st.data = bs.length := by unfold SpecExtend.lenOf; rw [hself, hL]
  have hcapO : SpecExtend.capOf st.data = capW st.data.dmem (V m) := by unfold SpecExtend.capOf; rw [hself]
  have hP : SpecExtend.Pre st.data := by
    refine ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, by rw [hWS]; exact (hpre.wMap.mono (by omega)).of_kept hk,
      by rw [hWS]; exact hpre.wNw.mono (by omega), by rw [hWS]; exact hpre.wG.mono (by omega) (Nat.le_refl _),
      by rw [hWS, hself]; exact hd, by rw [hsrc, hnB]; exact hsM.of_kept hk, by rw [hsrc, hnB]; exact hsN,
      by rw [hsrc, hnB, hWS]; exact hsW, by rw [hsrc, hnB, hself]; exact hsV, by rw [hsrc, hnB]; exact hsG,
      fun hc => ?_, fun hlt => ?_, hM.cf.df.trans hpre.df⟩
    · rw [hcapO] at hc
      obtain ⟨-, -, -, hnw, -, -, -⟩ := hd.own hc
      rw [hsrc, hnB, hcapO]
      unfold SpecExtend.ptrOf
      rw [hself]
      exact (fresh_apart hV.fresh (by rwa [Nat.mul_one] at hnw) hsM (Nat.pos_of_ne_zero hc) hn).symm.mono
        (Nat.le_refl _) (by omega)
    · rw [hcapO, hlenO, hnB] at hlt ⊢
      exact ⟨by omega, Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩⟩
  refine call_leaf hpc hse hP fun st' hpc' hsp' hQ => ?_
  obtain ⟨hR, hlw, hby, hfr, hsv⟩ := hQ
  unfold SpecExtend.Chg SpecExtend.Old SpecExtend.ptrOf at hfr
  rw [hself, hnB] at hR
  rw [hself, hlenO, hnB] at hlw
  rw [hself, hlenO, hnB, hsrc] at hby
  rw [hself, hWS] at hfr
  unfold SpecExtend.Old SpecExtend.ptrOf at hsv
  rw [hself] at hsv
  have hk' : Kept m.dmem st'.data.dmem := fun q hq =>
    hsv.2.1 q (fun hin => by rw [old_none hV hin] at hq; exact absurd hq (by decide)) (hk q hq)
  have hfr' : ∀ i < capW st'.data.dmem (V m),
      m.dmem.get? (ptrW st'.data.dmem (V m) + BitVec.ofNat 64 i) = none :=
    new_fresh hV hk fun i hi hn' => hR.fresh i (by omega) hn'
  have hlen' : lenW st'.data.dmem (V m) = bs.length + n := by
    unfold lenW
    rw [hlw, BitVec.toNat_ofNat]
    omega
  have hroom := hR.room
  rw [hL] at hroom
  have hv' : VecOk m st'.data.dmem (bs ++ bytesOf st.data.dmem src n) := by
    refine vecOk_of hpre hV hk' hlen' (by omega) (by have := hR.capOk; omega) (fun hc => ?_) hfr'
      (by rw [List.length_append, bytesOf_length]) ?_
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hR.buf hc
      simp only [Nat.mul_one] at a2 a3 a4 a5
      exact ⟨a1, a5, a3, a2, a4⟩
    · have hkeep : bytesOf st'.data.dmem (ptrW st'.data.dmem (V m)) bs.length =
          bytesOf st.data.dmem (ptrW st.data.dmem (V m)) bs.length := by
        unfold bytesOf
        exact List.map_congr_left fun j hj => by
          rw [hR.keep j (by rw [hL, Nat.mul_one]; exact List.mem_range.mp hj)]
      rw [bytesOf_append, hby, hkeep, hV.bytes]
  refine cont st' hpc' ?_ ?_ hsv.1
  · rw [hsp', hsp, BitVec.add_assoc]
    rfl
  · refine hM.step hpre hfr (fun q hq => ?_) hk' (hsv.2.2.trans (hM.cf.df)) hv'
    rcases hq with hq | hq | hq | hq | hq
    · exact hdr_xc hpre hq
    · exact .inr (.inr (old_none hV hq))
    · exact .inr (.inr (none_of_in hfr' (by rwa [Nat.mul_one] at hq)))
    · exact .inr (.inl hq)
    · exact .inl (hq.mono (by omega))

/-- **A call to `grow_one`** at the frame's base on the frame's full vector: room for one more byte. -/
theorem growCall {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {bs : List UInt8} (hpre : Pre m)
    (hgo : Spec (Labels.label goL) (GrowNNInline.Pre 1 1 GrowNNOne4.nc) (GrowNNInline.Post 1 1 GrowNNOne4.nc))
    (hpc : Stop.Ok env k st (.call goL i)) (hM : Mid m bs st.data) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st.data .rdi = V m) (hfull : capW st.data.dmem (V m) = bs.length) (hlen : bs.length + 1 ≤ 2 ^ 60)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      Mid m bs st'.data → bs.length < capW st'.data.dmem (V m) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      SameOutside st.data.dmem st'.data.dmem (Xc m) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hM.cf.kept
  have hV := hM.vec
  have hd := hV.hdr
  have hL := hV.len
  have wN := hpre.wNw
  have wG := hpre.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at wN b0
  unfold Apart at wG
  simp only [Nat.reducePow, ← Nat.add_assoc] at wN wG b0
  have hrsp : (rspOf st.data).toNat = (B m).toNat + 8 := by rw [hsp]; exact bN hpre (by decide)
  have hGW : (GrowNNInline.W st.data).toNat = (Wc m).toNat + 168 := by
    unfold GrowNNInline.W
    rw [toNat_below (by omega), hrsp, hW, hB]
    omega
  have hself : GrowNNInline.selfOf st.data = V m := hdi
  have hcap : GrowNNInline.capOf st.data = capW st.data.dmem (V m) := by unfold GrowNNInline.capOf; rw [hself]; rfl
  have hptr : GrowNNInline.ptrOf st.data = ptrW st.data.dmem (V m) := by unfold GrowNNInline.ptrOf; rw [hself]; rfl
  have hosz : GrowNNInline.osz 1 st.data = oszW 1 st.data.dmem (V m) := by
    unfold GrowNNInline.osz oszW
    rw [hcap]
  have hnc : GrowNNOne4.nc st.data = max 8 (2 * bs.length) := by unfold GrowNNOne4.nc; rw [hcap, hfull]
  have e := vN hpre
  have apW : ∀ {x : BitVec 64} {n : Nat}, Apart x n (Wc m) (stack + 256) →
      Apart x n (GrowNNInline.W st.data) (stack + 88) := fun ha => by
    unfold Apart at ha ⊢
    rw [hGW]
    omega
  have hP : GrowNNInline.Pre 1 1 GrowNNOne4.nc st.data := by
    obtain ⟨wm, wn⟩ := part_ok hpre.wMap hpre.wNw hk (b := GrowNNInline.W st.data) (n := stack + 88) (by omega)
      (by omega)
    refine ⟨by rw [hcap]; exact hd.capOk, by rw [hnc, Nat.mul_one]; exact Nat.max_le.mpr ⟨by omega, by omega⟩,
      by rw [hrsp]; omega, wm, wn, by unfold Apart; rw [hGW]; omega,
      by rw [hself]; exact ((hdr_mapped hpre).of_kept hk).mono (by decide),
      by rw [hself]; exact hd.sNw.mono (by decide),
      by rw [hself]; exact hd.sG.mono (by decide) (Nat.le_refl _), by rw [hself]; exact apW (hd.sW.mono (by decide)
      (Nat.le_refl _)), fun hc => ?_, hM.cf.df.trans hpre.df⟩
    rw [hcap] at hc
    rw [hcap, hptr, hself]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd.own hc
    exact ⟨o1, o2, o3, o4, o5, apW o6, o7.mono (Nat.le_refl _) (by decide)⟩
  refine call_leaf hpc hgo hP fun st' hpc' hsp' hQ => ?_
  obtain ⟨hcw, hmv, hfr, hsv⟩ := hQ
  rw [hself, hnc] at hcw
  rw [hptr, hosz, hnc, hself] at hmv
  rw [hself, hptr, hosz, hnc] at hfr
  rw [hptr, hosz] at hsv
  have hk' : Kept m.dmem st'.data.dmem := fun q hq =>
    hsv.2.1 q (fun hin => by rw [old_none hV hin] at hq; exact absurd hq (by decide)) (hk q hq)
  have hcap' : capW st'.data.dmem (V m) = max 8 (2 * bs.length) := by
    unfold capW
    rw [hcw, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.max_lt.mpr ⟨by omega, by omega⟩)
  have hfr' : ∀ i < capW st'.data.dmem (V m),
      m.dmem.get? (ptrW st'.data.dmem (V m) + BitVec.ofNat 64 i) = none :=
    new_fresh hV hk fun i hi hn' => hmv.2.2.2.2.2.2.1 i (by rw [hcap'] at hi; omega) hn'
  have hsM := hdr_mapped hpre
  have hlen' : lenW st'.data.dmem (V m) = bs.length := by
    rw [← hL]
    unfold lenW
    rw [hfr.word fun j hj hx => ?_]
    have hq : (m.dmem.get? (V m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j)).isSome := by
      rw [← add_ofNat_add]
      exact hsM _ (by omega)
    have ha : (V m + BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat = (V m).toNat + 16 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff (by omega), ha] at hx
      omega
    · rw [old_none hV hx] at hq
      exact absurd hq (by decide)
    · rw [Nat.mul_one, ← hcap'] at hx
      rw [none_of_in hfr' hx] at hq
      exact absurd hq (by decide)
    · rw [inRange_iff b0, ha] at hx
      have := hd.sG
      unfold Apart at this
      omega
    · rw [inRange_iff (by rw [hGW]; omega), ha, hGW] at hx
      omega
  have hv' : VecOk m st'.data.dmem bs := by
    refine vecOk_of hpre hV hk' hlen' (by rw [hcap']; omega)
      (by rw [hcap']; exact Nat.max_lt.mpr ⟨by omega, by omega⟩) (fun _ => ?_) hfr' rfl ?_
    · rw [hcap']
      rw [Nat.mul_one] at hmv
      exact ⟨hmv.1, hmv.2.2.2.2.2.2.2.2.1, hmv.2.2.1, hmv.2.1, hmv.2.2.2.1⟩
    · refine Eq.trans ?_ hV.bytes
      unfold bytesOf
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      have hcp := hmv.2.2.2.2.2.1 j (by
        rw [Nat.lt_min]
        unfold oszW
        rw [hfull]
        split <;> omega)
      rw [show ptrW st'.data.dmem (V m) = word st'.data.dmem (V m + BitVec.ofNat 64 8) from rfl, hcp]
  have hfrX : SameOutside st.data.dmem st'.data.dmem (Xc m) := hfr.mono fun q hq => by
    rcases hq with hq | hq | hq | hq | hq
    · exact hdr_xc hpre (hq.mono (by decide))
    · exact .inr (.inr (old_none hV hq))
    · rw [Nat.mul_one, ← hcap'] at hq
      exact .inr (.inr (none_of_in hfr' hq))
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [hGW]; omega), hGW] at hq
      exact .inl ((inRange_iff (hpre.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩)
  refine cont st' hpc' ?_ (hM.step hpre hfrX (fun q hq => hq) hk' (hsv.2.2.trans (hM.cf.df)) hv')
    (by rw [hcap']; omega) hsv.1 hfrX
  rw [hsp', hsp, BitVec.add_assoc]
  rfl

end

end

end X86.Pilot.ToBytes2
