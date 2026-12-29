module

public import Elf.X64.Linear

/-!
# The size of a `ud2` in an accepted layout

`decodeX64Instr` accepts a `ud2` only as the two bytes `0F 0B` (`decodeX64Instr_ud2`), and only a
decoded `ud2` matches the program's `ud2` (`x64InstrMatches_ud2`). So the sizes that
`matchX64Program` returns give each `ud2` of the program the size 2 (`matchX64Program_ud2`).

`verifyX64Elf_ud2Size`: if `verifyX64Elf` accepts an ELF, the directive after each `ud2` of a code
function is 2 bytes after it, in the `Host` that `mkX64Host` builds from the layout.
-/

namespace NativeRustc.Binary.X64

public section

/-- **A decoded `ud2` is of length 2.** -/
theorem decodeX64Instr_ud2 {bs : ByteArray} {off pc len : Nat} {aw w : Width}
    (h : decodeX64Instr bs off pc = .ok (.regular aw w .ud2, len)) :
    aw = .W64 ∧ w = .W64 ∧ len = 2 := by
  unfold decodeX64Instr at h
  cases hc : decodeX64InstrCore bs off pc with
  | error e => rw [hc] at h; cases h
  | ok r =>
    rw [hc] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hne
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [isUd2Instr, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hne
      simp only [Prod.mk.injEq, Instr.regular.injEq] at hne
      obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := hne
      exact ⟨rfl, rfl, rfl⟩

/-- **Only a decoded `ud2` matches an expected `ud2`.** -/
theorem x64InstrMatches_ud2 {decoded : Instr} {pc nextPc : Nat} {lookupLabel : Label → Option Nat}
    {allowExt : Label → Bool}
    (h : x64InstrMatches (.regular .W64 .W64 .ud2) decoded pc nextPc lookupLabel allowExt = true) :
    decoded = .regular .W64 .W64 .ud2 := by
  refine Classical.byContradiction fun hne => ?_
  have hf : x64InstrMatches (.regular .W64 .W64 .ud2) decoded pc nextPc lookupLabel allowExt = false := by
    cases decoded with
    | regular aw2 w2 op2 =>
      cases aw2 <;> cases w2 <;> first | rfl | (cases op2 <;> first | rfl | exact absurd rfl hne)
    | avx aw2 w2 op2 => rfl
  rw [hf] at h
  cases h

end

end NativeRustc.Binary.X64

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64 NativeRustc.Binary.X64 NativeRustc.Binary.Elf64

public section

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem instrSizeList_unsized {I C : Type} (d : Directive I C) (hd : sizedByLayout d = false)
    (ds : Program I C) (t : List Nat) : instrSizeList (d :: ds) t = 1 :: instrSizeList ds t := by
  cases t <;> simp [instrSizeList, hd]

private theorem instrSizeList_sized {I C : Type} (d : Directive I C) (hd : sizedByLayout d = true)
    (ds : Program I C) (s : Nat) (t : List Nat) :
    instrSizeList (d :: ds) (s :: t) = max 1 s :: instrSizeList ds t := by
  simp [instrSizeList, hd]

/-- `matchX64Program_ud2` for the loop of `matchX64Program`, from any offset. -/
private theorem matchGo_ud2 (bytes : ByteArray) (vaddr : Nat) (lk : _root_.Label → Option Nat)
    (ae : _root_.Label → Bool) :
    ∀ (ds : _root_.Program) (off idx : Nat) (acc res : List Nat),
      matchX64Program.go bytes vaddr lk ae off idx acc ds = .ok res →
      ∃ tail, res = acc.reverse ++ tail ∧
        ∀ j : Nat,
          ds[j]? = some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive) →
          (instrSizeList ds tail)[j]? = some 2
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], fun j hj => by simp at hj⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds off (idx + 1) acc res h
      refine ⟨tail, hres, fun j hj => ?_⟩
      cases j with
      | zero => simp at hj
      | succ j => rw [instrSizeList_unsized _ rfl]; simpa using hq j (by simpa using hj)
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds _ (idx + 1) _ res h
          refine ⟨(a - (vaddr + off) % a) % a :: tail, by simp [hres], fun j hj => ?_⟩
          rw [instrSizeList_sized _ rfl]
          cases j with
          | zero => simp at hj
          | succ j => simpa using hq j (by simpa using hj)
    · next e ds' heq =>
      cases heq
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hm =>
          obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
          refine ⟨len :: tail, by simp [hres], fun j hj => ?_⟩
          rw [instrSizeList_sized _ rfl]
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Directive.instr.injEq] at hj
            subst hj
            have hm' : x64InstrMatches (.regular .W64 .W64 .ud2) dec (vaddr + off) (vaddr + off + len) lk ae =
                true := by
              simpa using hm
            have hd := x64InstrMatches_ud2 hm'
            subst hd
            obtain ⟨-, -, rfl⟩ := decodeX64Instr_ud2 hdec
            rfl
          | succ j => simpa using hq j (by simpa using hj)
    · cases h

/-- The sizes that `matchX64Program` returns give each `ud2` of the program the size 2. -/
theorem matchX64Program_ud2 {bytes : ByteArray} {vaddr : Nat} {prog : _root_.Program}
    {lk : _root_.Label → Option Nat} {ae : _root_.Label → Bool} {szs : List Nat}
    (h : matchX64Program bytes vaddr prog lk ae = .ok szs) {j : Nat}
    (hj : prog[j]? = some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive)) :
    (instrSizeList prog szs)[j]? = some 2 := by
  obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae prog 0 0 [] szs h
  simp only [List.reverse_nil, List.nil_append] at hres
  subst hres
  exact hq j hj

/-- A check `if c then throw e` that let the rest `x` run. -/
private theorem of_check {ε α β : Type} {c : Prop} [Decidable c] {e : ε} {f : α → Except ε β}
    {x : Except ε β} {b : β} (h : (if c then throw e >>= f else x) = .ok b) : x = .ok b := by
  split at h
  · cases h
  · exact h

/-- What holds for the element of each round of a `for` loop that ends without an error. -/
private theorem forIn_all {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit.{1})} {P : α → Prop}
    (hf : ∀ x u r, f x u = .ok r → P x ∧ ∃ v, r = .yield v) :
    ∀ (xs : List α) (u v : PUnit.{1}), forIn xs u f = .ok v → ∀ x ∈ xs, P x
  | [], _, _, _ => by simp
  | x :: xs, u, v, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨r, hx, h⟩ := bind_ok h
    obtain ⟨hp, w, rfl⟩ := hf x u r hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hp
    · exact forIn_all hf xs w v h y hy

/-- The bytes of each code function of an accepted ELF match its program with exactly its sizes in
the layout. -/
private theorem verifyX64ElfBytes_match {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (h : verifyX64ElfBytes spec elfBytes lay = .ok ()) :
    ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes, ∃ slice lk,
      matchX64Program slice x.1.2 x.1.1.2 lk spec.allowExt = .ok x.2 := by
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, -, h⟩ := bind_ok h
  have h := of_check (of_check (of_check h))
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, h, -⟩ := bind_ok h
  refine forIn_all (fun x u r hx => ?_) _ _ _ h
  obtain ⟨⟨⟨name, prog⟩, vaddr⟩, szs⟩ := x
  have hx := of_check (of_check (of_check hx))
  split at hx
  · next slice _ =>
    obtain ⟨dec, hm, hx⟩ := bind_ok hx
    split at hx
    · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht
    · next hne =>
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      exact ⟨⟨slice, _, by rw [hm, hne]⟩, _, hx.symm⟩
  · obtain ⟨_, ht, -⟩ := bind_ok hx; cases ht

private theorem codeOffset_succ (F : _root_.Program) (szs : List Nat) {j n : Nat} (hj : j < F.length)
    (hn : (instrSizeList F szs)[j]? = some n) :
    codeOffset F szs (j + 1) = codeOffset F szs j + directiveBytes F[j] n := by
  unfold codeOffset
  rw [List.take_add_one, List.sum_append, List.getElem?_zipWith, List.getElem?_eq_getElem hj, hn]
  simp

private theorem ofNat_add_two (a : Nat) : Int64.ofNat (a + 2) = Int64.ofNat a + 2 := by
  apply Int64.toBitVec_inj.mp
  change BitVec.ofNat 64 (a + 2) = BitVec.ofNat 64 a + BitVec.ofNat 64 2
  rw [← BitVec.ofNat_add]

/-- An accepted ELF's code function `i` matches its program with exactly its sizes in the layout. -/
private theorem verifyX64Elf_match {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {i : Nat} (hi : i < spec.codeFns.length) :
    ∃ slice lk, matchX64Program slice (lay.codeAddrs.getD i 0) spec.codeFns[i].2 lk spec.allowExt =
      .ok (lay.instrSizes.getD i []) := by
  have hst' := verifyX64Elf_structuralOk hok
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, _⟩, _⟩, _⟩ := hst'
  have hiZ : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
    simp [hlenC, hlenS, hi]
  obtain ⟨slice, lk, hm⟩ := verifyX64ElfBytes_match (verifyX64Elf_bytes hok) _ (List.getElem_mem hiZ)
  simp only [List.getElem_zip] at hm
  have hgetC : lay.codeAddrs.getD i 0 = lay.codeAddrs[i] := by
    simp [List.getD, show i < lay.codeAddrs.length by omega]
  have hgetS : lay.instrSizes.getD i [] = lay.instrSizes[i] := by
    simp [List.getD, show i < lay.instrSizes.length by omega]
  exact ⟨slice, lk, by rw [hgetC, hgetS]; exact hm⟩

/-- On any `Host` that places a program `F` at `k` with the addresses of `codeOffset` under sizes `szs`
that `matchX64Program` returned, each `ud2` directive `j` of `F` ends 2 bytes after it starts. -/
private theorem addrOf_ud2 [Host] {F : _root_.Program} {k a : Nat} {szs : List Nat}
    (haddr : ∀ j ≤ F.length, Host.addrOf (k + j) = Int64.ofNat (a + codeOffset F szs j))
    {slice : ByteArray} {lk : _root_.Label → Option Nat} {ae : _root_.Label → Bool}
    (hm : matchX64Program slice a F lk ae = .ok szs) {j : Nat}
    (hj : F[j]? = some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive)) :
    Host.addrOf (k + j + 1) = Host.addrOf (k + j) + 2 := by
  have hjF : j < F.length := by
    rcases Nat.lt_or_ge j F.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj
      cases hj
  have h2 := matchX64Program_ud2 hm hj
  have hd : F[j] = Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) := by
    rw [List.getElem?_eq_getElem hjF, Option.some.injEq] at hj
    exact hj
  rw [Nat.add_assoc, haddr (j + 1) hjF, haddr j (Nat.le_of_lt hjF), codeOffset_succ _ _ hjF h2, hd,
    show directiveBytes (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive) 2 = 2
      from rfl, ← Nat.add_assoc]
  exact ofNat_add_two _

/-- **A `ud2` of an accepted ELF takes 2 bytes at its verified placement.** If `verifyX64Elf`
accepts the ELF, the `Host` that `mkX64Host` builds places code function `i` at some `k`
(`Placed`), with its directive `j` at the address of `X64ElfLayout.structuralOk_addrOf`, and each
`ud2` directive `j` of the function ends 2 bytes after it starts. -/
theorem verifyX64Elf_ud2Size {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) {i : Nat} (hi : i < spec.codeFns.length) :
    letI : Host := mkX64Host spec lay (verifyX64Elf_structuralOk hok)
    ∃ k, Placed spec.codeFns[i].2 k ∧
      (∀ j ≤ spec.codeFns[i].2.length, Host.addrOf (k + j) =
        Int64.ofNat (lay.codeAddrs.getD i 0 + codeOffset spec.codeFns[i].2 (lay.instrSizes.getD i []) j)) ∧
      ∀ j, spec.codeFns[i].2[j]? =
          some (Directive.instr (Instr.regular .W64 .W64 Kraken.X64.Operation.ud2) : _root_.Directive) →
        Host.addrOf (k + j + 1) = Host.addrOf (k + j) + 2 := by
  letI : Host := mkX64Host spec lay (verifyX64Elf_structuralOk hok)
  obtain ⟨k, hP, haddr⟩ := X64ElfLayout.structuralOk_addrOf spec lay (verifyX64Elf_structuralOk hok) hi
  obtain ⟨slice, lk, hm⟩ := verifyX64Elf_match hok hi
  exact ⟨k, hP, haddr, fun _ hj => addrOf_ud2 haddr hm hj⟩

end

end NativeRustcX64.BinaryBridge
