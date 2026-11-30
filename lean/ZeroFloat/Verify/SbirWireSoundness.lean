/-
  ZeroFloat.Verify.SbirWireSoundness
  Canonical SBIR binary wire-format invariants (varint, fixed-width LE, section frames),
  modelled over `List Nat` bytes (every byte checked `< 256` by the decoders).
  The fixed-width little-endian conventions match `read_u16_le/u32_le/u64_le` in
  `crates/zf-format/src/wire.rs`; canonical varints and length-prefixed section frames
  are the zero-malleability layer behind the SHA-256 Merkle commitment.
  Init-only Lean 4.37; zero `sorry`, zero `native_decide`.
-/

namespace ZeroFloat.Verify.SbirWire

/-! ### Canonical LEB128 varint -/

def encodeVarint (n : Nat) : List Nat :=
  if h : n < 128 then [n] else (n % 128 + 128) :: encodeVarint (n / 128)
termination_by n
decreasing_by omega

theorem encodeVarint_lt {n : Nat} (h : n < 128) : encodeVarint n = [n] := by
  rw [encodeVarint]; simp [h]

theorem encodeVarint_ge {n : Nat} (h : ¬ n < 128) :
    encodeVarint n = (n % 128 + 128) :: encodeVarint (n / 128) := by
  rw [encodeVarint]; simp [h]

/-- Strict canonical decoder: rejects bytes `≥ 256`, truncation, and overlong encodings
    (a continuation byte whose tail decodes to `0`). -/
def decodeVarint : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
    if 256 ≤ b then none
    else if b < 128 then some (b, rest)
    else match decodeVarint rest with
      | none => none
      | some (m, r) => if m = 0 then none else some (m * 128 + (b - 128), r)

theorem decodeVarint_encodeVarint (n : Nat) (rest : List Nat) :
    decodeVarint (encodeVarint n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn generalizing rest with
  | _ n ih =>
    by_cases h : n < 128
    · have h1 : ¬ 256 ≤ n := by omega
      rw [encodeVarint_lt h]
      simp [decodeVarint, h, h1]
    · have h1 : ¬ 256 ≤ n % 128 + 128 := by omega
      have h2 : ¬ n % 128 + 128 < 128 := by omega
      have h3 : n / 128 ≠ 0 := by omega
      have key : n / 128 * 128 + (n % 128 + 128 - 128) = n := by omega
      rw [encodeVarint_ge h, List.cons_append]
      have key2 : n / 128 * 128 + n % 128 = n := by omega
      simp [decodeVarint, h1, h2, ih (n / 128) (by omega) rest, h3, key2]

theorem encodeVarint_injective {a b : Nat} (h : encodeVarint a = encodeVarint b) : a = b := by
  have h1 := decodeVarint_encodeVarint a []
  have h2 := decodeVarint_encodeVarint b []
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  exact (Prod.mk.inj (Option.some.inj h2)).1

theorem decodeVarint_canonical_unique : ∀ (bs : List Nat) (n : Nat) (rest : List Nat),
    decodeVarint bs = some (n, rest) → encodeVarint n ++ rest = bs
  | [], n, rest, h => by simp [decodeVarint] at h
  | b :: bs, n, rest, h => by
    unfold decodeVarint at h
    by_cases h1 : 256 ≤ b
    · simp [h1] at h
    · by_cases h2 : b < 128
      · simp [h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [encodeVarint_lt h2]; rfl
      · simp only [h1, h2, ite_false] at h
        cases hd : decodeVarint bs with
        | none => rw [hd] at h; simp at h
        | some p =>
          obtain ⟨m, r⟩ := p
          rw [hd] at h
          by_cases hm : m = 0
          · simp [hm] at h
          · simp [hm] at h
            obtain ⟨rfl, rfl⟩ := h
            have ih := decodeVarint_canonical_unique bs m r hd
            have hn : ¬ (m * 128 + (b - 128)) < 128 := by omega
            have e1 : (m * 128 + (b - 128)) % 128 + 128 = b := by omega
            have e2 : (m * 128 + (b - 128)) / 128 = m := by omega
            rw [encodeVarint_ge hn, e1, e2, List.cons_append, ih]

/-- Overlong (`≥128` byte followed by a terminal `0`) is rejected, for every tail. -/
theorem decodeVarint_rejects_overlong (b : Nat) (rest : List Nat) (hb : 128 ≤ b) :
    decodeVarint (b :: 0 :: rest) = none := by
  by_cases h : 256 ≤ b
  · simp [decodeVarint, h]
  · simp [decodeVarint, h, show ¬ b < 128 by omega]

/-- A lone continuation byte (truncated stream) is rejected. -/
theorem decodeVarint_rejects_truncated (b : Nat) (hb : 128 ≤ b) :
    decodeVarint [b] = none := by
  by_cases h : 256 ≤ b
  · simp [decodeVarint, h]
  · simp [decodeVarint, h, show ¬ b < 128 by omega]

theorem decodeVarint_rejects_nil : decodeVarint [] = none := rfl
theorem decodeVarint_rejects_byte_ge_256 (b : Nat) (rest : List Nat) (h : 256 ≤ b) :
    decodeVarint (b :: rest) = none := by simp [decodeVarint, h]

example : decodeVarint [0x80, 0x00] = none := by decide
example : decodeVarint [0x81, 0x00] = none := by decide
example : decodeVarint [0x80] = none := by decide
example : decodeVarint [] = none := by decide
example : encodeVarint 300 = [0xAC, 0x02] := by simp [encodeVarint]
example : decodeVarint [0xAC, 0x02, 7] = some (300, [7]) := by decide
example : encodeVarint 0 = [0] := by simp [encodeVarint]

/-! ### Fixed-width little-endian -/

def encodeLE : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => n % 256 :: encodeLE k (n / 256)

def decodeLE : Nat → List Nat → Option (Nat × List Nat)
  | 0, bs => some (0, bs)
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    if 256 ≤ b then none
    else match decodeLE k bs with
      | none => none
      | some (m, r) => some (b + 256 * m, r)

theorem decodeLE_encodeLE : ∀ (k n : Nat) (rest : List Nat), n < 256 ^ k →
    decodeLE k (encodeLE k n ++ rest) = some (n, rest)
  | 0, n, rest, h => by
    have : n = 0 := by simpa using h
    subst this; simp [encodeLE, decodeLE]
  | k + 1, n, rest, h => by
    have h' : n / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at h
      generalize 256 ^ k = P at *
      omega
    have h1 : ¬ 256 ≤ n % 256 := by omega
    have key : n % 256 + 256 * (n / 256) = n := by omega
    simp [encodeLE, decodeLE, h1, decodeLE_encodeLE k (n / 256) rest h', key]

theorem decodeLE_unique : ∀ (k : Nat) (bs : List Nat) (n : Nat) (rest : List Nat),
    decodeLE k bs = some (n, rest) → n < 256 ^ k ∧ encodeLE k n ++ rest = bs
  | 0, bs, n, rest, h => by
    simp [decodeLE] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encodeLE]
  | k + 1, [], n, rest, h => by simp [decodeLE] at h
  | k + 1, b :: bs, n, rest, h => by
    unfold decodeLE at h
    by_cases h1 : 256 ≤ b
    · simp [h1] at h
    · simp only [h1, ite_false] at h
      cases hd : decodeLE k bs with
      | none => rw [hd] at h; simp at h
      | some p =>
        obtain ⟨m, r⟩ := p
        rw [hd] at h
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hm, he⟩ := decodeLE_unique k bs m r hd
        have e1 : (b + 256 * m) % 256 = b := by omega
        have e2 : (b + 256 * m) / 256 = m := by omega
        constructor
        · rw [Nat.pow_succ]
          generalize 256 ^ k = P at *
          omega
        · simp [encodeLE, e1, e2, he]

theorem encodeLE_injective {k a b : Nat} (ha : a < 256 ^ k) (hb : b < 256 ^ k)
    (h : encodeLE k a = encodeLE k b) : a = b := by
  have h1 := decodeLE_encodeLE k a [] ha
  have h2 := decodeLE_encodeLE k b [] hb
  simp only [List.append_nil] at h1 h2
  rw [h] at h1
  rw [h1] at h2
  exact (Prod.mk.inj (Option.some.inj h2)).1

def encodeU16LE (n : Nat) : List Nat := encodeLE 2 n
def encodeU32LE (n : Nat) : List Nat := encodeLE 4 n
def encodeU64LE (n : Nat) : List Nat := encodeLE 8 n
def decodeU16LE (bs : List Nat) : Option (Nat × List Nat) := decodeLE 2 bs
def decodeU32LE (bs : List Nat) : Option (Nat × List Nat) := decodeLE 4 bs
def decodeU64LE (bs : List Nat) : Option (Nat × List Nat) := decodeLE 8 bs

theorem decodeU16LE_encodeU16LE (n : Nat) (rest : List Nat) (h : n < 65536) :
    decodeU16LE (encodeU16LE n ++ rest) = some (n, rest) :=
  decodeLE_encodeLE 2 n rest (by simpa using h)
theorem decodeU32LE_encodeU32LE (n : Nat) (rest : List Nat) (h : n < 4294967296) :
    decodeU32LE (encodeU32LE n ++ rest) = some (n, rest) :=
  decodeLE_encodeLE 4 n rest (by simpa using h)
theorem decodeU64LE_encodeU64LE (n : Nat) (rest : List Nat) (h : n < 18446744073709551616) :
    decodeU64LE (encodeU64LE n ++ rest) = some (n, rest) :=
  decodeLE_encodeLE 8 n rest (by simpa using h)

theorem encodeU16LE_injective {a b : Nat} (ha : a < 65536) (hb : b < 65536)
    (h : encodeU16LE a = encodeU16LE b) : a = b :=
  encodeLE_injective (k := 2) (by simpa using ha) (by simpa using hb) h
theorem encodeU32LE_injective {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (h : encodeU32LE a = encodeU32LE b) : a = b :=
  encodeLE_injective (k := 4) (by simpa using ha) (by simpa using hb) h
theorem encodeU64LE_injective {a b : Nat} (ha : a < 18446744073709551616)
    (hb : b < 18446744073709551616)
    (h : encodeU64LE a = encodeU64LE b) : a = b :=
  encodeLE_injective (k := 8) (by simpa using ha) (by simpa using hb) h

theorem decodeU16LE_unique {bs : List Nat} {n : Nat} {rest : List Nat}
    (h : decodeU16LE bs = some (n, rest)) : encodeU16LE n ++ rest = bs :=
  (decodeLE_unique 2 bs n rest h).2
theorem decodeU32LE_unique {bs : List Nat} {n : Nat} {rest : List Nat}
    (h : decodeU32LE bs = some (n, rest)) : encodeU32LE n ++ rest = bs :=
  (decodeLE_unique 4 bs n rest h).2
theorem decodeU64LE_unique {bs : List Nat} {n : Nat} {rest : List Nat}
    (h : decodeU64LE bs = some (n, rest)) : encodeU64LE n ++ rest = bs :=
  (decodeLE_unique 8 bs n rest h).2

example : encodeU32LE 0x01020304 = [4, 3, 2, 1] := by decide
example : decodeU32LE [4, 3, 2, 1, 9] = some (0x01020304, [9]) := by decide
example : decodeU16LE [1] = none := by decide
example : decodeU64LE [0, 0, 0, 0, 0, 0, 0, 1] = some (2 ^ 56, []) := by decide

/-! ### Section frames -/

abbrev Section := Nat × List Nat

def ValidBytes (l : List Nat) : Prop := ∀ b ∈ l, b < 256

instance (l : List Nat) : Decidable (ValidBytes l) :=
  inferInstanceAs (Decidable (∀ b ∈ l, b < 256))

def ValidSecs (secs : List Section) : Prop := ∀ s ∈ secs, ValidBytes s.2

def encodeSection (tag : Nat) (payload : List Nat) : List Nat :=
  encodeVarint tag ++ encodeVarint payload.length ++ payload

def decodeSection (bs : List Nat) : Option (Section × List Nat) :=
  match decodeVarint bs with
  | none => none
  | some (tag, r1) =>
    match decodeVarint r1 with
    | none => none
    | some (len, r2) =>
      if len ≤ r2.length ∧ ValidBytes (r2.take len) then
        some ((tag, r2.take len), r2.drop len)
      else none

theorem decodeSection_encodeSection (tag : Nat) (payload rest : List Nat)
    (hp : ValidBytes payload) :
    decodeSection (encodeSection tag payload ++ rest) = some ((tag, payload), rest) := by
  have e : encodeSection tag payload ++ rest =
      encodeVarint tag ++ (encodeVarint payload.length ++ (payload ++ rest)) := by
    simp [encodeSection, List.append_assoc]
  rw [e]
  unfold decodeSection
  simp only [decodeVarint_encodeVarint]
  have h1 : payload.length ≤ (payload ++ rest).length := by simp
  have h2 : (payload ++ rest).take payload.length = payload := List.take_left
  have h3 : (payload ++ rest).drop payload.length = rest := List.drop_left
  rw [h2, h3]
  simp [hp]

theorem decodeSection_unique {bs : List Nat} {s : Section} {rest : List Nat}
    (h : decodeSection bs = some (s, rest)) : encodeSection s.1 s.2 ++ rest = bs := by
  unfold decodeSection at h
  cases hd1 : decodeVarint bs with
  | none => rw [hd1] at h; simp at h
  | some p1 =>
    obtain ⟨tag, r1⟩ := p1
    rw [hd1] at h
    simp only [] at h
    cases hd2 : decodeVarint r1 with
    | none => rw [hd2] at h; simp at h
    | some p2 =>
      obtain ⟨len, r2⟩ := p2
      rw [hd2] at h
      simp only [] at h
      split at h
      · rename_i hc
        simp at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        have e1 := decodeVarint_canonical_unique bs tag r1 hd1
        have e2 := decodeVarint_canonical_unique r1 len r2 hd2
        have hl : (r2.take len).length = len := by simp; omega
        simp only [encodeSection, hl]
        rw [List.append_assoc, List.take_append_drop, List.append_assoc, e2, e1]
      · simp at h

theorem decodeSection_valid {bs : List Nat} {s : Section} {rest : List Nat}
    (h : decodeSection bs = some (s, rest)) : ValidBytes s.2 := by
  unfold decodeSection at h
  cases hd1 : decodeVarint bs with
  | none => rw [hd1] at h; simp at h
  | some p1 =>
    obtain ⟨tag, r1⟩ := p1
    rw [hd1] at h
    simp only [] at h
    cases hd2 : decodeVarint r1 with
    | none => rw [hd2] at h; simp at h
    | some p2 =>
      obtain ⟨len, r2⟩ := p2
      rw [hd2] at h
      simp only [] at h
      split at h
      · rename_i hc
        simp at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact hc.2
      · simp at h

/-- Multi-section stream: varint section count, then the frames. -/
def encodeBody : List Section → List Nat
  | [] => []
  | s :: ss => encodeSection s.1 s.2 ++ encodeBody ss

def encodeSections (secs : List Section) : List Nat :=
  encodeVarint secs.length ++ encodeBody secs

def decodeSectionsN : Nat → List Nat → Option (List Section × List Nat)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match decodeSection bs with
    | none => none
    | some (s, r) =>
      match decodeSectionsN n r with
      | none => none
      | some (ss, r') => some (s :: ss, r')

def decodeSections (bs : List Nat) : Option (List Section) :=
  match decodeVarint bs with
  | none => none
  | some (n, r) =>
    match decodeSectionsN n r with
    | some (ss, []) => some ss
    | _ => none

theorem decodeSectionsN_encodeBody : ∀ (secs : List Section) (rest : List Nat),
    ValidSecs secs →
    decodeSectionsN secs.length (encodeBody secs ++ rest) = some (secs, rest)
  | [], rest, _ => by simp [encodeBody, decodeSectionsN]
  | s :: ss, rest, hv => by
    have hs : ValidBytes s.2 := hv s (by simp)
    have hss : ValidSecs ss := fun x hx => hv x (by simp [hx])
    have e : encodeBody (s :: ss) ++ rest =
        encodeSection s.1 s.2 ++ (encodeBody ss ++ rest) := by
      simp [encodeBody, List.append_assoc]
    rw [List.length_cons, decodeSectionsN, e,
      decodeSection_encodeSection s.1 s.2 _ hs]
    simp only []
    rw [decodeSectionsN_encodeBody ss rest hss]

theorem decodeSectionsN_unique : ∀ (n : Nat) (bs : List Nat) (ss : List Section)
    (r : List Nat), decodeSectionsN n bs = some (ss, r) →
    ss.length = n ∧ encodeBody ss ++ r = bs ∧ ValidSecs ss
  | 0, bs, ss, r, h => by
    simp [decodeSectionsN] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encodeBody, ValidSecs]
  | n + 1, bs, ss, r, h => by
    unfold decodeSectionsN at h
    cases hd : decodeSection bs with
    | none => rw [hd] at h; simp at h
    | some p =>
      obtain ⟨s, r1⟩ := p
      rw [hd] at h
      simp only [] at h
      cases hd2 : decodeSectionsN n r1 with
      | none => rw [hd2] at h; simp at h
      | some q =>
        obtain ⟨ss', r2⟩ := q
        rw [hd2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, he, hv⟩ := decodeSectionsN_unique n r1 ss' _ hd2
        have e1 := decodeSection_unique hd
        refine ⟨by simp [hl], ?_, ?_⟩
        · simp only [encodeBody, List.append_assoc, he, e1]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact decodeSection_valid hd
          · exact hv x hx

theorem decodeSections_encodeSections (secs : List Section) (hv : ValidSecs secs) :
    decodeSections (encodeSections secs) = some secs := by
  unfold decodeSections encodeSections
  have := decodeVarint_encodeVarint secs.length (encodeBody secs)
  rw [this]
  simp only []
  have h2 := decodeSectionsN_encodeBody secs [] hv
  rw [List.append_nil] at h2
  rw [h2]

/-- Wire uniqueness / non-malleability: parsing succeeds on at most one byte string per
    section list. -/
theorem decodeSections_unique {bs : List Nat} {secs : List Section}
    (h : decodeSections bs = some secs) : encodeSections secs = bs := by
  unfold decodeSections at h
  cases hd : decodeVarint bs with
  | none => rw [hd] at h; simp at h
  | some p =>
    obtain ⟨n, r⟩ := p
    rw [hd] at h
    simp only [] at h
    cases hs : decodeSectionsN n r with
    | none => rw [hs] at h; simp at h
    | some q =>
      obtain ⟨ss, r2⟩ := q
      rw [hs] at h
      cases r2 with
      | cons x xs => simp at h
      | nil =>
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hl, he, _⟩ := decodeSectionsN_unique n r ss [] hs
        have e1 := decodeVarint_canonical_unique bs n r hd
        simp only [List.append_nil] at he
        unfold encodeSections
        rw [hl, he, e1]

theorem decodeSections_inj {a b : List Nat} {secs : List Section}
    (ha : decodeSections a = some secs) (hb : decodeSections b = some secs) : a = b := by
  rw [← decodeSections_unique ha, ← decodeSections_unique hb]

theorem encodeSections_injective {s1 s2 : List Section} (h1 : ValidSecs s1)
    (h2 : ValidSecs s2) (h : encodeSections s1 = encodeSections s2) : s1 = s2 := by
  have a := decodeSections_encodeSections s1 h1
  have b := decodeSections_encodeSections s2 h2
  rw [h] at a
  rw [a] at b
  exact Option.some.inj b

example : encodeSection 1 [10, 20] = [1, 2, 10, 20] := by simp [encodeSection, encodeVarint]
example : decodeSection [1, 2, 10, 20, 99] = some ((1, [10, 20]), [99]) := by decide
example : decodeSection [1, 5, 10] = none := by decide
example : decodeSection [1, 1, 300] = none := by decide
example : encodeSections [(1, [7]), (2, [])] = [2, 1, 1, 7, 2, 0] := by
  simp [encodeSections, encodeBody, encodeSection, encodeVarint]
example : decodeSections [2, 1, 1, 7, 2, 0] = some [(1, [7]), (2, [])] := by decide
example : decodeSections [2, 1, 1, 7, 2, 0, 0] = none := by decide
example : decodeSections [1, 0x81, 0x00, 0] = none := by decide

end ZeroFloat.Verify.SbirWire
