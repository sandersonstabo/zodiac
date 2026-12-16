import Zodiac.Numbers.Slice

namespace Zodiac.Numbers

open Free Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 48000000

theorem fixedLetter {k : Key Char} (g : Grid pack choices k)
    {i : Char} (hi : i ∈ pack) (out : i ∉ flexible) : k i = exampleKey i := by
  have mem := g i hi
  simpa [choices,out] using mem

theorem enough {k : Key Char} (g : Grid pack choices k) : allowed k := by
  refine ⟨20,"TWENTY","THREE",(rule _ _).mpr (broad g),by unfold permitted; decide +kernel,?_⟩
  have all : ∀ i ∈ ['J','|','#','O','k','[','R','T','G','X','6'],
      i ∈ pack ∧ i ∉ flexible := by decide +kernel
  have eq : ∀ i ∈ ['J','|','#','O','k','[','R','T','G','X','6'], k i = exampleKey i :=
    fun i hi => fixedLetter g (all i hi).1 (all i hi).2
  change mismatches k [('J','T'),('|','W'),('#','E'),('O','N'),('k','T'),('[','Y')] +
    mismatches k [('R','T'),('T','H'),('G','R'),('X','E'),('6','E')] ≤ 1
  simp [mismatches,eq,exampleKey]

theorem count : Count := by
  have unique : ∀ i ∈ pack, (choices i).Nodup := by decide +kernel
  have n := grid (by decide +kernel : pack.Nodup) unique
  have same := exchange (t:=z32) n (fun _ a _ b => sameWords (broad a) (broad b))
  rw [show (pack.map fun i => (choices i).length).prod = 185220 by decide +kernel] at same
  apply same.transport
  intro w
  constructor
  · rintro ⟨k,g,eq⟩
    exact ⟨k,enough g,eq⟩
  rintro ⟨k,h,eq⟩
  exact ⟨k,narrow h,eq⟩

theorem edges : Edges := by
  intro k h
  have agree := spelled h
  have s : k 'C' = 'S' := agree ('C','S') (by decide +kernel)
  have a : k 'E' = 'A' := agree ('E','A') (by decide +kernel)
  have n : k 'z' = 'N' := agree ('z','N') (by decide +kernel)
  have m := narrow h 'L' (by decide +kernel)
  have cert : ∀ v ∈ choices 'L', ∀ w ∈ connectors,
      ['S'] ≠ w.toList.take 1 ∧
      (['A',v].take w.length = w.toList.take 2 → w = "A" ∨ w = "AT") := by decide +kernel
  refine ⟨s,a,n,?_⟩
  intro word hw
  obtain ⟨pre,last⟩ := cert _ m word hw
  constructor
  · intro eq
    apply pre
    rw [← eq,← s]
    rfl
  intro eq
  apply last
  rw [← eq,List.map_take,List.take_take,Nat.min_comm,← List.take_take,← List.map_take,← a]
  rfl

end Zodiac.Numbers
