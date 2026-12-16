import Zodiac.Blind.Check

namespace Zodiac.Blind

open Lapses

def records : List Record :=
  [⟨(98,'S'), ⟨⟨"GSl8", ""⟩, ⟨"F@K7", ""⟩⟩, ⟨⟨"GS8l", ""⟩, ⟨"F@K7", ""⟩⟩⟩,
   ⟨(106,'D'), ⟨⟨"X!Td", ""⟩, ⟨"zf", ""⟩⟩, ⟨⟨"!TdX", ""⟩, ⟨"fz", ""⟩⟩⟩,
   ⟨(107,'C'), ⟨⟨"Y", ""⟩, ⟨"e", ""⟩⟩, ⟨⟨"Y", ""⟩, ⟨"e", ""⟩⟩⟩,
   ⟨(108,'S'), ⟨⟨"EZpW+6N", ""⟩, ⟨"F@K7", ""⟩⟩, ⟨⟨"ZpW+6NE", ""⟩, ⟨"F@K7", ""⟩⟩⟩,
   ⟨(111,'I'), ⟨⟨"GSl8", ""⟩, ⟨"9PUk", ""⟩⟩, ⟨⟨"GS8l", ""⟩, ⟨"k9PU", ""⟩⟩⟩,
   ⟨(112,'V'), ⟨⟨"q", ""⟩, ⟨"c", ""⟩⟩, ⟨⟨"q", ""⟩, ⟨"c", ""⟩⟩⟩,
   ⟨(114,'N'), ⟨⟨"#B%", "%"⟩, ⟨"O^D(", ""⟩⟩, ⟨⟨"B#%", ""⟩, ⟨"(O^D", "O^"⟩⟩⟩,
   ⟨(147,'S'), ⟨⟨"GSl8", ""⟩, ⟨"F@K7", ""⟩⟩, ⟨⟨"8GSl", ""⟩, ⟨"F7K@", "@"⟩⟩⟩,
   ⟨(232,'E'), ⟨⟨"GSl8", ""⟩, ⟨"EZpW+6N", ""⟩⟩, ⟨⟨"GlS8", "8"⟩, ⟨"EZpW+6N", ""⟩⟩⟩,
   ⟨(233,'T'), ⟨⟨"EZpW+6N", ""⟩, ⟨"HI5L", ""⟩⟩, ⟨⟨"EZpW+6N", ""⟩, ⟨"HI5L", ""⟩⟩⟩,
   ⟨(247,'W'), ⟨⟨"V", ""⟩, ⟨"A", ""⟩⟩, ⟨⟨"V", ""⟩, ⟨"A", ""⟩⟩⟩,
   ⟨(263,'S'), ⟨⟨"e", ""⟩, ⟨"F@K7", ""⟩⟩, ⟨⟨"e", ""⟩, ⟨"F@K7", ""⟩⟩⟩,
   ⟨(265,'A'), ⟨⟨"F@K7", ""⟩, ⟨"GSl8", ""⟩⟩, ⟨⟨"F@K7", ""⟩, ⟨"GSl8", ""⟩⟩⟩,
   ⟨(266,'A'), ⟨⟨"O^D(", ""⟩, ⟨"GSl8", ""⟩⟩, ⟨⟨"O^D(", ""⟩, ⟨"GSl8", ""⟩⟩⟩]

def verify (screen kept : List Guess) :=
  (kept.all screen.contains) &&
  (screen.all fun p =>
    if (pool p.2).isEmpty then !kept.contains p
    else records.any fun r => r.guess == p && improves r == kept.contains p)

theorem correct (h : records.all checked = true) {screen kept : List Guess}
    (ok : verify screen kept = true) : Exact screen kept := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  intro p
  have exactIn (hp : p ∈ screen) : Improves p ↔ p ∈ kept := by
    have row := ok.2 p hp
    by_cases no : pool p.2 = []
    · simp [no] at row
      simp [Improves,no,row]
    simp [no,List.any_eq_true,Bool.and_eq_true] at row
    obtain ⟨r,hr,e,stat⟩ := row
    have cert := sound r (List.all_eq_true.mp h r hr) (by rwa [e])
    rw [e] at cert
    rw [cert,stat]
    simp
  constructor
  · intro u
    have mem := ok.1 p u
    exact ⟨mem,(exactIn mem).mpr u⟩
  exact fun p => (exactIn p.1).mp p.2

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem checkedAll : records.all checked = true := by decide +kernel

theorem selection : Selection := by
  refine ⟨correct checkedAll ?_,correct checkedAll ?_,correct checkedAll ?_,correct checkedAll ?_⟩
  all_goals decide +kernel

end Zodiac.Blind
