import Zodiac.Lapses.Complete

namespace Zodiac.Lapses

def Order : Prop :=
  ∀ m c, legal c → complete m c = 16 →
    c 'A' = "GSl8".toList ∧ c 'C' = ['e'] ∧ c 'E' = "ZpW+6NE".toList ∧
    c 'I' = "9PUk".toList ∧ c 'S' = "F@K7".toList ∧ c 'T' = "HI5L".toList

end Zodiac.Lapses
