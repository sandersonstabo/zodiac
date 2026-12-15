import Zodiac.Counting.Union

namespace Zodiac.Counting

open Misprint Completion Rotation

theorem actual (w : Word) : AnyReading true w ↔ ∃ p, layout p ∧ Reading p w := by
  constructor
  · rintro ⟨p,hp,a⟩
    exact ⟨p,permitted hp,(comesFrom hp).mp (matchTrue.mp a)⟩
  · rintro ⟨p,hp,m⟩
    have ok : possible p := by
      obtain ⟨f,k,h,_,_⟩ := m
      exact ((classification.1 p hp f k h.1).2 h.2).1
    exact ⟨p,ok,matchTrue.mpr ((comesFrom ok).mpr m)⟩

theorem allCaps (w : Word) : AnyReading false w ↔ ∃ p, layout p ∧ Full p w := by
  constructor
  · rintro ⟨p,hp,a⟩
    exact ⟨p,permitted hp,(unrestricted hp).mp (matchFalse.mp a)⟩
  · rintro ⟨p,hp,m⟩
    have ok : possible p := by
      obtain ⟨f,k,h,_,_⟩ := m
      exact ((classification.1 p hp f k h.1).2 h.2).1
    exact ⟨p,ok,matchFalse.mpr ((unrestricted ok).mpr m)⟩

theorem total : Total := by
  have full := (unionCount false).transport allCaps
  have inside := (unionCount true).transport actual
  rw [ordinarySum.1,overlapSum.1] at full
  rw [ordinarySum.2,overlapSum.2] at inside
  exact ⟨inside,full⟩

end Zodiac.Counting
