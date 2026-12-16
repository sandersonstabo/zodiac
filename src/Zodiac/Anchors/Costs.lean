import Zodiac.Anchors.Sieve

namespace Zodiac.Anchors

open Rotation Clues Interior

def letterA : Mask := [('A','A')]
def letterM : Mask := [('M','N')]
def start : Mask := [('A','A'),('E','I')]
def suffix : Mask := [('A','A'),('M','N'),('[','R')]

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem one : ∀ m ∈ options, check 1 letterA m = true := by decide +kernel

theorem two : ∀ m ∈ options, check 2 letterM m = true := by decide +kernel

theorem initial : ∀ m ∈ options, check 2 start m = true := by decide +kernel

theorem finalLetters : ∀ m ∈ options, check 3 suffix m = true := by decide +kernel

theorem barriers : Barriers := by
  intro k hk m hm
  refine ⟨fun a => ?_,fun b => ?_,fun a e => ?_,fun a b r => ?_⟩
  · exact sound hk (by simp [letterA,Matches,a]) (by decide +kernel) _ hm (one _ hm)
  · exact sound hk (by simp [letterM,Matches,b]) (by decide +kernel) _ hm (two _ hm)
  · exact sound hk (by simp [start,Matches,a,e]) (by decide +kernel) _ hm (initial _ hm)
  · exact sound hk (by simp [suffix,Matches,a,b,r]) (by decide +kernel) _ hm (finalLetters _ hm)

end Zodiac.Anchors
