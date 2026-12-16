import Zodiac.Terms.Certificates

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 68000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

def each : List ProofRow :=
  [⟨14,3,"SGSINCHESFOOOCRADIANSOLNNSBADILG",'L'⟩,
   ⟨15,3,"SGSINCHESFOOOCORADIANSLNNSBADILG",'L'⟩,
   ⟨16,3,"SGSINCHESFOOOCOLRADIANSNNSBADILG",'L'⟩,
   ⟨17,3,"SGSINCHESFOOOCOLNRADIANSNSBADILG",'L'⟩,
   ⟨17,11,"LGLOOCOMLFOINCHESRADIANSNLBADEIG",'I'⟩,
   ⟨18,3,"SGSINCHESFOOOCOLNNRADIANSSBADILG",'L'⟩,
   ⟨18,11,"LGLOOCOMLFOINCHESNRADIANSLBADEIG",'I'⟩,
   ⟨19,3,"SGSINCHESFSOOCOOLNNRADIANSBADILG",'L'⟩,
   ⟨19,11,"SGSOOCOLSFOINCHESLLRADIANSBADEIG",'I'⟩]

def other : List ProofRow :=
  [⟨14,26,"LSLSSGODLBOOOGRADIANSNEEELINCEHS",'A'⟩,
   ⟨15,26,"LSLSSGODLBOOOGNRADIANSEEELINCEHS",'A'⟩,
   ⟨16,26,"LSLSSGODLBOOOGNERADIANSEELINCEHS",'A'⟩,
   ⟨17,26,"LSLSSGODLBOOOGNEERADIANSELINCEHS",'A'⟩,
   ⟨18,26,"LSLSSGODLBOOOGNEEERADIANSLINCEHS",'A'⟩,
   ⟨19,26,"SSSOOGODSBOLLGLNEEERADIANSINCEHS",'A'⟩]

def ending : ProofRow := ⟨14,21,"SGSOOLLFSDLOOLRADIANSINCHSEABING",'N'⟩

theorem eachOK : ∀ z ∈ each, good true angle distance z := by decide +kernel
theorem otherOK : ∀ z ∈ other, good false angle extra z := by decide +kernel
theorem endingOK : good true angle last ending := by decide +kernel

theorem exactPlaces : Exact := by
  intro pad extend r t
  constructor
  · rintro ⟨non,x,y,h,a,b⟩
    exact upper h non a b
  exact present eachOK pad extend (fun _ => rfl)

theorem swapPlaces : ForwardSwap := by
  intro pad extend u v r t h lt
  refine ⟨swapUpper h lt,?_⟩
  rintro ⟨rfl,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,lo,hi,rfl⟩⟩
  · exact attained endingOK pad _ (fun _ => rfl)
  apply present otherOK pad false (fun h => h)
  change (r,26) ∈ [(14,26),(15,26),(16,26),(17,26),(18,26),(19,26)]
  have opts : r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Zodiac.Terms
