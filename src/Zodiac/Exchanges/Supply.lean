import Zodiac.Exchanges.Seeds

namespace Zodiac.Exchanges

open Rotation Runs Counting Window Inverse Terms
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 46000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}
open Alternatives

variable {z : Word} {m : Shape}

set_option Elab.async false

def batch0 : List Seed := [
  ⟨(14,3,"NINETY","FIVE"),2,"NGNFIVEINCHESVNINETYRADIANSEALOG","ABDEFHKLMOPRSTUWX"⟩,
  ⟨(14,3,"NINETY","FIVE"),2,"NMNFIVEINCHESVNINETYRADIANSABELM","G"⟩,
  ⟨(14,3,"ONE","FIVE"),2,"NGNFIVEINCHESVONERADIANSONAEBLOG","ADEFHIKLMPRSTUWXY"⟩,
  ⟨(14,3,"ONE","FIVE"),2,"NLNFIVEINCHESVONERADIANSLNLABEOL","GO"⟩,
  ⟨(14,3,"ONE","FIVE"),2,"NGNFIVEINCHESVONERADIANSONDAMELG","B"⟩,
  ⟨(14,3,"TEN","FIVE"),2,"NGNFIVEINCHESVTENRADIANSONAEBLOG","ADEFHIKLMOPRSTUWXY"⟩]

theorem batch0Valid : ∀ s ∈ batch0, certifies s := by decide +kernel

def batch1 : List Seed := [
  ⟨(14,3,"TEN","FIVE"),2,"NLNFIVEINCHESVTENRADIANSLNLABEOL","G"⟩,
  ⟨(14,3,"TEN","FIVE"),2,"NGNFIVEINCHESVTENRADIANSONDAMELG","B"⟩,
  ⟨(14,3,"TWENTY","FIVE"),2,"NNNFIVEINCHESVTWENTYRADIANSEALON","ABDEFGHIKLMOPRSTUX"⟩,
  ⟨(14,3,"TWO","FIVE"),2,"NGNFIVEINCHESVTWORADIANSNNAEBLOG","ADEFHIKLMOPRSTUXY"⟩,
  ⟨(14,3,"TWO","FIVE"),2,"NGNFIVEINCHESVTWORADIANSNNDAMELG","B"⟩,
  ⟨(14,3,"TWO","FIVE"),2,"NMNFIVEINCHESVTWORADIANSNNBADELM","G"⟩]

theorem batch1Valid : ∀ s ∈ batch1, certifies s := by decide +kernel

def batch2 : List Seed := [
  ⟨(15,3,"ONE","FIVE"),2,"NGNFIVEINCHESVOONERADIANSNAEBLOG","ADEFHIKLMPRSTUWXY"⟩,
  ⟨(15,3,"ONE","FIVE"),2,"NLNFIVEINCHESVLONERADIANSNLABEOL","GO"⟩,
  ⟨(15,3,"ONE","FIVE"),2,"NGNFIVEINCHESVOONERADIANSNDAMELG","B"⟩,
  ⟨(15,3,"TEN","FIVE"),2,"NGNFIVEINCHESVOTENRADIANSNAEBLOG","ADEFHIKLMOPRSTUWXY"⟩,
  ⟨(15,3,"TEN","FIVE"),2,"NLNFIVEINCHESVLTENRADIANSNLABEOL","G"⟩,
  ⟨(15,3,"TEN","FIVE"),2,"NGNFIVEINCHESVOTENRADIANSNDAMELG","B"⟩]

theorem batch2Valid : ∀ s ∈ batch2, certifies s := by decide +kernel

def batch3 : List Seed := [
  ⟨(15,3,"TWO","FIVE"),2,"NGNFIVEINCHESVNTWORADIANSNAEBLOG","ADEFHIKLMOPRSTUXY"⟩,
  ⟨(15,3,"TWO","FIVE"),2,"NGNFIVEINCHESVNTWORADIANSNDAMELG","B"⟩,
  ⟨(15,3,"TWO","FIVE"),2,"NMNFIVEINCHESVNTWORADIANSNBADELM","G"⟩,
  ⟨(16,7,"FIVE","ONE"),6,"NGNOOHNONEINCHESFIVERADIANSABLRG","H"⟩,
  ⟨(16,7,"FOUR","ONE"),6,"NGNOOHNONEINCHESFOURRADIANSABILG","H"⟩,
  ⟨(16,3,"NINE","FIVE"),2,"NGNFIVEINCHESVOONINERADIANSEALOG","ABDEFHKLMPRSTUWXY"⟩]

theorem batch3Valid : ∀ s ∈ batch3, certifies s := by decide +kernel

def batch4 : List Seed := [
  ⟨(16,3,"NINE","FIVE"),2,"NLNFIVEINCHESVLLNINERADIANSABEOL","GO"⟩,
  ⟨(17,3,"ONE","FIVE"),2,"NGNFIVEINCHESVNOLONERADIANSEALOG","ABDEFHIKMPRSTUWXY"⟩,
  ⟨(17,3,"ONE","FIVE"),2,"NGNFIVEINCHESVNOOONERADIANSABELG","LO"⟩,
  ⟨(17,3,"ONE","FIVE"),2,"NLNFIVEINCHESVNLLONERADIANSABEOL","G"⟩,
  ⟨(17,7,"ONE","ONE"),6,"NGOOLHNONEINCHESEONERADIANSABILG","H"⟩,
  ⟨(17,3,"TEN","FIVE"),2,"NGNFIVEINCHESVNOOTENRADIANSEALOG","ABDEFHIKLMPRSTUWXY"⟩]

theorem batch4Valid : ∀ s ∈ batch4, certifies s := by decide +kernel

def batch5 : List Seed := [
  ⟨(17,3,"TEN","FIVE"),2,"NLNFIVEINCHESVNLLTENRADIANSABEOL","GO"⟩,
  ⟨(17,7,"TEN","ONE"),6,"NGOOOHNONEINCHESLTENRADIANSABILG","H"⟩,
  ⟨(17,3,"TWO","FIVE"),2,"NGNFIVEINCHESVNNOTWORADIANSEALOG","ABDEFHIKLMPRSTUXY"⟩,
  ⟨(17,3,"TWO","FIVE"),2,"NLNFIVEINCHESVNNLTWORADIANSALEOL","GO"⟩,
  ⟨(17,7,"TWO","ONE"),6,"NGNOOHNONEINCHESLTWORADIANSABILG","H"⟩,
  ⟨(19,7,"ONE","FIVE"),2,"IGIIOCOFIVEINCHESLEONERADIANSELG","ABDEFHKMOPRSTUWXY"⟩]

theorem batch5Valid : ∀ s ∈ batch5, certifies s := by decide +kernel

def batch6 : List Seed := [
  ⟨(19,7,"ONE","FIVE"),2,"IGIIOCOFIVEINCHESOEONERADIANSELG","L"⟩,
  ⟨(19,7,"ONE","FIVE"),2,"IIIOOCOFIVEINCHESLEONERADIANSELI","G"⟩,
  ⟨(19,7,"TEN","FIVE"),2,"IGIIOCOFIVEINCHESOLTENRADIANSELG","ABDEFHKMOPRSTUWXY"⟩,
  ⟨(19,7,"TEN","FIVE"),2,"IGIIOCOFIVEINCHESOOTENRADIANSELG","L"⟩,
  ⟨(19,7,"TEN","FIVE"),2,"IIIOOCOFIVEINCHESOLTENRADIANSELI","G"⟩,
  ⟨(19,7,"TWO","FIVE"),2,"IGIIOCOFIVEINCHESLNTWORADIANSELG","ABDEFHKMOPRSTUXY"⟩]

theorem batch6Valid : ∀ s ∈ batch6, certifies s := by decide +kernel

def batch7 : List Seed := [
  ⟨(19,7,"TWO","FIVE"),2,"IGIIOCOFIVEINCHESOLTWORADIANSELG","N"⟩,
  ⟨(19,7,"TWO","FIVE"),2,"IGIIOCOFIVEINCHESONTWORADIANSELG","L"⟩,
  ⟨(19,7,"TWO","FIVE"),2,"IIIOOCOFIVEINCHESLNTWORADIANSELI","G"⟩,
  ⟨(20,11,"TEN","TWO"),2,"DGDLLOOFDOOTWOINCHESTENRADIANSEG","ABEFHIKLMNPRSTUVXY"⟩,
  ⟨(20,11,"TEN","TWO"),2,"DLDLLOOBDOOTWOINCHESTENRADIANSEL","G"⟩]

theorem batch7Valid : ∀ s ∈ batch7, certifies s := by decide +kernel

def seeds := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7

theorem seedList : ∀ s ∈ seeds, certifies s := by
  simp only [seeds,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨batch0Valid,batch1Valid⟩,batch2Valid⟩,batch3Valid⟩,batch4Valid⟩,batch5Valid⟩,batch6Valid⟩,batch7Valid⟩

theorem supplied : includesAll seeds := by decide +kernel

end Zodiac.Exchanges
