import Zodiac.Placement.Witness

namespace Zodiac.Placement

open Clues

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000

def examples : List (Witness × Witness) :=
  [
  (⟨"SOUGHTEORADIANAINCAAAAAAAAAAAAAA",0,3,["A","E[","N","z","0","K","M","C","9#kRTGX6FDVj%HLPW","J","|f","O8","?"]⟩,
   ⟨"SOUGHTEOAAAINCAAAARADIANAAAAABBB",3,5,["A","E[","N","z","0","K","M","C9Jkf8?T6DVj%H","|X","#F","O","R","G","LPW"]⟩),
  (⟨"SOUTHTEORADIANAINCAAAAAAAAAAAAAA",0,3,["A","E[","N","zK","0","M","C","9#kRTGX6FDVj%HLPW","J","|f","O8","?"]⟩,
   ⟨"SOUTHTEOAAAINCAAAARADIANAAAAABBB",3,5,["A","E[","N","zK","0","M","C9Jkf8?T6DVj%H","|X","#F","O","R","G","LPW"]⟩),
  (⟨"SMUCHTEORADIANAINCAAAAAAAAAAAAAA",0,3,["A","E","N","?z","0","K","M","[","C","9#kRTGX6FDVj%HLPW","J","|f","O8"]⟩,
   ⟨"SMUCHTEOINCAADAARAIANAAAAAAAAAAA",0,5,["A","E","N","Jz","0","K","M","[","CR","9G","|#kf?TX6FDVj%HLPW","O","8"]⟩),
  (⟨"CHIEFOARRBDBBNSBBNHESBBBBBBBBBBB",0,4,["A","RE","N","Tz","0","K","M","[C","9|#f8X6FDVj%HLPW","J","O?","kG"]⟩,
   ⟨"CHIEFOARBBBBBGBBBNHESRBDBBNSBDDD",11,0,["A","RE","N","Tz","0","K","M","[X","C9J|#kf86DVH","O","?j","G%","FLPW"]⟩),
  (⟨"INTHEDSRAAAAABARADANAANCHAAAACCC",10,0,["A","T6E","N","Dz","0","K?","M","[f","C9J|#k8RGXVj%H","O","FLPW"]⟩,
   ⟨"INTHEDSRANCHABARADANAAAAAAAAACCC",0,4,["A","E9T","N","|z","0","K?","M","[f","C#k8RGX6FDVj%H","JLPW","O"]⟩),
  (⟨"HECHURBNAAAAADAARAIANSINAAESAEEE",11,0,["Az","jELPW","N","0","K8","M","[GF","C9J|#kf?TDVH","O","R6","X%"]⟩,
   ⟨"HECHURBNAAAAAFIESARADIANSAAAADDD",6,2,["Az","fE","N","0","KR","M","[F","C9J|#?T6Vj%H","O","kX","8D","GLPW"]⟩),
  (⟨"PUMPHTCARADIANSINAESAAAAAAAAAAAA",0,3,["Az","E","N","0","K","M","[?GX6FDVj%HLPW9#","C","J","|f","O8","kT","R"]⟩,
   ⟨"PUMPHTCAAINAAESAAARADIANSAAAABBB",1,7,["Az","E","N","0","K","M","[f8?T6Vj%HC|#","9X","JF","O","kD","R","G","LPW"]⟩),
  (⟨"BECOMEYARADIANSAINHESAAAAAAAAAAA",0,4,["A","TEK","N","z","0","M","[fX6FDVj%HLPW9#","C","J","|8","O?","kG","R"]⟩,
   ⟨"BECOMEYAAAAAAHAINAESRADIANSAADDD",10,0,["A","REK","N","z","0","M","[?XD%HC9J|#k","O","fF","8V","Tj","G","6LPW"]⟩),
  (⟨"HECOMEYYRADIANSINAESAAAAAAAAAAAA",0,3,["A","REK","N","z","0","M[","C","9#?GX6FDVj%HLPW","J","|f","O8","kT"]⟩,
   ⟨"HECOMEYYAAAAABAINAESRADIANSAADDD",10,0,["A","REK","N","z","0","M[","C9J|#k?XD%H","O","fF","8V","Tj","G","6LPW"]⟩),
  (⟨"AACABAUERDDIDNSDINHESDDDDDDDDDDD",0,4,["AEzK","N","0","M","[T","C","9J#fX6FDVj%HLPW","|8","O?","kG","R"]⟩,
   ⟨"AACABAUEINDHESDDDDDDDDDDDDRDDNDD",0,16,["AEzK","N","0","M","#[","C","9L","Jkf8?RTGX6FDV%HPW","|","O","j"]⟩),
  (⟨"PAMPHTCABBBBBDBARAIANSINAAESAEEE",11,0,["Az","E[f?TDVH","N","0","K","M","C9J|#k","O","8","R6","GF","X%","jLPW"]⟩,
   ⟨"PAMPHTCABINBBESAAARADIANSAAAADDD",1,7,["Az","E[f8?T6Vj%H","N","0","K","M","C|#","9X","JF","O","kD","R","GLPW"]⟩),
  (⟨"PERIODRUBBBBBAAADINSINCHESBBBCCC",9,0,["A","DE","NM","?Gz","0","K8","[","C9J|#j%H","Okf","RX","TV","6LPW","F"]⟩,
   ⟨"PERIODRUBINCHASADINSBBBBBBBBBCCC",1,2,["A","E","NM","z9?","0","K8","[","CGX6FDVj%H","JR","|LPW","#","Of","kT"]⟩),
  (⟨"BILITYOERADIANSAAICHESAAAAAAAAAA",0,5,["A","|?Ez","N","0","K","M","[G","C","9#f86FDVj%HLPW","J","O","kX","R","T"]⟩,
   ⟨"BILITYOEAINCHESAAARADIANSAAAACCC",1,7,["A","Ez9X","N","0","K","M","[O","Cf8?T6Vj%H","JF","|LPW","#","kD","R","G"]⟩),
  (⟨"YELLONTNAAAAADAARAIANSINCHESABBB",11,0,["A","jE","Nz","0","K[GF","M","C9J|#kf?TH","O","8","R6","X%","D","V","LPW"]⟩,
   ⟨"YELLONTNAAAAAHAINCESRADIANSAABBB",10,0,["A","RE","Nz","0","K[8V","M","C9J|#kXD%H","O","fF","?","Tj","G","6","LPW"]⟩)]

theorem attainable : ∀ d ∈ leaders.zip examples,
    Supplies d.1.1 angle distance d.1.2.1 d.2.1 ∧ Supplies d.1.1 distance angle d.1.2.2 d.2.2 := by
  decide +kernel

theorem floors : ∀ r ∈ leaders, Requires r.1 angle distance r.2.1 ∧ Requires r.1 distance angle r.2.2 := by
  decide +kernel

theorem checked : Leaders := by
  intro r hr
  have proj : (leaders.zip examples).map Prod.fst = leaders := by
    apply List.map_fst_zip
    decide +kernel
  have seen : r ∈ (leaders.zip examples).map Prod.fst := proj.symm ▸ hr
  obtain ⟨⟨u,d⟩,h,rfl⟩ := List.mem_map.mp seen
  obtain ⟨p,q⟩ := floors _ hr
  obtain ⟨l,r⟩ := attainable _ h
  exact ⟨minimum p l,minimum q r⟩

end Zodiac.Placement
