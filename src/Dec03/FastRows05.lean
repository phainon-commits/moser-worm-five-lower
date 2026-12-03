import Dec03.FastScope
import Coverage.GlobalData.FiveArea_0072
import Coverage.GlobalData.FiveArea_0074
import Coverage.GlobalData.FiveArea_0104
import Coverage.GlobalData.FiveArea_0107
import Coverage.GlobalData.FiveArea_0110
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Endpoint
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FastRows05
def b821 : Box := [(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1614540466412324),(-24477271140341506,-21757574346970227),(-1447427376623322,0),(-5439393586742557,0),(1432657010997427,4305441243766194)]
theorem cert821 : fast b821 := .inr (.inr (.inr ⟨(2,4,1,7),by decide +kernel⟩))
def b1028 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,9116525756991277),(-13598483966856393,-10878787173485114),(11068807372418771,12177930830217486),(-5439393586742557,-2719696793371279),(0,2152720621883097)]
theorem cert1028 : fast b1028 := .inr (.inr (.inr ⟨(1,2,5,7),by decide +kernel⟩))
def b10693 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]
theorem cert10693 : fast b10693 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b10694 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8910651446217393),(-5439393586742557,0),(0,2152720621883097)]
theorem cert10694 : fast b10694 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b10757 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(5919981710178516,6458161865649291),(-19655950485595365,-16318180760227671),(8861459167919580,11773716550702325),(-7798652169840627,-5439393586742557),(770661012267221,4305441243766194)]
theorem cert10757 : fast b10757 := .inr (.inr (.inr ⟨(2,4,1,9),by decide +kernel⟩))
def b13379 : Box := [(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,9641522255056872),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]
theorem cert13379 : fast b13379 := .inr (.inr (.inr ⟨(0,1,2,5),by decide +kernel⟩))
def b17371 : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]
theorem cert17371 : fast b17371 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b31184 : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,12145643263480971),(-8159090380113836,-5439393586742557),(0,4305441243766194)]
theorem cert31184 : fast b31184 := .inr (.inr (.inr ⟨(0,1,2,5),by decide +kernel⟩))
def b32736 : Box := [(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-27196967933712784,-21757574346970227),(-2020438731900150,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]
theorem cert32736 : fast b32736 := .inr (.inr (.inr ⟨(2,4,1,7),by decide +kernel⟩))
def r72_244 : Row := (FiveArea_0072[244]?).getD ⟨[],#[],.retained 0⟩
theorem cr72_244 : r72_244.cuts.toList = [b17371] := by rfl
theorem ruler72_244 : ∀ b ∈ r72_244.cuts.toList, fast b := by
  intro b selected
  rw [cr72_244] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert17371
def r74_110 : Row := (FiveArea_0074[110]?).getD ⟨[],#[],.retained 0⟩
theorem cr74_110 : r74_110.cuts.toList = [b821] := by rfl
theorem ruler74_110 : ∀ b ∈ r74_110.cuts.toList, fast b := by
  intro b selected
  rw [cr74_110] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert821
def r74_111 : Row := (FiveArea_0074[111]?).getD ⟨[],#[],.retained 0⟩
theorem cr74_111 : r74_111.cuts.toList = [b32736] := by rfl
theorem ruler74_111 : ∀ b ∈ r74_111.cuts.toList, fast b := by
  intro b selected
  rw [cr74_111] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert32736
def r74_112 : Row := (FiveArea_0074[112]?).getD ⟨[],#[],.retained 0⟩
theorem cr74_112 : r74_112.cuts.toList = [b32736] := by rfl
theorem ruler74_112 : ∀ b ∈ r74_112.cuts.toList, fast b := by
  intro b selected
  rw [cr74_112] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert32736
def r74_129 : Row := (FiveArea_0074[129]?).getD ⟨[],#[],.retained 0⟩
theorem cr74_129 : r74_129.cuts.toList = [b10693] := by rfl
theorem ruler74_129 : ∀ b ∈ r74_129.cuts.toList, fast b := by
  intro b selected
  rw [cr74_129] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert10693
def r74_131 : Row := (FiveArea_0074[131]?).getD ⟨[],#[],.retained 0⟩
theorem cr74_131 : r74_131.cuts.toList = [b10694] := by rfl
theorem ruler74_131 : ∀ b ∈ r74_131.cuts.toList, fast b := by
  intro b selected
  rw [cr74_131] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert10694
def r104_226 : Row := (FiveArea_0104[226]?).getD ⟨[],#[],.retained 0⟩
theorem cr104_226 : r104_226.cuts.toList = [b13379] := by rfl
theorem ruler104_226 : ∀ b ∈ r104_226.cuts.toList, fast b := by
  intro b selected
  rw [cr104_226] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert13379
def r107_76 : Row := (FiveArea_0107[76]?).getD ⟨[],#[],.retained 0⟩
theorem cr107_76 : r107_76.cuts.toList = [b1028] := by rfl
theorem ruler107_76 : ∀ b ∈ r107_76.cuts.toList, fast b := by
  intro b selected
  rw [cr107_76] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert1028
def r110_104 : Row := (FiveArea_0110[104]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_104 : r110_104.cuts.toList = [b31184] := by rfl
theorem ruler110_104 : ∀ b ∈ r110_104.cuts.toList, fast b := by
  intro b selected
  rw [cr110_104] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert31184
def r110_105 : Row := (FiveArea_0110[105]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_105 : r110_105.cuts.toList = [b31184] := by rfl
theorem ruler110_105 : ∀ b ∈ r110_105.cuts.toList, fast b := by
  intro b selected
  rw [cr110_105] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert31184
def r110_106 : Row := (FiveArea_0110[106]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_106 : r110_106.cuts.toList = [b31184] := by rfl
theorem ruler110_106 : ∀ b ∈ r110_106.cuts.toList, fast b := by
  intro b selected
  rw [cr110_106] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert31184
def r110_130 : Row := (FiveArea_0110[130]?).getD ⟨[],#[],.retained 0⟩
theorem cr110_130 : r110_130.cuts.toList = [b10757] := by rfl
theorem ruler110_130 : ∀ b ∈ r110_130.cuts.toList, fast b := by
  intro b selected
  rw [cr110_130] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert10757
def actualRows : List Row := [r72_244,r74_110,r74_111,r74_112,r74_129,r74_131,r104_226,r107_76,r110_104,r110_105,r110_106,r110_130]
theorem signedRows : AllRows actualRows := by
  apply rows_of_fast
  intro r selected
  simp only [actualRows,List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruler72_244
  · exact ruler74_110
  · exact ruler74_111
  · exact ruler74_112
  · exact ruler74_129
  · exact ruler74_131
  · exact ruler104_226
  · exact ruler107_76
  · exact ruler110_104
  · exact ruler110_105
  · exact ruler110_106
  · exact ruler110_130
#print axioms signedRows
end FastRows05
end FifthStrict.Endpoint
