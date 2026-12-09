import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0038
def c6009 : Cut := ⟨6009,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7370289228835535,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6009 : AnnotatedLeaf := [⟨⟨34583809224244394,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34148631292167977,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3325153521515564,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6009 : CornerProof.Search := (.branch (2,1) .done .done)
def c6010 : Cut := ⟨6010,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7370289228835535,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6010 : AnnotatedLeaf := [⟨⟨34583809224244394,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34148631292167977,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3325153521515564,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6010 : CornerProof.Search := (.branch (2,1) .done .done)
def c6110 : Cut := ⟨6110,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6110 : AnnotatedLeaf := [⟨⟨26361310224686099,[4, 0, 9, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨37513961424474149,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8182322388767686,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6110 : CornerProof.Search := (.branch (0,1) .done .done)
def c6221 : Cut := ⟨6221,[(14148475504056880,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(2156903565216998,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16194661073679735),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6221 : AnnotatedLeaf := [⟨⟨2587705944010650,[5, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37592305576702689,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31877582517214595,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t6221 : CornerProof.Search := (.branch (1,0) .done .done)
def c6233 : Cut := ⟨6233,[(14148475504056880,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(887000159569277,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6233 : AnnotatedLeaf := [⟨⟨20559646894106388,[2, 7, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨37879763063100750,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13618184080720796,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6233 : CornerProof.Search := (.branch (0,1) .done .done)
def c6260 : Cut := ⟨6260,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6260 : AnnotatedLeaf := [⟨⟨923197787531072,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨29992173159300465,[2, 7, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨41142223091096397,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6260 : CornerProof.Search := (.branch (1,1) .done .done)
def c6265 : Cut := ⟨6265,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6265 : AnnotatedLeaf := [⟨⟨923197787531072,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨29992173159300465,[2, 7, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨41142223091096397,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t6265 : CornerProof.Search := (.branch (1,1) .done .done)
def c6320 : Cut := ⟨6320,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6320 : AnnotatedLeaf := [⟨⟨17958511125990814,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36846834349254818,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17252248562682303,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6320 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c6009,c6010,c6110,c6221,c6233,c6260,c6265,c6320]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6009,t6009,c6009.box),(f6010,t6010,c6010.box),(f6110,t6110,c6110.box),(f6221,t6221,c6221.box),(f6233,t6233,c6233.box),(f6260,t6260,c6260.box),(f6265,t6265,c6265.box),(f6320,t6320,c6320.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6009 : FifthStrict.CornerKernel.rawCheck f6009 t6009 c6009.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6009 : StrictCut c6009 := physical c6009 f6009 t6009 check6009
theorem check6010 : FifthStrict.CornerKernel.rawCheck f6010 t6010 c6010.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6010 : StrictCut c6010 := physical c6010 f6010 t6010 check6010
theorem check6110 : FifthStrict.CornerKernel.rawCheck f6110 t6110 c6110.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6110 : StrictCut c6110 := physical c6110 f6110 t6110 check6110
theorem check6221 : FifthStrict.CornerKernel.rawCheck f6221 t6221 c6221.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6221 : StrictCut c6221 := physical c6221 f6221 t6221 check6221
theorem check6233 : FifthStrict.CornerKernel.rawCheck f6233 t6233 c6233.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6233 : StrictCut c6233 := physical c6233 f6233 t6233 check6233
theorem check6260 : FifthStrict.CornerKernel.rawCheck f6260 t6260 c6260.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6260 : StrictCut c6260 := physical c6260 f6260 t6260 check6260
theorem check6265 : FifthStrict.CornerKernel.rawCheck f6265 t6265 c6265.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6265 : StrictCut c6265 := physical c6265 f6265 t6265 check6265
theorem check6320 : FifthStrict.CornerKernel.rawCheck f6320 t6320 c6320.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6320 : StrictCut c6320 := physical c6320 f6320 t6320 check6320
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6009
  · exact area6010
  · exact area6110
  · exact area6221
  · exact area6233
  · exact area6260
  · exact area6265
  · exact area6320
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0038
