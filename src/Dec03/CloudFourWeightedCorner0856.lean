import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0856
def c33649 : Cut := ⟨33649,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33649 : AnnotatedLeaf := [⟨⟨10721301554720331,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12876944400272042,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24848505667871822,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23610842415063738,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33649 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done) .done)
def c33880 : Cut := ⟨33880,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33880 : AnnotatedLeaf := [⟨⟨15410446084621126,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1845301666881753,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37608168514018812,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨17193677772406243,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33880 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done))
def c33905 : Cut := ⟨33905,[(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f33905 : AnnotatedLeaf := [⟨⟨17920514364059077,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28181248411125400,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5778032063198250,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20177799199545207,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33905 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,1) (.branch (1,3) .done .done) .done) .done) .done))
def c34001 : Cut := ⟨34001,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(13598483966856391,14278408165199210),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f34001 : AnnotatedLeaf := [⟨⟨30713447625996348,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9069717288019426,[0, 9, 2, 7, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨9777526640347818,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22496902483564342,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t34001 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)
def c34519 : Cut := ⟨34519,[(14148475504056880,18864634005409174),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,10878787173485113),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
def f34519 : AnnotatedLeaf := [⟨⟨17748720304515419,[0, 9, 2, 10, 1, 6, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9221804865463849,[4, 0, 9, 8, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13242806615064075,[0, 9, 8, 10, 1, 5, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31844262252884591,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩]
def t34519 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done) .done)
def c34789 : Cut := ⟨34789,[(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,9584308525390757),(-12694375533022659,-8610882487532389),(-5439393586742557,0),(-6103988702889711,0)]⟩
def f34789 : AnnotatedLeaf := [⟨⟨10307900436368493,[0, 6, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨302205225939427,[0, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14424431096091619,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨47023057279528395,[0, 2, 1, 3, 4]⟩,.terminal⟩]
def t34789 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)) .done)
def c2577 : Cut := ⟨2577,[(60131020892241743,61310060517579817),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f2577 : AnnotatedLeaf := [⟨⟨721436164658340,[2, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6744984531388862,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32088758353443389,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨10478942693124137,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨22023472295313205,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2577 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done)
def c2711 : Cut := ⟨2711,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f2711 : AnnotatedLeaf := [⟨⟨3716646032803328,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨104233543561277,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24222245552040816,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨42437834628684218,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1576634280838294,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩]
def t2711 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (1,1) (.branch (0,1) .done .done) .done) (.branch (0,1) .done .done)))
def cuts : List Cut := [c33649,c33880,c33905,c34001,c34519,c34789,c2577,c2711]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33649,t33649,c33649.box),(f33880,t33880,c33880.box),(f33905,t33905,c33905.box),(f34001,t34001,c34001.box),(f34519,t34519,c34519.box),(f34789,t34789,c34789.box),(f2577,t2577,c2577.box),(f2711,t2711,c2711.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33649 : FifthStrict.CornerKernel.rawCheck f33649 t33649 c33649.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33649 : StrictCut c33649 := physical c33649 f33649 t33649 check33649
theorem check33880 : FifthStrict.CornerKernel.rawCheck f33880 t33880 c33880.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33880 : StrictCut c33880 := physical c33880 f33880 t33880 check33880
theorem check33905 : FifthStrict.CornerKernel.rawCheck f33905 t33905 c33905.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33905 : StrictCut c33905 := physical c33905 f33905 t33905 check33905
theorem check34001 : FifthStrict.CornerKernel.rawCheck f34001 t34001 c34001.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34001 : StrictCut c34001 := physical c34001 f34001 t34001 check34001
theorem check34519 : FifthStrict.CornerKernel.rawCheck f34519 t34519 c34519.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34519 : StrictCut c34519 := physical c34519 f34519 t34519 check34519
theorem check34789 : FifthStrict.CornerKernel.rawCheck f34789 t34789 c34789.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34789 : StrictCut c34789 := physical c34789 f34789 t34789 check34789
theorem check2577 : FifthStrict.CornerKernel.rawCheck f2577 t2577 c2577.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2577 : StrictCut c2577 := physical c2577 f2577 t2577 check2577
theorem check2711 : FifthStrict.CornerKernel.rawCheck f2711 t2711 c2711.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2711 : StrictCut c2711 := physical c2711 f2711 t2711 check2711
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33649
  · exact area33880
  · exact area33905
  · exact area34001
  · exact area34519
  · exact area34789
  · exact area2577
  · exact area2711
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0856
