import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0092
def c7108 : Cut := ⟨7108,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7108 : AnnotatedLeaf := [⟨⟨14034977310311970,[2, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8240716141776089,[4, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨41381076217106401,[8, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨8400824368733475,[9, 8, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t7108 : CornerProof.Search := (.branch (1,1) .done .done)
def c7300 : Cut := ⟨7300,[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7300 : AnnotatedLeaf := [⟨⟨18905277601395917,[5, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5987238611128856,[5, 9, 10, 1, 8]⟩,.terminal⟩,⟨⟨17360961583829197,[5, 9, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29804116241573964,[2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t7300 : CornerProof.Search := (.branch (2,3) .done .done)
def c7309 : Cut := ⟨7309,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7309 : AnnotatedLeaf := [⟨⟨1260050898757321,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33958415673039288,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18559050805991650,[0, 2, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18280076660139675,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7309 : CornerProof.Search := (.branch (2,0) .done .done)
def c7360 : Cut := ⟨7360,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f7360 : AnnotatedLeaf := [⟨⟨6886772763722239,[2, 7, 3, 5, 12, 0, 9]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10221799331877531,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3527936132687591,[2, 10, 3, 5, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨51421085809640572,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t7360 : CornerProof.Search := (.branch (1,1) .done .done)
def c7461 : Cut := ⟨7461,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f7461 : AnnotatedLeaf := [⟨⟨49182309467090181,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10789680835545086,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10720317186648496,[0, 9, 6, 2, 1, 3, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1365286548644171,[0, 9, 6, 2, 1, 8, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t7461 : CornerProof.Search := (.branch (2,0) .done .done)
def c7678 : Cut := ⟨7678,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7678 : AnnotatedLeaf := [⟨⟨8464562048848595,[2, 10, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12225778297637767,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34594024397005587,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16773229294435985,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t7678 : CornerProof.Search := (.branch (2,1) .done .done)
def c7772 : Cut := ⟨7772,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f7772 : AnnotatedLeaf := [⟨⟨15215120660736871,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4864628854030003,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨497856942019931,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨51479987581141128,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t7772 : CornerProof.Search := (.branch (1,1) .done .done)
def c7883 : Cut := ⟨7883,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8842646371268158,12729958293534528),(-8159090380113836,-5439393586742557),(250644414525588,4305441243766194)]⟩
def f7883 : AnnotatedLeaf := [⟨⟨1044465962495698,[5, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16349323259737327,[4, 9, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨10608514774746751,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44055290040948157,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t7883 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c7108,c7300,c7309,c7360,c7461,c7678,c7772,c7883]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7108,t7108,c7108.box),(f7300,t7300,c7300.box),(f7309,t7309,c7309.box),(f7360,t7360,c7360.box),(f7461,t7461,c7461.box),(f7678,t7678,c7678.box),(f7772,t7772,c7772.box),(f7883,t7883,c7883.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7108 : FifthStrict.CornerKernel.rawCheck f7108 t7108 c7108.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7108 : StrictCut c7108 := physical c7108 f7108 t7108 check7108
theorem check7300 : FifthStrict.CornerKernel.rawCheck f7300 t7300 c7300.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7300 : StrictCut c7300 := physical c7300 f7300 t7300 check7300
theorem check7309 : FifthStrict.CornerKernel.rawCheck f7309 t7309 c7309.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7309 : StrictCut c7309 := physical c7309 f7309 t7309 check7309
theorem check7360 : FifthStrict.CornerKernel.rawCheck f7360 t7360 c7360.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7360 : StrictCut c7360 := physical c7360 f7360 t7360 check7360
theorem check7461 : FifthStrict.CornerKernel.rawCheck f7461 t7461 c7461.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7461 : StrictCut c7461 := physical c7461 f7461 t7461 check7461
theorem check7678 : FifthStrict.CornerKernel.rawCheck f7678 t7678 c7678.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7678 : StrictCut c7678 := physical c7678 f7678 t7678 check7678
theorem check7772 : FifthStrict.CornerKernel.rawCheck f7772 t7772 c7772.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7772 : StrictCut c7772 := physical c7772 f7772 t7772 check7772
theorem check7883 : FifthStrict.CornerKernel.rawCheck f7883 t7883 c7883.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7883 : StrictCut c7883 := physical c7883 f7883 t7883 check7883
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7108
  · exact area7300
  · exact area7309
  · exact area7360
  · exact area7461
  · exact area7678
  · exact area7772
  · exact area7883
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0092
