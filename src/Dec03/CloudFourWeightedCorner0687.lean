import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0687
def c29240 : Cut := ⟨29240,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f29240 : AnnotatedLeaf := [⟨⟨23414653028631176,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20006033102862633,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨28636907906434125,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def t29240 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))))
def c29286 : Cut := ⟨29286,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,21222713256085320),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]⟩
def f29286 : AnnotatedLeaf := [⟨⟨16541568957462847,[0, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27025996736223803,[0, 8, 2, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28490028344241285,[0, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29286 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done)
def c29328 : Cut := ⟨29328,[(0,4716158501352293),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f29328 : AnnotatedLeaf := [⟨⟨24470425188975168,[9, 2, 3, 1, 6, 7, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨40728634303440725,[9, 8, 3, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨6858534545512042,[9, 2, 1, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t29328 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done))
def c29707 : Cut := ⟨29707,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f29707 : AnnotatedLeaf := [⟨⟨18582603604653878,[2, 7, 1, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨20944640365928043,[2, 7, 10, 1, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨32530350067346013,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t29707 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) .done .done))) .done)
def c29896 : Cut := ⟨29896,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-16318180760227671,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f29896 : AnnotatedLeaf := [⟨⟨19057000702307891,[9, 6, 2, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6943332852066063,[9, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46057260483553980,[9, 6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t29896 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)
def c29908 : Cut := ⟨29908,[(70742377520284405,75458536021636699),(311266461089251372,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]⟩
def f29908 : AnnotatedLeaf := [⟨⟨15455629598200273,[0, 2, 12, 9, 1, 5, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨20321367130372144,[0, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 2 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨36280597309355518,[0, 6, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩]
def t29908 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)
def c30028 : Cut := ⟨30028,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8072702332061615,-7534522176590841),(-8159090380113836,-6799241983428197),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f30028 : AnnotatedLeaf := [⟨⟨18787400817094686,[12, 0, 6, 2, 7, 1, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨25414917268110716,[12, 0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨27855275952722533,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t30028 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done)))
def c30228 : Cut := ⟨30228,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,2719696793371278),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30228 : AnnotatedLeaf := [⟨⟨18296694870707078,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨41295381146936043,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12465518020284814,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30228 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done)) .done)
def cuts : List Cut := [c29240,c29286,c29328,c29707,c29896,c29908,c30028,c30228]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29240,t29240,c29240.box),(f29286,t29286,c29286.box),(f29328,t29328,c29328.box),(f29707,t29707,c29707.box),(f29896,t29896,c29896.box),(f29908,t29908,c29908.box),(f30028,t30028,c30028.box),(f30228,t30228,c30228.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29240 : FifthStrict.CornerKernel.rawCheck f29240 t29240 c29240.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29240 : StrictCut c29240 := physical c29240 f29240 t29240 check29240
theorem check29286 : FifthStrict.CornerKernel.rawCheck f29286 t29286 c29286.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29286 : StrictCut c29286 := physical c29286 f29286 t29286 check29286
theorem check29328 : FifthStrict.CornerKernel.rawCheck f29328 t29328 c29328.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29328 : StrictCut c29328 := physical c29328 f29328 t29328 check29328
theorem check29707 : FifthStrict.CornerKernel.rawCheck f29707 t29707 c29707.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29707 : StrictCut c29707 := physical c29707 f29707 t29707 check29707
theorem check29896 : FifthStrict.CornerKernel.rawCheck f29896 t29896 c29896.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29896 : StrictCut c29896 := physical c29896 f29896 t29896 check29896
theorem check29908 : FifthStrict.CornerKernel.rawCheck f29908 t29908 c29908.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29908 : StrictCut c29908 := physical c29908 f29908 t29908 check29908
theorem check30028 : FifthStrict.CornerKernel.rawCheck f30028 t30028 c30028.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30028 : StrictCut c30028 := physical c30028 f30028 t30028 check30028
theorem check30228 : FifthStrict.CornerKernel.rawCheck f30228 t30228 c30228.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30228 : StrictCut c30228 := physical c30228 f30228 t30228 check30228
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29240
  · exact area29286
  · exact area29328
  · exact area29707
  · exact area29896
  · exact area29908
  · exact area30028
  · exact area30228
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0687
