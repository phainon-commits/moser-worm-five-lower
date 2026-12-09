import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0048
def c30611 : Cut := ⟨30611,[(0,4716158501352293),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,11269400582125615),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-12238635570170754,-10878787173485114),(4305441243766194,6458161865649291)]⟩
def f30611 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t30611 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c30641 : Cut := ⟨30641,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,12149208673233968),(-19037877553598949,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(4305441243766194,6458161865649291)]⟩
def f30641 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t30641 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c31483 : Cut := ⟨31483,[(56593902016227524,58951981266903670),(367860363105478894,389083076361564214),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31483 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t31483 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c31508 : Cut := ⟨31508,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-16607368061228206,-8610882487532389),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f31508 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31508 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c31782 : Cut := ⟨31782,[(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(0,14148475504056880),(-2719696793371279,0),(4305441243766194,8610882487532388),(-10878787173485114,0),(4305441243766194,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f31782 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 4, 5]⟩,(.cut 3 5 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t31782 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c33408 : Cut := ⟨33408,[(61310060517579817,63668139768255964),(343100530973379353,353711887601422013),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f33408 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33408 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c35931 : Cut := ⟨35931,[(61310060517579817,62489100142917890),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7479166181771014),(-9149062643003164,-8879972565267777),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def f35931 : AnnotatedLeaf := [⟨⟨72057594037927936,[6, 12, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩]
def t35931 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done .done))
def c580 : Cut := ⟨580,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8282279682593107),(-10878787173485114,-8159090380113836),(5681208784270677,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f580 : AnnotatedLeaf := [⟨⟨34753285805550592,[12, 9, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨37304308232377344,[1, 4, 12, 9, 0, 2]⟩,.terminal⟩]
def t580 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c30611,c30641,c31483,c31508,c31782,c33408,c35931,c580]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30611,t30611,c30611.box),(f30641,t30641,c30641.box),(f31483,t31483,c31483.box),(f31508,t31508,c31508.box),(f31782,t31782,c31782.box),(f33408,t33408,c33408.box),(f35931,t35931,c35931.box),(f580,t580,c580.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30611 : FifthStrict.CornerKernel.rawCheck f30611 t30611 c30611.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30611 : StrictCut c30611 := physical c30611 f30611 t30611 check30611
theorem check30641 : FifthStrict.CornerKernel.rawCheck f30641 t30641 c30641.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30641 : StrictCut c30641 := physical c30641 f30641 t30641 check30641
theorem check31483 : FifthStrict.CornerKernel.rawCheck f31483 t31483 c31483.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31483 : StrictCut c31483 := physical c31483 f31483 t31483 check31483
theorem check31508 : FifthStrict.CornerKernel.rawCheck f31508 t31508 c31508.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31508 : StrictCut c31508 := physical c31508 f31508 t31508 check31508
theorem check31782 : FifthStrict.CornerKernel.rawCheck f31782 t31782 c31782.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31782 : StrictCut c31782 := physical c31782 f31782 t31782 check31782
theorem check33408 : FifthStrict.CornerKernel.rawCheck f33408 t33408 c33408.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33408 : StrictCut c33408 := physical c33408 f33408 t33408 check33408
theorem check35931 : FifthStrict.CornerKernel.rawCheck f35931 t35931 c35931.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35931 : StrictCut c35931 := physical c35931 f35931 t35931 check35931
theorem check580 : FifthStrict.CornerKernel.rawCheck f580 t580 c580.box = true := check_of_batch batchCheckOK 7 rfl
theorem area580 : StrictCut c580 := physical c580 f580 t580 check580
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30611
  · exact area30641
  · exact area31483
  · exact area31508
  · exact area31782
  · exact area33408
  · exact area35931
  · exact area580
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0048
