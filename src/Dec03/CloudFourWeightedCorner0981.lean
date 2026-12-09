import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0981
def c9421 : Cut := ⟨9421,[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(9403030353765780,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9421 : AnnotatedLeaf := [⟨⟨31127145261347652,[9, 2, 6, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨13796975616833118,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27133473159747164,[8, 9, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t9421 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,1) .done (.branch (0,3) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)) .done)))
def c9841 : Cut := ⟨9841,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-6727251943384680,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f9841 : AnnotatedLeaf := [⟨⟨25154673340907395,[6, 2, 7, 1, 11, 5, 4, 0]⟩,.terminal⟩,⟨⟨43291094324248394,[6, 2, 7, 10, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨3611826372772145,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t9841 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))))) .done)
def c10129 : Cut := ⟨10129,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10129 : AnnotatedLeaf := [⟨⟨17190329362452901,[8, 3, 1, 11, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨16446872541149738,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38420392134325296,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t10129 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done) .done))) .done)
def c11298 : Cut := ⟨11298,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11298 : AnnotatedLeaf := [⟨⟨31537660000192773,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26063442269814161,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14456491767921000,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t11298 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done) .done)) .done)
def c11406 : Cut := ⟨11406,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(2152720621883097,3229080932824645)]⟩
def f11406 : AnnotatedLeaf := [⟨⟨24113908832902236,[0, 2, 1, 9, 8, 4, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨40723972568723401,[2, 7, 12, 1, 9, 4, 10, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7219712636302297,[0, 2, 12, 1, 5, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11406 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (2,3) (.branch (0,3) .done (.branch (2,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)) .done) .done) .done)
def c12591 : Cut := ⟨12591,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12591 : AnnotatedLeaf := [⟨⟨2791638662913181,[8, 1, 9, 4, 7, 11, 0]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25306951069120679,[0, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨43959004305894074,[2, 5, 12, 1, 9, 4, 7, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t12591 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done .done)) .done) .done))))
def c13372 : Cut := ⟨13372,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13372 : AnnotatedLeaf := [⟨⟨29058828293434566,[2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18806876327438475,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24191889417054894,[4, 12, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t13372 : CornerProof.Search := (.branch (0,1) (.branch (2,1) (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)) .done) .done)
def c15292 : Cut := ⟨15292,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15292 : AnnotatedLeaf := [⟨⟨7386382564501583,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨42528693159399453,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨22142518314026899,[0, 2, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15292 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)) .done))
def cuts : List Cut := [c9421,c9841,c10129,c11298,c11406,c12591,c13372,c15292]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9421,t9421,c9421.box),(f9841,t9841,c9841.box),(f10129,t10129,c10129.box),(f11298,t11298,c11298.box),(f11406,t11406,c11406.box),(f12591,t12591,c12591.box),(f13372,t13372,c13372.box),(f15292,t15292,c15292.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9421 : FifthStrict.CornerKernel.rawCheck f9421 t9421 c9421.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9421 : StrictCut c9421 := physical c9421 f9421 t9421 check9421
theorem check9841 : FifthStrict.CornerKernel.rawCheck f9841 t9841 c9841.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9841 : StrictCut c9841 := physical c9841 f9841 t9841 check9841
theorem check10129 : FifthStrict.CornerKernel.rawCheck f10129 t10129 c10129.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10129 : StrictCut c10129 := physical c10129 f10129 t10129 check10129
theorem check11298 : FifthStrict.CornerKernel.rawCheck f11298 t11298 c11298.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11298 : StrictCut c11298 := physical c11298 f11298 t11298 check11298
theorem check11406 : FifthStrict.CornerKernel.rawCheck f11406 t11406 c11406.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11406 : StrictCut c11406 := physical c11406 f11406 t11406 check11406
theorem check12591 : FifthStrict.CornerKernel.rawCheck f12591 t12591 c12591.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12591 : StrictCut c12591 := physical c12591 f12591 t12591 check12591
theorem check13372 : FifthStrict.CornerKernel.rawCheck f13372 t13372 c13372.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13372 : StrictCut c13372 := physical c13372 f13372 t13372 check13372
theorem check15292 : FifthStrict.CornerKernel.rawCheck f15292 t15292 c15292.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15292 : StrictCut c15292 := physical c15292 f15292 t15292 check15292
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9421
  · exact area9841
  · exact area10129
  · exact area11298
  · exact area11406
  · exact area12591
  · exact area13372
  · exact area15292
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0981
