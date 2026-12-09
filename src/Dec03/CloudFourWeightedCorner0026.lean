import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0026
def c30525 : Cut := ⟨30525,[(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-14131037505096715,-8610882487532389),(-21757574346970227,-5439393586742557),(-17171273498346461,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f30525 : AnnotatedLeaf := [⟨⟨44104089173012899,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27953504864915036,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 2 true (.side 5 true) .terminal (.cut 1 3 true (.side 1 true) .terminal .terminal))⟩]
def t30525 : CornerProof.Search := (.branch (1,0) .done .done)
def c30729 : Cut := ⟨30729,[(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]⟩
def f30729 : AnnotatedLeaf := [⟨⟨33687271089182692,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨38370322948745243,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t30729 : CornerProof.Search := (.branch (1,0) .done .done)
def c30758 : Cut := ⟨30758,[(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(5305678314021330,7074237752028440),(-339962099171410,0),(10763603109415485,11301783264886259),(1359848396685639,2039772595028458),(11301783264886259,11839963420357033),(-1359848396685640,0),(2567054669904944,4305441243766194)]⟩
def f30758 : AnnotatedLeaf := [⟨⟨51970385697487006,[0, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20087208340440929,[4, 12, 0, 5, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩]
def t30758 : CornerProof.Search := (.branch (2,3) .done .done)
def c30794 : Cut := ⟨30794,[(56593902016227524,75458536021636699),(205152894808824767,208690013684838987),(0,14148475504056880),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0)]⟩
def f30794 : AnnotatedLeaf := [⟨⟨53892295181142702,[0, 7, 2, 1, 6]⟩,.terminal⟩,⟨⟨18165298856785233,[0, 7, 8, 1, 4]⟩,.terminal⟩]
def t30794 : CornerProof.Search := (.branch (0,1) .done .done)
def c31130 : Cut := ⟨31130,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5955244534972857),(-2685545456964973,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31130 : AnnotatedLeaf := [⟨⟨21384667074451912,[5, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨50672926963476023,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31130 : CornerProof.Search := (.branch (2,3) .done .done)
def c31171 : Cut := ⟨31171,[(9432317002704587,14148475504056880),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f31171 : AnnotatedLeaf := [⟨⟨13887580979691597,[4, 12, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨58170013058236338,[9, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31171 : CornerProof.Search := (.branch (2,3) .done .done)
def c31324 : Cut := ⟨31324,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31324 : AnnotatedLeaf := [⟨⟨47439538355622196,[0, 9, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨24618055682305739,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31324 : CornerProof.Search := (.branch (1,0) .done .done)
def c31524 : Cut := ⟨31524,[(66026219018932111,70742377520284405),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f31524 : AnnotatedLeaf := [⟨⟨39354629611245745,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32702964426682190,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31524 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c30525,c30729,c30758,c30794,c31130,c31171,c31324,c31524]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30525,t30525,c30525.box),(f30729,t30729,c30729.box),(f30758,t30758,c30758.box),(f30794,t30794,c30794.box),(f31130,t31130,c31130.box),(f31171,t31171,c31171.box),(f31324,t31324,c31324.box),(f31524,t31524,c31524.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30525 : FifthStrict.CornerKernel.rawCheck f30525 t30525 c30525.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30525 : StrictCut c30525 := physical c30525 f30525 t30525 check30525
theorem check30729 : FifthStrict.CornerKernel.rawCheck f30729 t30729 c30729.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30729 : StrictCut c30729 := physical c30729 f30729 t30729 check30729
theorem check30758 : FifthStrict.CornerKernel.rawCheck f30758 t30758 c30758.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30758 : StrictCut c30758 := physical c30758 f30758 t30758 check30758
theorem check30794 : FifthStrict.CornerKernel.rawCheck f30794 t30794 c30794.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30794 : StrictCut c30794 := physical c30794 f30794 t30794 check30794
theorem check31130 : FifthStrict.CornerKernel.rawCheck f31130 t31130 c31130.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31130 : StrictCut c31130 := physical c31130 f31130 t31130 check31130
theorem check31171 : FifthStrict.CornerKernel.rawCheck f31171 t31171 c31171.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31171 : StrictCut c31171 := physical c31171 f31171 t31171 check31171
theorem check31324 : FifthStrict.CornerKernel.rawCheck f31324 t31324 c31324.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31324 : StrictCut c31324 := physical c31324 f31324 t31324 check31324
theorem check31524 : FifthStrict.CornerKernel.rawCheck f31524 t31524 c31524.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31524 : StrictCut c31524 := physical c31524 f31524 t31524 check31524
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30525
  · exact area30729
  · exact area30758
  · exact area30794
  · exact area31130
  · exact area31171
  · exact area31324
  · exact area31524
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0026
