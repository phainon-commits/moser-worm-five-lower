import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0454
def c16015 : Cut := ⟨16015,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f16015 : AnnotatedLeaf := [⟨⟨38294061442613549,[0, 6, 2, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨33763532595314386,[0, 6, 2, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16015 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)
theorem check16015 : FifthStrict.CornerKernel.rawCheck f16015 t16015 c16015.box = true := by decide +kernel
theorem area16015 : StrictCut c16015 := physical c16015 f16015 t16015 check16015
def c16037 : Cut := ⟨16037,[(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16037 : AnnotatedLeaf := [⟨⟨16494812874361863,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.rotate 7 .terminal)⟩,⟨⟨55562781163566072,[4, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16037 : CornerProof.Search := (.branch (1,0) (.branch (1,3) (.branch (0,1) .done .done) .done) .done)
theorem check16037 : FifthStrict.CornerKernel.rawCheck f16037 t16037 c16037.box = true := by decide +kernel
theorem area16037 : StrictCut c16037 := physical c16037 f16037 t16037 check16037
def c16499 : Cut := ⟨16499,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16499 : AnnotatedLeaf := [⟨⟨25755876365160434,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46301717672767501,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t16499 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
theorem check16499 : FifthStrict.CornerKernel.rawCheck f16499 t16499 c16499.box = true := by decide +kernel
theorem area16499 : StrictCut c16499 := physical c16499 f16499 t16499 check16499
def c16500 : Cut := ⟨16500,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16500 : AnnotatedLeaf := [⟨⟨25755876365160434,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46301717672767501,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16500 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
theorem check16500 : FifthStrict.CornerKernel.rawCheck f16500 t16500 c16500.box = true := by decide +kernel
theorem area16500 : StrictCut c16500 := physical c16500 f16500 t16500 check16500
def c16501 : Cut := ⟨16501,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16501 : AnnotatedLeaf := [⟨⟨25755876365160434,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46301717672767501,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16501 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) .done .done)))
theorem check16501 : FifthStrict.CornerKernel.rawCheck f16501 t16501 c16501.box = true := by decide +kernel
theorem area16501 : StrictCut c16501 := physical c16501 f16501 t16501 check16501
def c16502 : Cut := ⟨16502,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16502 : AnnotatedLeaf := [⟨⟨25755876365160434,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46301717672767501,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16502 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) .done .done)))
theorem check16502 : FifthStrict.CornerKernel.rawCheck f16502 t16502 c16502.box = true := by decide +kernel
theorem area16502 : StrictCut c16502 := physical c16502 f16502 t16502 check16502
def c16503 : Cut := ⟨16503,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16503 : AnnotatedLeaf := [⟨⟨25755876365160434,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46301717672767501,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16503 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) .done .done)))
theorem check16503 : FifthStrict.CornerKernel.rawCheck f16503 t16503 c16503.box = true := by decide +kernel
theorem area16503 : StrictCut c16503 := physical c16503 f16503 t16503 check16503
def c16504 : Cut := ⟨16504,[(56593902016227524,58951981266903670),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16504 : AnnotatedLeaf := [⟨⟨25755876365160434,[0, 9, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46301717672767501,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t16504 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) .done .done)))
theorem check16504 : FifthStrict.CornerKernel.rawCheck f16504 t16504 c16504.box = true := by decide +kernel
theorem area16504 : StrictCut c16504 := physical c16504 f16504 t16504 check16504
def cuts : List Cut := [c16015,c16037,c16499,c16500,c16501,c16502,c16503,c16504]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16015
  · exact area16037
  · exact area16499
  · exact area16500
  · exact area16501
  · exact area16502
  · exact area16503
  · exact area16504
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0454
