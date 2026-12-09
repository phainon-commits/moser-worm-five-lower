import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0793
def c18694 : Cut := ⟨18694,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f18694 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩]
def t18694 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done .done)))))
def c19910 : Cut := ⟨19910,[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19910 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t19910 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done))
def c27004 : Cut := ⟨27004,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f27004 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t27004 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done) .done)
def c27024 : Cut := ⟨27024,[(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f27024 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27024 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)))
def c30387 : Cut := ⟨30387,[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-494751764120055),(0,2719696793371278),(0,2152720621883097)]⟩
def f30387 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30387 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)) .done)
def c32367 : Cut := ⟨32367,[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-17678029156913310,-13598483966856393),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f32367 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t32367 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done) .done)
def c32595 : Cut := ⟨32595,[(11790396253380733,12969435878718806),(155633230544625685,159170349420639905),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(2152720621883097,2690900777353871)]⟩
def f32595 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32595 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done) .done))
def c33483 : Cut := ⟨33483,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f33483 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t33483 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done) .done)
def cuts : List Cut := [c18694,c19910,c27004,c27024,c30387,c32367,c32595,c33483]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18694,t18694,c18694.box),(f19910,t19910,c19910.box),(f27004,t27004,c27004.box),(f27024,t27024,c27024.box),(f30387,t30387,c30387.box),(f32367,t32367,c32367.box),(f32595,t32595,c32595.box),(f33483,t33483,c33483.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18694 : FifthStrict.CornerKernel.rawCheck f18694 t18694 c18694.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18694 : StrictCut c18694 := physical c18694 f18694 t18694 check18694
theorem check19910 : FifthStrict.CornerKernel.rawCheck f19910 t19910 c19910.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19910 : StrictCut c19910 := physical c19910 f19910 t19910 check19910
theorem check27004 : FifthStrict.CornerKernel.rawCheck f27004 t27004 c27004.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27004 : StrictCut c27004 := physical c27004 f27004 t27004 check27004
theorem check27024 : FifthStrict.CornerKernel.rawCheck f27024 t27024 c27024.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27024 : StrictCut c27024 := physical c27024 f27024 t27024 check27024
theorem check30387 : FifthStrict.CornerKernel.rawCheck f30387 t30387 c30387.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30387 : StrictCut c30387 := physical c30387 f30387 t30387 check30387
theorem check32367 : FifthStrict.CornerKernel.rawCheck f32367 t32367 c32367.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32367 : StrictCut c32367 := physical c32367 f32367 t32367 check32367
theorem check32595 : FifthStrict.CornerKernel.rawCheck f32595 t32595 c32595.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32595 : StrictCut c32595 := physical c32595 f32595 t32595 check32595
theorem check33483 : FifthStrict.CornerKernel.rawCheck f33483 t33483 c33483.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33483 : StrictCut c33483 := physical c33483 f33483 t33483 check33483
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18694
  · exact area19910
  · exact area27004
  · exact area27024
  · exact area30387
  · exact area32367
  · exact area32595
  · exact area33483
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0793
