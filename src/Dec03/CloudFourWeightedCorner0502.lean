import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0502
def c29897 : Cut := ⟨29897,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29897 : AnnotatedLeaf := [⟨⟨1379965255645162,[0, 9, 2, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨41348607641693663,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29329021140589109,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29897 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def c29912 : Cut := ⟨29912,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,0),(-11551094613922147,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]⟩
def f29912 : AnnotatedLeaf := [⟨⟨11606307952720174,[9, 2, 7, 1, 8, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21015211576860797,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39436074508346964,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29912 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))
def c29953 : Cut := ⟨29953,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-8072702332061615),(-16998104958570491,-16318180760227671),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f29953 : AnnotatedLeaf := [⟨⟨15868529788026889,[4, 0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44986345465865035,[4, 0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11202718784036011,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29953 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)
def c30204 : Cut := ⟨30204,[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,14148475504056880),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30204 : AnnotatedLeaf := [⟨⟨353842922806105,[0, 6, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨42272767470162736,[0, 6, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨29430983644959094,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩]
def t30204 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)
def c30307 : Cut := ⟨30307,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30307 : AnnotatedLeaf := [⟨⟨8278630758088619,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56973137502130266,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6805825777709050,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30307 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c30359 : Cut := ⟨30359,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30359 : AnnotatedLeaf := [⟨⟨1155302360726756,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨47126958540592928,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨23775333136608250,[0, 6, 2, 7, 1, 3, 8, 4]⟩,.terminal⟩]
def t30359 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c30437 : Cut := ⟨30437,[(56593902016227524,61310060517579817),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-13598483966856393),(-15069044353181680,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f30437 : AnnotatedLeaf := [⟨⟨27856511308114719,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29486438160524367,[0, 9, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14714644569288849,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t30437 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,1) .done .done) .done))
def c30460 : Cut := ⟨30460,[(61310060517579817,66026219018932111),(91965090776369723,113187804032455044),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-16318180760227671,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30460 : AnnotatedLeaf := [⟨⟨21137253650385391,[0, 9, 2, 1, 11, 6, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨14597255254611284,[0, 8, 2, 1, 7]⟩,.terminal⟩,⟨⟨36323085132931260,[0, 8, 2, 5, 1, 3, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t30460 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c29897,c29912,c29953,c30204,c30307,c30359,c30437,c30460]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29897,t29897,c29897.box),(f29912,t29912,c29912.box),(f29953,t29953,c29953.box),(f30204,t30204,c30204.box),(f30307,t30307,c30307.box),(f30359,t30359,c30359.box),(f30437,t30437,c30437.box),(f30460,t30460,c30460.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29897 : FifthStrict.CornerKernel.rawCheck f29897 t29897 c29897.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29897 : StrictCut c29897 := physical c29897 f29897 t29897 check29897
theorem check29912 : FifthStrict.CornerKernel.rawCheck f29912 t29912 c29912.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29912 : StrictCut c29912 := physical c29912 f29912 t29912 check29912
theorem check29953 : FifthStrict.CornerKernel.rawCheck f29953 t29953 c29953.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29953 : StrictCut c29953 := physical c29953 f29953 t29953 check29953
theorem check30204 : FifthStrict.CornerKernel.rawCheck f30204 t30204 c30204.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30204 : StrictCut c30204 := physical c30204 f30204 t30204 check30204
theorem check30307 : FifthStrict.CornerKernel.rawCheck f30307 t30307 c30307.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30307 : StrictCut c30307 := physical c30307 f30307 t30307 check30307
theorem check30359 : FifthStrict.CornerKernel.rawCheck f30359 t30359 c30359.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30359 : StrictCut c30359 := physical c30359 f30359 t30359 check30359
theorem check30437 : FifthStrict.CornerKernel.rawCheck f30437 t30437 c30437.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30437 : StrictCut c30437 := physical c30437 f30437 t30437 check30437
theorem check30460 : FifthStrict.CornerKernel.rawCheck f30460 t30460 c30460.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30460 : StrictCut c30460 := physical c30460 f30460 t30460 check30460
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29897
  · exact area29912
  · exact area29953
  · exact area30204
  · exact area30307
  · exact area30359
  · exact area30437
  · exact area30460
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0502
