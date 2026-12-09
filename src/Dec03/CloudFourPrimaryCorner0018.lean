import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0018
def c1234 : Cut := ⟨1234,[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-7480599317244438,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f1234 : AnnotatedLeaf := [⟨⟨17067049215755264,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨1852349193025792,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨53138195629146880,[2, 10, 3, 11, 4, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t1234 : CornerProof.Search := (.branch (2,3) .done .done)
def c1285 : Cut := ⟨1285,[(68384298269608258,70742377520284405),(311266461089251372,318340698841279812),(14148475504056880,15917034942063990),(13598483966856391,16318180760227669),(-8610882487532389,-5487409164529729),(5439393586742556,10878787173485113),(-15099198294558732,-12916323731298583),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f1285 : AnnotatedLeaf := [⟨⟨27681606257315584,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨36310194421278464,[0, 9, 2, 11, 4]⟩,.terminal⟩,⟨⟨8065793359333888,[0, 9, 2, 1, 11]⟩,.terminal⟩]
def t1285 : CornerProof.Search := (.branch (2,3) .done .done)
def c1312 : Cut := ⟨1312,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-1472956661615020,0),(-10878787173485114,-8159090380113836),(-2152720621883098,-186294821321897),(-1359848396685640,0),(1076360310941548,2152720621883097)]⟩
def f1312 : AnnotatedLeaf := [⟨⟨30143076311850752,[0, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29480023043371520,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨12434494682705664,[0, 2, 12, 1, 4]⟩,.terminal⟩]
def t1312 : CornerProof.Search := (.branch (0,3) .done .done)
def c1313 : Cut := ⟨1313,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(222838489188895868,226375608064910089),(-8159090380113836,-5439393586742557),(-1611603398879337,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-1359848396685640,0),(1076360310941548,2152720621883097)]⟩
def f1313 : AnnotatedLeaf := [⟨⟨30143076311850752,[0, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29480023043371520,[0, 2, 1, 4, 10]⟩,.terminal⟩,⟨⟨12434494682705664,[0, 2, 12, 1, 4]⟩,.terminal⟩]
def t1313 : CornerProof.Search := (.branch (0,3) .done .done)
def c1522 : Cut := ⟨1522,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-27196967933712784,-21757574346970227),(-12372951826177376,-8610882487532389),(-21757574346970227,-10878787173485114),(-16924651338720070,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f1522 : AnnotatedLeaf := [⟨⟨469254251011840,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨69524073331021824,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2064266455894272,[4, 9, 2, 1, 0]⟩,.terminal⟩]
def t1522 : CornerProof.Search := (.branch (2,3) .done .done)
def c1542 : Cut := ⟨1542,[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-27196967933712784,-21757574346970227),(-12372951826177376,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]⟩
def f1542 : AnnotatedLeaf := [⟨⟨469254251011840,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨69524073331021824,[9, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2064266455894272,[4, 9, 2, 1, 0]⟩,.terminal⟩]
def t1542 : CornerProof.Search := (.branch (2,3) .done .done)
def c2157 : Cut := ⟨2157,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-10546226244905328,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-4744778556343261),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f2157 : AnnotatedLeaf := [⟨⟨51427125501174784,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16453889608296192,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨4176578928456960,[0, 2, 10, 1, 12]⟩,.terminal⟩]
def t2157 : CornerProof.Search := (.branch (0,3) .done .done)
def c2162 : Cut := ⟨2162,[(64847179393594037,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-15417890298014037,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,679924198342819),(-4305441243766195,0)]⟩
def f2162 : AnnotatedLeaf := [⟨⟨57433622054949632,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3930102349952512,[0, 2, 10, 1]⟩,.terminal⟩,⟨⟨10693869633025792,[0, 2, 10, 1, 4]⟩,.terminal⟩]
def t2162 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c1234,c1285,c1312,c1313,c1522,c1542,c2157,c2162]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1234,t1234,c1234.box),(f1285,t1285,c1285.box),(f1312,t1312,c1312.box),(f1313,t1313,c1313.box),(f1522,t1522,c1522.box),(f1542,t1542,c1542.box),(f2157,t2157,c2157.box),(f2162,t2162,c2162.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1234 : FifthStrict.CornerKernel.rawCheck f1234 t1234 c1234.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1234 : StrictCut c1234 := physical c1234 f1234 t1234 check1234
theorem check1285 : FifthStrict.CornerKernel.rawCheck f1285 t1285 c1285.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1285 : StrictCut c1285 := physical c1285 f1285 t1285 check1285
theorem check1312 : FifthStrict.CornerKernel.rawCheck f1312 t1312 c1312.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1312 : StrictCut c1312 := physical c1312 f1312 t1312 check1312
theorem check1313 : FifthStrict.CornerKernel.rawCheck f1313 t1313 c1313.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1313 : StrictCut c1313 := physical c1313 f1313 t1313 check1313
theorem check1522 : FifthStrict.CornerKernel.rawCheck f1522 t1522 c1522.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1522 : StrictCut c1522 := physical c1522 f1522 t1522 check1522
theorem check1542 : FifthStrict.CornerKernel.rawCheck f1542 t1542 c1542.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1542 : StrictCut c1542 := physical c1542 f1542 t1542 check1542
theorem check2157 : FifthStrict.CornerKernel.rawCheck f2157 t2157 c2157.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2157 : StrictCut c2157 := physical c2157 f2157 t2157 check2157
theorem check2162 : FifthStrict.CornerKernel.rawCheck f2162 t2162 c2162.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2162 : StrictCut c2162 := physical c2162 f2162 t2162 check2162
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1234
  · exact area1285
  · exact area1312
  · exact area1313
  · exact area1522
  · exact area1542
  · exact area2157
  · exact area2162
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0018
