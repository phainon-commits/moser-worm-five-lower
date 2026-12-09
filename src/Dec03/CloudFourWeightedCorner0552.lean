import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0552
def c29717 : Cut := ⟨29717,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4843621399236970,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f29717 : AnnotatedLeaf := [⟨⟨36793140634639837,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4222817993052490,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19062802942957816,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11978832467277790,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29717 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c29736 : Cut := ⟨29736,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-538180155470775,0)]⟩
def f29736 : AnnotatedLeaf := [⟨⟨22668954689079078,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21100773772827749,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8264344763609848,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20023520812411259,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t29736 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done)
def c29812 : Cut := ⟨29812,[(0,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(13598483966856391,21757574346970226),(2152720621883097,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f29812 : AnnotatedLeaf := [⟨⟨18783287769627001,[0, 9, 7, 8, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22090415003130067,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16719768324267365,[0, 9, 7, 10, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14464122940903501,[0, 7, 8, 10, 1, 11, 5, 6, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29812 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c29825 : Cut := ⟨29825,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f29825 : AnnotatedLeaf := [⟨⟨12681384112596988,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31280973565646065,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨18071933093542416,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨10023303266142465,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t29825 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)
def c29867 : Cut := ⟨29867,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(0,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-4305441243766195,0)]⟩
def f29867 : AnnotatedLeaf := [⟨⟨3966833894379926,[11, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨15447084807973558,[2, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨9341927973321742,[11, 2, 1, 5]⟩,.terminal⟩,⟨⟨43301747362252709,[2, 12, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t29867 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) .done .done)))
def c29874 : Cut := ⟨29874,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-5430544193618759,0),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]⟩
def f29874 : AnnotatedLeaf := [⟨⟨19500814664972159,[2, 1, 10, 11, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14707106840549323,[2, 1, 8, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24098443543839440,[11, 0, 2, 7, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13751228988567011,[11, 0, 2, 1, 5]⟩,.terminal⟩]
def t29874 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c29893 : Cut := ⟨29893,[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-11558711371827934,-10878787173485114),(-2690900777353873,-2152720621883098),(-12238635570170754,-10878787173485114),(-4305441243766195,-2152720621883098),(-4079545190056918,0),(0,4305441243766194)]⟩
def f29893 : AnnotatedLeaf := [⟨⟨11173642452775078,[0, 6, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4769382982115482,[0, 6, 2, 12, 1, 9, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9870125188314980,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨46244443414722395,[0, 6, 2, 7, 1, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t29893 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))
def c29921 : Cut := ⟨29921,[(68384298269608258,69563337894946331),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f29921 : AnnotatedLeaf := [⟨⟨9076529324729396,[4, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37800126018976349,[4, 0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9153836818896145,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16027101875326044,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t29921 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c29717,c29736,c29812,c29825,c29867,c29874,c29893,c29921]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29717,t29717,c29717.box),(f29736,t29736,c29736.box),(f29812,t29812,c29812.box),(f29825,t29825,c29825.box),(f29867,t29867,c29867.box),(f29874,t29874,c29874.box),(f29893,t29893,c29893.box),(f29921,t29921,c29921.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29717 : FifthStrict.CornerKernel.rawCheck f29717 t29717 c29717.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29717 : StrictCut c29717 := physical c29717 f29717 t29717 check29717
theorem check29736 : FifthStrict.CornerKernel.rawCheck f29736 t29736 c29736.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29736 : StrictCut c29736 := physical c29736 f29736 t29736 check29736
theorem check29812 : FifthStrict.CornerKernel.rawCheck f29812 t29812 c29812.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29812 : StrictCut c29812 := physical c29812 f29812 t29812 check29812
theorem check29825 : FifthStrict.CornerKernel.rawCheck f29825 t29825 c29825.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29825 : StrictCut c29825 := physical c29825 f29825 t29825 check29825
theorem check29867 : FifthStrict.CornerKernel.rawCheck f29867 t29867 c29867.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29867 : StrictCut c29867 := physical c29867 f29867 t29867 check29867
theorem check29874 : FifthStrict.CornerKernel.rawCheck f29874 t29874 c29874.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29874 : StrictCut c29874 := physical c29874 f29874 t29874 check29874
theorem check29893 : FifthStrict.CornerKernel.rawCheck f29893 t29893 c29893.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29893 : StrictCut c29893 := physical c29893 f29893 t29893 check29893
theorem check29921 : FifthStrict.CornerKernel.rawCheck f29921 t29921 c29921.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29921 : StrictCut c29921 := physical c29921 f29921 t29921 check29921
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29717
  · exact area29736
  · exact area29812
  · exact area29825
  · exact area29867
  · exact area29874
  · exact area29893
  · exact area29921
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0552
