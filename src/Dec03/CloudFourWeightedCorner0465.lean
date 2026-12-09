import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0465
def c29911 : Cut := ⟨29911,[(70742377520284405,75458536021636699),(328952055469322472,332489174345336692),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f29911 : AnnotatedLeaf := [⟨⟨5174988477598733,[0, 11, 2, 7, 8, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨66882605560329202,[0, 11, 6, 2, 7, 3, 4, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t29911 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)
def c30126 : Cut := ⟨30126,[(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(0,6606575289209510),(-21757574346970227,-16318180760227671),(601546883091787,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f30126 : AnnotatedLeaf := [⟨⟨37168758388822341,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨34888835649105594,[8, 9, 2, 10, 1]⟩,.terminal⟩]
def t30126 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done .done)))
def c30237 : Cut := ⟨30237,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30237 : AnnotatedLeaf := [⟨⟨38770125790295808,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨33287468247632127,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30237 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done .done)))
def c30459 : Cut := ⟨30459,[(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f30459 : AnnotatedLeaf := [⟨⟨19983897062025743,[4, 0, 9, 2, 1, 11, 3]⟩,(.rotate 2 .terminal)⟩,⟨⟨52073696975902192,[0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩]
def t30459 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)
def c30603 : Cut := ⟨30603,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-11831730840238201,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-12378143575827809),(-5439393586742557,0),(-17221764975064777,-12916323731298583)]⟩
def f30603 : AnnotatedLeaf := [⟨⟨6310967008061848,[0, 11, 2, 9, 3, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨65746627029866087,[0, 11, 5, 9, 3, 7, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t30603 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
def c30637 : Cut := ⟨30637,[(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f30637 : AnnotatedLeaf := [⟨⟨2269047879682136,[2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨69788546158245799,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30637 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def c30670 : Cut := ⟨30670,[(63668139768255964,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f30670 : AnnotatedLeaf := [⟨⟨43734690672978668,[4, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28322903364949267,[4, 0, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t30670 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))
def c30855 : Cut := ⟨30855,[(60131020892241743,61310060517579817),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10538825074313703,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,3059658892542687),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f30855 : AnnotatedLeaf := [⟨⟨58851304711555614,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13206289326372321,[0, 9, 8, 1, 3, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t30855 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c29911,c30126,c30237,c30459,c30603,c30637,c30670,c30855]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29911,t29911,c29911.box),(f30126,t30126,c30126.box),(f30237,t30237,c30237.box),(f30459,t30459,c30459.box),(f30603,t30603,c30603.box),(f30637,t30637,c30637.box),(f30670,t30670,c30670.box),(f30855,t30855,c30855.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29911 : FifthStrict.CornerKernel.rawCheck f29911 t29911 c29911.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29911 : StrictCut c29911 := physical c29911 f29911 t29911 check29911
theorem check30126 : FifthStrict.CornerKernel.rawCheck f30126 t30126 c30126.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30126 : StrictCut c30126 := physical c30126 f30126 t30126 check30126
theorem check30237 : FifthStrict.CornerKernel.rawCheck f30237 t30237 c30237.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30237 : StrictCut c30237 := physical c30237 f30237 t30237 check30237
theorem check30459 : FifthStrict.CornerKernel.rawCheck f30459 t30459 c30459.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30459 : StrictCut c30459 := physical c30459 f30459 t30459 check30459
theorem check30603 : FifthStrict.CornerKernel.rawCheck f30603 t30603 c30603.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30603 : StrictCut c30603 := physical c30603 f30603 t30603 check30603
theorem check30637 : FifthStrict.CornerKernel.rawCheck f30637 t30637 c30637.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30637 : StrictCut c30637 := physical c30637 f30637 t30637 check30637
theorem check30670 : FifthStrict.CornerKernel.rawCheck f30670 t30670 c30670.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30670 : StrictCut c30670 := physical c30670 f30670 t30670 check30670
theorem check30855 : FifthStrict.CornerKernel.rawCheck f30855 t30855 c30855.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30855 : StrictCut c30855 := physical c30855 f30855 t30855 check30855
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29911
  · exact area30126
  · exact area30237
  · exact area30459
  · exact area30603
  · exact area30637
  · exact area30670
  · exact area30855
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0465
