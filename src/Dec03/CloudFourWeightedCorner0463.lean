import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0463
def c28698 : Cut := ⟨28698,[(69563337894946331,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-4305441243766195,0)]⟩
def f28698 : AnnotatedLeaf := [⟨⟨39009519132088314,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33048074905839621,[2, 7, 10, 1, 4, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28698 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c28740 : Cut := ⟨28740,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,14148475504056880),(1359848396685639,2719696793371278),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28740 : AnnotatedLeaf := [⟨⟨13962523039218863,[0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨58095070998709072,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t28740 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c28989 : Cut := ⟨28989,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28989 : AnnotatedLeaf := [⟨⟨41971666454794346,[0, 9, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨30085927583133589,[0, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28989 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done))
def c29031 : Cut := ⟨29031,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-11839963420357035),(20078848578668,5439393586742556),(-6458161865649292,-2152720621883098)]⟩
def f29031 : AnnotatedLeaf := [⟨⟨22243708671361692,[0, 2, 5, 3, 7, 12]⟩,(.cut 1 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨49813885366566243,[0, 9, 5, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t29031 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done)))
def c29042 : Cut := ⟨29042,[(0,2358079250676146),(84890853024341283,113187804032455044),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,17221764975064777),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f29042 : AnnotatedLeaf := [⟨⟨11982458753718917,[0, 12, 1, 9, 6, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨60075135284209018,[0, 5, 12, 1, 9, 6, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t29042 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c29154 : Cut := ⟨29154,[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16536988688555421,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f29154 : AnnotatedLeaf := [⟨⟨34589911709825872,[8, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37467682328102063,[2, 5, 10, 1, 6, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t29154 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c29195 : Cut := ⟨29195,[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,5795897092093325)]⟩
def f29195 : AnnotatedLeaf := [⟨⟨24467913885294927,[7, 0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨47589680152633008,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t29195 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c29233 : Cut := ⟨29233,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29233 : AnnotatedLeaf := [⟨⟨38936672075050107,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨33120921962877828,[0, 2, 5, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩]
def t29233 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)
def cuts : List Cut := [c28698,c28740,c28989,c29031,c29042,c29154,c29195,c29233]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28698,t28698,c28698.box),(f28740,t28740,c28740.box),(f28989,t28989,c28989.box),(f29031,t29031,c29031.box),(f29042,t29042,c29042.box),(f29154,t29154,c29154.box),(f29195,t29195,c29195.box),(f29233,t29233,c29233.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28698 : FifthStrict.CornerKernel.rawCheck f28698 t28698 c28698.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28698 : StrictCut c28698 := physical c28698 f28698 t28698 check28698
theorem check28740 : FifthStrict.CornerKernel.rawCheck f28740 t28740 c28740.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28740 : StrictCut c28740 := physical c28740 f28740 t28740 check28740
theorem check28989 : FifthStrict.CornerKernel.rawCheck f28989 t28989 c28989.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28989 : StrictCut c28989 := physical c28989 f28989 t28989 check28989
theorem check29031 : FifthStrict.CornerKernel.rawCheck f29031 t29031 c29031.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29031 : StrictCut c29031 := physical c29031 f29031 t29031 check29031
theorem check29042 : FifthStrict.CornerKernel.rawCheck f29042 t29042 c29042.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29042 : StrictCut c29042 := physical c29042 f29042 t29042 check29042
theorem check29154 : FifthStrict.CornerKernel.rawCheck f29154 t29154 c29154.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29154 : StrictCut c29154 := physical c29154 f29154 t29154 check29154
theorem check29195 : FifthStrict.CornerKernel.rawCheck f29195 t29195 c29195.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29195 : StrictCut c29195 := physical c29195 f29195 t29195 check29195
theorem check29233 : FifthStrict.CornerKernel.rawCheck f29233 t29233 c29233.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29233 : StrictCut c29233 := physical c29233 f29233 t29233 check29233
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28698
  · exact area28740
  · exact area28989
  · exact area29031
  · exact area29042
  · exact area29154
  · exact area29195
  · exact area29233
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0463
