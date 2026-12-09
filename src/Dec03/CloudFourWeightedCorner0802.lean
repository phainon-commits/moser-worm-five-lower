import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0802
def c24272 : Cut := ⟨24272,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f24272 : AnnotatedLeaf := [⟨⟨30467115209955584,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41590478827972351,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t24272 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)) .done)
def c26036 : Cut := ⟨26036,[(71921417145622478,73100456770960552),(348406209287400683,350174768725407793),(0,7074237752028440),(-5439393586742557,0),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26036 : AnnotatedLeaf := [⟨⟨52694765197967577,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19362828839960358,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩]
def t26036 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done))) .done)
def c26213 : Cut := ⟨26213,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f26213 : AnnotatedLeaf := [⟨⟨31318807148446277,[0, 9, 5, 1, 11, 7, 4]⟩,(.cut 0 2 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40738786889481658,[0, 9, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26213 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)) .done)
def c26387 : Cut := ⟨26387,[(2358079250676146,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26387 : AnnotatedLeaf := [⟨⟨41198538478737641,[4, 7, 0, 2, 8, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨30859055559190294,[4, 7, 0, 2, 8, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t26387 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,0) .done .done))) .done) .done)
def c27034 : Cut := ⟨27034,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8441838254223171,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f27034 : AnnotatedLeaf := [⟨⟨39334533685017289,[6, 2, 10, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32723060352910646,[6, 2, 7, 1, 11, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t27034 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)))
def c27359 : Cut := ⟨27359,[(72510936958291515,73100456770960552),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f27359 : AnnotatedLeaf := [⟨⟨27387525249952400,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨44670068787975535,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27359 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)) .done)
def c27412 : Cut := ⟨27412,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f27412 : AnnotatedLeaf := [⟨⟨14421262723681771,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨57636331314246164,[0, 6, 2, 1, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t27412 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (0,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done) .done))
def c27803 : Cut := ⟨27803,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,0),(221505764648530,4305441243766194)]⟩
def f27803 : AnnotatedLeaf := [⟨⟨68464831798695216,[0, 8, 2, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨3592762239232719,[0, 8, 5, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩]
def t27803 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (0,3) (.branch (1,3) .done .done) .done) .done) .done))
def cuts : List Cut := [c24272,c26036,c26213,c26387,c27034,c27359,c27412,c27803]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f24272,t24272,c24272.box),(f26036,t26036,c26036.box),(f26213,t26213,c26213.box),(f26387,t26387,c26387.box),(f27034,t27034,c27034.box),(f27359,t27359,c27359.box),(f27412,t27412,c27412.box),(f27803,t27803,c27803.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check24272 : FifthStrict.CornerKernel.rawCheck f24272 t24272 c24272.box = true := check_of_batch batchCheckOK 0 rfl
theorem area24272 : StrictCut c24272 := physical c24272 f24272 t24272 check24272
theorem check26036 : FifthStrict.CornerKernel.rawCheck f26036 t26036 c26036.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26036 : StrictCut c26036 := physical c26036 f26036 t26036 check26036
theorem check26213 : FifthStrict.CornerKernel.rawCheck f26213 t26213 c26213.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26213 : StrictCut c26213 := physical c26213 f26213 t26213 check26213
theorem check26387 : FifthStrict.CornerKernel.rawCheck f26387 t26387 c26387.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26387 : StrictCut c26387 := physical c26387 f26387 t26387 check26387
theorem check27034 : FifthStrict.CornerKernel.rawCheck f27034 t27034 c27034.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27034 : StrictCut c27034 := physical c27034 f27034 t27034 check27034
theorem check27359 : FifthStrict.CornerKernel.rawCheck f27359 t27359 c27359.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27359 : StrictCut c27359 := physical c27359 f27359 t27359 check27359
theorem check27412 : FifthStrict.CornerKernel.rawCheck f27412 t27412 c27412.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27412 : StrictCut c27412 := physical c27412 f27412 t27412 check27412
theorem check27803 : FifthStrict.CornerKernel.rawCheck f27803 t27803 c27803.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27803 : StrictCut c27803 := physical c27803 f27803 t27803 check27803
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area24272
  · exact area26036
  · exact area26213
  · exact area26387
  · exact area27034
  · exact area27359
  · exact area27412
  · exact area27803
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0802
