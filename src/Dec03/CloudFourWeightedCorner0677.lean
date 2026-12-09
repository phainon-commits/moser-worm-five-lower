import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0677
def c17402 : Cut := ⟨17402,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f17402 : AnnotatedLeaf := [⟨⟨3149773195054770,[5, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4258063452001914,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨64649757390871251,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t17402 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))))
def c17808 : Cut := ⟨17808,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17808 : AnnotatedLeaf := [⟨⟨8635923222036508,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨50674024256518032,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12747646559373394,[0, 6, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩]
def t17808 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def c18095 : Cut := ⟨18095,[(0,1179039625338073),(121146321503487039,122030601222490594),(1768559438007110,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-1359848396685640),(1076360310941548,4305441243766194)]⟩
def f18095 : AnnotatedLeaf := [⟨⟨4304564302846752,[4, 7, 0, 8, 5, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨57827533185664450,[0, 2, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9925496549416733,[7, 9, 10, 1, 6, 4]⟩,.terminal⟩]
def t18095 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done))
def c18096 : Cut := ⟨18096,[(0,2358079250676146),(119377762065479929,120262041784483484),(0,7074237752028440),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(0,2719696793371278),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18096 : AnnotatedLeaf := [⟨⟨41781266152052137,[4, 12, 0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨8052209656720385,[9, 5, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22224118229155412,[4, 12, 0, 5, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t18096 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done))
def c18164 : Cut := ⟨18164,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18164 : AnnotatedLeaf := [⟨⟨5932520308001868,[2, 10, 1, 4, 7]⟩,.terminal⟩,⟨⟨26348121693725835,[2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39776952036200231,[2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t18164 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done))
def c18243 : Cut := ⟨18243,[(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(3537118876014220,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(10878787173485113,16318180760227669),(10763603109415485,11839963420357033),(0,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f18243 : AnnotatedLeaf := [⟨⟨33551208375746960,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21005796438560411,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17500589223620564,[0, 8, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t18243 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)
def c18433 : Cut := ⟨18433,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18433 : AnnotatedLeaf := [⟨⟨18111624524080667,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29105918363483916,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24840051150363352,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18433 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) .done .done))))
def c18491 : Cut := ⟨18491,[(58951981266903670,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18491 : AnnotatedLeaf := [⟨⟨29253872419882142,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23522067963612170,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19281653654433623,[0, 9, 6, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t18491 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)))
def cuts : List Cut := [c17402,c17808,c18095,c18096,c18164,c18243,c18433,c18491]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17402,t17402,c17402.box),(f17808,t17808,c17808.box),(f18095,t18095,c18095.box),(f18096,t18096,c18096.box),(f18164,t18164,c18164.box),(f18243,t18243,c18243.box),(f18433,t18433,c18433.box),(f18491,t18491,c18491.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17402 : FifthStrict.CornerKernel.rawCheck f17402 t17402 c17402.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17402 : StrictCut c17402 := physical c17402 f17402 t17402 check17402
theorem check17808 : FifthStrict.CornerKernel.rawCheck f17808 t17808 c17808.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17808 : StrictCut c17808 := physical c17808 f17808 t17808 check17808
theorem check18095 : FifthStrict.CornerKernel.rawCheck f18095 t18095 c18095.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18095 : StrictCut c18095 := physical c18095 f18095 t18095 check18095
theorem check18096 : FifthStrict.CornerKernel.rawCheck f18096 t18096 c18096.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18096 : StrictCut c18096 := physical c18096 f18096 t18096 check18096
theorem check18164 : FifthStrict.CornerKernel.rawCheck f18164 t18164 c18164.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18164 : StrictCut c18164 := physical c18164 f18164 t18164 check18164
theorem check18243 : FifthStrict.CornerKernel.rawCheck f18243 t18243 c18243.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18243 : StrictCut c18243 := physical c18243 f18243 t18243 check18243
theorem check18433 : FifthStrict.CornerKernel.rawCheck f18433 t18433 c18433.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18433 : StrictCut c18433 := physical c18433 f18433 t18433 check18433
theorem check18491 : FifthStrict.CornerKernel.rawCheck f18491 t18491 c18491.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18491 : StrictCut c18491 := physical c18491 f18491 t18491 check18491
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17402
  · exact area17808
  · exact area18095
  · exact area18096
  · exact area18164
  · exact area18243
  · exact area18433
  · exact area18491
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0677
