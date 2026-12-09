import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0654
def c17339 : Cut := ⟨17339,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17339 : AnnotatedLeaf := [⟨⟨32152475248882669,[0, 9, 8, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨39905118789045266,[0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17339 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c17841 : Cut := ⟨17841,[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f17841 : AnnotatedLeaf := [⟨⟨49243715746625489,[8, 0, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22813878291302446,[2, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17841 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done)
def c17842 : Cut := ⟨17842,[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17196215513946749),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f17842 : AnnotatedLeaf := [⟨⟨49243715746625489,[8, 0, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22813878291302446,[2, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17842 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,0) .done .done) .done)) .done)
def c17980 : Cut := ⟨17980,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(10878787173485113,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17980 : AnnotatedLeaf := [⟨⟨13965582604661714,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨58092011433266221,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17980 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))) .done)
def c17987 : Cut := ⟨17987,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f17987 : AnnotatedLeaf := [⟨⟨42492144149080228,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨29565449888847707,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17987 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def c18009 : Cut := ⟨18009,[(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18009 : AnnotatedLeaf := [⟨⟨5569665213967033,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨66487928823960902,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t18009 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done)
def c18515 : Cut := ⟨18515,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18515 : AnnotatedLeaf := [⟨⟨20939432136033216,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51118161901894719,[0, 9, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18515 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,3) (.branch (0,1) .done .done) .done) .done))
def c19022 : Cut := ⟨19022,[(64847179393594037,66026219018932111),(86659412462348393,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-10369444467148318,-9687242798473938),(4759469388399736,5099431487571146),(-2152720621883098,-1076360310941549)]⟩
def f19022 : AnnotatedLeaf := [⟨⟨22017856824986357,[0, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨50039737212941578,[5, 10, 1, 11, 4, 0, 2]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t19022 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))
def cuts : List Cut := [c17339,c17841,c17842,c17980,c17987,c18009,c18515,c19022]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17339,t17339,c17339.box),(f17841,t17841,c17841.box),(f17842,t17842,c17842.box),(f17980,t17980,c17980.box),(f17987,t17987,c17987.box),(f18009,t18009,c18009.box),(f18515,t18515,c18515.box),(f19022,t19022,c19022.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17339 : FifthStrict.CornerKernel.rawCheck f17339 t17339 c17339.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17339 : StrictCut c17339 := physical c17339 f17339 t17339 check17339
theorem check17841 : FifthStrict.CornerKernel.rawCheck f17841 t17841 c17841.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17841 : StrictCut c17841 := physical c17841 f17841 t17841 check17841
theorem check17842 : FifthStrict.CornerKernel.rawCheck f17842 t17842 c17842.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17842 : StrictCut c17842 := physical c17842 f17842 t17842 check17842
theorem check17980 : FifthStrict.CornerKernel.rawCheck f17980 t17980 c17980.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17980 : StrictCut c17980 := physical c17980 f17980 t17980 check17980
theorem check17987 : FifthStrict.CornerKernel.rawCheck f17987 t17987 c17987.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17987 : StrictCut c17987 := physical c17987 f17987 t17987 check17987
theorem check18009 : FifthStrict.CornerKernel.rawCheck f18009 t18009 c18009.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18009 : StrictCut c18009 := physical c18009 f18009 t18009 check18009
theorem check18515 : FifthStrict.CornerKernel.rawCheck f18515 t18515 c18515.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18515 : StrictCut c18515 := physical c18515 f18515 t18515 check18515
theorem check19022 : FifthStrict.CornerKernel.rawCheck f19022 t19022 c19022.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19022 : StrictCut c19022 := physical c19022 f19022 t19022 check19022
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17339
  · exact area17841
  · exact area17842
  · exact area17980
  · exact area17987
  · exact area18009
  · exact area18515
  · exact area19022
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0654
