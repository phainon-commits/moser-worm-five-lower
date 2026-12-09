import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0650
def c10839 : Cut := ⟨10839,[(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10839 : AnnotatedLeaf := [⟨⟨55950866791807723,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16106727246120212,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t10839 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done))) .done)
def c11001 : Cut := ⟨11001,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11001 : AnnotatedLeaf := [⟨⟨64962486563770160,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨7095107474157775,[0, 6, 2, 1, 8, 5]⟩,.terminal⟩]
def t11001 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done .done)) .done) .done)
def c11073 : Cut := ⟨11073,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11073 : AnnotatedLeaf := [⟨⟨37240057504625426,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34817536533302509,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11073 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)
def c11098 : Cut := ⟨11098,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17216981791972540,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11098 : AnnotatedLeaf := [⟨⟨25531543564925013,[8, 5, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46526050473002922,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t11098 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done)
def c11105 : Cut := ⟨11105,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16577696905731208,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11105 : AnnotatedLeaf := [⟨⟨25531543564925013,[8, 5, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46526050473002922,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t11105 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done))) .done)
def c11227 : Cut := ⟨11227,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11227 : AnnotatedLeaf := [⟨⟨54336785836672580,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17720808201255355,[2, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t11227 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done .done)) .done) .done)
def c11367 : Cut := ⟨11367,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f11367 : AnnotatedLeaf := [⟨⟨17528265626242399,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54529328411685536,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t11367 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))))
def c11369 : Cut := ⟨11369,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f11369 : AnnotatedLeaf := [⟨⟨17528265626242399,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54529328411685536,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t11369 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) .done .done))))
def cuts : List Cut := [c10839,c11001,c11073,c11098,c11105,c11227,c11367,c11369]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10839,t10839,c10839.box),(f11001,t11001,c11001.box),(f11073,t11073,c11073.box),(f11098,t11098,c11098.box),(f11105,t11105,c11105.box),(f11227,t11227,c11227.box),(f11367,t11367,c11367.box),(f11369,t11369,c11369.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10839 : FifthStrict.CornerKernel.rawCheck f10839 t10839 c10839.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10839 : StrictCut c10839 := physical c10839 f10839 t10839 check10839
theorem check11001 : FifthStrict.CornerKernel.rawCheck f11001 t11001 c11001.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11001 : StrictCut c11001 := physical c11001 f11001 t11001 check11001
theorem check11073 : FifthStrict.CornerKernel.rawCheck f11073 t11073 c11073.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11073 : StrictCut c11073 := physical c11073 f11073 t11073 check11073
theorem check11098 : FifthStrict.CornerKernel.rawCheck f11098 t11098 c11098.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11098 : StrictCut c11098 := physical c11098 f11098 t11098 check11098
theorem check11105 : FifthStrict.CornerKernel.rawCheck f11105 t11105 c11105.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11105 : StrictCut c11105 := physical c11105 f11105 t11105 check11105
theorem check11227 : FifthStrict.CornerKernel.rawCheck f11227 t11227 c11227.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11227 : StrictCut c11227 := physical c11227 f11227 t11227 check11227
theorem check11367 : FifthStrict.CornerKernel.rawCheck f11367 t11367 c11367.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11367 : StrictCut c11367 := physical c11367 f11367 t11367 check11367
theorem check11369 : FifthStrict.CornerKernel.rawCheck f11369 t11369 c11369.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11369 : StrictCut c11369 := physical c11369 f11369 t11369 check11369
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10839
  · exact area11001
  · exact area11073
  · exact area11098
  · exact area11105
  · exact area11227
  · exact area11367
  · exact area11369
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0650
