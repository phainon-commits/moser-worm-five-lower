import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0036
def c321 : Cut := ⟨321,[(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-6529709291921431,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5971882633436215),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f321 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 5, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩]
def t321 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c387 : Cut := ⟨387,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(16318180760227669,18765887878279475),(-8610882487532389,-7534522176590841),(2832431980107527,5439393586742556),(-12916323731298583,-11839963420357035),(0,2719696793371278),(-3702778909118700,-354769799638215)]⟩
def f387 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 5, 2, 3, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t387 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) .done)
def c397 : Cut := ⟨397,[(66026219018932111,67205258644270184),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(2761329149190601,4079545190056917),(-9687242798473938,-9418152720738551),(1359848396685639,2719696793371278),(-2152720621883098,-820160255915636)]⟩
def f397 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 2, 1, 3, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t397 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c424 : Cut := ⟨424,[(16506554754733027,17685594380071100),(0,14148475504056880),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(-3609226534779258,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f424 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 1, 9, 4, 8, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t424 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done .done) .done)
def c449 : Cut := ⟨449,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-8610882487532389,-5219514161991461),(10878787173485113,16318180760227669),(-12378143575827809,-11839963420357035),(-10878787173485114,-5439393586742557),(-16171962931557788,-12916323731298583)]⟩
def f449 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 5, 3, 4, 10, 0]⟩,(.cut 0 2 true (.side 5 true) .terminal .terminal)⟩]
def t449 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c458 : Cut := ⟨458,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-11307753236552303,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f458 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 1, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t458 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c459 : Cut := ⟨459,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-10304955802788134,-8610882487532389),(0,5439393586742556),(-12378143575827809,-11839963420357035),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f459 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 1, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t459 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c463 : Cut := ⟨463,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9967525942579205),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f463 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t463 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def cuts : List Cut := [c321,c387,c397,c424,c449,c458,c459,c463]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f321,t321,c321.box),(f387,t387,c387.box),(f397,t397,c397.box),(f424,t424,c424.box),(f449,t449,c449.box),(f458,t458,c458.box),(f459,t459,c459.box),(f463,t463,c463.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check321 : FifthStrict.CornerKernel.rawCheck f321 t321 c321.box = true := check_of_batch batchCheckOK 0 rfl
theorem area321 : StrictCut c321 := physical c321 f321 t321 check321
theorem check387 : FifthStrict.CornerKernel.rawCheck f387 t387 c387.box = true := check_of_batch batchCheckOK 1 rfl
theorem area387 : StrictCut c387 := physical c387 f387 t387 check387
theorem check397 : FifthStrict.CornerKernel.rawCheck f397 t397 c397.box = true := check_of_batch batchCheckOK 2 rfl
theorem area397 : StrictCut c397 := physical c397 f397 t397 check397
theorem check424 : FifthStrict.CornerKernel.rawCheck f424 t424 c424.box = true := check_of_batch batchCheckOK 3 rfl
theorem area424 : StrictCut c424 := physical c424 f424 t424 check424
theorem check449 : FifthStrict.CornerKernel.rawCheck f449 t449 c449.box = true := check_of_batch batchCheckOK 4 rfl
theorem area449 : StrictCut c449 := physical c449 f449 t449 check449
theorem check458 : FifthStrict.CornerKernel.rawCheck f458 t458 c458.box = true := check_of_batch batchCheckOK 5 rfl
theorem area458 : StrictCut c458 := physical c458 f458 t458 check458
theorem check459 : FifthStrict.CornerKernel.rawCheck f459 t459 c459.box = true := check_of_batch batchCheckOK 6 rfl
theorem area459 : StrictCut c459 := physical c459 f459 t459 check459
theorem check463 : FifthStrict.CornerKernel.rawCheck f463 t463 c463.box = true := check_of_batch batchCheckOK 7 rfl
theorem area463 : StrictCut c463 := physical c463 f463 t463 check463
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area321
  · exact area387
  · exact area397
  · exact area424
  · exact area449
  · exact area458
  · exact area459
  · exact area463
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0036
