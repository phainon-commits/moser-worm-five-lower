import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0326
def c15375 : Cut := ⟨15375,[(68384298269608258,70742377520284405),(343542670832881130,343984810692382908),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15375 : AnnotatedLeaf := [⟨⟨24893191583460499,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8470943821193620,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2555331473260394,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36138127160013421,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t15375 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done .done))
def c15385 : Cut := ⟨15385,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15385 : AnnotatedLeaf := [⟨⟨24893191583460499,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8470943821193620,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2555331473260394,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36138127160013421,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t15385 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c15423 : Cut := ⟨15423,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f15423 : AnnotatedLeaf := [⟨⟨4320145244347979,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21820640738539289,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12010780126364396,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33906027928676270,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t15423 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c15457 : Cut := ⟨15457,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15457 : AnnotatedLeaf := [⟨⟨23485511344716878,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨369131670763508,[0, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22546800998341320,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25656150024106228,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15457 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done .done) .done)
def c15513 : Cut := ⟨15513,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15513 : AnnotatedLeaf := [⟨⟨3803975297148872,[0, 5, 3, 4, 12]⟩,.terminal⟩,⟨⟨12794953955126362,[0, 9, 5, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38600116273456858,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16858548512195841,[0, 9, 2, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t15513 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c15543 : Cut := ⟨15543,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15543 : AnnotatedLeaf := [⟨⟨8094180250886123,[0, 2, 12, 1, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2874927369730642,[0, 5, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨52604292781370099,[0, 5, 1, 7, 10]⟩,.terminal⟩,⟨⟨8484193635941070,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t15543 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c15552 : Cut := ⟨15552,[(57772941641565597,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f15552 : AnnotatedLeaf := [⟨⟨8762762890172147,[0, 5, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19406903443814409,[0, 9, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29257341344516722,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14630586359424656,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t15552 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done .done))
def c15558 : Cut := ⟨15558,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15558 : AnnotatedLeaf := [⟨⟨1525181124995129,[5, 1, 3, 7, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨34003292960436621,[0, 9, 5, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4764325552584662,[0, 8, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31764794399911523,[0, 8, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩]
def t15558 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c15375,c15385,c15423,c15457,c15513,c15543,c15552,c15558]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15375,t15375,c15375.box),(f15385,t15385,c15385.box),(f15423,t15423,c15423.box),(f15457,t15457,c15457.box),(f15513,t15513,c15513.box),(f15543,t15543,c15543.box),(f15552,t15552,c15552.box),(f15558,t15558,c15558.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15375 : FifthStrict.CornerKernel.rawCheck f15375 t15375 c15375.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15375 : StrictCut c15375 := physical c15375 f15375 t15375 check15375
theorem check15385 : FifthStrict.CornerKernel.rawCheck f15385 t15385 c15385.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15385 : StrictCut c15385 := physical c15385 f15385 t15385 check15385
theorem check15423 : FifthStrict.CornerKernel.rawCheck f15423 t15423 c15423.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15423 : StrictCut c15423 := physical c15423 f15423 t15423 check15423
theorem check15457 : FifthStrict.CornerKernel.rawCheck f15457 t15457 c15457.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15457 : StrictCut c15457 := physical c15457 f15457 t15457 check15457
theorem check15513 : FifthStrict.CornerKernel.rawCheck f15513 t15513 c15513.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15513 : StrictCut c15513 := physical c15513 f15513 t15513 check15513
theorem check15543 : FifthStrict.CornerKernel.rawCheck f15543 t15543 c15543.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15543 : StrictCut c15543 := physical c15543 f15543 t15543 check15543
theorem check15552 : FifthStrict.CornerKernel.rawCheck f15552 t15552 c15552.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15552 : StrictCut c15552 := physical c15552 f15552 t15552 check15552
theorem check15558 : FifthStrict.CornerKernel.rawCheck f15558 t15558 c15558.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15558 : StrictCut c15558 := physical c15558 f15558 t15558 check15558
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15375
  · exact area15385
  · exact area15423
  · exact area15457
  · exact area15513
  · exact area15543
  · exact area15552
  · exact area15558
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0326
