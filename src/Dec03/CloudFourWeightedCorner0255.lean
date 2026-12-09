import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0255
def c34911 : Cut := ⟨34911,[(66026219018932111,75458536021636699),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-13749909758135366,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-9149062643003164,-8610882487532389)]⟩
def f34911 : AnnotatedLeaf := [⟨⟨44308782820108470,[0, 11, 6, 2, 12, 1, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨27748811217819465,[0, 11, 6, 2, 12, 1, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def t34911 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c2427 : Cut := ⟨2427,[(68384298269608258,70742377520284405),(33602629322135091,35371188760142201),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f2427 : AnnotatedLeaf := [⟨⟨27968153525264601,[4, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18461301581202658,[4, 9, 5, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25628138931460676,[4, 0, 5, 1, 11, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t2427 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done .done))
def c2476 : Cut := ⟨2476,[(3537118876014219,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,14148475504056880),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-1359848396685640),(1076360310941548,4305441243766194)]⟩
def f2476 : AnnotatedLeaf := [⟨⟨25265227488387304,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨42264137348297595,[4, 7, 0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4528229201243035,[4, 7, 9, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩]
def t2476 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c2648 : Cut := ⟨2648,[(64847179393594037,66026219018932111),(314803579965265592,316572139403272702),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2648 : AnnotatedLeaf := [⟨⟨15832144954399399,[0, 9, 6, 7, 8, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7579468468739436,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48645980614789100,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t2648 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c2657 : Cut := ⟨2657,[(62489100142917890,63668139768255964),(311266461089251372,318340698841279812),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12690703478030486,-9687242798473938),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]⟩
def f2657 : AnnotatedLeaf := [⟨⟨16326135918609457,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33752206582683505,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21979251536634973,[0, 2, 10, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t2657 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done .done))
def c2927 : Cut := ⟨2927,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2927 : AnnotatedLeaf := [⟨⟨7974671217964744,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨51739184223272702,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12343738596690488,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2927 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c2934 : Cut := ⟨2934,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2934 : AnnotatedLeaf := [⟨⟨35005129472181000,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2636100977088027,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34416363588658908,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t2934 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c3109 : Cut := ⟨3109,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3109 : AnnotatedLeaf := [⟨⟨21462313815771392,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10778167606495213,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 8 .terminal)⟩,⟨⟨39817112615661330,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3109 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def cuts : List Cut := [c34911,c2427,c2476,c2648,c2657,c2927,c2934,c3109]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34911,t34911,c34911.box),(f2427,t2427,c2427.box),(f2476,t2476,c2476.box),(f2648,t2648,c2648.box),(f2657,t2657,c2657.box),(f2927,t2927,c2927.box),(f2934,t2934,c2934.box),(f3109,t3109,c3109.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34911 : FifthStrict.CornerKernel.rawCheck f34911 t34911 c34911.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34911 : StrictCut c34911 := physical c34911 f34911 t34911 check34911
theorem check2427 : FifthStrict.CornerKernel.rawCheck f2427 t2427 c2427.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2427 : StrictCut c2427 := physical c2427 f2427 t2427 check2427
theorem check2476 : FifthStrict.CornerKernel.rawCheck f2476 t2476 c2476.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2476 : StrictCut c2476 := physical c2476 f2476 t2476 check2476
theorem check2648 : FifthStrict.CornerKernel.rawCheck f2648 t2648 c2648.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2648 : StrictCut c2648 := physical c2648 f2648 t2648 check2648
theorem check2657 : FifthStrict.CornerKernel.rawCheck f2657 t2657 c2657.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2657 : StrictCut c2657 := physical c2657 f2657 t2657 check2657
theorem check2927 : FifthStrict.CornerKernel.rawCheck f2927 t2927 c2927.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2927 : StrictCut c2927 := physical c2927 f2927 t2927 check2927
theorem check2934 : FifthStrict.CornerKernel.rawCheck f2934 t2934 c2934.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2934 : StrictCut c2934 := physical c2934 f2934 t2934 check2934
theorem check3109 : FifthStrict.CornerKernel.rawCheck f3109 t3109 c3109.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3109 : StrictCut c3109 := physical c3109 f3109 t3109 check3109
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34911
  · exact area2427
  · exact area2476
  · exact area2648
  · exact area2657
  · exact area2927
  · exact area2934
  · exact area3109
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0255
