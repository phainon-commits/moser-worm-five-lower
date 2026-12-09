import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0525
def c12038 : Cut := ⟨12038,[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12038 : AnnotatedLeaf := [⟨⟨4965650862682605,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22824505417328753,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28032006713702964,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16235431044213612,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12038 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,1) .done .done) .done) .done)
def c12113 : Cut := ⟨12113,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12113 : AnnotatedLeaf := [⟨⟨9107843609543240,[2, 10, 1, 3, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨22053971010254256,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8127524974584768,[2, 7, 10, 1, 3, 5, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨32768254443545670,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t12113 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c12372 : Cut := ⟨12372,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f12372 : AnnotatedLeaf := [⟨⟨1381560684216317,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12570977996667595,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38565156417353009,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19539898939691013,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12372 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c12523 : Cut := ⟨12523,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f12523 : AnnotatedLeaf := [⟨⟨29507418492154625,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15093958899744680,[0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23033558381714873,[0, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4422658264313755,[0, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩]
def t12523 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done .done) .done))
def c12532 : Cut := ⟨12532,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,14148475504056880),(-16318180760227671,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f12532 : AnnotatedLeaf := [⟨⟨28540853202906361,[0, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1767291971539114,[4, 7, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16364698316327690,[4, 7, 0, 2, 8, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25384750547154769,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t12532 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)
def c12670 : Cut := ⟨12670,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,0),(0,8610882487532388)]⟩
def f12670 : AnnotatedLeaf := [⟨⟨5424091873842318,[5, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨17403971770308092,[9, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨17820938947348240,[7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨31408591446429285,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩]
def t12670 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))
def c12675 : Cut := ⟨12675,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]⟩
def f12675 : AnnotatedLeaf := [⟨⟨24075196827254082,[0, 9, 7, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3256099720342701,[0, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19867265288834299,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24859032201496852,[0, 2, 3, 5, 12]⟩,.terminal⟩]
def t12675 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c12676 : Cut := ⟨12676,[(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12676 : AnnotatedLeaf := [⟨⟨33954455964131716,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨11115445857526285,[2, 10, 3, 5, 0]⟩,.terminal⟩,⟨⟨25872452077543716,[7, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨1115240138726217,[0, 9, 7, 3, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t12676 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c12038,c12113,c12372,c12523,c12532,c12670,c12675,c12676]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12038,t12038,c12038.box),(f12113,t12113,c12113.box),(f12372,t12372,c12372.box),(f12523,t12523,c12523.box),(f12532,t12532,c12532.box),(f12670,t12670,c12670.box),(f12675,t12675,c12675.box),(f12676,t12676,c12676.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12038 : FifthStrict.CornerKernel.rawCheck f12038 t12038 c12038.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12038 : StrictCut c12038 := physical c12038 f12038 t12038 check12038
theorem check12113 : FifthStrict.CornerKernel.rawCheck f12113 t12113 c12113.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12113 : StrictCut c12113 := physical c12113 f12113 t12113 check12113
theorem check12372 : FifthStrict.CornerKernel.rawCheck f12372 t12372 c12372.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12372 : StrictCut c12372 := physical c12372 f12372 t12372 check12372
theorem check12523 : FifthStrict.CornerKernel.rawCheck f12523 t12523 c12523.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12523 : StrictCut c12523 := physical c12523 f12523 t12523 check12523
theorem check12532 : FifthStrict.CornerKernel.rawCheck f12532 t12532 c12532.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12532 : StrictCut c12532 := physical c12532 f12532 t12532 check12532
theorem check12670 : FifthStrict.CornerKernel.rawCheck f12670 t12670 c12670.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12670 : StrictCut c12670 := physical c12670 f12670 t12670 check12670
theorem check12675 : FifthStrict.CornerKernel.rawCheck f12675 t12675 c12675.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12675 : StrictCut c12675 := physical c12675 f12675 t12675 check12675
theorem check12676 : FifthStrict.CornerKernel.rawCheck f12676 t12676 c12676.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12676 : StrictCut c12676 := physical c12676 f12676 t12676 check12676
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12038
  · exact area12113
  · exact area12372
  · exact area12523
  · exact area12532
  · exact area12670
  · exact area12675
  · exact area12676
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0525
