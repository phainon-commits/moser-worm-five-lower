import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0075
def c545 : Cut := ⟨545,[(0,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-15369042455015726,-13598483966856393),(10763603109415485,12683407646634146),(-2719696793371279,-507565766067820),(4305441243766194,5542249317048236)]⟩
def f545 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t545 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def c565 : Cut := ⟨565,[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2307759020639162,4305441243766194)]⟩
def f565 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t565 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c587 : Cut := ⟨587,[(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,7958517471031995),(-2719696793371279,-1359848396685640),(3767261088295419,4305441243766194),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291),(-1359848396685640,-679924198342820),(0,2152720621883097)]⟩
def f587 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t587 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)
def c589 : Cut := ⟨589,[(9432317002704587,11790396253380733),(113187804032455044,116724922908469264),(7958517471031995,8842797190035550),(-16318180760227671,-13598483966856393),(12916323731298582,13185413809033969),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f589 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t589 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,1) .done .done)))
def c595 : Cut := ⟨595,[(11790396253380733,12379916066049769),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(4423493920654471,6458161865649291),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(1076360310941548,1614540466412322)]⟩
def f595 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t595 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c598 : Cut := ⟨598,[(11790396253380733,12969435878718806),(130873398412526144,134410517288540364),(7074237752028440,7958517471031995),(-10878787173485114,-9518938776799475),(5381801554707742,6458161865649291),(-10878787173485114,-9518938776799475),(4816598360320864,6458161865649291),(-5439393586742557,-4079545190056918),(2152720621883097,2421810699618484)]⟩
def f598 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t598 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c605 : Cut := ⟨605,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(3189493211236148,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f605 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t605 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c607 : Cut := ⟨607,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4675385652132856,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13262716835629889),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f607 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t607 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def cuts : List Cut := [c545,c565,c587,c589,c595,c598,c605,c607]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f545,t545,c545.box),(f565,t565,c565.box),(f587,t587,c587.box),(f589,t589,c589.box),(f595,t595,c595.box),(f598,t598,c598.box),(f605,t605,c605.box),(f607,t607,c607.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check545 : FifthStrict.CornerKernel.rawCheck f545 t545 c545.box = true := check_of_batch batchCheckOK 0 rfl
theorem area545 : StrictCut c545 := physical c545 f545 t545 check545
theorem check565 : FifthStrict.CornerKernel.rawCheck f565 t565 c565.box = true := check_of_batch batchCheckOK 1 rfl
theorem area565 : StrictCut c565 := physical c565 f565 t565 check565
theorem check587 : FifthStrict.CornerKernel.rawCheck f587 t587 c587.box = true := check_of_batch batchCheckOK 2 rfl
theorem area587 : StrictCut c587 := physical c587 f587 t587 check587
theorem check589 : FifthStrict.CornerKernel.rawCheck f589 t589 c589.box = true := check_of_batch batchCheckOK 3 rfl
theorem area589 : StrictCut c589 := physical c589 f589 t589 check589
theorem check595 : FifthStrict.CornerKernel.rawCheck f595 t595 c595.box = true := check_of_batch batchCheckOK 4 rfl
theorem area595 : StrictCut c595 := physical c595 f595 t595 check595
theorem check598 : FifthStrict.CornerKernel.rawCheck f598 t598 c598.box = true := check_of_batch batchCheckOK 5 rfl
theorem area598 : StrictCut c598 := physical c598 f598 t598 check598
theorem check605 : FifthStrict.CornerKernel.rawCheck f605 t605 c605.box = true := check_of_batch batchCheckOK 6 rfl
theorem area605 : StrictCut c605 := physical c605 f605 t605 check605
theorem check607 : FifthStrict.CornerKernel.rawCheck f607 t607 c607.box = true := check_of_batch batchCheckOK 7 rfl
theorem area607 : StrictCut c607 := physical c607 f607 t607 check607
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area545
  · exact area565
  · exact area587
  · exact area589
  · exact area595
  · exact area598
  · exact area605
  · exact area607
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0075
