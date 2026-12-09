import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0037
def c492 : Cut := ⟨492,[(66026219018932111,75458536021636699),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12100468916626713,-8610882487532389),(-10878787173485114,-9518938776799475),(-13992684042240132,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f492 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t492 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c527 : Cut := ⟨527,[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2288898665975675,4305441243766194),(-5439393586742557,-2719696793371279),(-3263555447540212,0)]⟩
def f527 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t527 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c546 : Cut := ⟨546,[(0,2358079250676146),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-4079545190056918,-2719696793371279),(701696130165401,2152720621883097)]⟩
def f546 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 7]⟩,.terminal⟩]
def t546 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c554 : Cut := ⟨554,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(440866374722552,2152720621883097)]⟩
def f554 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t554 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c561 : Cut := ⟨561,[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11751114245180448),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f561 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 1, 11, 4, 7]⟩,.terminal⟩]
def t561 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done .done) .done)
def c564 : Cut := ⟨564,[(1179039625338073,2358079250676146),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3898053547809604)]⟩
def f564 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 4, 7, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t564 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c608 : Cut := ⟨608,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11822730846742864),(-5439393586742557,0),(4537894718676907,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f608 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t608 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c632 : Cut := ⟨632,[(2358079250676146,3537118876014219),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,9358525421960135),(0,679924198342819),(10061580558349091,10763603109415485),(-1359848396685640,0),(1525467192118278,2152720621883097)]⟩
def f632 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩]
def t632 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
def cuts : List Cut := [c492,c527,c546,c554,c561,c564,c608,c632]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f492,t492,c492.box),(f527,t527,c527.box),(f546,t546,c546.box),(f554,t554,c554.box),(f561,t561,c561.box),(f564,t564,c564.box),(f608,t608,c608.box),(f632,t632,c632.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check492 : FifthStrict.CornerKernel.rawCheck f492 t492 c492.box = true := check_of_batch batchCheckOK 0 rfl
theorem area492 : StrictCut c492 := physical c492 f492 t492 check492
theorem check527 : FifthStrict.CornerKernel.rawCheck f527 t527 c527.box = true := check_of_batch batchCheckOK 1 rfl
theorem area527 : StrictCut c527 := physical c527 f527 t527 check527
theorem check546 : FifthStrict.CornerKernel.rawCheck f546 t546 c546.box = true := check_of_batch batchCheckOK 2 rfl
theorem area546 : StrictCut c546 := physical c546 f546 t546 check546
theorem check554 : FifthStrict.CornerKernel.rawCheck f554 t554 c554.box = true := check_of_batch batchCheckOK 3 rfl
theorem area554 : StrictCut c554 := physical c554 f554 t554 check554
theorem check561 : FifthStrict.CornerKernel.rawCheck f561 t561 c561.box = true := check_of_batch batchCheckOK 4 rfl
theorem area561 : StrictCut c561 := physical c561 f561 t561 check561
theorem check564 : FifthStrict.CornerKernel.rawCheck f564 t564 c564.box = true := check_of_batch batchCheckOK 5 rfl
theorem area564 : StrictCut c564 := physical c564 f564 t564 check564
theorem check608 : FifthStrict.CornerKernel.rawCheck f608 t608 c608.box = true := check_of_batch batchCheckOK 6 rfl
theorem area608 : StrictCut c608 := physical c608 f608 t608 check608
theorem check632 : FifthStrict.CornerKernel.rawCheck f632 t632 c632.box = true := check_of_batch batchCheckOK 7 rfl
theorem area632 : StrictCut c632 := physical c632 f632 t632 check632
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area492
  · exact area527
  · exact area546
  · exact area554
  · exact area561
  · exact area564
  · exact area608
  · exact area632
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0037
