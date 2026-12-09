import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0000
def c8896 : Cut := ⟨8896,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-617712283738256)]⟩
def f8896 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t8896 : CornerProof.Search := (.branch (2,3) .done .done)
def c8958 : Cut := ⟨8958,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-78411632680192)]⟩
def f8958 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩]
def t8958 : CornerProof.Search := (.branch (2,0) .done .done)
def c9489 : Cut := ⟨9489,[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2535048127785177,4305441243766194)]⟩
def f9489 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 7, 12, 0, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t9489 : CornerProof.Search := (.branch (1,0) .done .done)
def c11340 : Cut := ⟨11340,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11340 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11340 : CornerProof.Search := (.branch (2,1) .done .done)
def c12533 : Cut := ⟨12533,[(1179039625338073,1768559438007109),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f12533 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 12, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t12533 : CornerProof.Search := (.branch (2,3) .done .done)
def c13262 : Cut := ⟨13262,[(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f13262 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t13262 : CornerProof.Search := (.branch (0,0) .done .done)
def c15496 : Cut := ⟨15496,[(66026219018932111,70742377520284405),(24759832132099540,28296951008113761),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-9687242798473938),(-19037877553598949,-17678029156913310),(-12916323731298583,-10495943735209721),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15496 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t15496 : CornerProof.Search := (.branch (1,1) .done .done)
def c15643 : Cut := ⟨15643,[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(2580882522200822,4305441243766194)]⟩
def f15643 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 7, 9, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩]
def t15643 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c8896,c8958,c9489,c11340,c12533,c13262,c15496,c15643]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8896,t8896,c8896.box),(f8958,t8958,c8958.box),(f9489,t9489,c9489.box),(f11340,t11340,c11340.box),(f12533,t12533,c12533.box),(f13262,t13262,c13262.box),(f15496,t15496,c15496.box),(f15643,t15643,c15643.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8896 : FifthStrict.CornerKernel.rawCheck f8896 t8896 c8896.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8896 : StrictCut c8896 := physical c8896 f8896 t8896 check8896
theorem check8958 : FifthStrict.CornerKernel.rawCheck f8958 t8958 c8958.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8958 : StrictCut c8958 := physical c8958 f8958 t8958 check8958
theorem check9489 : FifthStrict.CornerKernel.rawCheck f9489 t9489 c9489.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9489 : StrictCut c9489 := physical c9489 f9489 t9489 check9489
theorem check11340 : FifthStrict.CornerKernel.rawCheck f11340 t11340 c11340.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11340 : StrictCut c11340 := physical c11340 f11340 t11340 check11340
theorem check12533 : FifthStrict.CornerKernel.rawCheck f12533 t12533 c12533.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12533 : StrictCut c12533 := physical c12533 f12533 t12533 check12533
theorem check13262 : FifthStrict.CornerKernel.rawCheck f13262 t13262 c13262.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13262 : StrictCut c13262 := physical c13262 f13262 t13262 check13262
theorem check15496 : FifthStrict.CornerKernel.rawCheck f15496 t15496 c15496.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15496 : StrictCut c15496 := physical c15496 f15496 t15496 check15496
theorem check15643 : FifthStrict.CornerKernel.rawCheck f15643 t15643 c15643.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15643 : StrictCut c15643 := physical c15643 f15643 t15643 check15643
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8896
  · exact area8958
  · exact area9489
  · exact area11340
  · exact area12533
  · exact area13262
  · exact area15496
  · exact area15643
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0000
