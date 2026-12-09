import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0234
def c10103 : Cut := ⟨10103,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10103 : AnnotatedLeaf := [⟨⟨27025962652981823,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45031631384946112,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t10103 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c10123 : Cut := ⟨10123,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10123 : AnnotatedLeaf := [⟨⟨36221289946294631,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨35836304091633304,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t10123 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c10292 : Cut := ⟨10292,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-91736522969686)]⟩
def f10292 : AnnotatedLeaf := [⟨⟨21312114588858132,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50745479449069803,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t10292 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c10618 : Cut := ⟨10618,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-10480276973113996,-8610882487532389),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f10618 : AnnotatedLeaf := [⟨⟨1941159741960522,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨70116434295967413,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t10618 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done .done))
def c10759 : Cut := ⟨10759,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10759 : AnnotatedLeaf := [⟨⟨32519932805563894,[9, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39537661232364041,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t10759 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done .done))
def c10959 : Cut := ⟨10959,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f10959 : AnnotatedLeaf := [⟨⟨44251736768463682,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨27805857269464253,[0, 9, 6, 2, 1, 11, 3, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t10959 : CornerProof.Search := (.branch (1,3) (.branch (2,1) .done .done) .done)
def c11097 : Cut := ⟨11097,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-9539890783273897),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11097 : AnnotatedLeaf := [⟨⟨25531543564925013,[8, 5, 10, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨46526050473002922,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t11097 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c11186 : Cut := ⟨11186,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11186 : AnnotatedLeaf := [⟨⟨41187256493296717,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30870337544631218,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t11186 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c10103,c10123,c10292,c10618,c10759,c10959,c11097,c11186]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10103,t10103,c10103.box),(f10123,t10123,c10123.box),(f10292,t10292,c10292.box),(f10618,t10618,c10618.box),(f10759,t10759,c10759.box),(f10959,t10959,c10959.box),(f11097,t11097,c11097.box),(f11186,t11186,c11186.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10103 : FifthStrict.CornerKernel.rawCheck f10103 t10103 c10103.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10103 : StrictCut c10103 := physical c10103 f10103 t10103 check10103
theorem check10123 : FifthStrict.CornerKernel.rawCheck f10123 t10123 c10123.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10123 : StrictCut c10123 := physical c10123 f10123 t10123 check10123
theorem check10292 : FifthStrict.CornerKernel.rawCheck f10292 t10292 c10292.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10292 : StrictCut c10292 := physical c10292 f10292 t10292 check10292
theorem check10618 : FifthStrict.CornerKernel.rawCheck f10618 t10618 c10618.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10618 : StrictCut c10618 := physical c10618 f10618 t10618 check10618
theorem check10759 : FifthStrict.CornerKernel.rawCheck f10759 t10759 c10759.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10759 : StrictCut c10759 := physical c10759 f10759 t10759 check10759
theorem check10959 : FifthStrict.CornerKernel.rawCheck f10959 t10959 c10959.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10959 : StrictCut c10959 := physical c10959 f10959 t10959 check10959
theorem check11097 : FifthStrict.CornerKernel.rawCheck f11097 t11097 c11097.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11097 : StrictCut c11097 := physical c11097 f11097 t11097 check11097
theorem check11186 : FifthStrict.CornerKernel.rawCheck f11186 t11186 c11186.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11186 : StrictCut c11186 := physical c11186 f11186 t11186 check11186
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10103
  · exact area10123
  · exact area10292
  · exact area10618
  · exact area10759
  · exact area10959
  · exact area11097
  · exact area11186
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0234
