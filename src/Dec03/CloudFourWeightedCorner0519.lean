import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0519
def c9009 : Cut := ⟨9009,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9009 : AnnotatedLeaf := [⟨⟨13494512496764629,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6779787766103444,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11735969972699090,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40047323802360771,[6, 2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t9009 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done))
def c9276 : Cut := ⟨9276,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f9276 : AnnotatedLeaf := [⟨⟨29854550072217051,[2, 10, 1, 8, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨9254407602894881,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨17796062630452775,[2, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15152573732363227,[0, 9, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9276 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c9640 : Cut := ⟨9640,[(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9640 : AnnotatedLeaf := [⟨⟨27433555280735858,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12577553383667766,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨14544667334252028,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17501818039272282,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t9640 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)
def c9642 : Cut := ⟨9642,[(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f9642 : AnnotatedLeaf := [⟨⟨5098194321731910,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨5117969159321332,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24508941029381926,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨37332489527492766,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 8 true) .terminal .terminal))⟩]
def t9642 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c9790 : Cut := ⟨9790,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f9790 : AnnotatedLeaf := [⟨⟨7496295839126501,[0, 6, 2, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨49113326089061978,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12875434289273790,[2, 7, 1, 3, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨2572537820465666,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩]
def t9790 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)
def c9861 : Cut := ⟨9861,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9861 : AnnotatedLeaf := [⟨⟨10672870060500371,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11650467512477595,[6, 2, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨16892288399740190,[0, 6, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨32841968065209777,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9861 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def c9895 : Cut := ⟨9895,[(0,2358079250676146),(125567720098504814,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9895 : AnnotatedLeaf := [⟨⟨3513942684998735,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3509227812510360,[0, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37909866454194515,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27124557086224324,[0, 2, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t9895 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)
def c10124 : Cut := ⟨10124,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10124 : AnnotatedLeaf := [⟨⟨28459204483412462,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11350946864261645,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28626790343075946,[8, 3, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3620652347177881,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10124 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def cuts : List Cut := [c9009,c9276,c9640,c9642,c9790,c9861,c9895,c10124]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9009,t9009,c9009.box),(f9276,t9276,c9276.box),(f9640,t9640,c9640.box),(f9642,t9642,c9642.box),(f9790,t9790,c9790.box),(f9861,t9861,c9861.box),(f9895,t9895,c9895.box),(f10124,t10124,c10124.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9009 : FifthStrict.CornerKernel.rawCheck f9009 t9009 c9009.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9009 : StrictCut c9009 := physical c9009 f9009 t9009 check9009
theorem check9276 : FifthStrict.CornerKernel.rawCheck f9276 t9276 c9276.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9276 : StrictCut c9276 := physical c9276 f9276 t9276 check9276
theorem check9640 : FifthStrict.CornerKernel.rawCheck f9640 t9640 c9640.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9640 : StrictCut c9640 := physical c9640 f9640 t9640 check9640
theorem check9642 : FifthStrict.CornerKernel.rawCheck f9642 t9642 c9642.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9642 : StrictCut c9642 := physical c9642 f9642 t9642 check9642
theorem check9790 : FifthStrict.CornerKernel.rawCheck f9790 t9790 c9790.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9790 : StrictCut c9790 := physical c9790 f9790 t9790 check9790
theorem check9861 : FifthStrict.CornerKernel.rawCheck f9861 t9861 c9861.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9861 : StrictCut c9861 := physical c9861 f9861 t9861 check9861
theorem check9895 : FifthStrict.CornerKernel.rawCheck f9895 t9895 c9895.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9895 : StrictCut c9895 := physical c9895 f9895 t9895 check9895
theorem check10124 : FifthStrict.CornerKernel.rawCheck f10124 t10124 c10124.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10124 : StrictCut c10124 := physical c10124 f10124 t10124 check10124
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9009
  · exact area9276
  · exact area9640
  · exact area9642
  · exact area9790
  · exact area9861
  · exact area9895
  · exact area10124
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0519
