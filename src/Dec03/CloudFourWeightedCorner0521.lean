import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0521
def c10766 : Cut := ⟨10766,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10766 : AnnotatedLeaf := [⟨⟨12536297444183400,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨1447513195770307,[2, 7, 10, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21475764569201905,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36598018828772322,[5, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10766 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) (.branch (2,1) .done .done))
def c10784 : Cut := ⟨10784,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10784 : AnnotatedLeaf := [⟨⟨24132603599214625,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4831649894678695,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33306833726029820,[2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9786506818004795,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t10784 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def c10828 : Cut := ⟨10828,[(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10828 : AnnotatedLeaf := [⟨⟨3369520895374191,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20997104872573352,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15166350135536963,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32524618134443428,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10828 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def c11035 : Cut := ⟨11035,[(4716158501352293,7074237752028440),(431528502873734856,433297062311741966),(0,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f11035 : AnnotatedLeaf := [⟨⟨24070187887719724,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21430871916958506,[0, 2, 6, 10, 1, 8, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11692587626150961,[8, 9, 6, 1, 11]⟩,.terminal⟩,⟨⟨14863946607098743,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t11035 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c11040 : Cut := ⟨11040,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-10878787173485114,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11040 : AnnotatedLeaf := [⟨⟨10934723033778559,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10014474419456271,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21556534524295536,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29551862060397569,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11040 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)
def c11043 : Cut := ⟨11043,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11043 : AnnotatedLeaf := [⟨⟨16639778702335336,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨18740298209023973,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15697820792254083,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20979696334314541,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11043 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c11108 : Cut := ⟨11108,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11108 : AnnotatedLeaf := [⟨⟨16132822959725818,[8, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9304868373773269,[0, 9, 2, 1, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24019147236058097,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22600755468370750,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t11108 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def c11188 : Cut := ⟨11188,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,0),(-8444828644375745,-4305441243766195)]⟩
def f11188 : AnnotatedLeaf := [⟨⟨14664217440002008,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22810373914331599,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30648652356573533,[2, 1, 11, 6, 4, 7, 0, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3934350327020794,[2, 5, 1, 11, 4, 7, 0, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t11188 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)
def cuts : List Cut := [c10766,c10784,c10828,c11035,c11040,c11043,c11108,c11188]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10766,t10766,c10766.box),(f10784,t10784,c10784.box),(f10828,t10828,c10828.box),(f11035,t11035,c11035.box),(f11040,t11040,c11040.box),(f11043,t11043,c11043.box),(f11108,t11108,c11108.box),(f11188,t11188,c11188.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10766 : FifthStrict.CornerKernel.rawCheck f10766 t10766 c10766.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10766 : StrictCut c10766 := physical c10766 f10766 t10766 check10766
theorem check10784 : FifthStrict.CornerKernel.rawCheck f10784 t10784 c10784.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10784 : StrictCut c10784 := physical c10784 f10784 t10784 check10784
theorem check10828 : FifthStrict.CornerKernel.rawCheck f10828 t10828 c10828.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10828 : StrictCut c10828 := physical c10828 f10828 t10828 check10828
theorem check11035 : FifthStrict.CornerKernel.rawCheck f11035 t11035 c11035.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11035 : StrictCut c11035 := physical c11035 f11035 t11035 check11035
theorem check11040 : FifthStrict.CornerKernel.rawCheck f11040 t11040 c11040.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11040 : StrictCut c11040 := physical c11040 f11040 t11040 check11040
theorem check11043 : FifthStrict.CornerKernel.rawCheck f11043 t11043 c11043.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11043 : StrictCut c11043 := physical c11043 f11043 t11043 check11043
theorem check11108 : FifthStrict.CornerKernel.rawCheck f11108 t11108 c11108.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11108 : StrictCut c11108 := physical c11108 f11108 t11108 check11108
theorem check11188 : FifthStrict.CornerKernel.rawCheck f11188 t11188 c11188.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11188 : StrictCut c11188 := physical c11188 f11188 t11188 check11188
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10766
  · exact area10784
  · exact area10828
  · exact area11035
  · exact area11040
  · exact area11043
  · exact area11108
  · exact area11188
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0521
