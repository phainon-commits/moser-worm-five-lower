import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0097
def c10345 : Cut := ⟨10345,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-256759942531587)]⟩
def f10345 : AnnotatedLeaf := [⟨⟨13885905208284651,[0, 9, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12325892236490303,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5444022278353176,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40401774314799804,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10345 : CornerProof.Search := (.branch (1,0) .done .done)
def c10372 : Cut := ⟨10372,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-859918754002003)]⟩
def f10372 : AnnotatedLeaf := [⟨⟨22765110936636675,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨15542439615523179,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9514363371779644,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24235680113988435,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10372 : CornerProof.Search := (.branch (0,1) .done .done)
def c10584 : Cut := ⟨10584,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12253222369075836,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10584 : AnnotatedLeaf := [⟨⟨249659675445465,[4, 0, 8, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨8882042491714109,[4, 9, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33749140315884409,[4, 0, 8, 5, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨29176751554883951,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩]
def t10584 : CornerProof.Search := (.branch (0,0) .done .done)
def c10586 : Cut := ⟨10586,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10586 : AnnotatedLeaf := [⟨⟨6694458820568393,[4, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14776748631689536,[4, 9, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31189835007872680,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19396551577797326,[4, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10586 : CornerProof.Search := (.branch (0,0) .done .done)
def c10599 : Cut := ⟨10599,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-5919981710178518,-5381801554707744),(-19037877553598949,-16318180760227671),(-11021727102202211,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10599 : AnnotatedLeaf := [⟨⟨17991483203763089,[4, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1961836454358760,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27306507393459957,[4, 0, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24797766986346128,[4, 9, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t10599 : CornerProof.Search := (.branch (2,1) .done .done)
def c10634 : Cut := ⟨10634,[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f10634 : AnnotatedLeaf := [⟨⟨22149633879465475,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7559618107211993,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14295079572285412,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28053262478965054,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10634 : CornerProof.Search := (.branch (1,3) .done .done)
def c10678 : Cut := ⟨10678,[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,14958332363542030),(9687242798473936,10225422953944710),(0,5439393586742556),(0,4305441243766194)]⟩
def f10678 : AnnotatedLeaf := [⟨⟨13525101305721700,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨30246853663783306,[0, 9, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8117661010536916,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20167978057886013,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t10678 : CornerProof.Search := (.branch (1,0) .done .done)
def c10761 : Cut := ⟨10761,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12745720171654385),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10761 : AnnotatedLeaf := [⟨⟨12536297444183400,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨1447513195770307,[2, 7, 10, 1, 4, 6, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21475764569201905,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36598018828772322,[5, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10761 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c10345,c10372,c10584,c10586,c10599,c10634,c10678,c10761]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10345,t10345,c10345.box),(f10372,t10372,c10372.box),(f10584,t10584,c10584.box),(f10586,t10586,c10586.box),(f10599,t10599,c10599.box),(f10634,t10634,c10634.box),(f10678,t10678,c10678.box),(f10761,t10761,c10761.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10345 : FifthStrict.CornerKernel.rawCheck f10345 t10345 c10345.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10345 : StrictCut c10345 := physical c10345 f10345 t10345 check10345
theorem check10372 : FifthStrict.CornerKernel.rawCheck f10372 t10372 c10372.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10372 : StrictCut c10372 := physical c10372 f10372 t10372 check10372
theorem check10584 : FifthStrict.CornerKernel.rawCheck f10584 t10584 c10584.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10584 : StrictCut c10584 := physical c10584 f10584 t10584 check10584
theorem check10586 : FifthStrict.CornerKernel.rawCheck f10586 t10586 c10586.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10586 : StrictCut c10586 := physical c10586 f10586 t10586 check10586
theorem check10599 : FifthStrict.CornerKernel.rawCheck f10599 t10599 c10599.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10599 : StrictCut c10599 := physical c10599 f10599 t10599 check10599
theorem check10634 : FifthStrict.CornerKernel.rawCheck f10634 t10634 c10634.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10634 : StrictCut c10634 := physical c10634 f10634 t10634 check10634
theorem check10678 : FifthStrict.CornerKernel.rawCheck f10678 t10678 c10678.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10678 : StrictCut c10678 := physical c10678 f10678 t10678 check10678
theorem check10761 : FifthStrict.CornerKernel.rawCheck f10761 t10761 c10761.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10761 : StrictCut c10761 := physical c10761 f10761 t10761 check10761
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10345
  · exact area10372
  · exact area10584
  · exact area10586
  · exact area10599
  · exact area10634
  · exact area10678
  · exact area10761
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0097
