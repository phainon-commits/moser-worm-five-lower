import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0124
def c28542 : Cut := ⟨28542,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f28542 : AnnotatedLeaf := [⟨⟨6805137483570799,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16014978329244351,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34458983349689333,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14778494875423451,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28542 : CornerProof.Search := (.branch (1,0) .done .done)
def c28543 : Cut := ⟨28543,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28543 : AnnotatedLeaf := [⟨⟨16511912878514916,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21073253629643631,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34076101827022797,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨396325702746590,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t28543 : CornerProof.Search := (.branch (0,0) .done .done)
def c28565 : Cut := ⟨28565,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f28565 : AnnotatedLeaf := [⟨⟨10939316910631942,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43626626143803737,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10347956882258250,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨7143694101234005,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t28565 : CornerProof.Search := (.branch (2,0) .done .done)
def c28566 : Cut := ⟨28566,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10878787173485114,-10538825074313705),(-9149062643003164,-8879972565267777),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1883630544147711)]⟩
def f28566 : AnnotatedLeaf := [⟨⟨11505521284169700,[2, 1, 11, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨3039185753816643,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20694439847126369,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36818447152815222,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t28566 : CornerProof.Search := (.branch (2,0) .done .done)
def c28586 : Cut := ⟨28586,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f28586 : AnnotatedLeaf := [⟨⟨12866198582522156,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨446198275947190,[0, 6, 2, 10, 1, 11, 3, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25690905033344479,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33054292146114109,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28586 : CornerProof.Search := (.branch (1,0) .done .done)
def c28599 : Cut := ⟨28599,[(66026219018932111,70742377520284405),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8745427526400083,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f28599 : AnnotatedLeaf := [⟨⟨26727429698207350,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22835706482091573,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3899114956169781,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18595342901459229,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t28599 : CornerProof.Search := (.branch (0,3) .done .done)
def c28618 : Cut := ⟨28618,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(0,7074237752028440),(-5439393586742557,-4079545190056918),(-8459052813438832,-4305441243766195),(-8159090380113836,-7479166181771017),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28618 : AnnotatedLeaf := [⟨⟨33174099026125939,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6918858994654239,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21787458720887982,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10177177296259774,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t28618 : CornerProof.Search := (.branch (1,3) .done .done)
def c28699 : Cut := ⟨28699,[(69563337894946331,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(1359848396685639,2039772595028458),(-4305441243766195,0)]⟩
def f28699 : AnnotatedLeaf := [⟨⟨305441332487670,[0, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27990110050628710,[4, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12165455715134480,[0, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31596586939677074,[2, 7, 10, 1, 8, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28699 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c28542,c28543,c28565,c28566,c28586,c28599,c28618,c28699]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28542,t28542,c28542.box),(f28543,t28543,c28543.box),(f28565,t28565,c28565.box),(f28566,t28566,c28566.box),(f28586,t28586,c28586.box),(f28599,t28599,c28599.box),(f28618,t28618,c28618.box),(f28699,t28699,c28699.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28542 : FifthStrict.CornerKernel.rawCheck f28542 t28542 c28542.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28542 : StrictCut c28542 := physical c28542 f28542 t28542 check28542
theorem check28543 : FifthStrict.CornerKernel.rawCheck f28543 t28543 c28543.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28543 : StrictCut c28543 := physical c28543 f28543 t28543 check28543
theorem check28565 : FifthStrict.CornerKernel.rawCheck f28565 t28565 c28565.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28565 : StrictCut c28565 := physical c28565 f28565 t28565 check28565
theorem check28566 : FifthStrict.CornerKernel.rawCheck f28566 t28566 c28566.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28566 : StrictCut c28566 := physical c28566 f28566 t28566 check28566
theorem check28586 : FifthStrict.CornerKernel.rawCheck f28586 t28586 c28586.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28586 : StrictCut c28586 := physical c28586 f28586 t28586 check28586
theorem check28599 : FifthStrict.CornerKernel.rawCheck f28599 t28599 c28599.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28599 : StrictCut c28599 := physical c28599 f28599 t28599 check28599
theorem check28618 : FifthStrict.CornerKernel.rawCheck f28618 t28618 c28618.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28618 : StrictCut c28618 := physical c28618 f28618 t28618 check28618
theorem check28699 : FifthStrict.CornerKernel.rawCheck f28699 t28699 c28699.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28699 : StrictCut c28699 := physical c28699 f28699 t28699 check28699
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28542
  · exact area28543
  · exact area28565
  · exact area28566
  · exact area28586
  · exact area28599
  · exact area28618
  · exact area28699
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0124
