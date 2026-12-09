import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0091
def c6281 : Cut := ⟨6281,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6281 : AnnotatedLeaf := [⟨⟨13441834504412826,[8, 5, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨23151482098543381,[9, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨6508619475298409,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28955657959673317,[8, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t6281 : CornerProof.Search := (.branch (1,0) .done .done)
def c6325 : Cut := ⟨6325,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6325 : AnnotatedLeaf := [⟨⟨5154133856962652,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35121352102353497,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 3 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3845462384858615,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27936645693753170,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6325 : CornerProof.Search := (.branch (2,1) .done .done)
def c6582 : Cut := ⟨6582,[(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,14962091428079005),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6582 : AnnotatedLeaf := [⟨⟨7923863048120631,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19845419804222602,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 6 true (.side 6 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨584132580225453,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43704178605359247,[9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t6582 : CornerProof.Search := (.branch (1,3) .done .done)
def c6597 : Cut := ⟨6597,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6597 : AnnotatedLeaf := [⟨⟨20758527583033326,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2575823574696201,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10688363740255218,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38034879139943189,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6597 : CornerProof.Search := (.branch (2,3) .done .done)
def c6626 : Cut := ⟨6626,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6626 : AnnotatedLeaf := [⟨⟨21160478029116597,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨4267919197225982,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7905807288552171,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨38723389523033184,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6626 : CornerProof.Search := (.branch (2,3) .done .done)
def c6849 : Cut := ⟨6849,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6849 : AnnotatedLeaf := [⟨⟨22099088431609224,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10192059567329210,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23670037296220332,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16096408742769168,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t6849 : CornerProof.Search := (.branch (2,3) .done .done)
def c6906 : Cut := ⟨6906,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,-1614540466412324)]⟩
def f6906 : AnnotatedLeaf := [⟨⟨22558751511580977,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22617915984373722,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨544470638770626,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26336455903202609,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6906 : CornerProof.Search := (.branch (0,3) .done .done)
def c6941 : Cut := ⟨6941,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6941 : AnnotatedLeaf := [⟨⟨1826768527598094,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨28374864168067611,[0, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27289291149613125,[0, 2, 7, 1, 5, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14566670192649104,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6941 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c6281,c6325,c6582,c6597,c6626,c6849,c6906,c6941]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6281,t6281,c6281.box),(f6325,t6325,c6325.box),(f6582,t6582,c6582.box),(f6597,t6597,c6597.box),(f6626,t6626,c6626.box),(f6849,t6849,c6849.box),(f6906,t6906,c6906.box),(f6941,t6941,c6941.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6281 : FifthStrict.CornerKernel.rawCheck f6281 t6281 c6281.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6281 : StrictCut c6281 := physical c6281 f6281 t6281 check6281
theorem check6325 : FifthStrict.CornerKernel.rawCheck f6325 t6325 c6325.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6325 : StrictCut c6325 := physical c6325 f6325 t6325 check6325
theorem check6582 : FifthStrict.CornerKernel.rawCheck f6582 t6582 c6582.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6582 : StrictCut c6582 := physical c6582 f6582 t6582 check6582
theorem check6597 : FifthStrict.CornerKernel.rawCheck f6597 t6597 c6597.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6597 : StrictCut c6597 := physical c6597 f6597 t6597 check6597
theorem check6626 : FifthStrict.CornerKernel.rawCheck f6626 t6626 c6626.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6626 : StrictCut c6626 := physical c6626 f6626 t6626 check6626
theorem check6849 : FifthStrict.CornerKernel.rawCheck f6849 t6849 c6849.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6849 : StrictCut c6849 := physical c6849 f6849 t6849 check6849
theorem check6906 : FifthStrict.CornerKernel.rawCheck f6906 t6906 c6906.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6906 : StrictCut c6906 := physical c6906 f6906 t6906 check6906
theorem check6941 : FifthStrict.CornerKernel.rawCheck f6941 t6941 c6941.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6941 : StrictCut c6941 := physical c6941 f6941 t6941 check6941
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6281
  · exact area6325
  · exact area6582
  · exact area6597
  · exact area6626
  · exact area6849
  · exact area6906
  · exact area6941
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0091
