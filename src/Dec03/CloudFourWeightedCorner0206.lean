import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0206
def c21139 : Cut := ⟨21139,[(61310060517579817,63668139768255964),(148558992792597245,162707468296654125),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12916323731298583,-10763603109415486),(-19037877553598949,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21139 : AnnotatedLeaf := [⟨⟨23793086951082358,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1532953471735661,[4, 0, 9, 8, 5, 10, 1, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9605790551498126,[4, 9, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5513500642870111,[4, 7, 8, 10, 1, 11, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4039556359871208,[4, 7, 8, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27572706060870471,[4, 9, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21139 : CornerProof.Search := (.branch (1,3) .done .done)
def c21187 : Cut := ⟨21187,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(9687242798473936,10225422953944710),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,6458161865649291)]⟩
def f21187 : AnnotatedLeaf := [⟨⟨5194014127188929,[4, 7, 0, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨8453131472195633,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨19291746382050799,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨202566867004975,[4, 7, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15818168127406331,[4, 7, 9, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23097967062081266,[0, 2, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t21187 : CornerProof.Search := (.branch (1,0) .done .done)
def c21725 : Cut := ⟨21725,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-4574531321501583,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21725 : AnnotatedLeaf := [⟨⟨5935986854735845,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9190372541089166,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4244443769837147,[0, 9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5906059462434448,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31806132224579219,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨14974599185252107,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t21725 : CornerProof.Search := (.branch (0,0) .done .done)
def c21849 : Cut := ⟨21849,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f21849 : AnnotatedLeaf := [⟨⟨15040175327781336,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5600723472548538,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19227525699947062,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15797990055540850,[0, 6, 2, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4557573282763122,[0, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11833606199347025,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩]
def t21849 : CornerProof.Search := (.branch (0,1) .done .done)
def c25447 : Cut := ⟨25447,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25447 : AnnotatedLeaf := [⟨⟨332112370389011,[12, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18720245680187374,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25257900913656210,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19897365134855593,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1187241889316007,[2, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6662728049523737,[0, 6, 2, 1, 3, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t25447 : CornerProof.Search := (.branch (1,0) .done .done)
def c25449 : Cut := ⟨25449,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3597886077638097,3721413381703116),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-16318180760227671,-14361341137461124),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25449 : AnnotatedLeaf := [⟨⟨5310658438285091,[12, 0, 6, 2, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨18091112447155530,[4, 0, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨17249266675328807,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨8732093295920067,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13576231055031773,[6, 2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨9098232126206665,[6, 2, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩]
def t25449 : CornerProof.Search := (.branch (1,0) .done .done)
def c25490 : Cut := ⟨25490,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3762589149724788,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-16318180760227671,-14361341137461124),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25490 : AnnotatedLeaf := [⟨⟨5310658438285091,[12, 0, 6, 2, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨18091112447155530,[4, 0, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨17249266675328807,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨8732093295920067,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13576231055031773,[6, 2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨9098232126206665,[6, 2, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩]
def t25490 : CornerProof.Search := (.branch (1,0) .done .done)
def c25500 : Cut := ⟨25500,[(71190887830720333,71232063598742005),(344769256677002903,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-16318180760227671,-14361341137461124),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25500 : AnnotatedLeaf := [⟨⟨5270265046048314,[12, 0, 6, 2, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨20397335578268886,[4, 0, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨17082027141711536,[6, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨7438697754253788,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19143728213685625,[6, 2, 1, 11, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨2725540303959784,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t25500 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c21139,c21187,c21725,c21849,c25447,c25449,c25490,c25500]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21139,t21139,c21139.box),(f21187,t21187,c21187.box),(f21725,t21725,c21725.box),(f21849,t21849,c21849.box),(f25447,t25447,c25447.box),(f25449,t25449,c25449.box),(f25490,t25490,c25490.box),(f25500,t25500,c25500.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21139 : FifthStrict.CornerKernel.rawCheck f21139 t21139 c21139.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21139 : StrictCut c21139 := physical c21139 f21139 t21139 check21139
theorem check21187 : FifthStrict.CornerKernel.rawCheck f21187 t21187 c21187.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21187 : StrictCut c21187 := physical c21187 f21187 t21187 check21187
theorem check21725 : FifthStrict.CornerKernel.rawCheck f21725 t21725 c21725.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21725 : StrictCut c21725 := physical c21725 f21725 t21725 check21725
theorem check21849 : FifthStrict.CornerKernel.rawCheck f21849 t21849 c21849.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21849 : StrictCut c21849 := physical c21849 f21849 t21849 check21849
theorem check25447 : FifthStrict.CornerKernel.rawCheck f25447 t25447 c25447.box = true := check_of_batch batchCheckOK 4 rfl
theorem area25447 : StrictCut c25447 := physical c25447 f25447 t25447 check25447
theorem check25449 : FifthStrict.CornerKernel.rawCheck f25449 t25449 c25449.box = true := check_of_batch batchCheckOK 5 rfl
theorem area25449 : StrictCut c25449 := physical c25449 f25449 t25449 check25449
theorem check25490 : FifthStrict.CornerKernel.rawCheck f25490 t25490 c25490.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25490 : StrictCut c25490 := physical c25490 f25490 t25490 check25490
theorem check25500 : FifthStrict.CornerKernel.rawCheck f25500 t25500 c25500.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25500 : StrictCut c25500 := physical c25500 f25500 t25500 check25500
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21139
  · exact area21187
  · exact area21725
  · exact area21849
  · exact area25447
  · exact area25449
  · exact area25490
  · exact area25500
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0206
