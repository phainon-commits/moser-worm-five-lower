import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0384
def c17558 : Cut := ⟨17558,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(538180155470774,1076360310941548),(-13598483966856393,-10878787173485114),(-3141570587745285,0),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17558 : AnnotatedLeaf := [⟨⟨37720302994201736,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18597963203808824,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11428400707401885,[0, 2, 12, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2808195624525652,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨1502731507989837,[2, 1, 8, 4, 10, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t17558 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c17586 : Cut := ⟨17586,[(70742377520284405,75458536021636699),(226375608064910089,229912726940924309),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-4305441243766195),(0,10878787173485113),(-12916323731298583,0)]⟩
def f17586 : AnnotatedLeaf := [⟨⟨5525337178029414,[0, 7, 2, 12, 1, 5, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33464589743480436,[0, 11, 7, 8, 1, 5, 6, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4766259424762867,[0, 2, 12, 3, 6, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14685023335019496,[0, 11, 7, 8, 9, 5, 6]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13616384356635721,[0, 7, 8, 9, 5, 6, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t17586 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) .done .done))
def c17630 : Cut := ⟨17630,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f17630 : AnnotatedLeaf := [⟨⟨1853924222690897,[0, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2682600172183666,[2, 7, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3187411320041793,[6, 2, 7, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14703153025661309,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨49630505297350269,[2, 7, 1, 8, 5, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t17630 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c17974 : Cut := ⟨17974,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17974 : AnnotatedLeaf := [⟨⟨2502545036784895,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨7520292891438576,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20053451303189199,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27861926580421857,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14119378226093407,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t17974 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c18168 : Cut := ⟨18168,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,11567153369329439),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f18168 : AnnotatedLeaf := [⟨⟨27615767219106205,[4, 7, 0, 8, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨3592152196049442,[4, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨17994802140558191,[2, 1, 6, 4, 7, 12, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9192836973670020,[4, 12, 0, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13662035508544076,[2, 10, 1, 4, 7]⟩,.terminal⟩]
def t18168 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c18241 : Cut := ⟨18241,[(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,14148475504056880),(13598483966856391,16318180760227669),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(0,5439393586742556),(0,4305441243766194)]⟩
def f18241 : AnnotatedLeaf := [⟨⟨5275872429177030,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22652906764963798,[0, 9, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9164148702112685,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18629180517730274,[2, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨16335485623944146,[0, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t18241 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c18242 : Cut := ⟨18242,[(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(10763603109415485,11839963420357033),(0,5439393586742556),(2152720621883097,4305441243766194)]⟩
def f18242 : AnnotatedLeaf := [⟨⟨19330024279316645,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7306193645957021,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨12265598633405418,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13051134999998584,[8, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨20104642479250266,[0, 9, 8, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t18242 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c18295 : Cut := ⟨18295,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f18295 : AnnotatedLeaf := [⟨⟨16059018617624621,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16785038724680228,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9605551094507586,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10723495625677697,[2, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18884489975437801,[2, 7, 10, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18295 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c17558,c17586,c17630,c17974,c18168,c18241,c18242,c18295]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17558,t17558,c17558.box),(f17586,t17586,c17586.box),(f17630,t17630,c17630.box),(f17974,t17974,c17974.box),(f18168,t18168,c18168.box),(f18241,t18241,c18241.box),(f18242,t18242,c18242.box),(f18295,t18295,c18295.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17558 : FifthStrict.CornerKernel.rawCheck f17558 t17558 c17558.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17558 : StrictCut c17558 := physical c17558 f17558 t17558 check17558
theorem check17586 : FifthStrict.CornerKernel.rawCheck f17586 t17586 c17586.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17586 : StrictCut c17586 := physical c17586 f17586 t17586 check17586
theorem check17630 : FifthStrict.CornerKernel.rawCheck f17630 t17630 c17630.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17630 : StrictCut c17630 := physical c17630 f17630 t17630 check17630
theorem check17974 : FifthStrict.CornerKernel.rawCheck f17974 t17974 c17974.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17974 : StrictCut c17974 := physical c17974 f17974 t17974 check17974
theorem check18168 : FifthStrict.CornerKernel.rawCheck f18168 t18168 c18168.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18168 : StrictCut c18168 := physical c18168 f18168 t18168 check18168
theorem check18241 : FifthStrict.CornerKernel.rawCheck f18241 t18241 c18241.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18241 : StrictCut c18241 := physical c18241 f18241 t18241 check18241
theorem check18242 : FifthStrict.CornerKernel.rawCheck f18242 t18242 c18242.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18242 : StrictCut c18242 := physical c18242 f18242 t18242 check18242
theorem check18295 : FifthStrict.CornerKernel.rawCheck f18295 t18295 c18295.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18295 : StrictCut c18295 := physical c18295 f18295 t18295 check18295
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17558
  · exact area17586
  · exact area17630
  · exact area17974
  · exact area18168
  · exact area18241
  · exact area18242
  · exact area18295
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0384
