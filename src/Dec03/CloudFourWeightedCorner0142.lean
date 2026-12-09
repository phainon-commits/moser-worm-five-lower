import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0142
def c3514 : Cut := ⟨3514,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3514 : AnnotatedLeaf := [⟨⟨6435746189295972,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨21597439674875828,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8911175232868455,[0, 9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22522531784496564,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12590701156391115,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3514 : CornerProof.Search := (.branch (2,1) .done .done)
def c3630 : Cut := ⟨3630,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3630 : AnnotatedLeaf := [⟨⟨13776593680237332,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨149276673387515,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36908230013387122,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7804436008936832,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13419057661979131,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3630 : CornerProof.Search := (.branch (1,1) .done .done)
def c3711 : Cut := ⟨3711,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3711 : AnnotatedLeaf := [⟨⟨6795782966712796,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26752257574578683,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10381176380206414,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12375468869994714,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15752908246435327,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t3711 : CornerProof.Search := (.branch (2,3) .done .done)
def c4016 : Cut := ⟨4016,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4016 : AnnotatedLeaf := [⟨⟨5834094468238954,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22515966639619735,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24950071736309481,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11444819257821028,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7312641935938735,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4016 : CornerProof.Search := (.branch (1,3) .done .done)
def c4017 : Cut := ⟨4017,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4017 : AnnotatedLeaf := [⟨⟨5834094468238954,[0, 9, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22515966639619735,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24950071736309481,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨11444819257821028,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7312641935938735,[0, 9, 5, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4017 : CornerProof.Search := (.branch (1,3) .done .done)
def c4210 : Cut := ⟨4210,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f4210 : AnnotatedLeaf := [⟨⟨2867584698030593,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨7245107742808789,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨12506798362250464,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17563262901239447,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31874840333598642,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4210 : CornerProof.Search := (.branch (0,0) .done .done)
def c4337 : Cut := ⟨4337,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-11118716623777261),(12916323731298582,15069044353181679),(-21529780836665947,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(371777553558987,4305441243766194)]⟩
def f4337 : AnnotatedLeaf := [⟨⟨5771605396279228,[8, 5, 0, 2, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9468621066969180,[4, 9, 6, 1, 11]⟩,.terminal⟩,⟨⟨13911546903123048,[9, 2, 6, 1, 4, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5808306418592972,[9, 10, 1, 4, 5]⟩,.terminal⟩,⟨⟨37097514252963507,[9, 2, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4337 : CornerProof.Search := (.branch (2,0) .done .done)
def c4419 : Cut := ⟨4419,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4419 : AnnotatedLeaf := [⟨⟨523652840109569,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7919724852552627,[0, 6, 2, 7, 1, 11, 3, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨33031754509308377,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19970056887881284,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10612404948076077,[0, 9, 6, 2, 7, 10, 1, 11, 8, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t4419 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c3514,c3630,c3711,c4016,c4017,c4210,c4337,c4419]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3514,t3514,c3514.box),(f3630,t3630,c3630.box),(f3711,t3711,c3711.box),(f4016,t4016,c4016.box),(f4017,t4017,c4017.box),(f4210,t4210,c4210.box),(f4337,t4337,c4337.box),(f4419,t4419,c4419.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3514 : FifthStrict.CornerKernel.rawCheck f3514 t3514 c3514.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3514 : StrictCut c3514 := physical c3514 f3514 t3514 check3514
theorem check3630 : FifthStrict.CornerKernel.rawCheck f3630 t3630 c3630.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3630 : StrictCut c3630 := physical c3630 f3630 t3630 check3630
theorem check3711 : FifthStrict.CornerKernel.rawCheck f3711 t3711 c3711.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3711 : StrictCut c3711 := physical c3711 f3711 t3711 check3711
theorem check4016 : FifthStrict.CornerKernel.rawCheck f4016 t4016 c4016.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4016 : StrictCut c4016 := physical c4016 f4016 t4016 check4016
theorem check4017 : FifthStrict.CornerKernel.rawCheck f4017 t4017 c4017.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4017 : StrictCut c4017 := physical c4017 f4017 t4017 check4017
theorem check4210 : FifthStrict.CornerKernel.rawCheck f4210 t4210 c4210.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4210 : StrictCut c4210 := physical c4210 f4210 t4210 check4210
theorem check4337 : FifthStrict.CornerKernel.rawCheck f4337 t4337 c4337.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4337 : StrictCut c4337 := physical c4337 f4337 t4337 check4337
theorem check4419 : FifthStrict.CornerKernel.rawCheck f4419 t4419 c4419.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4419 : StrictCut c4419 := physical c4419 f4419 t4419 check4419
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3514
  · exact area3630
  · exact area3711
  · exact area4016
  · exact area4017
  · exact area4210
  · exact area4337
  · exact area4419
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0142
