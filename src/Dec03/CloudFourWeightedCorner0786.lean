import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0786
def c16656 : Cut := ⟨16656,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(0,4079545190056917),(-2152720621883098,0)]⟩
def f16656 : AnnotatedLeaf := [⟨⟨13606922257799280,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14223908848890994,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3766195136540621,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10831813249445539,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10391864024219850,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2834124466042165,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 2 8 true (.side 7 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16402766054989483,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16656 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done)
def c17309 : Cut := ⟨17309,[(16506554754733027,18864634005409174),(113187804032455044,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f17309 : AnnotatedLeaf := [⟨⟨1534818608964920,[0, 2, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14297437786868054,[0, 9, 2, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10360553270259424,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5015249180507572,[2, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨22470616643422223,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6833373965537128,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11545544582368612,[2, 1, 3, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩]
def t17309 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)
def c17379 : Cut := ⟨17379,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(1768559438007110,3537118876014220),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-8159090380113836,-2719696793371279),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17379 : AnnotatedLeaf := [⟨⟨8895723778863714,[2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6722952771151593,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17281254283550609,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8837196295143099,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3142668096960075,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19728110257301638,[2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨7449688554957205,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t17379 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))
def c18365 : Cut := ⟨18365,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18365 : AnnotatedLeaf := [⟨⟨2507338452055486,[0, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨14592410534333738,[5, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨10846780847538128,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11602280942019770,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9608926137702686,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨54158415621312,[5, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨22845698708656813,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t18365 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)
def c18429 : Cut := ⟨18429,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f18429 : AnnotatedLeaf := [⟨⟨6154441484680028,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2548124779663210,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16586061999765476,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨24144488922890428,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3839301676741154,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2937916083213333,[0, 9, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15847259090974303,[0, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t18429 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) .done) .done) .done)
def c18594 : Cut := ⟨18594,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(1359848396685639,5439393586742556),(-3229080932824647,0)]⟩
def f18594 : AnnotatedLeaf := [⟨⟨10568155161642765,[2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4720490674861159,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5001799846766624,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8261584156863076,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11213083670061812,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8429031233432996,[2, 7, 10, 11, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨23863449294299500,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18594 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (1,1) (.branch (2,0) .done .done) .done)) .done)
def c19257 : Cut := ⟨19257,[(58951981266903670,60131020892241743),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f19257 : AnnotatedLeaf := [⟨⟨930240408541963,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42297951815451,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2207151126979496,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23940087901684245,[2, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10058061409571467,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8846267409483752,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26033487829851558,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t19257 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def c19993 : Cut := ⟨19993,[(58951981266903670,61310060517579817),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19993 : AnnotatedLeaf := [⟨⟨4838171894734490,[0, 8, 5, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨272865895390108,[0, 9, 8, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8183996646963483,[0, 9, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11267719323073802,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19925356588012845,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6934065806193156,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20635417883560049,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19993 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (0,1) .done (.branch (1,0) .done .done)) .done))
def cuts : List Cut := [c16656,c17309,c17379,c18365,c18429,c18594,c19257,c19993]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16656,t16656,c16656.box),(f17309,t17309,c17309.box),(f17379,t17379,c17379.box),(f18365,t18365,c18365.box),(f18429,t18429,c18429.box),(f18594,t18594,c18594.box),(f19257,t19257,c19257.box),(f19993,t19993,c19993.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16656 : FifthStrict.CornerKernel.rawCheck f16656 t16656 c16656.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16656 : StrictCut c16656 := physical c16656 f16656 t16656 check16656
theorem check17309 : FifthStrict.CornerKernel.rawCheck f17309 t17309 c17309.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17309 : StrictCut c17309 := physical c17309 f17309 t17309 check17309
theorem check17379 : FifthStrict.CornerKernel.rawCheck f17379 t17379 c17379.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17379 : StrictCut c17379 := physical c17379 f17379 t17379 check17379
theorem check18365 : FifthStrict.CornerKernel.rawCheck f18365 t18365 c18365.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18365 : StrictCut c18365 := physical c18365 f18365 t18365 check18365
theorem check18429 : FifthStrict.CornerKernel.rawCheck f18429 t18429 c18429.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18429 : StrictCut c18429 := physical c18429 f18429 t18429 check18429
theorem check18594 : FifthStrict.CornerKernel.rawCheck f18594 t18594 c18594.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18594 : StrictCut c18594 := physical c18594 f18594 t18594 check18594
theorem check19257 : FifthStrict.CornerKernel.rawCheck f19257 t19257 c19257.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19257 : StrictCut c19257 := physical c19257 f19257 t19257 check19257
theorem check19993 : FifthStrict.CornerKernel.rawCheck f19993 t19993 c19993.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19993 : StrictCut c19993 := physical c19993 f19993 t19993 check19993
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16656
  · exact area17309
  · exact area17379
  · exact area18365
  · exact area18429
  · exact area18594
  · exact area19257
  · exact area19993
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0786
