import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0117
def c25874 : Cut := ⟨25874,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f25874 : AnnotatedLeaf := [⟨⟨48362660290201680,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13209952288897693,[2, 7, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4341728434975649,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6143253023852912,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t25874 : CornerProof.Search := (.branch (1,3) .done .done)
def c25965 : Cut := ⟨25965,[(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f25965 : AnnotatedLeaf := [⟨⟨12625958564239944,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39996081013170934,[8, 12, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7124956388614308,[8, 0, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12310598071902749,[8, 9, 1, 11, 4]⟩,.terminal⟩]
def t25965 : CornerProof.Search := (.branch (1,1) .done .done)
def c25974 : Cut := ⟨25974,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-12539709672027770,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f25974 : AnnotatedLeaf := [⟨⟨19163483163379093,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19861413203392102,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7034180112267727,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25998517558889011,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t25974 : CornerProof.Search := (.branch (0,3) .done .done)
def c25996 : Cut := ⟨25996,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-1359848396685640,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f25996 : AnnotatedLeaf := [⟨⟨1192044526771393,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨20044470116725906,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32714427492856932,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18106651901573704,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t25996 : CornerProof.Search := (.branch (1,3) .done .done)
def c26006 : Cut := ⟨26006,[(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-7534522176590841,-6996342021120067),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26006 : AnnotatedLeaf := [⟨⟨19517078784522460,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10128698027854967,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27585873865604962,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14825943359945545,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26006 : CornerProof.Search := (.branch (1,0) .done .done)
def c26086 : Cut := ⟨26086,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26086 : AnnotatedLeaf := [⟨⟨10440988012751367,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2167336209964334,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19780866019578274,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39668403795633960,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t26086 : CornerProof.Search := (.branch (2,3) .done .done)
def c26089 : Cut := ⟨26089,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,10611356628042660),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f26089 : AnnotatedLeaf := [⟨⟨22869071503162666,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8870324116613366,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15150228674872628,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25167969743279274,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26089 : CornerProof.Search := (.branch (2,3) .done .done)
def c26136 : Cut := ⟨26136,[(61310060517579817,63668139768255964),(28296951008113761,42445426512170641),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-14895864013974686,-11191074697982327),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f26136 : AnnotatedLeaf := [⟨⟨29521860160543937,[4, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨578014890491633,[4, 9, 5, 1, 11]⟩,.terminal⟩,⟨⟨12340903922998630,[5, 6, 10, 1, 4, 8]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨29616815063893733,[4, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t26136 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c25874,c25965,c25974,c25996,c26006,c26086,c26089,c26136]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f25874,t25874,c25874.box),(f25965,t25965,c25965.box),(f25974,t25974,c25974.box),(f25996,t25996,c25996.box),(f26006,t26006,c26006.box),(f26086,t26086,c26086.box),(f26089,t26089,c26089.box),(f26136,t26136,c26136.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check25874 : FifthStrict.CornerKernel.rawCheck f25874 t25874 c25874.box = true := check_of_batch batchCheckOK 0 rfl
theorem area25874 : StrictCut c25874 := physical c25874 f25874 t25874 check25874
theorem check25965 : FifthStrict.CornerKernel.rawCheck f25965 t25965 c25965.box = true := check_of_batch batchCheckOK 1 rfl
theorem area25965 : StrictCut c25965 := physical c25965 f25965 t25965 check25965
theorem check25974 : FifthStrict.CornerKernel.rawCheck f25974 t25974 c25974.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25974 : StrictCut c25974 := physical c25974 f25974 t25974 check25974
theorem check25996 : FifthStrict.CornerKernel.rawCheck f25996 t25996 c25996.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25996 : StrictCut c25996 := physical c25996 f25996 t25996 check25996
theorem check26006 : FifthStrict.CornerKernel.rawCheck f26006 t26006 c26006.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26006 : StrictCut c26006 := physical c26006 f26006 t26006 check26006
theorem check26086 : FifthStrict.CornerKernel.rawCheck f26086 t26086 c26086.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26086 : StrictCut c26086 := physical c26086 f26086 t26086 check26086
theorem check26089 : FifthStrict.CornerKernel.rawCheck f26089 t26089 c26089.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26089 : StrictCut c26089 := physical c26089 f26089 t26089 check26089
theorem check26136 : FifthStrict.CornerKernel.rawCheck f26136 t26136 c26136.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26136 : StrictCut c26136 := physical c26136 f26136 t26136 check26136
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area25874
  · exact area25965
  · exact area25974
  · exact area25996
  · exact area26006
  · exact area26086
  · exact area26089
  · exact area26136
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0117
