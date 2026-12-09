import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0068
def c28350 : Cut := ⟨28350,[(58951981266903670,61310060517579817),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f28350 : AnnotatedLeaf := [⟨⟨20829700021586092,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21015177277446035,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨30212716738895808,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28350 : CornerProof.Search := (.branch (1,0) .done .done)
def c28356 : Cut := ⟨28356,[(61310060517579817,63668139768255964),(346637649849393573,360786125353450453),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-12916323731298583,-11839963420357035),(-19037877553598949,-13598483966856393),(-12916323731298583,-8767348347226345),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f28356 : AnnotatedLeaf := [⟨⟨22436775753601650,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2636560992768365,[4, 9, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46984257291557920,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t28356 : CornerProof.Search := (.branch (2,3) .done .done)
def c28372 : Cut := ⟨28372,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(-12916323731298583,-8610882487532389),(-19037877553598949,-10878787173485114),(-16454717651138557,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f28372 : AnnotatedLeaf := [⟨⟨68802600617826499,[4, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨131442419012405,[4, 9, 2, 1, 11, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3123551001089031,[4, 9, 2, 10, 1, 11, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t28372 : CornerProof.Search := (.branch (2,3) .done .done)
def c28466 : Cut := ⟨28466,[(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f28466 : AnnotatedLeaf := [⟨⟨19039454389929280,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9384355619464534,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43633784028534121,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t28466 : CornerProof.Search := (.branch (2,3) .done .done)
def c28476 : Cut := ⟨28476,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f28476 : AnnotatedLeaf := [⟨⟨7555714531170176,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨41178835554627068,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23323043952130690,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t28476 : CornerProof.Search := (.branch (2,3) .done .done)
def c28508 : Cut := ⟨28508,[(72510936958291515,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f28508 : AnnotatedLeaf := [⟨⟨8247913190458916,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7597547142640878,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨56212133704828140,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28508 : CornerProof.Search := (.branch (2,0) .done .done)
def c28631 : Cut := ⟨28631,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28631 : AnnotatedLeaf := [⟨⟨13271399055135518,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨52521868045105152,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6264326937687265,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t28631 : CornerProof.Search := (.branch (1,0) .done .done)
def c28634 : Cut := ⟨28634,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-146722231828148)]⟩
def f28634 : AnnotatedLeaf := [⟨⟨18022305119067694,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨30590916888459906,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23444372030400334,[6, 2, 1, 11, 8, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t28634 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c28350,c28356,c28372,c28466,c28476,c28508,c28631,c28634]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28350,t28350,c28350.box),(f28356,t28356,c28356.box),(f28372,t28372,c28372.box),(f28466,t28466,c28466.box),(f28476,t28476,c28476.box),(f28508,t28508,c28508.box),(f28631,t28631,c28631.box),(f28634,t28634,c28634.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28350 : FifthStrict.CornerKernel.rawCheck f28350 t28350 c28350.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28350 : StrictCut c28350 := physical c28350 f28350 t28350 check28350
theorem check28356 : FifthStrict.CornerKernel.rawCheck f28356 t28356 c28356.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28356 : StrictCut c28356 := physical c28356 f28356 t28356 check28356
theorem check28372 : FifthStrict.CornerKernel.rawCheck f28372 t28372 c28372.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28372 : StrictCut c28372 := physical c28372 f28372 t28372 check28372
theorem check28466 : FifthStrict.CornerKernel.rawCheck f28466 t28466 c28466.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28466 : StrictCut c28466 := physical c28466 f28466 t28466 check28466
theorem check28476 : FifthStrict.CornerKernel.rawCheck f28476 t28476 c28476.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28476 : StrictCut c28476 := physical c28476 f28476 t28476 check28476
theorem check28508 : FifthStrict.CornerKernel.rawCheck f28508 t28508 c28508.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28508 : StrictCut c28508 := physical c28508 f28508 t28508 check28508
theorem check28631 : FifthStrict.CornerKernel.rawCheck f28631 t28631 c28631.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28631 : StrictCut c28631 := physical c28631 f28631 t28631 check28631
theorem check28634 : FifthStrict.CornerKernel.rawCheck f28634 t28634 c28634.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28634 : StrictCut c28634 := physical c28634 f28634 t28634 check28634
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28350
  · exact area28356
  · exact area28372
  · exact area28466
  · exact area28476
  · exact area28508
  · exact area28631
  · exact area28634
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0068
