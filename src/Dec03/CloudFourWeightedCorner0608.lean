import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0608
def c10964 : Cut := ⟨10964,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f10964 : AnnotatedLeaf := [⟨⟨8671745637434402,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨17831389784847202,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8604020362190542,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1565007714417673,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21079452630248414,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14305977908789701,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10964 : CornerProof.Search := (.branch (2,3) (.branch (2,2) (.branch (2,0) .done .done) .done) .done)
def c10999 : Cut := ⟨10999,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f10999 : AnnotatedLeaf := [⟨⟨6420735799824337,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12538978863909036,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨25352509555008753,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3683663686745099,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13286912190440755,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10774793941999951,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10999 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done)
def c11283 : Cut := ⟨11283,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11283 : AnnotatedLeaf := [⟨⟨23631768228602729,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9020797963887829,[0, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6094063417829331,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1120976427614794,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7306326080508669,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24883661919484580,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t11283 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c11286 : Cut := ⟨11286,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]⟩
def f11286 : AnnotatedLeaf := [⟨⟨14056957312394778,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10062650603557904,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨6397216699136299,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨95588001275425,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26872474330316227,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14572707091247300,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11286 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)
def c11311 : Cut := ⟨11311,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11311 : AnnotatedLeaf := [⟨⟨16029140440689831,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1143274865119338,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10155020512686813,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28994669191514842,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4865451458658089,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10870037569259020,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11311 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)
def c11437 : Cut := ⟨11437,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11437 : AnnotatedLeaf := [⟨⟨7382047507591002,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2661674646895977,[2, 7, 10, 1, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11257035199501295,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12849749851432379,[0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨21187583624847884,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16719503207659397,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11437 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done .done)))
def c11443 : Cut := ⟨11443,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11443 : AnnotatedLeaf := [⟨⟨14777848518804930,[0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3307859194543303,[2, 7, 1, 11, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8073042588020661,[0, 9, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20388185993208326,[2, 1, 0, 6]⟩,.terminal⟩,⟨⟨18923162656524101,[0, 9, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6587495086826612,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t11443 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c11471 : Cut := ⟨11471,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11471 : AnnotatedLeaf := [⟨⟨10740927593378066,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4295362259857733,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30215042685973758,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9672624618486650,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨4381330428309494,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12752306451922233,[0, 6, 2, 10, 1, 11, 3, 8, 12, 4]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t11471 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)
def cuts : List Cut := [c10964,c10999,c11283,c11286,c11311,c11437,c11443,c11471]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10964,t10964,c10964.box),(f10999,t10999,c10999.box),(f11283,t11283,c11283.box),(f11286,t11286,c11286.box),(f11311,t11311,c11311.box),(f11437,t11437,c11437.box),(f11443,t11443,c11443.box),(f11471,t11471,c11471.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10964 : FifthStrict.CornerKernel.rawCheck f10964 t10964 c10964.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10964 : StrictCut c10964 := physical c10964 f10964 t10964 check10964
theorem check10999 : FifthStrict.CornerKernel.rawCheck f10999 t10999 c10999.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10999 : StrictCut c10999 := physical c10999 f10999 t10999 check10999
theorem check11283 : FifthStrict.CornerKernel.rawCheck f11283 t11283 c11283.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11283 : StrictCut c11283 := physical c11283 f11283 t11283 check11283
theorem check11286 : FifthStrict.CornerKernel.rawCheck f11286 t11286 c11286.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11286 : StrictCut c11286 := physical c11286 f11286 t11286 check11286
theorem check11311 : FifthStrict.CornerKernel.rawCheck f11311 t11311 c11311.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11311 : StrictCut c11311 := physical c11311 f11311 t11311 check11311
theorem check11437 : FifthStrict.CornerKernel.rawCheck f11437 t11437 c11437.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11437 : StrictCut c11437 := physical c11437 f11437 t11437 check11437
theorem check11443 : FifthStrict.CornerKernel.rawCheck f11443 t11443 c11443.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11443 : StrictCut c11443 := physical c11443 f11443 t11443 check11443
theorem check11471 : FifthStrict.CornerKernel.rawCheck f11471 t11471 c11471.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11471 : StrictCut c11471 := physical c11471 f11471 t11471 check11471
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10964
  · exact area10999
  · exact area11283
  · exact area11286
  · exact area11311
  · exact area11437
  · exact area11443
  · exact area11471
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0608
