import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0733
def c8337 : Cut := ⟨8337,[(56593902016227524,66026219018932111),(335142013502347357,336026293221350912),(219301370312881648,226375608064910089),(-12238635570170754,-11558711371827934),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(0,4305441243766194)]⟩
def f8337 : AnnotatedLeaf := [⟨⟨28255023930189011,[4, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨776349382079414,[2, 7, 1, 3, 5, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28871375261532321,[2, 7, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨5171656241048387,[5, 0, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8983189223078800,[4, 0, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t8337 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (0,2) (.branch (0,1) .done .done) .done)))
def c8491 : Cut := ⟨8491,[(69563337894946331,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f8491 : AnnotatedLeaf := [⟨⟨5655771222940419,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7693842734293954,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6158509706165711,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16621308594979850,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35928161779548000,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t8491 : CornerProof.Search := (.branch (1,0) (.branch (2,3) .done .done) (.branch (0,0) (.branch (2,0) .done .done) .done))
def c8508 : Cut := ⟨8508,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f8508 : AnnotatedLeaf := [⟨⟨4601192847468396,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21299018625544897,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19227401852170437,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9408800870011525,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17521179842732679,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t8508 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done) .done)
def c8604 : Cut := ⟨8604,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-97621466674763)]⟩
def f8604 : AnnotatedLeaf := [⟨⟨19337048434253438,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9145930083217551,[9, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5791660609967052,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12500475537053216,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25282479373436676,[0, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t8604 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done)
def c8829 : Cut := ⟨8829,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8677977475068924),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8829 : AnnotatedLeaf := [⟨⟨11596527298847557,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26326230118580185,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3486777195219938,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3740847372135348,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26907212053144906,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t8829 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))))
def c8830 : Cut := ⟨8830,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8677977475068924),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f8830 : AnnotatedLeaf := [⟨⟨11596527298847557,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨26326230118580185,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3486777195219938,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3740847372135348,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨26907212053144906,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t8830 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (1,1) .done .done))))
def c8900 : Cut := ⟨8900,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8900 : AnnotatedLeaf := [⟨⟨5950345189088685,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8169631389145635,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10534929116834726,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2639186264452762,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44763502078406125,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8900 : CornerProof.Search := (.branch (1,3) (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done .done))) .done)
def c9114 : Cut := ⟨9114,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f9114 : AnnotatedLeaf := [⟨⟨14378400359110621,[0, 2, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17392005814172593,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21761464542061016,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17740766515219964,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨784956807363739,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t9114 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)
def cuts : List Cut := [c8337,c8491,c8508,c8604,c8829,c8830,c8900,c9114]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8337,t8337,c8337.box),(f8491,t8491,c8491.box),(f8508,t8508,c8508.box),(f8604,t8604,c8604.box),(f8829,t8829,c8829.box),(f8830,t8830,c8830.box),(f8900,t8900,c8900.box),(f9114,t9114,c9114.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8337 : FifthStrict.CornerKernel.rawCheck f8337 t8337 c8337.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8337 : StrictCut c8337 := physical c8337 f8337 t8337 check8337
theorem check8491 : FifthStrict.CornerKernel.rawCheck f8491 t8491 c8491.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8491 : StrictCut c8491 := physical c8491 f8491 t8491 check8491
theorem check8508 : FifthStrict.CornerKernel.rawCheck f8508 t8508 c8508.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8508 : StrictCut c8508 := physical c8508 f8508 t8508 check8508
theorem check8604 : FifthStrict.CornerKernel.rawCheck f8604 t8604 c8604.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8604 : StrictCut c8604 := physical c8604 f8604 t8604 check8604
theorem check8829 : FifthStrict.CornerKernel.rawCheck f8829 t8829 c8829.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8829 : StrictCut c8829 := physical c8829 f8829 t8829 check8829
theorem check8830 : FifthStrict.CornerKernel.rawCheck f8830 t8830 c8830.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8830 : StrictCut c8830 := physical c8830 f8830 t8830 check8830
theorem check8900 : FifthStrict.CornerKernel.rawCheck f8900 t8900 c8900.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8900 : StrictCut c8900 := physical c8900 f8900 t8900 check8900
theorem check9114 : FifthStrict.CornerKernel.rawCheck f9114 t9114 c9114.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9114 : StrictCut c9114 := physical c9114 f9114 t9114 check9114
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8337
  · exact area8491
  · exact area8508
  · exact area8604
  · exact area8829
  · exact area8830
  · exact area8900
  · exact area9114
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0733
