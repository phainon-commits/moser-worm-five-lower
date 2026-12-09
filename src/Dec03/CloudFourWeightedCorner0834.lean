import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0834
def c9562 : Cut := ⟨9562,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f9562 : AnnotatedLeaf := [⟨⟨21486022947423714,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16136028546123041,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27800227221269515,[0, 8, 2, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6635315323111664,[8, 1, 4, 7, 9]⟩,.terminal⟩]
def t9562 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done) .done)
def c9806 : Cut := ⟨9806,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9806 : AnnotatedLeaf := [⟨⟨7334916876498256,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31877389114632198,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8849591426296722,[6, 2, 7, 1, 11, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23995696620500759,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t9806 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)) .done))
def c10175 : Cut := ⟨10175,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10175 : AnnotatedLeaf := [⟨⟨5002647177016716,[5, 0, 2, 1, 11]⟩,.terminal⟩,⟨⟨16535265935597161,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨24515207806277810,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26004473119036246,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t10175 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done .done)))) .done)
def c10239 : Cut := ⟨10239,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f10239 : AnnotatedLeaf := [⟨⟨25679601744546624,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23030983282510298,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6316441655826474,[0, 9, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17030567355044538,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10239 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,3) (.branch (0,3) .done .done) .done) .done) .done))
def c10268 : Cut := ⟨10268,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12468837425411766,-8610882487532389),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10268 : AnnotatedLeaf := [⟨⟨4814093350121730,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨24628231367505399,[0, 9, 2, 11, 5]⟩,.terminal⟩,⟨⟨35852275297063840,[0, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6762994023236965,[7, 10, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩]
def t10268 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)))
def c10821 : Cut := ⟨10821,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10821 : AnnotatedLeaf := [⟨⟨14417647435656053,[0, 9, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨28786409918701751,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6323490971870119,[0, 6, 7, 8, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22530045711700011,[0, 9, 2, 7, 8, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10821 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (0,1) .done .done)))) .done)
def c10833 : Cut := ⟨10833,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10833 : AnnotatedLeaf := [⟨⟨12956314398952939,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32734840184268778,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22751235526328731,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3615203928377485,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t10833 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,0) (.branch (0,1) .done .done) (.branch (0,1) .done .done))) .done)
def c10973 : Cut := ⟨10973,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10973 : AnnotatedLeaf := [⟨⟨15228859089558549,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11884955317383187,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19975225651159218,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24968553979826980,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t10973 : CornerProof.Search := (.branch (2,1) (.branch (0,1) (.branch (2,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done) .done) .done)
def cuts : List Cut := [c9562,c9806,c10175,c10239,c10268,c10821,c10833,c10973]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9562,t9562,c9562.box),(f9806,t9806,c9806.box),(f10175,t10175,c10175.box),(f10239,t10239,c10239.box),(f10268,t10268,c10268.box),(f10821,t10821,c10821.box),(f10833,t10833,c10833.box),(f10973,t10973,c10973.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9562 : FifthStrict.CornerKernel.rawCheck f9562 t9562 c9562.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9562 : StrictCut c9562 := physical c9562 f9562 t9562 check9562
theorem check9806 : FifthStrict.CornerKernel.rawCheck f9806 t9806 c9806.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9806 : StrictCut c9806 := physical c9806 f9806 t9806 check9806
theorem check10175 : FifthStrict.CornerKernel.rawCheck f10175 t10175 c10175.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10175 : StrictCut c10175 := physical c10175 f10175 t10175 check10175
theorem check10239 : FifthStrict.CornerKernel.rawCheck f10239 t10239 c10239.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10239 : StrictCut c10239 := physical c10239 f10239 t10239 check10239
theorem check10268 : FifthStrict.CornerKernel.rawCheck f10268 t10268 c10268.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10268 : StrictCut c10268 := physical c10268 f10268 t10268 check10268
theorem check10821 : FifthStrict.CornerKernel.rawCheck f10821 t10821 c10821.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10821 : StrictCut c10821 := physical c10821 f10821 t10821 check10821
theorem check10833 : FifthStrict.CornerKernel.rawCheck f10833 t10833 c10833.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10833 : StrictCut c10833 := physical c10833 f10833 t10833 check10833
theorem check10973 : FifthStrict.CornerKernel.rawCheck f10973 t10973 c10973.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10973 : StrictCut c10973 := physical c10973 f10973 t10973 check10973
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9562
  · exact area9806
  · exact area10175
  · exact area10239
  · exact area10268
  · exact area10821
  · exact area10833
  · exact area10973
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0834
