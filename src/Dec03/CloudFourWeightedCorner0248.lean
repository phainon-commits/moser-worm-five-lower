import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0248
def c28880 : Cut := ⟨28880,[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f28880 : AnnotatedLeaf := [⟨⟨48770201012793074,[6, 7, 1, 9, 8, 10, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23287393025134861,[4, 5, 2, 1, 8]⟩,.terminal⟩]
def t28880 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c29159 : Cut := ⟨29159,[(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f29159 : AnnotatedLeaf := [⟨⟨21808295543298335,[0, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨50249298494629600,[8, 5, 10, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t29159 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done .done))
def c29235 : Cut := ⟨29235,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-5439393586742557,0),(8693609649519512,12916323731298582),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194)]⟩
def f29235 : AnnotatedLeaf := [⟨⟨27726776798196201,[4, 0, 8, 5, 1, 11]⟩,.terminal⟩,⟨⟨44330817239731734,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29235 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def c30107 : Cut := ⟨30107,[(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30107 : AnnotatedLeaf := [⟨⟨26068429998352430,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨45989164039575505,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30107 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c30431 : Cut := ⟨30431,[(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-7967832592002576,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f30431 : AnnotatedLeaf := [⟨⟨34474743570484526,[4, 9, 5, 1, 11]⟩,.terminal⟩,⟨⟨37582850467443409,[5, 10, 1, 7, 4, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t30431 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c30444 : Cut := ⟨30444,[(58951981266903670,61310060517579817),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-13598483966856393),(-14105535601990752,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f30444 : AnnotatedLeaf := [⟨⟨41511410462380097,[0, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩,⟨⟨30546183575547838,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30444 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c30465 : Cut := ⟨30465,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21328028940846973,-10878787173485114),(-8411717459339377,-1531841406886873),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f30465 : AnnotatedLeaf := [⟨⟨40866871712842272,[11, 0, 2, 1, 8, 10]⟩,(.rotate 1 .terminal)⟩,⟨⟨31190722325085663,[11, 0, 6, 7, 1, 10]⟩,(.rotate 5 .terminal)⟩]
def t30465 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c30607 : Cut := ⟨30607,[(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10523412090056980,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30607 : AnnotatedLeaf := [⟨⟨10045345333894000,[0, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨62012248704033935,[0, 9, 8, 5, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30607 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c28880,c29159,c29235,c30107,c30431,c30444,c30465,c30607]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28880,t28880,c28880.box),(f29159,t29159,c29159.box),(f29235,t29235,c29235.box),(f30107,t30107,c30107.box),(f30431,t30431,c30431.box),(f30444,t30444,c30444.box),(f30465,t30465,c30465.box),(f30607,t30607,c30607.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28880 : FifthStrict.CornerKernel.rawCheck f28880 t28880 c28880.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28880 : StrictCut c28880 := physical c28880 f28880 t28880 check28880
theorem check29159 : FifthStrict.CornerKernel.rawCheck f29159 t29159 c29159.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29159 : StrictCut c29159 := physical c29159 f29159 t29159 check29159
theorem check29235 : FifthStrict.CornerKernel.rawCheck f29235 t29235 c29235.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29235 : StrictCut c29235 := physical c29235 f29235 t29235 check29235
theorem check30107 : FifthStrict.CornerKernel.rawCheck f30107 t30107 c30107.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30107 : StrictCut c30107 := physical c30107 f30107 t30107 check30107
theorem check30431 : FifthStrict.CornerKernel.rawCheck f30431 t30431 c30431.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30431 : StrictCut c30431 := physical c30431 f30431 t30431 check30431
theorem check30444 : FifthStrict.CornerKernel.rawCheck f30444 t30444 c30444.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30444 : StrictCut c30444 := physical c30444 f30444 t30444 check30444
theorem check30465 : FifthStrict.CornerKernel.rawCheck f30465 t30465 c30465.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30465 : StrictCut c30465 := physical c30465 f30465 t30465 check30465
theorem check30607 : FifthStrict.CornerKernel.rawCheck f30607 t30607 c30607.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30607 : StrictCut c30607 := physical c30607 f30607 t30607 check30607
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28880
  · exact area29159
  · exact area29235
  · exact area30107
  · exact area30431
  · exact area30444
  · exact area30465
  · exact area30607
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0248
