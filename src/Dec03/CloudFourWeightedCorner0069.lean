import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0069
def c28665 : Cut := ⟨28665,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-2719696793371279),(-8610882487532389,-279540950886678),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f28665 : AnnotatedLeaf := [⟨⟨29400994758128988,[9, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26350179920491755,[9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨16306419359307191,[9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩]
def t28665 : CornerProof.Search := (.branch (2,3) .done .done)
def c28696 : Cut := ⟨28696,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(0,679924198342819),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f28696 : AnnotatedLeaf := [⟨⟨18604343778250038,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32951036418051661,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20502213841626235,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28696 : CornerProof.Search := (.branch (0,3) .done .done)
def c28814 : Cut := ⟨28814,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f28814 : AnnotatedLeaf := [⟨⟨37629474938949561,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10105002979024508,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24323116119953866,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28814 : CornerProof.Search := (.branch (2,3) .done .done)
def c28847 : Cut := ⟨28847,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f28847 : AnnotatedLeaf := [⟨⟨12889269275271478,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨37113232896526941,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22055091866129516,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28847 : CornerProof.Search := (.branch (0,3) .done .done)
def c28938 : Cut := ⟨28938,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-15069044353181680,-12916323731298583),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28938 : AnnotatedLeaf := [⟨⟨52092342743050635,[0, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14034304220326062,[4, 2, 6, 1, 11]⟩,.terminal⟩,⟨⟨5930947074551238,[4, 2, 6, 10, 1]⟩,.terminal⟩]
def t28938 : CornerProof.Search := (.branch (1,1) .done .done)
def c28962 : Cut := ⟨28962,[(70742377520284405,75458536021636699),(31834069884127981,33602629322135091),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f28962 : AnnotatedLeaf := [⟨⟨16230559950856648,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨602850332910339,[4, 9, 5, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨55224183754160948,[4, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t28962 : CornerProof.Search := (.branch (2,3) .done .done)
def c29037 : Cut := ⟨29037,[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(12238635570170752,12918559768513571),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,4079545190056917),(-4305441243766195,0)]⟩
def f29037 : AnnotatedLeaf := [⟨⟨10064241861469694,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31161330680995938,[0, 9, 2, 10, 1, 11, 3, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30832021495462302,[0, 8, 5, 1, 11, 3, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t29037 : CornerProof.Search := (.branch (2,0) .done .done)
def c29054 : Cut := ⟨29054,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f29054 : AnnotatedLeaf := [⟨⟨25085814671699187,[11, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨27672758894883262,[0, 2, 12, 1, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19299020471345486,[0, 2, 12, 1, 3, 4]⟩,.terminal⟩]
def t29054 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c28665,c28696,c28814,c28847,c28938,c28962,c29037,c29054]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28665,t28665,c28665.box),(f28696,t28696,c28696.box),(f28814,t28814,c28814.box),(f28847,t28847,c28847.box),(f28938,t28938,c28938.box),(f28962,t28962,c28962.box),(f29037,t29037,c29037.box),(f29054,t29054,c29054.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28665 : FifthStrict.CornerKernel.rawCheck f28665 t28665 c28665.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28665 : StrictCut c28665 := physical c28665 f28665 t28665 check28665
theorem check28696 : FifthStrict.CornerKernel.rawCheck f28696 t28696 c28696.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28696 : StrictCut c28696 := physical c28696 f28696 t28696 check28696
theorem check28814 : FifthStrict.CornerKernel.rawCheck f28814 t28814 c28814.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28814 : StrictCut c28814 := physical c28814 f28814 t28814 check28814
theorem check28847 : FifthStrict.CornerKernel.rawCheck f28847 t28847 c28847.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28847 : StrictCut c28847 := physical c28847 f28847 t28847 check28847
theorem check28938 : FifthStrict.CornerKernel.rawCheck f28938 t28938 c28938.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28938 : StrictCut c28938 := physical c28938 f28938 t28938 check28938
theorem check28962 : FifthStrict.CornerKernel.rawCheck f28962 t28962 c28962.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28962 : StrictCut c28962 := physical c28962 f28962 t28962 check28962
theorem check29037 : FifthStrict.CornerKernel.rawCheck f29037 t29037 c29037.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29037 : StrictCut c29037 := physical c29037 f29037 t29037 check29037
theorem check29054 : FifthStrict.CornerKernel.rawCheck f29054 t29054 c29054.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29054 : StrictCut c29054 := physical c29054 f29054 t29054 check29054
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28665
  · exact area28696
  · exact area28814
  · exact area28847
  · exact area28938
  · exact area28962
  · exact area29037
  · exact area29054
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0069
