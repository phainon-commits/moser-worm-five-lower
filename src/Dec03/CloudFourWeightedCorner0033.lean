import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0033
def c34967 : Cut := ⟨34967,[(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(1196788006129316,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f34967 : AnnotatedLeaf := [⟨⟨32514309575040362,[9, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39543284462887573,[9, 0, 2, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t34967 : CornerProof.Search := (.branch (1,0) .done .done)
def c35090 : Cut := ⟨35090,[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(17685594380071100,21222713256085320),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def f35090 : AnnotatedLeaf := [⟨⟨49260062660351340,[0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22797531377576595,[4, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35090 : CornerProof.Search := (.branch (0,1) .done .done)
def c35242 : Cut := ⟨35242,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-9149062643003164,-9014517604135471),(-1359848396685640,-679924198342820),(-10898148148283180,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35242 : AnnotatedLeaf := [⟨⟨40349252327139092,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31708341710788843,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t35242 : CornerProof.Search := (.branch (2,1) .done .done)
def c35273 : Cut := ⟨35273,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(-10726071911560831,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-5650891632443131,-5381801554707744)]⟩
def f35273 : AnnotatedLeaf := [⟨⟨32677064477426761,[0, 9, 2, 7, 1, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨39380529560501174,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35273 : CornerProof.Search := (.branch (1,1) .done .done)
def c35298 : Cut := ⟨35298,[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(225491328345906533,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f35298 : AnnotatedLeaf := [⟨⟨69551463343206119,[0, 2, 7, 1, 3, 8, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2506130694721816,[0, 2, 7, 1, 8, 5, 10]⟩,.terminal⟩]
def t35298 : CornerProof.Search := (.branch (1,0) .done .done)
def c2463 : Cut := ⟨2463,[(9432317002704587,18864634005409174),(139716195602561694,141484755040568805),(21222713256085320,28296951008113761),(-12238635570170754,-11558711371827934),(0,1076360310941548),(-13598483966856393,-10878787173485114),(902150268715752,4305441243766194),(-5439393586742557,-2719696793371279),(-6979794715225196,-4305441243766195)]⟩
def f2463 : AnnotatedLeaf := [⟨⟨32146293460036448,[4, 7, 0, 9, 3, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4805316595858039,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35105983982033447,[0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩]
def t2463 : CornerProof.Search := (.branch (0,3) .done .done)
def c2480 : Cut := ⟨2480,[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9149062643003162,9687242798473936),(-16318180760227671,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f2480 : AnnotatedLeaf := [⟨⟨22932808629686105,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18890377243870378,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨30234408164371451,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩]
def t2480 : CornerProof.Search := (.branch (1,1) .done .done)
def c2614 : Cut := ⟨2614,[(14148475504056880,16506554754733027),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-21757574346970227,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]⟩
def f2614 : AnnotatedLeaf := [⟨⟨13543793117672732,[4, 12, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19079782647411705,[4, 12, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨39434018272843498,[5, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t2614 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c34967,c35090,c35242,c35273,c35298,c2463,c2480,c2614]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34967,t34967,c34967.box),(f35090,t35090,c35090.box),(f35242,t35242,c35242.box),(f35273,t35273,c35273.box),(f35298,t35298,c35298.box),(f2463,t2463,c2463.box),(f2480,t2480,c2480.box),(f2614,t2614,c2614.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34967 : FifthStrict.CornerKernel.rawCheck f34967 t34967 c34967.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34967 : StrictCut c34967 := physical c34967 f34967 t34967 check34967
theorem check35090 : FifthStrict.CornerKernel.rawCheck f35090 t35090 c35090.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35090 : StrictCut c35090 := physical c35090 f35090 t35090 check35090
theorem check35242 : FifthStrict.CornerKernel.rawCheck f35242 t35242 c35242.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35242 : StrictCut c35242 := physical c35242 f35242 t35242 check35242
theorem check35273 : FifthStrict.CornerKernel.rawCheck f35273 t35273 c35273.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35273 : StrictCut c35273 := physical c35273 f35273 t35273 check35273
theorem check35298 : FifthStrict.CornerKernel.rawCheck f35298 t35298 c35298.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35298 : StrictCut c35298 := physical c35298 f35298 t35298 check35298
theorem check2463 : FifthStrict.CornerKernel.rawCheck f2463 t2463 c2463.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2463 : StrictCut c2463 := physical c2463 f2463 t2463 check2463
theorem check2480 : FifthStrict.CornerKernel.rawCheck f2480 t2480 c2480.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2480 : StrictCut c2480 := physical c2480 f2480 t2480 check2480
theorem check2614 : FifthStrict.CornerKernel.rawCheck f2614 t2614 c2614.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2614 : StrictCut c2614 := physical c2614 f2614 t2614 check2614
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34967
  · exact area35090
  · exact area35242
  · exact area35273
  · exact area35298
  · exact area2463
  · exact area2480
  · exact area2614
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0033
