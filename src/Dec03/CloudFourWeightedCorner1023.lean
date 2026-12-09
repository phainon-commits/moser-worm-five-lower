import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1023
def c13399 : Cut := ⟨13399,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f13399 : AnnotatedLeaf := [⟨⟨29645920134931969,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1267411005527543,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18661458626292789,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10628623238996569,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11854181032179063,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t13399 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (1,0) (.branch (0,1) .done .done) .done)) .done)))))
def c15732 : Cut := ⟨15732,[(61310060517579817,63668139768255964),(210458573122846097,212227132560853208),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15732 : AnnotatedLeaf := [⟨⟨8395884316259016,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12663420383257499,[2, 10, 1, 11, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11498559079433755,[2, 10, 1, 11, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26348612910344392,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨13151117348633271,[8, 10, 1, 11, 4, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t15732 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) (.branch (1,3) .done .done))))) .done) .done)
def c15797 : Cut := ⟨15797,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,0),(0,8610882487532388)]⟩
def f15797 : AnnotatedLeaf := [⟨⟨407024741448397,[7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨10807970904811705,[0, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨21034415120810272,[7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨15918097814890982,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23890085455966578,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15797 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done))) (.branch (1,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done)))
def c15849 : Cut := ⟨15849,[(0,18864634005409174),(254672559073023850,261746796825052290),(3537118876014220,7074237752028440),(0,10878787173485113),(0,8610882487532388),(0,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def f15849 : AnnotatedLeaf := [⟨⟨11804934062167376,[0, 9, 7, 8, 1, 5, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27946444805966388,[0, 9, 7, 10, 1, 5, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13387212470231473,[0, 7, 8, 1, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6760538876892905,[7, 10, 1, 11, 5, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12158463822669792,[0, 9, 7, 8, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t15849 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (1,3) .done .done)) (.branch (1,2) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))))
def c17529 : Cut := ⟨17529,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17529 : AnnotatedLeaf := [⟨⟨1509716627040686,[0, 9, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17653609811071374,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9927719526192803,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17259016661512158,[2, 7, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25707531412110913,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17529 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,1) (.branch (0,1) (.branch (2,0) (.branch (1,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done) .done) .done) .done))
def c18689 : Cut := ⟨18689,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-8072702332061615),(-14958332363542032,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f18689 : AnnotatedLeaf := [⟨⟨17493460456721253,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20217009667966130,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6572726889501266,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6339287090009921,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21435109933729363,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18689 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) (.branch (1,0) (.branch (1,1) .done (.branch (2,2) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)) .done) .done) .done))
def c18690 : Cut := ⟨18690,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f18690 : AnnotatedLeaf := [⟨⟨2407668318332298,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17830403352046616,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨24503427639135136,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22873585020423076,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4442509707990808,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t18690 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (2,2) (.branch (2,3) .done .done) .done) (.branch (2,3) .done .done))) .done) .done))
def c19267 : Cut := ⟨19267,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f19267 : AnnotatedLeaf := [⟨⟨938964996973922,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14914290855238149,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23656154368266454,[2, 7, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11535249353630738,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21012934463818670,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19267 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,2) (.branch (0,0) .done .done) .done)) .done)))))
def cuts : List Cut := [c13399,c15732,c15797,c15849,c17529,c18689,c18690,c19267]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13399,t13399,c13399.box),(f15732,t15732,c15732.box),(f15797,t15797,c15797.box),(f15849,t15849,c15849.box),(f17529,t17529,c17529.box),(f18689,t18689,c18689.box),(f18690,t18690,c18690.box),(f19267,t19267,c19267.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13399 : FifthStrict.CornerKernel.rawCheck f13399 t13399 c13399.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13399 : StrictCut c13399 := physical c13399 f13399 t13399 check13399
theorem check15732 : FifthStrict.CornerKernel.rawCheck f15732 t15732 c15732.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15732 : StrictCut c15732 := physical c15732 f15732 t15732 check15732
theorem check15797 : FifthStrict.CornerKernel.rawCheck f15797 t15797 c15797.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15797 : StrictCut c15797 := physical c15797 f15797 t15797 check15797
theorem check15849 : FifthStrict.CornerKernel.rawCheck f15849 t15849 c15849.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15849 : StrictCut c15849 := physical c15849 f15849 t15849 check15849
theorem check17529 : FifthStrict.CornerKernel.rawCheck f17529 t17529 c17529.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17529 : StrictCut c17529 := physical c17529 f17529 t17529 check17529
theorem check18689 : FifthStrict.CornerKernel.rawCheck f18689 t18689 c18689.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18689 : StrictCut c18689 := physical c18689 f18689 t18689 check18689
theorem check18690 : FifthStrict.CornerKernel.rawCheck f18690 t18690 c18690.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18690 : StrictCut c18690 := physical c18690 f18690 t18690 check18690
theorem check19267 : FifthStrict.CornerKernel.rawCheck f19267 t19267 c19267.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19267 : StrictCut c19267 := physical c19267 f19267 t19267 check19267
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13399
  · exact area15732
  · exact area15797
  · exact area15849
  · exact area17529
  · exact area18689
  · exact area18690
  · exact area19267
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1023
