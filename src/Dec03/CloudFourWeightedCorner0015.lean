import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0015
def c17427 : Cut := ⟨17427,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f17427 : AnnotatedLeaf := [⟨⟨32925578148896648,[4, 2, 7, 10, 1, 11]⟩,(.rotate 5 .terminal)⟩,⟨⟨39132015889031287,[2, 7, 10, 1, 11, 8, 5, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t17427 : CornerProof.Search := (.branch (0,0) .done .done)
def c17535 : Cut := ⟨17535,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17535 : AnnotatedLeaf := [⟨⟨16586242504038541,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨55471351533889394,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17535 : CornerProof.Search := (.branch (1,1) .done .done)
def c17771 : Cut := ⟨17771,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-82897938484993)]⟩
def f17771 : AnnotatedLeaf := [⟨⟨12083761714930672,[4, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨59973832322997263,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩]
def t17771 : CornerProof.Search := (.branch (2,0) .done .done)
def c17870 : Cut := ⟨17870,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17870 : AnnotatedLeaf := [⟨⟨35819195961484037,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36238398076443898,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17870 : CornerProof.Search := (.branch (1,0) .done .done)
def c17991 : Cut := ⟨17991,[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9390644373926600),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17991 : AnnotatedLeaf := [⟨⟨24106817428900182,[2, 1, 11, 7, 12, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨47950776609027753,[4, 0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t17991 : CornerProof.Search := (.branch (1,1) .done .done)
def c18036 : Cut := ⟨18036,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18036 : AnnotatedLeaf := [⟨⟨23998500525599963,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨48059093512327972,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩]
def t18036 : CornerProof.Search := (.branch (2,0) .done .done)
def c18175 : Cut := ⟨18175,[(16506554754733027,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18175 : AnnotatedLeaf := [⟨⟨38100190485854504,[0, 8, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33957403552073431,[0, 2, 10, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t18175 : CornerProof.Search := (.branch (2,3) .done .done)
def c18316 : Cut := ⟨18316,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f18316 : AnnotatedLeaf := [⟨⟨20835655797906109,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51221938240021826,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18316 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c17427,c17535,c17771,c17870,c17991,c18036,c18175,c18316]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17427,t17427,c17427.box),(f17535,t17535,c17535.box),(f17771,t17771,c17771.box),(f17870,t17870,c17870.box),(f17991,t17991,c17991.box),(f18036,t18036,c18036.box),(f18175,t18175,c18175.box),(f18316,t18316,c18316.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17427 : FifthStrict.CornerKernel.rawCheck f17427 t17427 c17427.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17427 : StrictCut c17427 := physical c17427 f17427 t17427 check17427
theorem check17535 : FifthStrict.CornerKernel.rawCheck f17535 t17535 c17535.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17535 : StrictCut c17535 := physical c17535 f17535 t17535 check17535
theorem check17771 : FifthStrict.CornerKernel.rawCheck f17771 t17771 c17771.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17771 : StrictCut c17771 := physical c17771 f17771 t17771 check17771
theorem check17870 : FifthStrict.CornerKernel.rawCheck f17870 t17870 c17870.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17870 : StrictCut c17870 := physical c17870 f17870 t17870 check17870
theorem check17991 : FifthStrict.CornerKernel.rawCheck f17991 t17991 c17991.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17991 : StrictCut c17991 := physical c17991 f17991 t17991 check17991
theorem check18036 : FifthStrict.CornerKernel.rawCheck f18036 t18036 c18036.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18036 : StrictCut c18036 := physical c18036 f18036 t18036 check18036
theorem check18175 : FifthStrict.CornerKernel.rawCheck f18175 t18175 c18175.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18175 : StrictCut c18175 := physical c18175 f18175 t18175 check18175
theorem check18316 : FifthStrict.CornerKernel.rawCheck f18316 t18316 c18316.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18316 : StrictCut c18316 := physical c18316 f18316 t18316 check18316
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17427
  · exact area17535
  · exact area17771
  · exact area17870
  · exact area17991
  · exact area18036
  · exact area18175
  · exact area18316
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0015
