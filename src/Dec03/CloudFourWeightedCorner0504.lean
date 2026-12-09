import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0504
def c31516 : Cut := ⟨31516,[(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f31516 : AnnotatedLeaf := [⟨⟨46995760421754947,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18634241175987971,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨6427592440185016,[0, 9, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩]
def t31516 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c31557 : Cut := ⟨31557,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f31557 : AnnotatedLeaf := [⟨⟨30971709248787686,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16176409677743461,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨24909475111396787,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t31557 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def c31727 : Cut := ⟨31727,[(9432317002704587,11790396253380733),(431528502873734856,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21729271565184010,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(0,1076360310941548)]⟩
def f31727 : AnnotatedLeaf := [⟨⟨23673208046530783,[8, 9, 10, 1, 7]⟩,.terminal⟩,⟨⟨38312030949241945,[4, 0, 9, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10072355042155206,[2, 6, 10, 1, 11, 8, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31727 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c31804 : Cut := ⟨31804,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f31804 : AnnotatedLeaf := [⟨⟨17614869253001112,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21702845069386100,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨32739879715540723,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩]
def t31804 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c31851 : Cut := ⟨31851,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31851 : AnnotatedLeaf := [⟨⟨38826935348916964,[0, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨103368708317634,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨33127289980693336,[0, 6, 2, 7, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t31851 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))
def c31936 : Cut := ⟨31936,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31936 : AnnotatedLeaf := [⟨⟨23709437740121925,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13368227600045488,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨34979928697760522,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩]
def t31936 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done)
def c31975 : Cut := ⟨31975,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31975 : AnnotatedLeaf := [⟨⟨29859421669977173,[0, 9, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1176200647109522,[0, 9, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41021971720841240,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t31975 : CornerProof.Search := (.branch (1,1) (.branch (0,1) (.branch (1,0) .done .done) .done) .done)
def c32009 : Cut := ⟨32009,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f32009 : AnnotatedLeaf := [⟨⟨5723372853076406,[9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3997453179732440,[9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨62336768005119088,[9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t32009 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c31516,c31557,c31727,c31804,c31851,c31936,c31975,c32009]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31516,t31516,c31516.box),(f31557,t31557,c31557.box),(f31727,t31727,c31727.box),(f31804,t31804,c31804.box),(f31851,t31851,c31851.box),(f31936,t31936,c31936.box),(f31975,t31975,c31975.box),(f32009,t32009,c32009.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31516 : FifthStrict.CornerKernel.rawCheck f31516 t31516 c31516.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31516 : StrictCut c31516 := physical c31516 f31516 t31516 check31516
theorem check31557 : FifthStrict.CornerKernel.rawCheck f31557 t31557 c31557.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31557 : StrictCut c31557 := physical c31557 f31557 t31557 check31557
theorem check31727 : FifthStrict.CornerKernel.rawCheck f31727 t31727 c31727.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31727 : StrictCut c31727 := physical c31727 f31727 t31727 check31727
theorem check31804 : FifthStrict.CornerKernel.rawCheck f31804 t31804 c31804.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31804 : StrictCut c31804 := physical c31804 f31804 t31804 check31804
theorem check31851 : FifthStrict.CornerKernel.rawCheck f31851 t31851 c31851.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31851 : StrictCut c31851 := physical c31851 f31851 t31851 check31851
theorem check31936 : FifthStrict.CornerKernel.rawCheck f31936 t31936 c31936.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31936 : StrictCut c31936 := physical c31936 f31936 t31936 check31936
theorem check31975 : FifthStrict.CornerKernel.rawCheck f31975 t31975 c31975.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31975 : StrictCut c31975 := physical c31975 f31975 t31975 check31975
theorem check32009 : FifthStrict.CornerKernel.rawCheck f32009 t32009 c32009.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32009 : StrictCut c32009 := physical c32009 f32009 t32009 check32009
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31516
  · exact area31557
  · exact area31727
  · exact area31804
  · exact area31851
  · exact area31936
  · exact area31975
  · exact area32009
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0504
