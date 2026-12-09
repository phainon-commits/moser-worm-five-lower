import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0810
def c7865 : Cut := ⟨7865,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-4310522745297748),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7865 : AnnotatedLeaf := [⟨⟨8610102392019333,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2624017062683054,[2, 10, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨60823474583225547,[2, 7, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t7865 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (1,3) .done .done)))) .done)
def c7966 : Cut := ⟨7966,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7966 : AnnotatedLeaf := [⟨⟨43500240121849193,[6, 2, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3228558371152682,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25328795544926059,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t7966 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (0,1) .done .done) .done))) .done)
def c8001 : Cut := ⟨8001,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,14148475504056880),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f8001 : AnnotatedLeaf := [⟨⟨8836966935821277,[0, 6, 2, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8908724193807255,[6, 2, 1, 5, 0]⟩,.terminal⟩,⟨⟨54311902908299403,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t8001 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)))
def c8007 : Cut := ⟨8007,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10448972992536099,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f8007 : AnnotatedLeaf := [⟨⟨484951931330897,[12, 0, 6, 2, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨11995756190065082,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨59576885916531956,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩]
def t8007 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done))
def c8375 : Cut := ⟨8375,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8375 : AnnotatedLeaf := [⟨⟨19453591360431433,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2306387980797402,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨50297614696699099,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8375 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)))
def c8732 : Cut := ⟨8732,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f8732 : AnnotatedLeaf := [⟨⟨21931678320417599,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2931163638133633,[0, 9, 8, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47194752079376703,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8732 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done) .done)
def c9218 : Cut := ⟨9218,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9218 : AnnotatedLeaf := [⟨⟨32359259214723687,[0, 9, 7, 8, 3, 11, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32729675528273704,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6968659294930544,[0, 9, 8, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t9218 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)) .done)
def c9423 : Cut := ⟨9423,[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9423 : AnnotatedLeaf := [⟨⟨6958500255035107,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨35792410712628258,[2, 6, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29306683070264570,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t9423 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)) .done)
def cuts : List Cut := [c7865,c7966,c8001,c8007,c8375,c8732,c9218,c9423]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7865,t7865,c7865.box),(f7966,t7966,c7966.box),(f8001,t8001,c8001.box),(f8007,t8007,c8007.box),(f8375,t8375,c8375.box),(f8732,t8732,c8732.box),(f9218,t9218,c9218.box),(f9423,t9423,c9423.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7865 : FifthStrict.CornerKernel.rawCheck f7865 t7865 c7865.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7865 : StrictCut c7865 := physical c7865 f7865 t7865 check7865
theorem check7966 : FifthStrict.CornerKernel.rawCheck f7966 t7966 c7966.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7966 : StrictCut c7966 := physical c7966 f7966 t7966 check7966
theorem check8001 : FifthStrict.CornerKernel.rawCheck f8001 t8001 c8001.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8001 : StrictCut c8001 := physical c8001 f8001 t8001 check8001
theorem check8007 : FifthStrict.CornerKernel.rawCheck f8007 t8007 c8007.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8007 : StrictCut c8007 := physical c8007 f8007 t8007 check8007
theorem check8375 : FifthStrict.CornerKernel.rawCheck f8375 t8375 c8375.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8375 : StrictCut c8375 := physical c8375 f8375 t8375 check8375
theorem check8732 : FifthStrict.CornerKernel.rawCheck f8732 t8732 c8732.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8732 : StrictCut c8732 := physical c8732 f8732 t8732 check8732
theorem check9218 : FifthStrict.CornerKernel.rawCheck f9218 t9218 c9218.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9218 : StrictCut c9218 := physical c9218 f9218 t9218 check9218
theorem check9423 : FifthStrict.CornerKernel.rawCheck f9423 t9423 c9423.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9423 : StrictCut c9423 := physical c9423 f9423 t9423 check9423
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7865
  · exact area7966
  · exact area8001
  · exact area8007
  · exact area8375
  · exact area8732
  · exact area9218
  · exact area9423
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0810
