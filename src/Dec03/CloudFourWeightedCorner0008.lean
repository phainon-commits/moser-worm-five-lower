import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0008
def c9131 : Cut := ⟨9131,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9131 : AnnotatedLeaf := [⟨⟨1341353770340691,[0, 8, 2, 10, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨70716240267587244,[5, 10, 1, 7, 0, 8]⟩,.terminal⟩]
def t9131 : CornerProof.Search := (.branch (1,1) .done .done)
def c9180 : Cut := ⟨9180,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f9180 : AnnotatedLeaf := [⟨⟨34663100896320571,[4, 7, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨37394493141607364,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t9180 : CornerProof.Search := (.branch (2,1) .done .done)
def c9220 : Cut := ⟨9220,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9220 : AnnotatedLeaf := [⟨⟨39826298229518908,[0, 2, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32231295808409027,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t9220 : CornerProof.Search := (.branch (1,0) .done .done)
def c9222 : Cut := ⟨9222,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9222 : AnnotatedLeaf := [⟨⟨39826298229518908,[0, 2, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨32231295808409027,[0, 9, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9222 : CornerProof.Search := (.branch (1,0) .done .done)
def c9290 : Cut := ⟨9290,[(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f9290 : AnnotatedLeaf := [⟨⟨11660141532707563,[0, 9, 6, 2, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨60397452505220372,[2, 7, 10, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t9290 : CornerProof.Search := (.branch (2,1) .done .done)
def c9414 : Cut := ⟨9414,[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(9813850152926397,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9414 : AnnotatedLeaf := [⟨⟨29722431608857381,[8, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨42335162429070554,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t9414 : CornerProof.Search := (.branch (1,3) .done .done)
def c9418 : Cut := ⟨9418,[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9632347161608022,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9418 : AnnotatedLeaf := [⟨⟨31177742518614017,[8, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨40879851519313918,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t9418 : CornerProof.Search := (.branch (1,3) .done .done)
def c9454 : Cut := ⟨9454,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-9518938776799475,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9454 : AnnotatedLeaf := [⟨⟨27535311916559676,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨44522282121368259,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t9454 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c9131,c9180,c9220,c9222,c9290,c9414,c9418,c9454]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9131,t9131,c9131.box),(f9180,t9180,c9180.box),(f9220,t9220,c9220.box),(f9222,t9222,c9222.box),(f9290,t9290,c9290.box),(f9414,t9414,c9414.box),(f9418,t9418,c9418.box),(f9454,t9454,c9454.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9131 : FifthStrict.CornerKernel.rawCheck f9131 t9131 c9131.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9131 : StrictCut c9131 := physical c9131 f9131 t9131 check9131
theorem check9180 : FifthStrict.CornerKernel.rawCheck f9180 t9180 c9180.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9180 : StrictCut c9180 := physical c9180 f9180 t9180 check9180
theorem check9220 : FifthStrict.CornerKernel.rawCheck f9220 t9220 c9220.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9220 : StrictCut c9220 := physical c9220 f9220 t9220 check9220
theorem check9222 : FifthStrict.CornerKernel.rawCheck f9222 t9222 c9222.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9222 : StrictCut c9222 := physical c9222 f9222 t9222 check9222
theorem check9290 : FifthStrict.CornerKernel.rawCheck f9290 t9290 c9290.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9290 : StrictCut c9290 := physical c9290 f9290 t9290 check9290
theorem check9414 : FifthStrict.CornerKernel.rawCheck f9414 t9414 c9414.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9414 : StrictCut c9414 := physical c9414 f9414 t9414 check9414
theorem check9418 : FifthStrict.CornerKernel.rawCheck f9418 t9418 c9418.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9418 : StrictCut c9418 := physical c9418 f9418 t9418 check9418
theorem check9454 : FifthStrict.CornerKernel.rawCheck f9454 t9454 c9454.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9454 : StrictCut c9454 := physical c9454 f9454 t9454 check9454
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9131
  · exact area9180
  · exact area9220
  · exact area9222
  · exact area9290
  · exact area9414
  · exact area9418
  · exact area9454
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0008
