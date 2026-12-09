import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0039
def c6323 : Cut := ⟨6323,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6323 : AnnotatedLeaf := [⟨⟨33124809325960987,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3250188835903769,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35682595876063179,[2, 7, 10, 3, 4, 5, 12, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t6323 : CornerProof.Search := (.branch (1,0) .done .done)
def c6480 : Cut := ⟨6480,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6480 : AnnotatedLeaf := [⟨⟨41432212681348951,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14746041287990273,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨15879340068588711,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6480 : CornerProof.Search := (.branch (2,1) .done .done)
def c6518 : Cut := ⟨6518,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6518 : AnnotatedLeaf := [⟨⟨24054105665590880,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31676749459453949,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16326738912883105,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6518 : CornerProof.Search := (.branch (1,3) .done .done)
def c6566 : Cut := ⟨6566,[(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,13363130534073622),(-16318180760227671,-10878787173485114),(2784884776681600,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6566 : AnnotatedLeaf := [⟨⟨17482855668538492,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22403609178679075,[9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32171129190710367,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t6566 : CornerProof.Search := (.branch (1,0) .done .done)
def c6691 : Cut := ⟨6691,[(70742377520284405,71921417145622478),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-13258521867684984,-12918559768513574),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9816771367788695),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6691 : AnnotatedLeaf := [⟨⟨35310864223191593,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9492950665077740,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27253779149658602,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6691 : CornerProof.Search := (.branch (2,1) .done .done)
def c6701 : Cut := ⟨6701,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f6701 : AnnotatedLeaf := [⟨⟨8655686674526073,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨59977368837655050,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3424538525746811,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 7 .terminal)⟩]
def t6701 : CornerProof.Search := (.branch (0,3) .done .done)
def c6949 : Cut := ⟨6949,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6949 : AnnotatedLeaf := [⟨⟨27877816937231883,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35408199477102838,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8771577623593213,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t6949 : CornerProof.Search := (.branch (0,1) .done .done)
def c6964 : Cut := ⟨6964,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9858900875970885),(-7974158528183165,-6458161865649292),(-11728692421413639,-11558711371827934),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f6964 : AnnotatedLeaf := [⟨⟨28208661165691309,[6, 2, 1, 11, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨28627352104079066,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15221580768157560,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t6964 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c6323,c6480,c6518,c6566,c6691,c6701,c6949,c6964]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6323,t6323,c6323.box),(f6480,t6480,c6480.box),(f6518,t6518,c6518.box),(f6566,t6566,c6566.box),(f6691,t6691,c6691.box),(f6701,t6701,c6701.box),(f6949,t6949,c6949.box),(f6964,t6964,c6964.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6323 : FifthStrict.CornerKernel.rawCheck f6323 t6323 c6323.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6323 : StrictCut c6323 := physical c6323 f6323 t6323 check6323
theorem check6480 : FifthStrict.CornerKernel.rawCheck f6480 t6480 c6480.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6480 : StrictCut c6480 := physical c6480 f6480 t6480 check6480
theorem check6518 : FifthStrict.CornerKernel.rawCheck f6518 t6518 c6518.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6518 : StrictCut c6518 := physical c6518 f6518 t6518 check6518
theorem check6566 : FifthStrict.CornerKernel.rawCheck f6566 t6566 c6566.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6566 : StrictCut c6566 := physical c6566 f6566 t6566 check6566
theorem check6691 : FifthStrict.CornerKernel.rawCheck f6691 t6691 c6691.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6691 : StrictCut c6691 := physical c6691 f6691 t6691 check6691
theorem check6701 : FifthStrict.CornerKernel.rawCheck f6701 t6701 c6701.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6701 : StrictCut c6701 := physical c6701 f6701 t6701 check6701
theorem check6949 : FifthStrict.CornerKernel.rawCheck f6949 t6949 c6949.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6949 : StrictCut c6949 := physical c6949 f6949 t6949 check6949
theorem check6964 : FifthStrict.CornerKernel.rawCheck f6964 t6964 c6964.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6964 : StrictCut c6964 := physical c6964 f6964 t6964 check6964
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6323
  · exact area6480
  · exact area6518
  · exact area6566
  · exact area6691
  · exact area6701
  · exact area6949
  · exact area6964
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0039
