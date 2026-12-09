import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0352
def c29041 : Cut := ⟨29041,[(70742377520284405,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,11558711371827932),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,0)]⟩
def f29041 : AnnotatedLeaf := [⟨⟨2837854242001287,[0, 9, 2, 5, 10, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37757424544634285,[0, 9, 2, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12000923728363918,[5, 10, 3, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19461391522928445,[0, 9, 8, 2, 5, 10, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t29041 : CornerProof.Search := (.branch (0,1) .done (.branch (0,0) .done .done))
def c29075 : Cut := ⟨29075,[(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f29075 : AnnotatedLeaf := [⟨⟨196103301022340,[0, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35576239876069513,[0, 9, 8, 2, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24118252536728437,[2, 10, 1, 11, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12166998324107644,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t29075 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c29084 : Cut := ⟨29084,[(62489100142917890,63668139768255964),(84890853024341283,88427971900355503),(7074237752028440,7958517471031995),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f29084 : AnnotatedLeaf := [⟨⟨18850297585087384,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨8640180240577081,[0, 9, 8, 5, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24694949421767523,[0, 9, 5, 1, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19872166790495947,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩]
def t29084 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c29091 : Cut := ⟨29091,[(63668139768255964,64847179393594037),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f29091 : AnnotatedLeaf := [⟨⟨161764831206082,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6701919814672188,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨42220722113649714,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22973187278399950,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29091 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c29192 : Cut := ⟨29192,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29192 : AnnotatedLeaf := [⟨⟨3682389852597697,[4, 7, 0, 2, 10, 1, 6]⟩,.terminal⟩,⟨⟨20326881698043867,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17138124555130816,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30910197932155555,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t29192 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c29250 : Cut := ⟨29250,[(9432317002704587,14148475504056880),(120262041784483484,134410517288540364),(10611356628042660,14148475504056880),(-5439393586742557,-4079545190056918),(10763603109415485,12916323731298582),(-8159090380113836,0),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]⟩
def f29250 : AnnotatedLeaf := [⟨⟨12073416766442617,[0, 9, 8, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4597626500966677,[4, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22073808321777710,[0, 9, 8, 5, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33312742448740930,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29250 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done .done) .done)
def c29268 : Cut := ⟨29268,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,10611356628042660),(0,2719696793371278),(9687242798473936,10225422953944710),(-2719696793371279,0),(10763603109415485,11839963420357033),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f29268 : AnnotatedLeaf := [⟨⟨2400990810742729,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨776444282707111,[0, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25998687182465377,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42881471762012717,[7, 0, 5, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩]
def t29268 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done .done) .done)
def c29277 : Cut := ⟨29277,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]⟩
def f29277 : AnnotatedLeaf := [⟨⟨13953326414502723,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28889712391708993,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6744664523613420,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22469890708102799,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29277 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c29041,c29075,c29084,c29091,c29192,c29250,c29268,c29277]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29041,t29041,c29041.box),(f29075,t29075,c29075.box),(f29084,t29084,c29084.box),(f29091,t29091,c29091.box),(f29192,t29192,c29192.box),(f29250,t29250,c29250.box),(f29268,t29268,c29268.box),(f29277,t29277,c29277.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29041 : FifthStrict.CornerKernel.rawCheck f29041 t29041 c29041.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29041 : StrictCut c29041 := physical c29041 f29041 t29041 check29041
theorem check29075 : FifthStrict.CornerKernel.rawCheck f29075 t29075 c29075.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29075 : StrictCut c29075 := physical c29075 f29075 t29075 check29075
theorem check29084 : FifthStrict.CornerKernel.rawCheck f29084 t29084 c29084.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29084 : StrictCut c29084 := physical c29084 f29084 t29084 check29084
theorem check29091 : FifthStrict.CornerKernel.rawCheck f29091 t29091 c29091.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29091 : StrictCut c29091 := physical c29091 f29091 t29091 check29091
theorem check29192 : FifthStrict.CornerKernel.rawCheck f29192 t29192 c29192.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29192 : StrictCut c29192 := physical c29192 f29192 t29192 check29192
theorem check29250 : FifthStrict.CornerKernel.rawCheck f29250 t29250 c29250.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29250 : StrictCut c29250 := physical c29250 f29250 t29250 check29250
theorem check29268 : FifthStrict.CornerKernel.rawCheck f29268 t29268 c29268.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29268 : StrictCut c29268 := physical c29268 f29268 t29268 check29268
theorem check29277 : FifthStrict.CornerKernel.rawCheck f29277 t29277 c29277.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29277 : StrictCut c29277 := physical c29277 f29277 t29277 check29277
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29041
  · exact area29075
  · exact area29084
  · exact area29091
  · exact area29192
  · exact area29250
  · exact area29268
  · exact area29277
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0352
