import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0315
def c8156 : Cut := ⟨8156,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8156 : AnnotatedLeaf := [⟨⟨55635471999740406,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8916517654948021,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2006798589636740,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5498805793602768,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t8156 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c8251 : Cut := ⟨8251,[(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(0,4305441243766194)]⟩
def f8251 : AnnotatedLeaf := [⟨⟨1674929918362877,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10287419074069529,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25523599719585489,[0, 2, 8, 10, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩,⟨⟨34571645325910039,[0, 8, 3, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t8251 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c8254 : Cut := ⟨8254,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f8254 : AnnotatedLeaf := [⟨⟨7058213697779980,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2747143747113107,[0, 9, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42175717852554257,[0, 9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨20076518740480591,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8254 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c8397 : Cut := ⟨8397,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9083614892066333),(-2719696793371279,-1359848396685640),(-2152720621883098,-284441587857197)]⟩
def f8397 : AnnotatedLeaf := [⟨⟨13841757912159974,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨2326210306667506,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨27648336874529888,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28241288944570566,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t8397 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c8544 : Cut := ⟨8544,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8544 : AnnotatedLeaf := [⟨⟨13323056567840556,[0, 9, 6, 2, 7, 1, 11, 3, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24746510953757302,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21882811742444837,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12105214773885238,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8544 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done .done) .done)
def c8674 : Cut := ⟨8674,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12947609697477970,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f8674 : AnnotatedLeaf := [⟨⟨1655399356017243,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23541922136612628,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23701687585595175,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23158584959702888,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t8674 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done .done) .done)
def c8675 : Cut := ⟨8675,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(13139086180387134,15069044353181679),(-2719696793371279,0),(5712005479386,2152720621883097)]⟩
def f8675 : AnnotatedLeaf := [⟨⟨1655399356017243,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23541922136612628,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23701687585595175,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23158584959702888,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t8675 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done .done) .done)
def c8773 : Cut := ⟨8773,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f8773 : AnnotatedLeaf := [⟨⟨13412005097027316,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8117209993938622,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 8 true) .terminal .terminal))⟩,⟨⟨11572749926970426,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨38955629019991570,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t8773 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c8156,c8251,c8254,c8397,c8544,c8674,c8675,c8773]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8156,t8156,c8156.box),(f8251,t8251,c8251.box),(f8254,t8254,c8254.box),(f8397,t8397,c8397.box),(f8544,t8544,c8544.box),(f8674,t8674,c8674.box),(f8675,t8675,c8675.box),(f8773,t8773,c8773.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8156 : FifthStrict.CornerKernel.rawCheck f8156 t8156 c8156.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8156 : StrictCut c8156 := physical c8156 f8156 t8156 check8156
theorem check8251 : FifthStrict.CornerKernel.rawCheck f8251 t8251 c8251.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8251 : StrictCut c8251 := physical c8251 f8251 t8251 check8251
theorem check8254 : FifthStrict.CornerKernel.rawCheck f8254 t8254 c8254.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8254 : StrictCut c8254 := physical c8254 f8254 t8254 check8254
theorem check8397 : FifthStrict.CornerKernel.rawCheck f8397 t8397 c8397.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8397 : StrictCut c8397 := physical c8397 f8397 t8397 check8397
theorem check8544 : FifthStrict.CornerKernel.rawCheck f8544 t8544 c8544.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8544 : StrictCut c8544 := physical c8544 f8544 t8544 check8544
theorem check8674 : FifthStrict.CornerKernel.rawCheck f8674 t8674 c8674.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8674 : StrictCut c8674 := physical c8674 f8674 t8674 check8674
theorem check8675 : FifthStrict.CornerKernel.rawCheck f8675 t8675 c8675.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8675 : StrictCut c8675 := physical c8675 f8675 t8675 check8675
theorem check8773 : FifthStrict.CornerKernel.rawCheck f8773 t8773 c8773.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8773 : StrictCut c8773 := physical c8773 f8773 t8773 check8773
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8156
  · exact area8251
  · exact area8254
  · exact area8397
  · exact area8544
  · exact area8674
  · exact area8675
  · exact area8773
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0315
