import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0090
def c2074 : Cut := ⟨2074,[(74279496396298625,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8913555367257121),(-2719696793371279,-1359848396685640),(-2152720621883098,-1383195957873853)]⟩
def f2074 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩]
def t2074 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c2079 : Cut := ⟨2079,[(9432317002704587,18864634005409174),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(-27196967933712784,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-5105802234568029,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f2079 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 7, 1, 4, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t2079 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c2082 : Cut := ⟨2082,[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-19037877553598949),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(-7253854244933409,-4305441243766195),(-5439393586742557,-2719696793371279),(0,1076360310941548)]⟩
def f2082 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t2082 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def c2089 : Cut := ⟨2089,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,538180155470774)]⟩
def f2089 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t2089 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done .done)))
def c2104 : Cut := ⟨2104,[(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9263128373213321,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f2104 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2104 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done .done)))
def c2111 : Cut := ⟨2111,[(0,4716158501352293),(435065621749749076,438602740625763297),(7074237752028440,7958517471031995),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(3229080932824645,3767261088295419)]⟩
def f2111 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t2111 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (0,1) .done .done) .done))
def c2128 : Cut := ⟨2128,[(7074237752028440,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10494513031680097),(-10198862975142295,-9858900875970885),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f2128 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t2128 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))
def c2145 : Cut := ⟨2145,[(14148475504056880,16506554754733027),(435065621749749076,438602740625763297),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(10763603109415485,11032693187150872),(-14958332363542032,-13598483966856393),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(121962521940775,2152720621883097)]⟩
def f2145 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8]⟩,.terminal⟩]
def t2145 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)
def cuts : List Cut := [c2074,c2079,c2082,c2089,c2104,c2111,c2128,c2145]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2074,t2074,c2074.box),(f2079,t2079,c2079.box),(f2082,t2082,c2082.box),(f2089,t2089,c2089.box),(f2104,t2104,c2104.box),(f2111,t2111,c2111.box),(f2128,t2128,c2128.box),(f2145,t2145,c2145.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2074 : FifthStrict.CornerKernel.rawCheck f2074 t2074 c2074.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2074 : StrictCut c2074 := physical c2074 f2074 t2074 check2074
theorem check2079 : FifthStrict.CornerKernel.rawCheck f2079 t2079 c2079.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2079 : StrictCut c2079 := physical c2079 f2079 t2079 check2079
theorem check2082 : FifthStrict.CornerKernel.rawCheck f2082 t2082 c2082.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2082 : StrictCut c2082 := physical c2082 f2082 t2082 check2082
theorem check2089 : FifthStrict.CornerKernel.rawCheck f2089 t2089 c2089.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2089 : StrictCut c2089 := physical c2089 f2089 t2089 check2089
theorem check2104 : FifthStrict.CornerKernel.rawCheck f2104 t2104 c2104.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2104 : StrictCut c2104 := physical c2104 f2104 t2104 check2104
theorem check2111 : FifthStrict.CornerKernel.rawCheck f2111 t2111 c2111.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2111 : StrictCut c2111 := physical c2111 f2111 t2111 check2111
theorem check2128 : FifthStrict.CornerKernel.rawCheck f2128 t2128 c2128.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2128 : StrictCut c2128 := physical c2128 f2128 t2128 check2128
theorem check2145 : FifthStrict.CornerKernel.rawCheck f2145 t2145 c2145.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2145 : StrictCut c2145 := physical c2145 f2145 t2145 check2145
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2074
  · exact area2079
  · exact area2082
  · exact area2089
  · exact area2104
  · exact area2111
  · exact area2128
  · exact area2145
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0090
