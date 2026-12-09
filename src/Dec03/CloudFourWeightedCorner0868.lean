import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0868
def c18517 : Cut := ⟨18517,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18517 : AnnotatedLeaf := [⟨⟨17785932053306983,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12079559676334350,[7, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3582593543619681,[2, 10, 11, 5, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨16327965172691703,[0, 9, 7, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22281543591975216,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t18517 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done) .done)
def c18711 : Cut := ⟨18711,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18711 : AnnotatedLeaf := [⟨⟨17159757830128070,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23089773992621933,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7665775444418895,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13174934473133033,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10967352297626002,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t18711 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (1,3) (.branch (2,2) (.branch (0,3) .done .done) .done) .done) .done) .done)
def c18794 : Cut := ⟨18794,[(0,9432317002704587),(431528502873734856,438602740625763297),(0,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-9518938776799475),(10763603109415485,16713789921862822),(-5439393586742557,0),(0,8610882487532388)]⟩
def f18794 : AnnotatedLeaf := [⟨⟨16830530052845167,[4, 0, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1757299600868679,[4, 0, 6, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25680738211239052,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10141610378276983,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17647415794698052,[0, 6, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t18794 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done .done)) (.branch (1,1) .done .done)) .done)
def c18816 : Cut := ⟨18816,[(70742377520284405,75458536021636699),(342216251254375798,343100530973379353),(0,10611356628042660),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f18816 : AnnotatedLeaf := [⟨⟨9497203927126218,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8516277703515744,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15212195323379518,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21662277580732036,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17169639503174416,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t18816 : CornerProof.Search := (.branch (0,3) (.branch (2,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done) .done)
def c18877 : Cut := ⟨18877,[(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,8159090380113834),(0,4305441243766194)]⟩
def f18877 : AnnotatedLeaf := [⟨⟨13260102861088465,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨3313547489760703,[0, 6, 10, 3, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16886463391066889,[0, 6, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11187562383488574,[4, 0, 9, 6, 1, 11]⟩,.terminal⟩,⟨⟨27409917912523302,[0, 6, 10, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩]
def t18877 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,1) .done .done) .done)) .done) .done)
def c19144 : Cut := ⟨19144,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-5439393586742557,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19144 : AnnotatedLeaf := [⟨⟨17219784327977456,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12036520612164219,[0, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3362168210536154,[0, 2, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6961640236752904,[0, 8, 5, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32477480650497201,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19144 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)))
def c19176 : Cut := ⟨19176,[(4716158501352293,7074237752028440),(113187804032455044,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,15069044353181679),(-2719696793371279,0),(5381801554707742,6458161865649291)]⟩
def f19176 : AnnotatedLeaf := [⟨⟨13678636438950946,[0, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3046683634706665,[0, 5, 1, 4, 7, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13263045634431483,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27708690630323057,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14360537699515782,[0, 9, 2, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t19176 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (1,2) (.branch (1,3) .done .done) .done) .done) .done))
def c19245 : Cut := ⟨19245,[(61310060517579817,62489100142917890),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f19245 : AnnotatedLeaf := [⟨⟨2398995968309383,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2776647368703966,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7867851095007881,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43903441055419398,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15110658550487305,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19245 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done) .done)
def cuts : List Cut := [c18517,c18711,c18794,c18816,c18877,c19144,c19176,c19245]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18517,t18517,c18517.box),(f18711,t18711,c18711.box),(f18794,t18794,c18794.box),(f18816,t18816,c18816.box),(f18877,t18877,c18877.box),(f19144,t19144,c19144.box),(f19176,t19176,c19176.box),(f19245,t19245,c19245.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18517 : FifthStrict.CornerKernel.rawCheck f18517 t18517 c18517.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18517 : StrictCut c18517 := physical c18517 f18517 t18517 check18517
theorem check18711 : FifthStrict.CornerKernel.rawCheck f18711 t18711 c18711.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18711 : StrictCut c18711 := physical c18711 f18711 t18711 check18711
theorem check18794 : FifthStrict.CornerKernel.rawCheck f18794 t18794 c18794.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18794 : StrictCut c18794 := physical c18794 f18794 t18794 check18794
theorem check18816 : FifthStrict.CornerKernel.rawCheck f18816 t18816 c18816.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18816 : StrictCut c18816 := physical c18816 f18816 t18816 check18816
theorem check18877 : FifthStrict.CornerKernel.rawCheck f18877 t18877 c18877.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18877 : StrictCut c18877 := physical c18877 f18877 t18877 check18877
theorem check19144 : FifthStrict.CornerKernel.rawCheck f19144 t19144 c19144.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19144 : StrictCut c19144 := physical c19144 f19144 t19144 check19144
theorem check19176 : FifthStrict.CornerKernel.rawCheck f19176 t19176 c19176.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19176 : StrictCut c19176 := physical c19176 f19176 t19176 check19176
theorem check19245 : FifthStrict.CornerKernel.rawCheck f19245 t19245 c19245.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19245 : StrictCut c19245 := physical c19245 f19245 t19245 check19245
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18517
  · exact area18711
  · exact area18794
  · exact area18816
  · exact area18877
  · exact area19144
  · exact area19176
  · exact area19245
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0868
