import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0568
def c9102 : Cut := ⟨9102,[(56593902016227524,58951981266903670),(339563412097365133,367860363105478894),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-425572150388002),(-10878787173485114,0),(0,2152720621883097)]⟩
def f9102 : AnnotatedLeaf := [⟨⟨28203701974100539,[2, 12, 1, 8, 10, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨2037518041049319,[2, 7, 1, 10, 11, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9610403976509214,[2, 12, 1, 4, 11, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23230982544700470,[2, 7, 1, 4, 11, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8974987501568392,[2, 1, 4, 11]⟩,.terminal⟩]
def t9102 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
def c9188 : Cut := ⟨9188,[(0,4716158501352293),(122030601222490594,123799160660497704),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f9188 : AnnotatedLeaf := [⟨⟨172321700916438,[9, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨601654825367656,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1703561643065877,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨68389079955926152,[0, 8, 5, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨1190975912651811,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t9188 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c9223 : Cut := ⟨9223,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9223 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9223 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c9229 : Cut := ⟨9229,[(66026219018932111,70742377520284405),(208247873825337209,208690013684838987),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9229 : AnnotatedLeaf := [⟨⟨1528833794969324,[0, 7, 8, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨887672168691275,[0, 9, 2, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18599199640064921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27602976663492270,[8, 10, 11, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨23438911770710144,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9229 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c9349 : Cut := ⟨9349,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9349 : AnnotatedLeaf := [⟨⟨8526423917149297,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1736574035404245,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6171897214491036,[0, 9, 6, 2, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39150941704896813,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16471757165986542,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t9349 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c9385 : Cut := ⟨9385,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f9385 : AnnotatedLeaf := [⟨⟨12687660197603888,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9680993099227839,[4, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27316024084655633,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16226494533458622,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6146422122981953,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t9385 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c9451 : Cut := ⟨9451,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f9451 : AnnotatedLeaf := [⟨⟨3063112691026606,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25593962205187307,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13276633305489800,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13095628160269638,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17028257675954583,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t9451 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c9456 : Cut := ⟨9456,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6189958033024885,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]⟩
def f9456 : AnnotatedLeaf := [⟨⟨7926797233349856,[6, 2, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31967625398494014,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1712416512566822,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12709979965299542,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17740774928217700,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t9456 : CornerProof.Search := (.branch (0,0) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)
def cuts : List Cut := [c9102,c9188,c9223,c9229,c9349,c9385,c9451,c9456]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9102,t9102,c9102.box),(f9188,t9188,c9188.box),(f9223,t9223,c9223.box),(f9229,t9229,c9229.box),(f9349,t9349,c9349.box),(f9385,t9385,c9385.box),(f9451,t9451,c9451.box),(f9456,t9456,c9456.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9102 : FifthStrict.CornerKernel.rawCheck f9102 t9102 c9102.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9102 : StrictCut c9102 := physical c9102 f9102 t9102 check9102
theorem check9188 : FifthStrict.CornerKernel.rawCheck f9188 t9188 c9188.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9188 : StrictCut c9188 := physical c9188 f9188 t9188 check9188
theorem check9223 : FifthStrict.CornerKernel.rawCheck f9223 t9223 c9223.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9223 : StrictCut c9223 := physical c9223 f9223 t9223 check9223
theorem check9229 : FifthStrict.CornerKernel.rawCheck f9229 t9229 c9229.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9229 : StrictCut c9229 := physical c9229 f9229 t9229 check9229
theorem check9349 : FifthStrict.CornerKernel.rawCheck f9349 t9349 c9349.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9349 : StrictCut c9349 := physical c9349 f9349 t9349 check9349
theorem check9385 : FifthStrict.CornerKernel.rawCheck f9385 t9385 c9385.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9385 : StrictCut c9385 := physical c9385 f9385 t9385 check9385
theorem check9451 : FifthStrict.CornerKernel.rawCheck f9451 t9451 c9451.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9451 : StrictCut c9451 := physical c9451 f9451 t9451 check9451
theorem check9456 : FifthStrict.CornerKernel.rawCheck f9456 t9456 c9456.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9456 : StrictCut c9456 := physical c9456 f9456 t9456 check9456
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9102
  · exact area9188
  · exact area9223
  · exact area9229
  · exact area9349
  · exact area9385
  · exact area9451
  · exact area9456
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0568
