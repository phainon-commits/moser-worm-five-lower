import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0792
def c12906 : Cut := ⟨12906,[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-6727251943384680,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12906 : AnnotatedLeaf := [⟨⟨507658071338124,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8916013098758554,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5824256865612168,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1032910301279708,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10909752544518873,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15624603127385136,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18673290248387745,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10569109780647624,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t12906 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done .done) (.branch (1,0) .done (.branch (1,3) .done .done)))
def c13414 : Cut := ⟨13414,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13414 : AnnotatedLeaf := [⟨⟨313744672850104,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6703867157745276,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4413813627000008,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11972790702296463,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7725956570139129,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27857789581975162,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6389720619693624,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6679911106228165,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t13414 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,3) (.branch (1,1) .done .done) .done)))
def c16149 : Cut := ⟨16149,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16149 : AnnotatedLeaf := [⟨⟨6454483037243278,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨568047451738743,[12, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨8932477042933135,[2, 7, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨12059712060574949,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5214372924714449,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14188652667619214,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2372934682100904,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22266914171003260,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t16149 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) (.branch (1,3) .done .done))
def c16590 : Cut := ⟨16590,[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16590 : AnnotatedLeaf := [⟨⟨260823054086603,[0, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5135992925318039,[4, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨3413180303371395,[2, 1, 5, 6, 9]⟩,.terminal⟩,⟨⟨6482964161574740,[4, 0, 7, 1, 11]⟩,.terminal⟩,⟨⟨4329869560778586,[9, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨15492100684731441,[0, 2, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨35059179297008098,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨1883484051059030,[0, 7, 3, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t16590 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))
def c18452 : Cut := ⟨18452,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-3767261088295421,-3229080932824647),(-4079545190056918,0),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f18452 : AnnotatedLeaf := [⟨⟨8473893435218913,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5927233442327305,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4550774581265622,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16601426840542184,[2, 10, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12561896781692799,[2, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9118803641654003,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7664033380025434,[2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7159531935201671,[2, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t18452 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done)
def c21563 : Cut := ⟨21563,[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(538180155470774,1076360310941548),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f21563 : AnnotatedLeaf := [⟨⟨11114660008520368,[9, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8941966820837115,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10921877985929642,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨246635274355141,[2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11039504442266812,[4, 12, 0, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10341024962400783,[2, 10, 1, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13839122621828183,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨5612801921789889,[9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t21563 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done .done) (.branch (1,0) (.branch (1,3) .done .done) .done))
def c25438 : Cut := ⟨25438,[(71190887830720333,71232063598742005),(344604553604916212,344728080908981231),(3597886077638097,3886116453789807),(-16318180760227671,-13935491528299065),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25438 : AnnotatedLeaf := [⟨⟨1964559582897771,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨745239310008662,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25299677889108545,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨12452251292925960,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨9181314838642319,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8648730747449540,[4, 0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7578172296736585,[4, 0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨6187648080158550,[4, 0, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩]
def t25438 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done))
def c12521 : Cut := ⟨12521,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-9518938776799475,-9178976677628066),(-14530864197710906,-13992684042240132),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]⟩
def f12521 : AnnotatedLeaf := [⟨⟨72057594037927936,[8, 10, 1, 11, 6, 4, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t12521 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done))
def cuts : List Cut := [c12906,c13414,c16149,c16590,c18452,c21563,c25438,c12521]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12906,t12906,c12906.box),(f13414,t13414,c13414.box),(f16149,t16149,c16149.box),(f16590,t16590,c16590.box),(f18452,t18452,c18452.box),(f21563,t21563,c21563.box),(f25438,t25438,c25438.box),(f12521,t12521,c12521.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12906 : FifthStrict.CornerKernel.rawCheck f12906 t12906 c12906.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12906 : StrictCut c12906 := physical c12906 f12906 t12906 check12906
theorem check13414 : FifthStrict.CornerKernel.rawCheck f13414 t13414 c13414.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13414 : StrictCut c13414 := physical c13414 f13414 t13414 check13414
theorem check16149 : FifthStrict.CornerKernel.rawCheck f16149 t16149 c16149.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16149 : StrictCut c16149 := physical c16149 f16149 t16149 check16149
theorem check16590 : FifthStrict.CornerKernel.rawCheck f16590 t16590 c16590.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16590 : StrictCut c16590 := physical c16590 f16590 t16590 check16590
theorem check18452 : FifthStrict.CornerKernel.rawCheck f18452 t18452 c18452.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18452 : StrictCut c18452 := physical c18452 f18452 t18452 check18452
theorem check21563 : FifthStrict.CornerKernel.rawCheck f21563 t21563 c21563.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21563 : StrictCut c21563 := physical c21563 f21563 t21563 check21563
theorem check25438 : FifthStrict.CornerKernel.rawCheck f25438 t25438 c25438.box = true := check_of_batch batchCheckOK 6 rfl
theorem area25438 : StrictCut c25438 := physical c25438 f25438 t25438 check25438
theorem check12521 : FifthStrict.CornerKernel.rawCheck f12521 t12521 c12521.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12521 : StrictCut c12521 := physical c12521 f12521 t12521 check12521
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12906
  · exact area13414
  · exact area16149
  · exact area16590
  · exact area18452
  · exact area21563
  · exact area25438
  · exact area12521
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0792
