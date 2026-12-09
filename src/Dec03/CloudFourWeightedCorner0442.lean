import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0442
def c31455 : Cut := ⟨31455,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(0,679924198342819),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31455 : AnnotatedLeaf := [⟨⟨14484346510099691,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6789762712425640,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3723422984911847,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6432170055825804,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2777210432298199,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3928384758724757,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12270179779278734,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21652116804363259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31455 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c2601 : Cut := ⟨2601,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4012576123165963,-155697005165572),(-5439393586742557,0),(0,1076360310941548)]⟩
def f2601 : AnnotatedLeaf := [⟨⟨1928990367249021,[4, 12, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨542591881665746,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8202351958134355,[4, 12, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨101328829888015,[4, 12, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1970970617132359,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19895315436695819,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20030726427699863,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2343534823445459,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17041783696017294,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2601 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c24582 : Cut := ⟨24582,[(71067360526655314,71190887830720333),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-16318180760227671,-13935491528299065),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f24582 : AnnotatedLeaf := [⟨⟨1599878837295710,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10296316828135243,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3256758546181748,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8598451768525763,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1551840921606347,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩,⟨⟨496928192187305,[0, 6, 2, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨3572377725912519,[2, 7, 1, 11, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨16630555635159413,[0, 6, 2, 7, 1, 3, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26054485582923884,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t24582 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c25455 : Cut := ⟨25455,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3721413381703116,3762589149724788),(-16318180760227671,-13935491528299065),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25455 : AnnotatedLeaf := [⟨⟨4106993693037018,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4465760887704487,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨135124850298119,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22641558968286610,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨9967909721325051,[0, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4425665448308398,[2, 7, 10, 1, 8, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨2204887149432419,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨17924468542452422,[0, 6, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6185224777083407,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t25455 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) .done .done))
def c6957 : Cut := ⟨6957,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6957 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6957 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c6959 : Cut := ⟨6959,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6959 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6959 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c9661 : Cut := ⟨9661,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4311365819147992),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9661 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t9661 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c10006 : Cut := ⟨10006,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f10006 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 4, 7, 12, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10006 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c31455,c2601,c24582,c25455,c6957,c6959,c9661,c10006]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31455,t31455,c31455.box),(f2601,t2601,c2601.box),(f24582,t24582,c24582.box),(f25455,t25455,c25455.box),(f6957,t6957,c6957.box),(f6959,t6959,c6959.box),(f9661,t9661,c9661.box),(f10006,t10006,c10006.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31455 : FifthStrict.CornerKernel.rawCheck f31455 t31455 c31455.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31455 : StrictCut c31455 := physical c31455 f31455 t31455 check31455
theorem check2601 : FifthStrict.CornerKernel.rawCheck f2601 t2601 c2601.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2601 : StrictCut c2601 := physical c2601 f2601 t2601 check2601
theorem check24582 : FifthStrict.CornerKernel.rawCheck f24582 t24582 c24582.box = true := check_of_batch batchCheckOK 2 rfl
theorem area24582 : StrictCut c24582 := physical c24582 f24582 t24582 check24582
theorem check25455 : FifthStrict.CornerKernel.rawCheck f25455 t25455 c25455.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25455 : StrictCut c25455 := physical c25455 f25455 t25455 check25455
theorem check6957 : FifthStrict.CornerKernel.rawCheck f6957 t6957 c6957.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6957 : StrictCut c6957 := physical c6957 f6957 t6957 check6957
theorem check6959 : FifthStrict.CornerKernel.rawCheck f6959 t6959 c6959.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6959 : StrictCut c6959 := physical c6959 f6959 t6959 check6959
theorem check9661 : FifthStrict.CornerKernel.rawCheck f9661 t9661 c9661.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9661 : StrictCut c9661 := physical c9661 f9661 t9661 check9661
theorem check10006 : FifthStrict.CornerKernel.rawCheck f10006 t10006 c10006.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10006 : StrictCut c10006 := physical c10006 f10006 t10006 check10006
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31455
  · exact area2601
  · exact area24582
  · exact area25455
  · exact area6957
  · exact area6959
  · exact area9661
  · exact area10006
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0442
